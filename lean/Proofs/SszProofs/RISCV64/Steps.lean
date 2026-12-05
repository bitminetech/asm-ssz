import SszProofs.RISCV64.SailRun

/-! Unfolding `runCall` one listed asm-ssz instruction at a time, and over a
whole checked `crypto_sha256` call at once. Every function proof uses these. -/

namespace Ssz.RISCV64.Steps

open Crypto.RISCV64
open Crypto.RISCV64.SailPort (shaStarts sha_site step_offset RAMWindow)
open Ssz.RISCV64 (Op Routine linked localAt routineBase shaBase Kind nextDepth Event runCall runWith)
open Ssz.RISCV64.SailRun (imageSpan routines_inside linked_routines)

/-- One listed, permitted asm-ssz instruction. -/
theorem runCall_local {base : Addr} {s : CPU} {d n : Nat} {op : Op}
    (listed : localAt (s.pc - base).toNat = some op)
    (allowed : (op.accesses s).all (Access.permitted s.mem) = true) :
    runCall base s d (n + 1) =
      match nextDepth d op.kind with
      | none => some (op.step s, [(op.accesses s, op.kind, op.step s)])
      | some d' => (runCall base (op.step s) d' n).map
          fun r => (r.1, (op.accesses s, op.kind, op.step s) :: r.2) := by
  have hs : Ssz.RISCV64.step base s = some (op.step s, op.accesses s, op.kind) := by
    unfold Ssz.RISCV64.step
    rw [listed]
    simp [allowed]
  show runWith (Ssz.RISCV64.step base) s d (n + 1) = _
  unfold runWith
  rw [hs]
  rfl

set_option maxRecDepth 100000 in
/-- No listed instruction lies at or beyond `crypto_sha256`. -/
theorem localAt_none {off : Nat} (h : Image.shaOffset ≤ off) : localAt off = none := by
  unfold localAt
  apply List.findSome?_eq_none_iff.mpr
  intro rp mem
  have inside := (routines_inside rp.1 (linked_routines rp mem)).2
  obtain ⟨r, program⟩ := rp
  simp only at inside ⊢
  rw [if_neg (by omega)]

theorem sha_offset {base : Addr} (window : RAMWindow base imageSpan) {pc : Addr}
    (inside : (pc - shaBase base).toNat < Crypto.RISCV64.image.size) :
    (pc - base).toNat = Image.shaOffset + (pc - shaBase base).toNat := by
  have noWrap := window.noWrap
  have hsize : imageSpan = Image.shaOffset + Crypto.RISCV64.image.size := rfl
  obtain ⟨k, hk⟩ : ∃ k, k = (pc - shaBase base).toNat := ⟨_, rfl⟩
  have atPC : pc = shaBase base + BitVec.ofNat 64 k := by
    rw [hk, Crypto.ARM64.Imported.address_reconstruct]
  rw [← hk] at inside ⊢
  rw [atPC, Ssz.RISCV64.SailRun.sha_address,
    show base + BitVec.ofNat 64 (Image.shaOffset + k) - base = BitVec.ofNat 64 (Image.shaOffset + k) by
      rw [BitVec.add_comm, BitVec.add_sub_cancel],
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]

/-- The events of a checked SHA-256 path. -/
def shaEvents : List Instruction → CPU → List Event
  | [], _ => []
  | i :: tail, s =>
    (i.observations s, (if i.op = .ret then .ret else .plain), i.step s) :: shaEvents tail (i.step s)

theorem shaEvents_accesses (code : List Instruction) (s : CPU) :
    (shaEvents code s).flatMap (·.1) = accessTrace code s := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih => simp [shaEvents, accessTrace, ih]

theorem shaEvents_length (code : List Instruction) (s : CPU) :
    (shaEvents code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i tail ih => simp [shaEvents, ih]

theorem shaEvents_no_call (code : List Instruction) (s : CPU) :
    ∀ ev ∈ shaEvents code s, ev.2.1 ≠ .call := by
  induction code generalizing s with
  | nil => simp [shaEvents]
  | cons i tail ih =>
    intro ev h
    simp only [shaEvents, List.mem_cons] at h
    rcases h with rfl | h
    · split <;> simp
    · exact ih _ ev h

set_option maxRecDepth 100000 in
/-- A whole checked `crypto_sha256` call, entered at depth `d + 1`, returns to depth `d`. -/
theorem runCall_sha {base : Addr} {s out : CPU} {code : List Instruction}
    (path : ImageExecution (shaBase base) s code out)
    (perms : PermittedPath (shaBase base) s code)
    (start : (s.pc - shaBase base).toNat ∈ shaStarts)
    (window : RAMWindow base imageSpan)
    (hasRet : ∃ i ∈ code, i.op = .ret) {d n : Nat} {r : CPU × List Event}
    (rest : runCall base out d n = some r) :
    runCall base s (d + 1) (code.length + n) = some (r.1, shaEvents code s ++ r.2) := by
  induction path generalizing d with
  | nil => simp at hasRet
  | @cons s out i tail decoded last restPath ih =>
    cases perms with
    | cons loaded allowed tailPerms =>
      have site := sha_site start decoded
      have inside : (s.pc - shaBase base).toNat < Crypto.RISCV64.image.size := by
        have := (decodeAt_range decoded).2
        have : codeEnd < Crypto.RISCV64.image.size := by decide
        omega
      have notLocal : localAt (s.pc - base).toNat = none := by
        rw [sha_offset window inside]; exact localAt_none (by omega)
      have checked : checkedStep (shaBase base) s =
          some (i.step s, i.observations s, i.op == .ret) := by
        have f : fetched (shaBase base) s = some i := (fetch_loaded _ s loaded).trans decoded
        simp [checkedStep, f, allowed]
      have hs : Ssz.RISCV64.step base s =
          some (i.step s, i.observations s, if i.op = .ret then .ret else .plain) := by
        unfold Ssz.RISCV64.step
        rw [notLocal]
        simp only [start, if_true, checked]
        by_cases ret : i.op = .ret <;> simp [ret]
      by_cases ret : i.op = .ret
      · have tailNil := last ret
        subst tailNil
        cases restPath
        show runWith (Ssz.RISCV64.step base) s (d + 1) (1 + n) = _
        rw [Nat.add_comm 1 n]
        unfold runWith
        rw [hs]
        simp only [ret, if_true, nextDepth, Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
        change (runCall base (i.step s) d n).map _ = _
        rw [rest]
        simp [shaEvents, ret]
      · have nextStart := site.2 _ (step_offset (base := shaBase base) ret)
        obtain ⟨a, ha, ra⟩ := hasRet
        have tailRet : ∃ a ∈ tail, a.op = .ret :=
          ⟨a, (List.mem_cons.mp ha).resolve_left (fun h => ret (h ▸ ra)), ra⟩
        have recurse := ih tailPerms nextStart tailRet rest
        show runWith (Ssz.RISCV64.step base) s (d + 1) ((i :: tail).length + n) = _
        rw [show (i :: tail).length + n = (tail.length + n) + 1 by simp; omega]
        unfold runWith
        rw [hs]
        simp only [ret, if_false, nextDepth]
        change (runCall base (i.step s) (d + 1) (tail.length + n)).map _ = _
        rw [recurse]
        simp [shaEvents, ret]

end Ssz.RISCV64.Steps
