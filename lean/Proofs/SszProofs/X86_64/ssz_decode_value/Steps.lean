import SszProofs.X86_64.ssz_decode_value.Paths
import SszProofs.X86_64.ssz_get_generalized_index.Arith
import SszProofs.X86_64.Bridge
import SszProofs.X86_64.ssz_decode_value.Stores

/-! Shared tools of the path groups of `ssz_decode_value` on x86-64.

- Jumps of `dv` as pieces: `jcc_taken_piece`, `jcc_fall_piece`, `jmp_piece` (`pc_canonical`).
- Step and access lemmas missing elsewhere: `subRR_step`, `accessOf_cmpMI`, `accessOf_jcc`,
  `accessOf_jmp`.
- Memory at a label: `shared_not_cursor`, `CurAt.not_stores` (in write mode a byte apart from
  the value region is no byte of the stores), `Setup.shared_word` (a word of the shared
  reads is the entry memory's), `holds_append'` (`holds_append` with the bound from
  `WalkStoresIn`). -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Crypto.ARM64.Imported (DataAccess)

/-! ## Steps and accesses -/

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem subRR_step (d r : GPR) (len : Nat) :
    X86.step ⟨.bin .sub .q (.reg d) (.reg r), len⟩ s = {s with
      regs := s.regs.set d (s.regs.get d - s.regs.get r),
      rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.sub .q (s.regs.get d) (s.regs.get r) s.flags} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2,
    Operand.isMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView,
    Value.trunc, Op.lockIllegal, and_mask_q, Flags.subResult]

end

theorem accessOf_cmpMI (b : GPR) (d imm : Val) (len : Nat) (s : Cpu) :
    accessOf ⟨.bin .cmp .q (.mem {base := some b, disp := d}) (.imm imm), len⟩ s =
      [⟨false, s.regs.get b + d, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes]

theorem accessOf_jcc (c : Cc) (d : Val) (len : Nat) (s : Cpu) : accessOf ⟨.jcc c d, len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses]

theorem accessOf_jmp (d : Val) (len : Nat) (s : Cpu) : accessOf ⟨.jmp (.rel d), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses]

theorem pc_canonical (link : Link) (valid : link.Valid) (t : Nat) (ht : t < 2164) :
    canonical (pcOf dv link t) = true :=
  valid.canonicalText _ (by have := routines_end dv member; rw [size_eq] at this; omega)

/-! ## Jumps as pieces -/

section
variable {e : Env} {m : Bytes} {a : Args}

theorem jcc_taken_piece (j : Nat) (c : Cc) (d : Val) (len : Nat)
    (ok : listed dv j [⟨.jcc c d, len⟩] = true) (T : Nat) (hT : T < 2164)
    (target : BitVec.ofNat 64 (dv.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (dv.offset + T))
    (s : Cpu) (pc : s.rip = pcOf dv e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (holds : c.eval s.flags = true) (dep : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ e.bound)
    (valid : e.link.Valid) :
    DPiece e m a s {s with rip := pcOf dv e.link T} [(s.rip, ⟨.jcc c d, len⟩)] 1 := by
  have tgt := pcOf_jump dv e.link j len T d target
  have st : X86.step ⟨.jcc c d, len⟩ s = {s with rip := pcOf dv e.link T} := by
    rw [jcc_taken s live c d len holds (by rw [pc, tgt]; exact pc_canonical e.link valid T hT), pc, tgt]
  have p := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member j _ ok s pc live text rfl rfl
    (by rw [accessOf_jcc]; exact safeAcc_nil _ _) dep
  rw [st] at p; exact p

theorem jcc_fall_piece (j : Nat) (c : Cc) (d : Val) (len : Nat)
    (ok : listed dv j [⟨.jcc c d, len⟩] = true)
    (s : Cpu) (pc : s.rip = pcOf dv e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (holds : c.eval s.flags = false) (dep : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ e.bound) :
    DPiece e m a s {s with rip := pcOf dv e.link (j + len)} [(s.rip, ⟨.jcc c d, len⟩)] 1 := by
  have st : X86.step ⟨.jcc c d, len⟩ s = {s with rip := pcOf dv e.link (j + len)} := by
    rw [jcc_not s live c d len holds, pc, pcOf_next]
  have p := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member j _ ok s pc live text rfl rfl
    (by rw [accessOf_jcc]; exact safeAcc_nil _ _) dep
  rw [st] at p; exact p

theorem jmp_piece (j : Nat) (d : Val) (len : Nat)
    (ok : listed dv j [⟨.jmp (.rel d), len⟩] = true) (T : Nat) (hT : T < 2164)
    (target : BitVec.ofNat 64 (dv.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (dv.offset + T))
    (s : Cpu) (pc : s.rip = pcOf dv e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (dep : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ e.bound) (valid : e.link.Valid) :
    DPiece e m a s {s with rip := pcOf dv e.link T} [(s.rip, ⟨.jmp (.rel d), len⟩)] 1 := by
  have tgt := pcOf_jump dv e.link j len T d target
  have st : X86.step ⟨.jmp (.rel d), len⟩ s = {s with rip := pcOf dv e.link T} := by
    rw [jmp_step s live d len (by rw [pc, tgt]; exact pc_canonical e.link valid T hT), pc, tgt]
  have p := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member j _ ok s pc live text rfl rfl
    (by rw [accessOf_jmp]; exact safeAcc_nil _ _) dep
  rw [st] at p; exact p

end

/-! ## Memory at a label -/

theorem addr_toNat (p : Address) : addr p.toNat = p := by
  unfold addr; simp

theorem shared_not_cursor {m : Bytes} {a : Args} (he : Ssz.Contract.DecodeValue.entry m a) (q : Address)
    (hq : sharedReads m a.ctx a.desc q) : ¬Within a.cursor 16 q := by
  obtain ⟨_, _, _, _, _, _, _, _, _, ⟨a1, a2, a3, a4⟩, _⟩ := he
  unfold Apart at a1 a2 a3 a4
  intro hc
  unfold Within at hc
  rcases hq with q1 | q2 | q3 | q4
  · unfold descriptorBytes Within at q1; omega
  · unfold Within at q2; omega
  · unfold Within at q3; omega
  · unfold Within at q4; omega

/-- In write mode, a byte that no byte of the value region is lies in no store of `st`. -/
theorem CurAt.not_stores {e : Env} {m : Bytes} {a : Args} {u : Cpu} {st : DState} (c : CurAt e m a u st)
    (hw : writes m a = true) (p : Address) (hp : ∀ x : Nat, InRegion m a (addr x) → addr x ≠ p) :
    ¬InStores st.writes p := by
  rintro ⟨w, hwm, h1, h2⟩
  have hc := lastStore_cover st.writes p.toNat ⟨w, hwm, h1, h2⟩
  cases hl : lastStore st.writes p.toNat with
  | none => exact hc hl
  | some y =>
    obtain ⟨_, hR⟩ := c.inR hw _ _ hl
    exact hp p.toNat ((inRegion_iff m a _).mpr hR) (addr_toNat p)

-- The elaborator reduces the slot form test of `valueRegion` here: more heartbeats.
set_option maxHeartbeats 1000000 in
/-- `DecodeRequests.region_apart` for the folded region. -/
theorem region_apart' {m : Bytes} {a : Args} (he : Ssz.Contract.DecodeValue.entry m a) (hw : writes m a = true)
    (p : Address) (hp : InRegion m a p) :
    ¬Within a.cursor 16 p ∧ ¬Within a.slot 32 p ∧ ¬Within (pos m a) (endAddr m a - pos m a) p ∧
      ¬sharedReads m a.ctx a.desc p :=
  Ssz.Proofs.Reference.DecodeRequests.region_apart m a he hw p ((inRegion_iff m a p).mp hp)

theorem writes_iff (m : Bytes) (a : Args) : writes m a = true ↔ ctxWrite m a.ctx = 1 := by
  unfold writes; simp

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- A byte of the shared reads is the entry memory's at every label. -/
theorem shared_byte {u : Cpu} {st : DState} (c : CurAt e m a u st) (q : Address)
    (hq : sharedReads m a.ctx a.desc q) : u.mem.read q = m q := by
  apply c.keep q (h.readable_not_stack (Or.inl hq)) (shared_not_cursor h.entry q hq)
  intro hw
  apply c.not_stores hw q
  intro x hx eq
  obtain ⟨_, _, _, ns⟩ := region_apart' h.entry hw (addr x) hx
  rw [eq] at ns
  exact ns hq

/-- A word of the shared reads is the entry memory's. -/
theorem shared_word {u : Cpu} {st : DState} (c : CurAt e m a u st) (x : Nat) (hx : x + 8 ≤ 2 ^ 64)
    (hs : ∀ q : Address, Within x 8 q → sharedReads m a.ctx a.desc q) :
    u.mem.readSize .q (nv x) = nv (u64At m x) := by
  apply u64_read_local m u.mem x
  intro j hj
  apply h.shared_byte c
  apply hs
  unfold Within
  rw [toNat_ofNat_lt (by omega)]
  omega

/-- The `ctx.write` word. -/
theorem ctx_write_word {u : Cpu} {st : DState} (c : CurAt e m a u st) :
    u.mem.readSize .q (nv a.ctx + 0x10) = nv (ctxWrite m a.ctx) := by
  obtain ⟨⟨_, _, hcf, _⟩, _⟩ := h.entry
  have hcf' : a.ctx + 64 ≤ 2 ^ 64 := hcf
  rw [show nv a.ctx + 0x10 = nv (a.ctx + 16) by
    rw [show (0x10 : Val) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add]]
  exact h.shared_word c (a.ctx + 16) (by omega) (fun q hq => by
    right; left; unfold Within at hq ⊢; omega)

theorem write_cases : ctxWrite m a.ctx = 0 ∨ ctxWrite m a.ctx = 1 := by
  obtain ⟨⟨_, _, _, _, _, _, _, h01⟩, _⟩ := h.entry
  exact h01

end Setup

/-- `holds_append` with the bound of the first stores from `WalkStoresIn`. -/
theorem holds_append' {M M' : Bytes} {ws vs : List (Nat × ByteArray)} (hw : HoldsStores M ws)
    (lt : ∀ p x, lastStore ws p = some x → p < 2 ^ 64) (same : ∀ p : Address, ¬InStores vs p → M' p = M p)
    (hv : HoldsStores M' vs) : HoldsStores M' (ws ++ vs) := by
  intro p x hp
  rw [lastStore_append] at hp
  cases hl : lastStore vs p with
  | some y => rw [hl] at hp; exact hv p x (by rw [hl]; exact hp)
  | none =>
    rw [hl] at hp
    have hx := hw p x hp
    have plt : p < 2 ^ 64 := lt p x hp
    unfold byteAt at hx ⊢
    rw [same (addr p) ?_]
    · exact hx
    · rintro ⟨w, hwm, h1, h2⟩
      unfold addr at h1 h2
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt plt] at h1 h2
      exact lastStore_cover vs p ⟨w, hwm, h1, h2⟩ hl

end Ssz.X86_64.ssz_decode_value
