import SszProofs.X86_64.ssz_decode_value.PathA1

/-! Group (a) on x86-64, part 2: the `rep movsb` of the leaf's copy (offset 243).

With RCX = n it runs `n + 1` steps at one RIP (one byte per step, then the step at RCX = 0) and
moves `n` bytes. Own copies of the lemmas of `ssz_encode_value/Copy*.lean`.

- `pa_movsb_step`, `pa_movsb_done`, `Machine.accessOf_movsb`, `Machine.accessOf_movsb_done`.
- `paCopyMem`, `pa_copyMem_nat`: the memory after `n` byte moves between ranges that do not wrap
  and do not overlap.
- `PaInv`: off the writable bytes the memory is `M0`.
- `Setup.pa_copy`: the copy loop as a piece of `n + 1` steps. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem pa_movsb_step (len : Nat) (nz : s.regs.get .rcx ≠ 0) (df : s.flags.df = false) :
    X86.step ⟨.repstrop .rep .movs .b, len⟩ s = {s with
      regs := ((s.regs.set .rsi (s.regs.get .rsi + 1#64)).set .rdi (s.regs.get .rdi + 1#64)).set .rcx
        (s.regs.get .rcx - 1#64),
      mem := s.mem.writeSize .b (s.regs.get .rdi) (s.mem.readSize .b (s.regs.get .rsi))} := by
  have nz' : (s.regs.get .rcx = 0#64) = False := eq_false nz
  simp (config := {decide := true}) [X86.step, Cpu.stopped, live, stringIter, Cpu.readMem, Cpu.writeMem,
    Cpu.setReg, Cpu.setRip, Value.writeView, Op.lockIllegal, repApplies, RepPrefix.terminates, df, nz', Size.bytes]

theorem pa_movsb_done (len : Nat) (z : s.regs.get .rcx = 0) :
    X86.step ⟨.repstrop .rep .movs .b, len⟩ s = {s with rip := s.rip + BitVec.ofNat 64 len} := by
  simp (config := {decide := true}) [X86.step, Cpu.stopped, live, stringIter, Cpu.readMem, Cpu.writeMem,
    Cpu.setReg, Cpu.setRip, Value.writeView, Op.lockIllegal, repApplies, RepPrefix.terminates, z, Size.bytes]

end

namespace Machine
variable (s : Cpu) (len : Nat)

theorem accessOf_movsb (nz : s.regs.get .rcx ≠ 0) :
    accessOf ⟨.repstrop .rep .movs .b, len⟩ s = [⟨false, s.regs.get .rsi, 1⟩, ⟨true, s.regs.get .rdi, 1⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset, Size.bytes]
  exact nz

theorem accessOf_movsb_done (z : s.regs.get .rcx = 0) : accessOf ⟨.repstrop .rep .movs .b, len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, z]

end Machine

/-- The memory after `n` byte moves from `src` to `dst`. -/
def paCopyMem (M : Mem) (src dst : Val) : Nat → Mem
  | 0 => M
  | n + 1 => paCopyMem (M.writeSize .b dst (M.readSize .b src)) (src + 1#64) (dst + 1#64) n

theorem pa_byte_outside (M : Mem) (a v p : Val) (h : p ≠ a) : (M.writeSize .b a v).read p = M.read p := by
  apply writeN_read_outside
  show 1 ≤ (p - a).toNat
  by_contra c
  have z : p - a = 0 := BitVec.eq_of_toNat_eq (by show _ = 0; omega)
  exact h (by bv_omega)

theorem pa_byte_copy (M src : Mem) (a b : Val) : (M.writeSize .b a (src.readSize .b b)).read a = src.read b := by
  simp only [Mem.writeSize, Mem.readSize, Size.bytes]
  have h1 := writeN_read_inside M a (src.readN b 1) 1 0 (by omega) (by omega)
  have h2 := readN_byte src b 1 0 (by omega) (by omega)
  simp only [BitVec.add_zero] at h1 h2
  rw [h1, ← h2]

theorem pa_copyMem_nat (n : Nat) : ∀ (M : Mem) (S T : Nat), S + n ≤ 2 ^ 64 → T + n ≤ 2 ^ 64 →
    (S + n ≤ T ∨ T + n ≤ S) → ∀ P, P < 2 ^ 64 →
    (paCopyMem M (nv S) (nv T) n).read (nv P) =
      if T ≤ P ∧ P < T + n then M.read (nv (S + (P - T))) else M.read (nv P) := by
  induction n with
  | zero => intro M S T _ _ _ P _; simp only [paCopyMem]; rw [if_neg (by omega)]
  | succ n ih =>
    intro M S T hS hT ap P hP
    show (paCopyMem (M.writeSize .b (nv T) (M.readSize .b (nv S))) (nv S + 1#64) (nv T + 1#64) n).read (nv P) = _
    rw [show nv S + 1#64 = nv (S + 1) by rw [nv_add]; rfl, show nv T + 1#64 = nv (T + 1) by rw [nv_add]; rfl,
      ih _ (S + 1) (T + 1) (by omega) (by omega) (by omega) P hP]
    by_cases c1 : T + 1 ≤ P ∧ P < T + 1 + n
    · rw [if_pos c1, if_pos (by omega), pa_byte_outside _ _ _ _ (by
        intro c; have := congrArg BitVec.toNat c; rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)] at this
        omega),
        show S + 1 + (P - (T + 1)) = S + (P - T) by omega]
    · rw [if_neg c1]
      by_cases c2 : P = T
      · subst c2
        rw [if_pos (by omega), pa_byte_copy, Nat.sub_self, Nat.add_zero]
      · rw [pa_byte_outside _ _ _ _ (by
          intro c; have := congrArg BitVec.toNat c; rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)] at this
          omega)]
        rw [if_neg (by omega)]

/-- Off the writable bytes the memory is `M0`. -/
def PaInv (m : Bytes) (a : Args) (M0 M : Mem) : Prop := ∀ p, ¬writableW m a p → M.read p = M0.read p

theorem pa_safeAcc_cons {e : Env} {Al : Bool → Address → Prop} {x : DataAccess} {A : List DataAccess}
    (hx : ∀ j < x.bytes, stack e (x.address + BitVec.ofNat 64 j) ∨ code e.link (x.address + BitVec.ofNat 64 j) ∨
      Al x.write (x.address + BitVec.ofNat 64 j)) (hA : SafeAcc e Al A) : SafeAcc e Al (x :: A) := by
  intro acc h
  rcases List.mem_cons.mp h with rfl | h
  · exact hx
  · exact hA acc h

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem pa_text {M0 M : Mem} (t0 : TextLoaded e.link M0) (inv : PaInv m a M0 M) : TextLoaded e.link M :=
  TextLoaded.frame (fun p hp => inv p (fun w => h.adm.dataApart p w (Or.inl hp))) t0

theorem pa_inv_byte {M0 M : Mem} (inv : PaInv m a M0 M) {T : Nat} (hT : T < 2 ^ 64) (w : writableW m a (nv T))
    (v : Val) : PaInv m a M0 (M.writeSize .b (nv T) v) := by
  intro p hp
  rw [pa_byte_outside _ _ _ _ (fun c => hp (by rw [c]; exact w))]
  exact inv p hp

/-- `rep movsb` of `r` bytes from `S` to `T` at offset 243, as a piece. -/
theorem pa_copy {M0 : Mem} (t0 : TextLoaded e.link M0) :
    ∀ (r : Nat) (u : Cpu) (S T : Nat), u.ms = none → u.rip = pcOf dv e.link 243 → u.flags.df = false →
      u.regs.get .rsp = SP e → PaInv m a M0 u.mem → u.regs.get .rsi = nv S → u.regs.get .rdi = nv T →
      u.regs.get .rcx = nv r → r < 2 ^ 64 → (∀ k < r, Allowed m a false (nv (S + k))) →
      (∀ k < r, writableW m a (nv (T + k))) → S + r ≤ 2 ^ 64 → T + r ≤ 2 ^ 64 →
      ∃ tr t, DPiece e m a u t tr (r + 1) ∧ t.ms = none ∧ t.rip = pcOf dv e.link 245 ∧ t.flags = u.flags ∧
        t.mem = paCopyMem u.mem (nv S) (nv T) r ∧ t.regs.get .rcx = 0 ∧
        (∀ g, g ≠ .rsi → g ≠ .rdi → g ≠ .rcx → t.regs.get g = u.regs.get g) := by
  intro r
  induction r with
  | zero =>
    intro u S T live pc df sp inv si di cx _ _ _ _ _
    have z : u.regs.get .rcx = 0 := by rw [cx]; rfl
    have st : X86.step i243 u = {u with rip := u.rip + BitVec.ofNat 64 2} := pa_movsb_done u live 2 z
    have p := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 243 i243 i243_l u pc live
      (h.pa_text t0 inv) rfl rfl (by rw [show accessOf i243 u = _ from Machine.accessOf_movsb_done u 2 z]; exact safeAcc_nil _ _)
      (by rw [sp]; exact h.depth_sp.le.trans (by have := h.big; omega))
    rw [st] at p
    exact ⟨_, _, p, live, by show u.rip + _ = _; rw [pc, pcOf_next], rfl, rfl, z, fun _ _ _ _ => rfl⟩
  | succ r ih =>
    intro u S T live pc df sp inv si di cx hr rd wr hS hT
    have nz : u.regs.get .rcx ≠ 0 := by
      rw [cx]; intro c
      have := congrArg BitVec.toNat c
      rw [toNat_ofNat_lt hr] at this; simp at this
    have st : X86.step i243 u = _ := pa_movsb_step u live 2 nz df
    have p1 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 243 i243 i243_l u pc live
      (h.pa_text t0 inv) rfl rfl (by
        rw [show accessOf i243 u = _ from Machine.accessOf_movsb u 2 nz, si, di]
        refine pa_safeAcc_cons (fun k hk => Or.inr (Or.inr ?_)) (pa_safeAcc_cons (fun k hk => Or.inr (Or.inr ?_)) (safeAcc_nil _ _))
        · simp only at hk; have : k = 0 := by omega
          subst this; simpa using rd 0 (by omega)
        · simp only at hk; have : k = 0 := by omega
          subst this; simpa using allowed_wr (wr 0 (by omega)))
      (by rw [sp]; exact h.depth_sp.le.trans (by have := h.big; omega))
    have inv1 := h.pa_inv_byte inv (T := T) (by omega) (by simpa using wr 0 (by omega)) (u.mem.readSize .b (u.regs.get .rsi))
    rw [← di] at inv1
    obtain ⟨tr, t, p2, lt, pt, ft, mt, cxt, others⟩ := ih (X86.step i243 u) (S + 1) (T + 1)
      (by rw [st]; exact live) (by rw [st]; exact pc) (by rw [st]; exact df)
      (by rw [st]; simpa [Regs.get_set_ne] using sp) (by rw [st]; exact inv1)
      (by rw [st]; simp [Regs.get_set_ne, si, nv_add]) (by rw [st]; simp [Regs.get_set_ne, di, nv_add])
      (by rw [st]; simp only [Regs.get_set_same, cx]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]; simp; omega) (by omega)
      (fun k hk => by rw [show S + 1 + k = S + (k + 1) by omega]; exact rd _ (by omega))
      (fun k hk => by rw [show T + 1 + k = T + (k + 1) by omega]; exact wr _ (by omega))
      (by omega) (by omega)
    refine ⟨_, t, (p1.append p2).congr rfl (by omega), lt, pt, by rw [ft, st], ?_, cxt, ?_⟩
    · have e1 : (X86.step i243 u).mem = u.mem.writeSize .b (nv T) (u.mem.readSize .b (nv S)) := by
        rw [st]; show u.mem.writeSize .b (u.regs.get .rdi) (u.mem.readSize .b (u.regs.get .rsi)) = _
        rw [si, di]
      rw [mt, e1, paCopyMem, show nv S + 1#64 = nv (S + 1) by rw [nv_add]; rfl,
        show nv T + 1#64 = nv (T + 1) by rw [nv_add]; rfl]
    · intro g n1 n2 n3
      rw [others g n1 n2 n3, st]
      simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
        Regs.get_set_ne _ _ _ _ (Ne.symm n3)]

end Setup

end Ssz.X86_64.ssz_decode_value
