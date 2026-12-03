import SszProofs.X86_64.ssz_encode_value.Head

/-! The memory after `rep movsb` between two ranges that do not wrap and do not overlap,
and the copy as a piece. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue
open Crypto.ARM64.Imported (DataAccess)

theorem byte_copy (M src : Mem) (a b : Val) : (M.writeSize .b a (src.readSize .b b)).read a = src.read b := by
  simp only [Mem.writeSize, Mem.readSize, Size.bytes]
  have h1 := writeN_read_inside M a (src.readN b 1) 1 0 (by omega) (by omega)
  have h2 := readN_byte src b 1 0 (by omega) (by omega)
  simp only [BitVec.add_zero] at h1 h2
  rw [h1, ← h2]

theorem byte_other (M : Mem) (a v p : Val) (h : p ≠ a) : (M.writeSize .b a v).read p = M.read p :=
  byte_outside M a v p h

theorem copyMem_nat (n : Nat) : ∀ (M : Mem) (S T : Nat), S + n ≤ 2 ^ 64 → T + n ≤ 2 ^ 64 → (S + n ≤ T ∨ T + n ≤ S) →
    ∀ P, P < 2 ^ 64 → (copyMem M (nv S) (nv T) n).read (nv P) =
      if T ≤ P ∧ P < T + n then M.read (nv (S + (P - T))) else M.read (nv P) := by
  induction n with
  | zero => intro M S T _ _ _ P _; simp only [copyMem]; rw [if_neg (by omega)]
  | succ n ih =>
    intro M S T hS hT ap P hP
    show (copyMem (M.writeSize .b (nv T) (M.readSize .b (nv S))) (nv S + 1#64) (nv T + 1#64) n).read (nv P) = _
    rw [show nv S + 1#64 = nv (S + 1) by rw [nv_add]; rfl, show nv T + 1#64 = nv (T + 1) by rw [nv_add]; rfl,
      ih _ (S + 1) (T + 1) (by omega) (by omega) (by omega) P hP]
    by_cases c1 : T + 1 ≤ P ∧ P < T + 1 + n
    · rw [if_pos c1, if_pos (by omega), byte_other _ _ _ _ (by
        intro c; have := congrArg BitVec.toNat c; rw [nv_toNat (by omega), nv_toNat (by omega)] at this; omega),
        show S + 1 + (P - (T + 1)) = S + (P - T) by omega]
    · rw [if_neg c1]
      by_cases c2 : P = T
      · subst c2
        rw [if_pos (by omega), byte_copy, Nat.sub_self, Nat.add_zero]
      · rw [byte_other _ _ _ _ (by
          intro c; have := congrArg BitVec.toNat c; rw [nv_toNat (by omega), nv_toNat (by omega)] at this; omega)]
        rw [if_neg (by omega)]

theorem copyAcc_mem (S T : Nat) (hS : S + 0 < 2 ^ 64 ∨ True) : ∀ n (x : DataAccess), x ∈ copyAcc (nv S) (nv T) n →
    ∃ k < n, x = ⟨false, nv (S + k), 1⟩ ∨ x = ⟨true, nv (T + k), 1⟩ := by
  intro n
  induction n generalizing S T with
  | zero => intro x hx; simp [copyAcc] at hx
  | succ n ih =>
    intro x hx
    simp only [copyAcc, List.mem_cons] at hx
    rcases hx with rfl | rfl | hx
    · exact ⟨0, by omega, Or.inl (by simp)⟩
    · exact ⟨0, by omega, Or.inr (by simp)⟩
    · rw [show nv S + 1#64 = nv (S + 1) by rw [nv_add]; rfl, show nv T + 1#64 = nv (T + 1) by rw [nv_add]; rfl] at hx
      obtain ⟨k, hk, h⟩ := ih (S + 1) (T + 1) (Or.inr trivial) x hx
      refine ⟨k + 1, by omega, ?_⟩
      rw [show S + 1 + k = S + (k + 1) by omega, show T + 1 + k = T + (k + 1) by omega] at h
      exact h

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem memOK_byte {M : Mem} (ok : MemOK e m a M) (P : Nat) (hP : P < 2 ^ 64) (w : writable m a (nv P)) (v : Val) :
    MemOK e m a (M.writeSize .b (nv P) v) := by
  have r := h.rR
  have fr := h.writable_not_frame w
  rw [nv_toNat hP] at fr
  refine ⟨fun p ns nw => ?_, fun p lo hi => ?_⟩
  · rw [byte_other _ _ _ _ (fun c => nw (by rw [c]; exact w))]; exact ok.keep p ns nw
  · rw [byte_other _ _ _ _ (fun c => by subst c; rw [nv_toNat hP] at lo hi; omega)]; exact ok.saved p lo hi

/-- `rep movsb` of `r` bytes from `S` to `T` at offset `j` as a piece. -/
theorem copy_piece (j : Nat) (ok : listed ev j [movsbI] = true) :
    ∀ (r : Nat) (u : Cpu) (S T : Nat), u.ms = none → u.rip = pcAt e.link j → u.flags.df = false →
      u.regs.get .rsp = SP e → MemOK e m a u.mem → u.regs.get .rsi = nv S → u.regs.get .rdi = nv T →
      u.regs.get .rcx = nv r → r < 2 ^ 64 → (∀ k < r, readable m a (nv (S + k)) ∨ writable m a (nv (S + k))) →
      (∀ k < r, writable m a (nv (T + k))) → S + r ≤ 2 ^ 64 → T + r ≤ 2 ^ 64 →
      ∃ tr t, Piece e m a u t tr (r + 1) ∧ t.ms = none ∧ t.rip = pcAt e.link (j + 2) ∧ t.flags = u.flags ∧
        t.mem = copyMem u.mem (nv S) (nv T) r ∧ t.regs.get .rcx = 0 ∧
        (∀ g, g ≠ .rsi → g ≠ .rdi → g ≠ .rcx → t.regs.get g = u.regs.get g) := by
  intro r
  induction r with
  | zero =>
    intro u S T live pc df sp mok si di cx _ _ _ _ _
    have z : u.regs.get .rcx = 0 := by rw [cx]; rfl
    have st : X86.step movsbI u = {u with rip := u.rip + BitVec.ofNat 64 2} := movsb_done u live 2 z
    have p := one_piece (m := m) (a := a) j movsbI ok u pc live (h.text_of mok) rfl rfl
      (by rw [movsbI, Acc.movsb_done u 2 z]; exact safeAcc_nil) (by rw [sp]; exact h.depth_sp)
    rw [st] at p
    exact ⟨_, _, p, live, by show u.rip + _ = _; rw [pc, pc_next], rfl, rfl, z, fun _ _ _ _ => rfl⟩
  | succ r ih =>
    intro u S T live pc df sp mok si di cx hr rd wr hS hT
    have r0 := h.rR
    have nz : u.regs.get .rcx ≠ 0 := by
      rw [cx]; intro c
      have := congrArg BitVec.toNat c
      rw [nv_toNat hr, toNat_zero'] at this; omega
    have st := movsb_step u live 2 nz df
    have p1 := one_piece (m := m) (a := a) j movsbI ok u pc live (h.text_of mok) rfl rfl (by
      rw [movsbI, Acc.movsb u 2 nz, si, di]
      refine safeAcc_cons (fun k hk => Or.inr (Or.inr ?_)) (safeAcc_cons (fun k hk => Or.inr (Or.inr ?_)) safeAcc_nil)
      · simp only at hk; have : k = 0 := by omega
        subst this; simpa [Allowed] using rd 0 (by omega)
      · simp only at hk; have : k = 0 := by omega
        subst this; simpa [Allowed] using wr 0 (by omega)) (by rw [sp]; exact h.depth_sp)
    have mok1 := h.memOK_byte mok T (by omega) (by simpa using wr 0 (by omega)) (u.mem.readSize .b (u.regs.get .rsi))
    rw [← di] at mok1
    obtain ⟨tr, t, p2, lt, pt, ft, mt, cxt, others⟩ := ih (X86.step movsbI u) (S + 1) (T + 1)
      (by rw [movsbI, st]; exact live) (by rw [movsbI, st]; exact pc) (by rw [movsbI, st]; exact df)
      (by rw [movsbI, st]; simpa [Regs.get_set_ne] using sp) (by rw [movsbI, st]; exact mok1)
      (by rw [movsbI, st]; simp [Regs.get_set_ne, si, nv_add]) (by rw [movsbI, st]; simp [Regs.get_set_ne, di, nv_add])
      (by rw [movsbI, st]; simp only [Regs.get_set_same, cx]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, nv_toNat (by omega), nv_toNat (by omega)]; simp; omega) (by omega)
      (fun k hk => by rw [show S + 1 + k = S + (k + 1) by omega]; exact rd _ (by omega))
      (fun k hk => by rw [show T + 1 + k = T + (k + 1) by omega]; exact wr _ (by omega))
      (by omega) (by omega)
    refine ⟨_, t, (p1.append p2).congr rfl (by omega), lt, pt, by rw [ft, movsbI, st], ?_, cxt, ?_⟩
    · rw [mt, movsbI, st]
      show _ = copyMem (u.mem.writeSize .b (nv T) (u.mem.readSize .b (nv S))) (nv S + 1#64) (nv T + 1#64) r
      rw [si, di, show nv S + 1#64 = nv (S + 1) by rw [nv_add]; rfl, show nv T + 1#64 = nv (T + 1) by rw [nv_add]; rfl]
    · intro g n1 n2 n3
      rw [others g n1 n2 n3, movsbI, st]
      simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
        Regs.get_set_ne _ _ _ _ (Ne.symm n3)]

end Setup

end Ssz.X86_64.ssz_encode_value
