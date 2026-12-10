import SszProofs.X86_64.ssz_get_generalized_index.Loop

/-! After the loop: label 90 (the 64-bit limit, the index store) or a refusal, to
label 99 with the status in RAX. -/
namespace Ssz.X86_64.ssz_get_generalized_index
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.GetGeneralizedIndex
open Crypto.ARM64.Imported (DataAccess)

def status : Except Nat GState → Nat
  | .error c => c
  | .ok st => if st.over then 23 else 0

def exitAcc (P g : Nat) : Except Nat GState → List DataAccess
  | .error _ => []
  | .ok st => [rd (P + 16)] ++ (if st.over then [] else [rd P, wr g])

def exitLen : Except Nat GState → Nat
  | .error _ => 0
  | .ok st => 2 + (if st.over then 1 else 4)

section
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem keep_slots {M : Mem} (k : Keep e M) (p : Val) (lo : (e.cpu.regs.get .rsp).toNat - 48 ≤ p.toNat)
    (hi : p.toNat < (e.cpu.regs.get .rsp).toNat + 8) : M.read p = (pushMem e.cpu.mem (e.cpu.regs.get .rsp) e.cpu).read p :=
  k p (by omega)

theorem seg_exit {r : Except Nat GState} {t : Cpu} (lo : LoopOut e m a r t) :
    ∃ tr u, Piece e t u tr (exitAcc (sp e) a.gindex r) (exitLen r) ∧ u.ms = none ∧ u.rip = pcAt e.link 680 ∧
      u.regs.get .rsp = nv (sp e) ∧ u.regs.get .rax = nv (status r) ∧ TextLoaded e.link u.mem ∧
      (∀ p : Val, (e.cpu.regs.get .rsp).toNat - 48 ≤ p.toNat → p.toNat < (e.cpu.regs.get .rsp).toNat + 8 →
        u.mem.read p = (pushMem e.cpu.mem (e.cpu.regs.get .rsp) e.cpu).read p) ∧
      (∀ p, ¬stack e p → ¬Within a.gindex 8 p → u.mem.read p = m p) ∧
      (∀ st, r = .ok st → st.over = false → u64At u.mem.read a.gindex = st.index) := by
  have room := h.room
  have gb := h.gbuf
  cases r with
  | error c =>
    obtain ⟨k, c1, rp, rax⟩ := lo
    exact ⟨[], t, by simpa [exitAcc, exitLen] using Piece.nil e t, c1.live, rp, c1.rsp, rax, c1.text h,
      fun p lo hi => keep_slots h c1.keep p lo hi, fun p ns _ => h.keep_data c1.keep p ns, fun st hst => by cases hst⟩
  | ok st =>
    obtain ⟨k, c1, rp, r8, fl, hix⟩ := lo
    obtain ⟨tr1, t1, p1, g1, m1, l1, rp1⟩ := seg_fin h c1 rp st.over fl
    have c2 := c1.frame l1 (fun g _ => by rw [g1]) m1
    cases ho : st.over
    · rw [ho] at rp1
      simp only [Bool.false_eq_true, if_false] at rp1
      obtain ⟨tr2, t2, p2, l2, rp2, rsp2, rax2, m2⟩ := seg_ok h c2 rp1 st.index (by rw [g1, r8])
      have stg : ∀ p : Val, stack e p → (t2.mem.read p = t1.mem.read p) := by
        intro p sp'
        rw [m2]
        apply store_nat_outside _ _ gb.2
        have nw : ¬Within a.gindex 8 p := fun w => h.writable_not_stack w sp'
        unfold Within at nw; omega
      refine ⟨tr1 ++ tr2, t2, by simpa [exitAcc, exitLen, ho] using p1.append p2, l2, rp2, rsp2, by rw [rax2]; simp [status, ho],
        ?_, ?_, ?_, ?_⟩
      · rw [m2]
        apply (textLoaded_store _).mpr (c2.text h)
        apply textApart_nat _ _ gb.2
        intro p lo hi
        exact h.adm.dataApart p ⟨lo, hi⟩
      · intro p lo hi
        rw [stg p ((h.stack_iff p).mpr (by omega)), keep_slots h c2.keep p lo hi]
      · intro p ns nw
        rw [m2, store_nat_outside _ _ gb.2 _ _ (by unfold Within at nw; omega), h.keep_data c2.keep p ns]
      · intro st' hst hov
        cases hst
        have e1 : t2.mem.readSize .q (nv a.gindex) = nv (u64At t2.mem.read a.gindex) :=
          u64_read_local _ _ _ (fun _ _ => rfl)
        have e2 : t2.mem.readSize .q (nv a.gindex) = nv st.index := by rw [m2, load_store]
        rw [e2] at e1
        exact ((nv_inj hix (u64_lt _ _)).mp e1).symm
    · rw [ho] at rp1
      simp only [if_true] at rp1
      obtain ⟨tr2, t2, p2, c3, rp2, rax2, m2⟩ := seg_e86 h c2 rp1
      refine ⟨tr1 ++ tr2, t2, by simpa [exitAcc, exitLen, ho] using p1.append p2, c3.live, rp2, c3.rsp,
        by rw [rax2]; simp [status, ho], c3.text h, fun p lo hi => keep_slots h c3.keep p lo hi,
        fun p ns _ => h.keep_data c3.keep p ns, fun st' hst hov => by cases hst; rw [ho] at hov; cases hov⟩

end

end Ssz.X86_64.ssz_get_generalized_index
