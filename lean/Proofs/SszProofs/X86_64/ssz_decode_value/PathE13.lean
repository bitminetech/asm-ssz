import SszProofs.X86_64.ssz_decode_value.PathE12

/-! Group (e) on x86-64, loop 52: the exit, a refusing child, one entry, and the loop.

- `Setup.call_err`: after a `call` that refused: `test %rax, %rax`, `jne 2131`, the walk's refusal.
- `Setup.lw_after`: the locals of the frame survive a call.
- `Setup.l52_exit`: no entry left: `J1967`.
- `Setup.l52_iter`: one entry (setup, `call`, next) or the refusal.
- `Setup.loop52`: the loop by induction on the entries left. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_get_generalized_index (e_sub ne_logic imul_eq addRR_step stImm_step cmpMI_step testRR_step)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall elemStart)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall childFuel)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 4000000 in
/-- A refusing child: `test %rax, %rax` at `J + 5`, `jne 2131` taken. -/
theorem call_err {SB : Bytes → Args → Nat} {f : Cpu} {n J : Nat} (R : Reach e m a f n) (co : Core e m a f)
    (pc : f.rip = pcOf dv e.link J) {c : Nat} (hrax : f.regs.get .rax = nv c) (hc0 : c ≠ 0) (hc64 : c < 2 ^ 64)
    (hkeep : writes m a = false → KeepM e m a f.mem) (hwk : walk m a = .error c) (hn : n + 14 ≤ SB m a)
    {d : Val} (ok1 : listed dv J [⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩] = true)
    (ok2 : listed dv (J + 3) [⟨.jcc .ne d, 6⟩] = true)
    (target : BitVec.ofNat 64 (dv.offset + (J + 3)) + BitVec.ofNat 64 6 + d = BitVec.ofNat 64 (dv.offset + 2131)) :
    Fin SB e m a := by
  have l0 := co.fr.live
  have st1 := testRR_step f l0 .rax 3
  have p1 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member J _ ok1 f pc l0 co.fr.text rfl rfl
    (by rw [show accessOf ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ f = [] from
          accessOf_binRegReg f 3 .test .q .rax .rax]; exact safeAcc_nil _ _) (by rw [co.fr.rsp]; exact h.dsp)
  generalize hs1 : X86.step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ f = s1 at p1 st1
  have l1 : s1.ms = none := by rw [st1]; exact l0
  have rp1 : s1.rip = pcOf dv e.link (J + 3) := by rw [st1]; show f.rip + _ = _; rw [pc, pcOf_next]
  have hold : Cc.ne.eval s1.flags = true := by
    rw [st1]
    show Cc.ne.eval (Flags.logic _ _ _ _) = _
    rw [ne_logic, hrax]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro c'; exact hc0 ((nv_eq_lit hc64 (by decide)).mp c')
  have pj := jcc_taken_piece (m := m) (a := a) (J + 3) .ne d 6 ok2 2131 (by decide) target s1 rp1 l1
    (by rw [st1]; exact co.fr.text) hold (by rw [st1]; show (_ + 8 - f.regs.get .rsp).toNat ≤ _; rw [co.fr.rsp]; exact h.dsp)
    h.adm.valid
  have R2 := (R.append p1).append pj
  have c2 : Core e m a ({s1 with rip := pcOf dv e.link 2131} : Cpu) :=
    Core.same co (by show s1.mem = _; rw [st1]) l1 (h.reach_df R2) (by show s1.regs.get .rsp = _; rw [st1])
      (by show s1.regs.get .r13 = _; rw [st1]) (by show s1.regs.get .rbx = _; rw [st1])
      (by show s1.regs.get .r12 = _; rw [st1])
  exact refuse_fin h R2 (by omega) c2.fr rfl (by show KeepM e m a s1.mem; rw [st1]; exact hkeep (by
    cases hw : writes m a
    · rfl
    · obtain ⟨r', hr', _⟩ := Ssz.Proofs.Reference.DecodeEntry3.walk_of_write m a h.entry hw
      rw [← walk_eq, hwk] at hr'; cases hr')) hc64
    (by show s1.regs.get .rax = _; rw [st1]; exact hrax) hwk

/-- The locals of the frame after a call. -/
theorem lw_after {u f : Cpu} {J j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (AC : AfterCall e m a u f J j t sc st') (c : Nat) (hc : c + 8 ≤ 176) : lw e f c = lw e u c := by
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  apply load_congr
  intro j' hj
  have e1 : nv (rE e - 168 + c) + BitVec.ofNat 64 j' = nv (rE e - 168 + c + j') := by rw [← BitVec.ofNat_add]
  rw [e1]
  apply AC.frame
  · exact h.stack_nat _ (by omega) (by omega)
  · rw [h.sp_toNat, toNat_ofNat_lt (by omega)]; omega

set_option maxHeartbeats 4000000 in
/-- Loop 52, no entry left: label 288. -/
theorem l52_exit {SB : Bytes → Args → Nat} (j1967 : J1967 SB e m a) {u : Cpu} {n r b : Nat} {stp : DState}
    {st : DState} (L : L52 e m a u n r b stp (cnt m a) st) (hn : n + 2 + 32 ≤ SB m a)
    (hpw : peWalk m a r b stp) (hes : (el m a).sszSize ≠ 0) (h0 : scope m a ≠ 0)
    (hdiv : scope m a % (el m a).sszSize = 0) (hlen : cnt m a ≤ (nd m a).length) : Fin SB e m a := by
  have g0 := L.gd
  have co0 := g0.core
  have l0 := co0.fr.live
  obtain ⟨sf1, v1⟩ := h.rdS co0 0x50 (by omega)
  obtain ⟨s1, g1, rg1, mm1, ff1⟩ := h.adv g0 i1491_l rfl rfl
    (by rw [accessOf_cmpMI .rsp 0x50#64 0x0#64 6 u]; exact sf1)
    (Ssz.X86_64.ssz_get_generalized_index.cmpMI_step u l0 .rsp 0x50#64 0x0#64 6) (keepR0 _) (df_sub _ _ _ _)
  have fz : Cc.e.eval s1.flags = true := by
    rw [ff1, e_sub, v1, L.l50, Nat.sub_self]; rfl
  have g2 := h.jt g1 i1497_l 1994 (by decide) (by rw [offset_eq]; rfl) fz
  have hstep : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok st) := by
    rw [hpw, pe_elems_fixed hes h0 hdiv hlen]
    exact congrArg (decFinish (slotRef m a)) L.pre
  exact j1967 _ _ st g2.reach (by omega) g2.core rfl hstep g2.cur

set_option maxHeartbeats 8000000 in
/-- One entry of loop 52. -/
theorem l52_iter {SB : Bytes → Args → Nat} {K : Nat} (hK : ∀ m' a', rank m' a' < rank m a → SB m' a' ≤ K)
    (rs : RegionOffStack e m a) (ih : IH SB m a) {s0 : Cpu} {n r b : Nat} {stp : DState} {k : Nat} {st : DState}
    (L : L52 e m a s0 n r b stp k st) (hk : k < cnt m a) (hel : (nd m a).element < (D m a).nodesCount)
    (top : TopCall m a (nd m a).element (tE m a b stp k) (el m a).sszSize st)
    (ci : ChildIn m a (nd m a).element (tE m a b stp k) (el m a).sszSize st)
    (hb64 : b < 2 ^ 64) (hb : n + K + 21 + 14 ≤ SB m a)
    (go : ∀ v n' st'', n' ≤ n + K + 21 → L52 e m a v n' r b stp (k + 1) st'' → Fin SB e m a) : Fin SB e m a := by
  obtain ⟨v, R1, CA, l48, l50, l58, v15⟩ := h.l52_setup L rs hk hel top hb64
  have R1' : Reach e m a v (n + 13) := R1
  obtain ⟨tr2, f, k2, P2, hk2, AC⟩ := h.self_call rs ih (K := K) hK (J := 1552)
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))) CA ci
  have R2 := R1'.append P2
  have fc := AC.core
  have res := AC.res
  cases hkid : kid m a (nd m a).element (tE m a b stp k) (el m a).sszSize st with
  | error c =>
    rw [hkid] at res
    obtain ⟨hrax, hc64, hkeep⟩ := res
    have hc0 : c ≠ 0 :=
      (Ssz.Proofs.Reference.DecodeRequests2.child_err m a _ _ _ _ c h.entry top hkid).1
    exact h.call_err (SB := SB) R2 fc AC.rip hrax hc0 hc64 hkeep (walk_err_of_kid top hkid) (by omega)
      i1557_l i1560_l (by rw [offset_eq]; rfl)
  | ok r' =>
    rw [hkid] at res
    obtain ⟨hrax, curf⟩ := res
    have pre' : decFixedEntries (kid m a) (nd m a).element (k + 1) stp.next (el m a).memSize b (el m a).sszSize
        (stF m a r b stp) = .ok r' := by
      rw [Ssz.Proofs.Reference.DecodeWalk.fixedEntries_succ, L.pre]; exact hkid
    have gf : Gd e m a f (n + 13 + k2) 1557 r' := ⟨R2, fc, curf, AC.rip⟩
    have r15f : f.regs.get .r15 = nv b := by rw [AC.regs .r15 (by simp [calleeSaved])]; exact v15
    obtain ⟨v2, L2⟩ := h.l52_next gf hrax hel rs hk r15f
      (by rw [h.lw_after AC 0x48 (by omega)]; exact l48) (by rw [h.lw_after AC 0x50 (by omega)]; exact l50)
      (by rw [h.lw_after AC 0x58 (by omega)]; exact l58) pre'
    exact go v2 _ r' (by omega) L2

end Setup

end Ssz.X86_64.ssz_decode_value
