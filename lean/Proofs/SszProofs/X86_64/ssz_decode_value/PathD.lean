import SszProofs.X86_64.ssz_decode_value.PathD6
import SszProofs.Reference.DecodeRequests2

/-! **Group (d)** on x86-64: label 30 (offsets 381 to 485), the container part with its self
call. `path_dv : PathDV stepBound` (PathsP.lean): from `Setup`, `RegionOffStack`, the
induction hypothesis and the continuations `J486P`, `J1967`, the continuation `J381`.

- Kind not a container: `Setup.d_other` (to label 31).
- Container (in place, variable size, by `PartAt`): `Setup.d_cont`, `Setup.d_setup`, the call
  at 436 (`Setup.self_call`), 441 `test`, 444 `jne 2104` (a child refusal: `refuse_fin`, measure
  mode only since in write mode the child accepts), then `Setup.d_pre` and `Setup.d_meas` or
  `Setup.d_write` to label 288 (`J1967`). -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt PartAt)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 4000000 in
/-- Label 30, a container in place: the self call and label 288. -/
theorem d_cont_fin (rs : RegionOffStack e m a) (ih : IH stepBound m a) (j1967 : J1967 stepBound e m a)
    {u : Cpu} {n : Nat} (hr : Reach e m a u n) (hn : n ≤ 64) (hc : Core e m a u) (pc : u.rip = pcOf dv e.link 387)
    (r14 : u.regs.get .r14 = nv (slotRef m a).p) (r15 : u.regs.get .r15 = nv (slotRef m a).b)
    (rbp : u.regs.get .rbp = nv (scope m a)) (cur : CurAt e m a u (st0 m a))
    (hk : (nd m a).kind = kindContainer) (hpl : (slotRef m a).form = formPlace) (hs : (nd m a).sszSize = 0) :
    Fin stepBound e m a := by
  have hSB := stepBound_ge m a
  have hK1 : 1 ≤ 2 ^ (72 * rank m a) := Nat.one_le_two_pow
  obtain ⟨s, R1, c1, rp1, m1, g1⟩ := h.d_cont hr hc pc hk
  obtain ⟨tr2, v, P2, CA, l48, v14, v15⟩ := h.d_setup rs c1 rp1 (CurAt.same cur m1)
    (by rw [g1 .rbp (by decide)]; exact rbp) (top_cont hpl hs hk)
  have R2 := R1.append P2
  obtain ⟨tr3, f, k, P3, hk3, AC⟩ := h.self_call rs ih (K := 2 ^ (72 * rank m a))
    (fun m' a' hlt => stepBound_child hlt) (J := 442) (Or.inr (Or.inl rfl)) CA (childIn_cont hpl hs hk)
  have R3 := R2.append P3
  have fc := AC.core
  obtain ⟨tr4, s4, P4, l4, rp4, m4, g4, f4⟩ := h.d_test fc.fr.live fc.fr.text fc.fr.rsp AC.rip
  have R4 := R3.append P4
  have res := AC.res
  have f14 : f.regs.get .r14 = nv (slotRef m a).p := by
    rw [AC.regs .r14 (by simp [calleeSaved]), v14, g1 .r14 (by decide)]; exact r14
  have f15 : f.regs.get .r15 = nv (slotRef m a).b := by
    rw [AC.regs .r15 (by simp [calleeSaved]), v15, g1 .r15 (by decide)]; exact r15
  cases hkid : kid m a (nodeIndex m a) (tC m a) (scope m a) (st0 m a) with
  | error c =>
    rw [hkid] at res
    obtain ⟨hrax, hc64, hkeep⟩ := res
    have hc0 : c ≠ 0 :=
      (Ssz.Proofs.Reference.DecodeRequests2.child_err m a _ _ _ _ c h.entry (top_cont hpl hs hk) hkid).1
    have hold : Cc.ne.eval s4.flags = true := by
      rw [f4, hrax]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro c'; exact hc0 ((nv_eq_lit hc64 (by decide)).mp c')
    have pj := jcc_taken_piece (m := m) (a := a) 450 .ne 0x68b#64 6 i450_l 2131 (by decide)
      (by rw [offset_eq]; rfl) s4 rp4 l4 (by rw [m4]; exact fc.fr.text) hold
      (by rw [g4, fc.fr.rsp]; exact h.dsp) h.adm.valid
    have R5 := R4.append pj
    have hw0 : writes m a = false := by
      cases hw : writes m a
      · rfl
      · obtain ⟨r', hr'⟩ := kid_ok_of_write h.entry hw (top_cont hpl hs hk)
        rw [hkid] at hr'; cases hr'
    have c5 : Core e m a {s4 with rip := pcOf dv e.link 2131} :=
      Core.same fc m4 l4 (h.reach_df R5) (g4 _) (g4 _) (g4 _) (g4 _)
    exact refuse_fin h R5 (by omega) c5.fr rfl (by show KeepM e m a s4.mem; rw [m4]; exact hkeep hw0) hc64
      (by show s4.regs.get .rax = _; rw [g4]; exact hrax) (walk_cont_err hpl hs hk hkid)
  | ok r =>
    rw [hkid] at res
    obtain ⟨hrax, curf⟩ := res
    have hold : Cc.ne.eval s4.flags = false := by rw [f4, hrax]; rfl
    have pf := jcc_fall_piece (m := m) (a := a) 450 .ne 0x68b#64 6 i450_l s4 rp4 l4 (by rw [m4]; exact fc.fr.text)
      hold (by rw [g4, fc.fr.rsp]; exact h.dsp)
    have R5 := R4.append pf
    have c5 : Core e m a {s4 with rip := pcOf dv e.link (450 + 6)} :=
      Core.same fc m4 l4 (h.reach_df R5) (g4 _) (g4 _) (g4 _) (g4 _)
    have cur5 : CurAt e m a {s4 with rip := pcOf dv e.link (450 + 6)} r := CurAt.same curf m4
    obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
    have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
    have l48' : ({s4 with rip := pcOf dv e.link (450 + 6)} : Cpu).mem.readSize .q (nv (rE e - 168 + 0x48)) =
        nv (next m a) := by
      show s4.mem.readSize .q _ = _
      rw [m4, ← l48]
      apply load_congr
      intro j hj
      have e1 : nv (rE e - 168 + 0x48) + BitVec.ofNat 64 j = nv (rE e - 168 + 0x48 + j) := by
        rw [← BitVec.ofNat_add]
      rw [e1]
      apply AC.frame
      · exact h.stack_nat _ (by omega) (by omega)
      · rw [h.sp_toNat, toNat_ofNat_lt (by omega)]; omega
    obtain ⟨tr6, s6, P6, l6, rp6, m6, g6, x8, x9, f6⟩ := h.d_pre c5 cur5 rfl l48'
    have R6 := R5.append P6
    have c6 : Core e m a s6 := Core.same c5 m6 l6 (h.reach_df R6) (g6 _ (by decide) (by decide))
      (g6 _ (by decide) (by decide)) (g6 _ (by decide) (by decide)) (g6 _ (by decide) (by decide))
    have cur6 : CurAt e m a s6 r := CurAt.same cur5 m6
    have hstep := step_cont_ok hpl hs hk hkid
    rcases h.write_cases with w0 | w1
    · have hw0 : writes m a = false := by
        cases hw : writes m a
        · rfl
        · rw [(writes_iff m a).mp hw] at w0; exact absurd w0 (by decide)
      obtain ⟨tr7, t, P7, c7, rp7, m7⟩ := h.d_meas c6 rp6 l6 f6 w0
      have R7 := R6.append P7
      exact j1967 t _ (r.store (wC m a)) R7 (by omega) c7 rp7 hstep (CurAt.store_meas (CurAt.same cur6 m7) hw0 _)
    · have hw1 : writes m a = true := (writes_iff m a).mpr w1
      have hold6 : Cc.e.eval s6.flags = false := by rw [f6, w1]; rfl
      have pf6 := jcc_fall_piece (m := m) (a := a) 472 .e 0xd#64 2 i472_l s6 rp6 l6 c6.fr.text hold6
        (by rw [c6.fr.rsp]; exact h.dsp)
      have R7 := R6.append pf6
      have c7 : Core e m a {s6 with rip := pcOf dv e.link (472 + 2)} :=
        Core.same c6 rfl l6 (h.reach_df R7) rfl rfl rfl rfl
      obtain ⟨tr8, t, P8, c8, rp8, cur8⟩ := h.d_write (v := {s6 with rip := pcOf dv e.link (472 + 2)}) c7
        (CurAt.same cur6 rfl) rfl l6
        (by show s6.regs.get .r14 = _; rw [g6 .r14 (by decide) (by decide)]; show s4.regs.get .r14 = _; rw [g4]; exact f14)
        (by show s6.regs.get .r15 = _; rw [g6 .r15 (by decide) (by decide)]; show s4.regs.get .r15 = _; rw [g4]; exact f15)
        x8 x9 hw1 hpl hs (walk_cont_ok hpl hs hk hkid)
      have R8 := R7.append P8
      exact j1967 t _ (r.store (wC m a)) R8 (by omega) c8 rp8 hstep cur8

end Setup

/-- **Group (d)**, with `RegionOffStack` and `J486P` (PathsP.lean). -/
theorem path_dv : PathDV stepBound := by
  intro e m a h rs ih j486 j1967 u n r b stp hr hn hc pc hp r14 r15 rbp cur
  by_cases hk : (nd m a).kind = kindContainer
  · have hp' : (slotRef m a).form = formPlace ∧ (nd m a).sszSize = 0 ∧ r = (slotRef m a).p ∧
        b = (slotRef m a).b ∧ stp = st0 m a := by
      rcases hp with ⟨_, hk', _⟩ | ⟨hpl, hs, hr', hb', hst⟩
      · exact absurd hk hk'
      · exact ⟨hpl, hs, hr', hb', hst⟩
    obtain ⟨hpl, hs, rfl, rfl, rfl⟩ := hp'
    exact h.d_cont_fin rs ih j1967 hr hn hc pc r14 r15 rbp cur hk hpl hs
  · exact h.d_other hr hn hc pc hp r14 r15 rbp cur hk j486

end Ssz.X86_64.ssz_decode_value
