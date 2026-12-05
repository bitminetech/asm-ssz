import SszProofs.X86_64.ssz_decode_value.PathC4

/-! Group (c) on x86-64: the stores of the vector's entries, the status test after a call,
and one entry of the loop.

- `fixed_grows`: later entries only add stores; `childIn_vec`: an entry's stores are the
  caller's (`ChildIn`).
- `Setup.c_test`: 351 `test %rax, %rax`.
- `Setup.c_iter`: one entry, 285 back to 285 (or a child refusal at 354 to the exit). -/
set_option maxHeartbeats 4000000
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (finish_ok fixedEntries_succ)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall childFuel)
open Ssz.X86_64.ssz_get_generalized_index (ne_logic)
open Crypto.ARM64.Imported (DataAccess)

section
variable {m : Bytes} {a : Args}

/-- Later entries only add stores. -/
theorem fixed_grows (el' K stride b esz : Nat) (pa : Nat) (S0 s1 : DState)
    (h1 : decFixedEntries (kid m a) el' K pa stride b esz S0 = .ok s1) :
    ∀ d s2, decFixedEntries (kid m a) el' (K + d) pa stride b esz S0 = .ok s2 → ∃ ws, s2.writes = s1.writes ++ ws
  | 0, s2, h2 => by rw [Nat.add_zero, h1] at h2; cases h2; exact ⟨[], by simp⟩
  | d + 1, s2, h2 => by
    rw [← Nat.add_assoc, fixedEntries_succ] at h2
    cases h3 : decFixedEntries (kid m a) el' (K + d) pa stride b esz S0 with
    | error c => rw [h3] at h2; cases h2
    | ok s' =>
      rw [h3] at h2
      obtain ⟨w1, e1⟩ := fixed_grows el' K stride b esz pa S0 s1 h1 d s' h3
      have h2' : decWalk (D m a) m (endAddr m a) (childFuel (D m a)) el' ⟨pa + (K + d) * stride, b, formPlace⟩ esz s' =
          .ok s2 := h2
      obtain ⟨w2, e2⟩ := Ssz.Proofs.Reference.DecodeRequests.walk_grows _ _ _ _ _ _ _ _ _ h2'
      exact ⟨w1 ++ w2, by rw [e2, e1, List.append_assoc]⟩

/-- The walk of a vector in place through its entries. -/
theorem walk_vec (F : CFacts m a) (hsc : scope m a = (nd m a).sszSize) :
    walk m a = decFixedEntries (kid m a) (nd m a).element (nd m a).length (slotRef m a).p (el m a).memSize
      (slotRef m a).b (el m a).sszSize (st0 m a) := by
  rw [walk_step, c_step _ _ _ _ _ _ _ _ F.hpl F.hs F.hk9 F.hk7, if_neg (fun c => c hsc)]
  cases decFixedEntries (kid m a) (nd m a).element (nd m a).length (slotRef m a).p (el m a).memSize
    (slotRef m a).b (el m a).sszSize (st0 m a) with
  | error c => rfl
  | ok r => rw [finish_ok, if_neg (show ¬(slotRef m a).form = formNested by rw [F.hpl]; decide)]

/-- An entry's stores are the caller's. -/
theorem childIn_vec (he : entry m a) (F : CFacts m a) (hsc : scope m a = (nd m a).sszSize) {k : Nat}
    (hk : k < (nd m a).length) {st : DState}
    (hpre : decFixedEntries (kid m a) (nd m a).element k (slotRef m a).p (el m a).memSize (slotRef m a).b
      (el m a).sszSize (st0 m a) = .ok st) :
    ChildIn m a (nd m a).element (tV m a k) (el m a).sszSize st := by
  intro hw r hkid p hp
  obtain ⟨fin, hfin, _⟩ := Ssz.Proofs.Reference.DecodeEntry3.walk_of_write m a he hw
  have hwk : walk m a = .ok fin := by rw [walk_eq]; exact hfin
  have h1 : decFixedEntries (kid m a) (nd m a).element (k + 1) (slotRef m a).p (el m a).memSize (slotRef m a).b
      (el m a).sszSize (st0 m a) = .ok r := by
    rw [fixedEntries_succ, hpre]; exact hkid
  have h2 : decFixedEntries (kid m a) (nd m a).element (k + 1 + ((nd m a).length - (k + 1))) (slotRef m a).p
      (el m a).memSize (slotRef m a).b (el m a).sszSize (st0 m a) = .ok fin := by
    rw [show k + 1 + ((nd m a).length - (k + 1)) = (nd m a).length by omega, ← walk_vec F hsc]; exact hwk
  obtain ⟨ws, hws⟩ := fixed_grows _ _ _ _ _ _ _ _ h1 _ _ h2
  right
  refine ⟨hw, fin, hwk, ?_⟩
  obtain ⟨w, hwm, c1, c2⟩ := hp
  exact ⟨w, by rw [hws]; exact List.mem_append_left _ hwm, c1, c2⟩

end

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- 351: `test %rax, %rax`. -/
theorem c_test {w : Cpu} (live : w.ms = none) (text : TextLoaded e.link w.mem) (rsp : w.regs.get .rsp = SP e)
    (pc : w.rip = pcOf dv e.link 357) :
    ∃ tr s, DPiece e m a w s tr 1 ∧ s.ms = none ∧ s.rip = pcOf dv e.link 360 ∧ s.mem = w.mem ∧
      (∀ g, s.regs.get g = w.regs.get g) ∧ Cc.ne.eval s.flags = !decide (w.regs.get .rax = 0) := by
  have st1 := testRR_step w live .rax 3
  have p1 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 357 i357 i357_l w pc
    live text rfl rfl (by
      rw [show accessOf i357 w = _ from accessOf_binRegReg w 3 .test .q .rax .rax]; exact safeAcc_nil _ _)
    (by rw [rsp]; exact h.dsp)
  generalize hs1 : X86.step i357 w = s1 at p1 st1
  refine ⟨_, s1, p1, by rw [st1]; exact live, by rw [st1]; show w.rip + _ = _; rw [pc, pcOf_next],
    by rw [st1], fun g => by rw [st1], ?_⟩
  rw [st1]
  exact ne_logic _ _ _

set_option maxHeartbeats 8000000 in
/-- One entry of the loop. -/
theorem c_iter (rs : RegionOffStack e m a) (ih : IH stepBound m a) (F : CFacts m a)
    (hsc : scope m a = (nd m a).sszSize) {u : Cpu} {n k : Nat} {st : DState} (L : LoopC e m a u k st)
    (hk : k < (nd m a).length) (hr : Reach e m a u n) (hb : n + 2 ^ (72 * rank m a) + 21 + 12 ≤ stepBound m a)
    (go : ∀ v n' st'', Reach e m a v n' → n' ≤ n + 2 ^ (72 * rank m a) + 21 → LoopC e m a v (k + 1) st'' →
      Fin stepBound e m a) : Fin stepBound e m a := by
  have he := h.entry
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  obtain ⟨tr1, v, P1, CA, loc, v15⟩ := h.c_setup rs F hsc L hk
  have R1 := hr.append P1
  obtain ⟨tr2, f, k2, P2, hk2, AC⟩ := h.self_call rs ih (K := 2 ^ (72 * rank m a))
    (fun m' a' hlt => stepBound_child hlt) (J := 352) (Or.inl rfl) CA (childIn_vec he F hsc hk L.pre)
  have R2 := R1.append P2
  have fc := AC.core
  obtain ⟨tr3, s3, P3, l3, rp3, m3, g3, f3⟩ := h.c_test fc.fr.live fc.fr.text fc.fr.rsp AC.rip
  have R3 := R2.append P3
  have res := AC.res
  have top := top_vec F hsc hk L.pre
  cases hkid : kid m a (nd m a).element (tV m a k) (el m a).sszSize st with
  | error c =>
    rw [hkid] at res
    obtain ⟨hrax, hc64, hkeep⟩ := res
    have hc0 : c ≠ 0 := (Ssz.Proofs.Reference.DecodeRequests2.child_err m a _ _ _ _ c he top hkid).1
    have hold : Cc.ne.eval s3.flags = true := by
      rw [f3, hrax]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro c'; exact hc0 ((nv_eq_lit hc64 (by decide)).mp c')
    have pj := jcc_taken_piece (m := m) (a := a) 360 .ne 0x6e5#64 6 i360_l 2131 (by decide)
      (by rw [offset_eq]; rfl) s3 rp3 l3 (by rw [m3]; exact fc.fr.text) hold
      (by rw [g3, fc.fr.rsp]; exact h.dsp) h.adm.valid
    have R4 := R3.append pj
    have hw0 : writes m a = false := by
      cases hw : writes m a
      · rfl
      · obtain ⟨r', hr'⟩ := kid_ok_of_write he hw top
        rw [hkid] at hr'; cases hr'
    have c4 : Core e m a {s3 with rip := pcOf dv e.link 2131} :=
      Core.same fc m3 l3 (h.reach_df R4) (g3 _) (g3 _) (g3 _) (g3 _)
    exact refuse_fin h R4 (by omega) c4.fr rfl (by show KeepM e m a s3.mem; rw [m3]; exact hkeep hw0) hc64
      (by show s3.regs.get .rax = _; rw [g3]; exact hrax) (walk_err_of_kid top hkid)
  | ok r =>
    rw [hkid] at res
    obtain ⟨hrax, curf⟩ := res
    have hold : Cc.ne.eval s3.flags = false := by rw [f3, hrax]; rfl
    have pf := jcc_fall_piece (m := m) (a := a) 360 .ne 0x6e5#64 6 i360_l s3 rp3 l3 (by rw [m3]; exact fc.fr.text)
      hold (by rw [g3, fc.fr.rsp]; exact h.dsp)
    have R4 := R3.append pf
    have c4 : Core e m a {s3 with rip := pcOf dv e.link (360 + 6)} :=
      Core.same fc m3 l3 (h.reach_df R4) (g3 _) (g3 _) (g3 _) (g3 _)
    -- the locals after the call
    have kept : ∀ c, c = 0x48 ∨ c = 0x50 ∨ c = 0x58 →
        ({s3 with rip := pcOf dv e.link (360 + 6)} : Cpu).mem.readSize .q (nv (rE e - 168 + c)) =
          u.mem.readSize .q (nv (rE e - 168 + c)) := by
      intro c hc
      show s3.mem.readSize .q _ = _
      rw [m3, ← loc c hc]
      apply load_congr
      intro j hj
      have e1 : nv (rE e - 168 + c) + BitVec.ofNat 64 j = nv (rE e - 168 + c + j) := by rw [← BitVec.ofNat_add]
      rw [e1]
      apply AC.frame
      · exact h.stack_nat _ (by rcases hc with rfl | rfl | rfl <;> omega) (by rcases hc with rfl | rfl | rfl <;> omega)
      · rw [h.sp_toNat, toNat_ofNat_lt (by rcases hc with rfl | rfl | rfl <;> omega)]; omega
    have pre1 : decFixedEntries (kid m a) (nd m a).element (k + 1) (slotRef m a).p (el m a).memSize (slotRef m a).b
        (el m a).sszSize (st0 m a) = .ok r := by
      rw [fixedEntries_succ, L.pre]; exact hkid
    obtain ⟨tr5, v5, P5, L5⟩ := h.c_next rs F (s := {s3 with rip := pcOf dv e.link (360 + 6)}) c4 rfl
      (CurAt.same curf m3)
      (by show s3.regs.get .r15 = _; rw [g3, AC.regs .r15 (by simp [calleeSaved]), v15]; exact L.r15) hk
      (by rw [kept 0x48 (by simp)]; exact L.l48) (by rw [kept 0x50 (by simp)]; exact L.l50)
      (by rw [kept 0x58 (by simp)]; exact L.l58) pre1
    exact go v5 _ r (R4.append P5) (by omega) L5

end Setup

end Ssz.X86_64.ssz_decode_value
