import SszProofs.ARM64.ssz_decode_value.PathF7
import SszProofs.Reference.MerkleWalkBounds2

/-!
Group (f), pass 1 complete.

- `place_tp`: a child slot in place of a fixed-size child is below 2^64 (read mode from
  `MB`, write mode from `AccOk`).
- `iter_fix`: 2360 to 2496 for a fixed field: `fix_head`, `DE_CHILD` with its BL at 2484
  (`de_call`), a refusal to 280 (`cbnz x0`), else the next record.
- `pass1`: `J44 → J41` (induction on the fields left).
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut subFlags flags_c)
open Ssz.Layout (u64At TypeField SlotRef)
open Ssz.Reference (DState nodeRec fieldRecs fieldVariable decFixedPass decFields)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt DecCall fields_err)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall childFuel)
open Ssz.Proofs.Reference.EncodeComposes (fw)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The `DE_CHILD` words of label 42. -/
theorem dc2448 : DeCode 2448 10#5 22#5 0#16 27#5 24#5 :=
  ⟨i2448, i2452, i2456, i2460, i2464, i2468, i2472, i2476, i2480⟩

/-- A child slot in place of a fixed-size child is below 2^64. -/
theorem place_tp (he : entry m a) {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState} (h : TopCall m a j t sc st')
    (hj : j < (D m a).nodesCount) (hpl : t.form = Ssz.Layout.formPlace)
    (hs : (nodeRec (D m a) j).sszSize ≠ 0) : t.p < 2 ^ 64 := by
  cases hw : writes m a with
  | false =>
    obtain ⟨_, hmb⟩ := Ssz.Proofs.Reference.CallSite.DecodeChild.top_mok he hw h
    unfold Ssz.Proofs.Reference.DecodeEntry2.MB at hmb
    rw [if_pos hs] at hmb
    omega
  | true =>
    obtain ⟨_, _, _, _, v, N, hN64, _, _, hstep⟩ := Ssz.Proofs.Reference.DecodeEntry3.write_inside_entry m a he hw
    obtain ⟨_, hN, hE, _⟩ := Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry m a he []
    obtain ⟨_, _, _, hin, _⟩ := Ssz.Proofs.Reference.CallSite.DecodeRel.call_acc hN hE hstep h
    unfold Ssz.Proofs.Reference.DecodeEntry2.inPlaceOf at hin
    rw [if_pos hpl, if_pos hs] at hin
    have := Ssz.Proofs.Reference.MerkleWalkBounds.node_mem_pos (D m a) hN j _
      (Ssz.Proofs.Reference.DecodeEntry2.node_of_lt hj) hs
    omega

/-- 2360 to 2496 for a fixed field `k`. -/
theorem iter_fix (en : ErrNZ) (cs : CallStores) (ih : IHyp stB m a) (hB : ∀ m a, 2 ^ 72 * Cb m a ≤ stB m a)
    (he : entry m a) (A : Adm e m a) (fend : fa m a (nd m a).length < 2 ^ 64)
    {v k : Nat} {stf st : DState} {u : State} {evs : List Event} (core : Core e m a u evs)
    (hl : evs.length ≤ 128 + k * (Cb m a + 64)) (pc : u.pc = e.base + BitVec.ofNat 64 2360)
    (p : PS e m a v stf k st u) (hkl : k < (fsl m a).length) (hfv : fieldVariable ((fsl m a)[k]) = false)
    (next : ∀ w evs' st', Core e m a w evs' → evs'.length ≤ 128 + (k + 1) * (Cb m a + 64) →
      w.pc = e.base + BitVec.ofNat 64 2360 → PS e m a v stf (k + 1) st' w → Done e m a stB) : Done e m a stB := by
  have hk := p.hF.1
  have hkl2 : k < (nd m a).length := by rw [← fsl_len]; exact hkl
  have hb := bud hB he hk
  have hkL : k * (Cb m a + 64) ≤ (nd m a).length * (Cb m a + 64) := Nat.mul_le_mul_right _ (by omega)
  have hsucc : (k + 1) * (Cb m a + 64) = k * (Cb m a + 64) + (Cb m a + 64) := Nat.succ_mul _ _
  have hkL1 : (k + 1) * (Cb m a + 64) ≤ (nd m a).length * (Cb m a + 64) := Nat.mul_le_mul_right _ (by omega)
  have hC : 2 ^ (72 * rank m a) = Cb m a := rfl
  have hj := (ffacts he hk hkl).1
  have hv0 := (ffacts he hk hkl).2.1
  have hdc := DecCall.fixedField (m := m) (e := endAddr m a) (F := childFuel (D m a)) (scope := scope m a)
    v stf p.hF k hkl hfv st p.pass
  have hpass := p.pass
  generalize hf : (fsl m a)[k] = f at hfv hj hv0 hdc
  have hs : (nodeRec (D m a) f.node).sszSize ≠ 0 := by
    rw [hfv] at hv0
    intro h; rw [h] at hv0; simp at hv0
  have tp : v + f.memOffset < 2 ^ 64 := place_tp he hdc hj rfl hs
  obtain ⟨b1, _, _⟩ := (nodeBounds_iff m a).mp (Ssz.Proofs.Reference.DecodeEntry3.nodeBounds_of_entry m a he)
  have tsc : (nodeRec (D m a) f.node).sszSize < 2 ^ 64 := by
    have := b1 _ _ (Ssz.Proofs.Reference.DecodeEntry2.node_of_lt hj); omega
  obtain ⟨w, ev1, cw, hl1, pcw, x10, x24, x27, kw, mw⟩ := fix_head he A fend core pc p hkl hf hfv
  have hpos : st.pos < 2 ^ 64 := by rw [← p.cur.pos]; exact u64_lt _ _
  have hnext : st.next < 2 ^ 64 := by rw [← p.cur.next]; exact u64_lt _ _
  obtain ⟨g, ev2, cg, pcg, hl2, kept2, fr2, res⟩ :=
    de_call (j := f.node) (t := ⟨v + f.memOffset, v, Ssz.Layout.formPlace⟩)
      (sc := (nodeRec (D m a) f.node).sszSize) (st' := st) en cs he A ih cw dc2448 pcw (by decide) (by decide) i2484
      (by decide) (by decide) (by decide) (by decide) x10
      (by rw [kw _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact p.x22)
      (by show (0#16 : BitVec 16).zeroExtend 64 = BitVec.ofNat 64 Ssz.Layout.formPlace; decide) x27 x24
      tp (show v < 2 ^ 64 by omega) (show Ssz.Layout.formPlace < 2 ^ 64 by decide) tsc (p.cur.mem_eq mw) p.so hpos hnext hdc
  have pcg' : g.pc = e.base + BitVec.ofNat 64 2488 := pcg
  have kg : ∀ j : BitVec 5, j = 22#5 ∨ j = 25#5 ∨ j = 28#5 → g.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
    fun j hj => by
      rw [kept2 j (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide),
        kw j (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
          (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
          (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)]
  have hfv' : ¬fieldVariable f = true := by rw [hfv]; decide
  revert res
  cases hR : kid m a f.node ⟨v + f.memOffset, v, Ssz.Layout.formPlace⟩ (nodeRec (D m a) f.node).sszSize st with
  | error c =>
    intro res
    obtain ⟨h0, hc0⟩ := res
    obtain ⟨f1, s1, c1, j1⟩ := step_cbnz_taken (ret := ret e) (d := 3504) cg.ctx pcg' (by decide) i2488 (by decide)
      (show g.readReg64 (.gpr 0#5) ≠ 0#64 by
        intro h; apply hc0; rw [← h0]; show (g.readReg64 (.gpr 0#5)).toNat = 0; rw [h]; try rfl)
    have c1' := cg.ext s1 c1 (good_pev1 A 2488) (fun j _ => j1.regs j) (fun q _ => by rw [j1.mem])
    refine done_here c1' j1.pc (by show (f1.readReg64 (.gpr 0#5)).toNat = c; rw [j1.regs]; exact h0) ?_
      (by simp only [List.length_append, List.length_cons, List.length_nil] at hl1 ⊢; omega)
    have h1 : decFixedPass (D m a) (kid m a) v (endAddr m a) ((fsl m a).take (k + 1)) stf = .error c := by
      rw [pass_succ hkl hpass, hf, if_neg hfv', hR]
    rw [wv_fields p.hF, fields_err _ _ _ _ c (pass_err h1)]; try rfl
  | ok st'' =>
    intro res
    obtain ⟨h0, cur'', so''⟩ := res
    obtain ⟨f1, s1, c1, j1⟩ := step_cbnz_next (ret := ret e) cg.ctx pcg' (by decide) i2488 h0
    obtain ⟨f2, s2, c2, r2⟩ := step_addi (ret := ret e) c1 j1.pc (by decide) i2492 rfl (by decide)
    obtain ⟨f3, s3, c3, j3⟩ := step_b (ret := ret e) (d := 2360) c2 r2.pc (by decide) i2496 (by decide)
    have m3 : f3.mem = g.mem := by rw [j3.mem, r2.mem, j1.mem]
    have k3 : ∀ j, j ≠ 28#5 → f3.readReg64 (.gpr j) = g.readReg64 (.gpr j) := fun j h => by
      rw [j3.regs, r2.other _ h, j1.regs]
    have core3 := cg.ext (s1.trans (s2.trans s3)) c3 ((good_pev1 A 2488).append ((good_pev1 A 2492).append
      (good_pev1 A 2496))) (fun j hj => k3 j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun q _ => by rw [m3])
    obtain ⟨hpos', hpe⟩ := fix_child he p.hF hkl (by rw [hf]; exact hfv) hpass (by rw [hf]; exact hR)
    have l : ∀ c, 160 ≤ c → c + 8 ≤ 192 →
        f3.mem.read64 (S0 e.state + BitVec.ofNat 64 c) = u.mem.read64 (S0 e.state + BitVec.ofNat 64 c) :=
      fun c h1 h2 => by
        rw [m3, ← mw]; exact read64_congr fun j hj => fr2 _ (by unfold Within; bv_omega)
    refine next f3 _ st'' core3 (by simp only [List.length_append, List.length_cons, List.length_nil] at hl1 ⊢; omega)
      j3.pc ⟨p.hF, by omega, ?_, ?_, hpe, by rw [k3 _ (by decide), kg _ (Or.inl rfl)]; exact p.x22,
        by rw [k3 _ (by decide), kg _ (Or.inr (Or.inl rfl))]; exact p.x25, ?_,
        by rw [l 184 (by omega) (by omega)]; exact p.l184,
        by rw [l 168 (by omega) (by omega)]; exact p.l168, ?_, cur''.mem_eq m3, so''⟩
    · rw [pass_succ hkl hpass, hf, if_neg hfv', hR]
    · rw [hpos', p.pos, sum_succ _ hkl, hf]; omega
    · rw [j3.regs, r2.val, j1.regs, kg _ (Or.inr (Or.inr rfl)), p.x28]
      have h2 : fa m a (k + 1) = fa m a k + 32 := by
        unfold fa Ssz.Layout.Descriptor.fieldAddr; simp only [Ssz.Layout.fieldStride]; omega
      rw [h2]; apply BitVec.eq_of_toNat_eq; simp <;> omega
    · rw [l 176 (by omega) (by omega), p.l176, fv_succ hkl, hf, if_neg (fun h => hfv' h.2)]

/-- Pass 1: from 2360 after `k` fields to `Done`, by the fields left. -/
theorem pass1_loop (en : ErrNZ) (cs : CallStores) (ih : IHyp stB m a) (hB : ∀ m a, 2 ^ 72 * Cb m a ≤ stB m a)
    (he : entry m a) (A : Adm e m a) (fend : fa m a (nd m a).length < 2 ^ 64) (j44 : J44 stB e m a)
    {v : Nat} {stf : DState} :
    ∀ n k st u evs, (nd m a).length - k = n → Core e m a u evs → evs.length ≤ 128 + k * (Cb m a + 64) →
      u.pc = e.base + BitVec.ofNat 64 2360 → PS e m a v stf k st u → Done e m a stB
  | 0, k, st, u, evs, hn, core, hl, pc, p => by
    have hk : k = (nd m a).length := by have := p.hk; omega
    subst hk
    exact exit41 he A j44 core hl pc p
  | n + 1, k, st, u, evs, hn, core, hl, pc, p => by
    have hkl : k < (fsl m a).length := by rw [fsl_len]; omega
    by_cases hv : fieldVariable ((fsl m a)[k]) = true
    · exact iter_var hB he A fend core hl pc p hkl hv fun w evs' cw hl' pcw pw =>
        pass1_loop en cs ih hB he A fend j44 n (k + 1) _ w evs' (by omega) cw hl' pcw pw
    · exact iter_fix en cs ih hB he A fend core hl pc p hkl (by simpa using hv) fun w evs' st' cw hl' pcw pw =>
        pass1_loop en cs ih hB he A fend j44 n (k + 1) st' w evs' (by omega) cw hl' pcw pw

theorem pass1 (en : ErrNZ) (cs : CallStores) (ih : IHyp stB m a) (hB : ∀ m a, 2 ^ 72 * Cb m a ≤ stB m a)
    (he : entry m a) (A : Adm e m a) (fend : fa m a (nd m a).length < 2 ^ 64) (j44 : J44 stB e m a) :
    J41 stB e m a := by
  intro u evs v stf k st core hl pc hF hk hpass hpos hpe x22 x25 x28 l184 l168 l176 cur so
  exact pass1_loop en cs ih hB he A fend j44 _ k st u evs rfl core hl pc
    ⟨hF, hk, hpass, hpos, hpe, x22, x25, x28, l184, l168, l176, cur, so⟩

end

end Ssz.ARM64.ssz_decode_value
