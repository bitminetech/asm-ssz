import SszProofs.X86_64.ssz_build_proof.PubMix
import SszProofs.X86_64.ssz_build_proof.PubCallS
import SszProofs.X86_64.ssz_active_fields_word.Public

/-! The mixin turns of `ssz_build_proof` for both runs that need a callee: the call of
`ssz_active_fields_word` (`Pr.call_af`), the left mixin turn (`Pr.mix_left`), the right mixin turn
(`Pr.mix_right_all` with the `ssz_subtree_root` and `ssz_progressive_root` calls) and the whole mixin
turn (`Pr.seg_mix`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (ctxOf afArgs)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)

/-- `ssz_active_fields_word`: the trace is the same for two entries with the same environment and the
same readable bytes (the proof of `ssz_active_fields_word.publicTrace`, which uses only the link, the
stack pointer and the bound of the environments). -/
theorem af_sameRun {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Ssz.Contract.ActiveFieldsWord.Args} {f₁ f₂ : Cpu}
    {r₁ r₂ : Ssz.Contract.Run} (entry₁ : Ssz.Contract.ActiveFieldsWord.spec.entry m₁ a)
    (entry₂ : Ssz.Contract.ActiveFieldsWord.spec.entry m₂ a)
    (adm₁ : ssz_active_fields_word.machine.admissible e₁ m₁ a) (adm₂ : ssz_active_fields_word.machine.admissible e₂ m₂ a)
    (same : SameEnv e₁ e₂) (agree : ∀ p, Ssz.Contract.ActiveFieldsWord.readable m₁ a p → m₁ p = m₂ p)
    (ex₁ : Exec e₁ f₁ r₁) (ex₂ : Exec e₂ f₂ r₂) : SameRun r₁ r₂ := by
  have h₁ := ssz_active_fields_word.setup_of entry₁ adm₁
  have h₂ := ssz_active_fields_word.setup_of entry₂ adm₂
  obtain ⟨hl, hr, hb⟩ := same
  obtain ⟨t₁, g₁, run₁, cl₁, -, -, -, acc₁, len₁, -, nc₁, -⟩ := h₁.final
  obtain ⟨t₂, g₂, run₂, cl₂, -, -, -, acc₂, len₂, -, nc₂, -⟩ := h₂.final
  obtain ⟨t₁', run₁', cl₁', rfl⟩ := ex₁
  obtain ⟨t₂', run₂', cl₂', rfl⟩ := ex₂
  obtain ⟨rfl, rfl⟩ := finished_unique run₁' cl₁' run₁ cl₁
  obtain ⟨rfl, rfl⟩ := finished_unique run₂' cl₂' run₂ cl₂
  have tr := h₁.accTop_agree (fun p hp => agree p hp) (e₁.cpu.regs.get .rsp)
  have acc : accessList (observe e₁.cpu (t₁'.map Prod.snd)) = accessList (observe e₂.cpu (t₂'.map Prod.snd)) := by
    rw [acc₁, acc₂, tr, hr]
  have hL : u64At m₁ (a.node + 8) = u64At m₂ (a.node + 8) :=
    h₁.u64_agree (fun p hp => agree p hp) _ (by have := h₁.node_in; omega) (by have := h₁.node_in; omega)
  refine ⟨dataBytes_congr hl hr hb acc false, dataBytes_congr hl hr hb acc true, ?_, ?_⟩
  · show Machine.calls e₁.link _ = Machine.calls e₂.link _; rw [nc₁, nc₂]
  · show t₁'.length = t₂'.length; rw [len₁, len₂]; unfold ssz_active_fields_word.stepBound; rw [hL]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The `Level` bytes at the call of `ssz_active_fields_word` are those of the caller. -/
theorem mcF_lv (hb : Big m a) {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} (u : Cpu)
    (c : AtF e m a lv w i s used acc u) : SameBytes (fun p => u.mem.read p) (mcF u) lv 80 := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  obtain ⟨lo', wq, we⟩ := st_fit c.mx.st
  have wg := LevelState.work_ge h.entry c.mx.st
  intro j hj
  have wj := h.scr_w (lv + j) (by omega) (by omega)
  exact h.mcF_off u c _ (h.writable_not_stack wj)

end Setup

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

/-- The two `ssz_active_fields_word` call memories agree on the readable bytes. -/
theorem Pr.callF_agree (hb₁ : Big m₁ a) {lv w i : Nat} {s : SlotRef} {used : Nat} {acc₁ acc₂ : List ByteArray}
    {u₁ u₂ : Cpu} (c₁ : AtF e₁ m₁ a lv w i s used acc₁ u₁) (c₂ : AtF e₂ m₂ a lv w i s used acc₂ u₂)
    (inv₁ : Inv e₁ m₁ a (X86.step c396 u₁).mem) (inv₂ : Inv e₂ m₂ a (X86.step c396 u₂).mem) :
    ∀ p, Ssz.Contract.ActiveFieldsWord.readable (mcF u₁) (afArgs a (mcF u₁) lv (nodeAt m₁ a used)) p →
      mcF u₁ p = mcF u₂ p := by
  obtain ⟨s256, sfit, s8⟩ := pr.h₁.scr_big hb₁
  have hD := pr.descSame
  have hdb₁ : descriptorBytes (mcF u₁) a.type = descriptorBytes m₁ a.type :=
    Frame.descriptorBytes_frame pr.h₁.desc_valid (fun p hp => by
      rw [pr.h₁.mcF_off u₁ c₁ p (pr.h₁.readable_not_stack (Or.inl hp))]; exact c₁.mx.inv.rd p (Or.inl hp))
  have hdb₂ : descriptorBytes m₂ a.type = descriptorBytes m₁ a.type :=
    Frame.descriptorBytes_frame pr.h₁.desc_valid (fun p hp => (pr.ag p (Or.inl hp)).symm)
  intro p hp
  rcases hp with hw | hd
  · have hw' : Within (a.scratch + 96 + 8) 8 p := hw
    unfold Within at hw'
    have e1 := inv₁.ctx.fields
    have e2 := inv₂.ctx.fields
    rw [hD.fieldsOffset] at e2
    have pe : p = nv (a.scratch + 104) + BitVec.ofNat 64 (p.toNat - (a.scratch + 104)) := by
      rw [nv_add]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]; have := p.isLt
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [pe]
    exact read_of_load (by rw [e1, e2]) _ (by omega)
  · have hd' : descriptorBytes m₁ a.type p := by rw [← hdb₁]; exact hd
    have hd2 : descriptorBytes m₂ a.type p := by rw [hdb₂]; exact hd'
    have ns₁ : ¬stack e₁ p := pr.h₁.readable_not_stack (Or.inl hd')
    have ns₂ : ¬stack e₂ p := pr.h₂.readable_not_stack (Or.inl hd2)
    rw [pr.h₁.mcF_off u₁ c₁ p ns₁, pr.h₂.mcF_off u₂ c₂ p ns₂, c₁.mx.inv.rd p (Or.inl hd'), c₂.mx.inv.rd p (Or.inl hd2)]
    exact pr.ag p (Or.inl hd')

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The `ssz_active_fields_word` call part of both runs. -/
theorem Pr.call_af (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc₁ acc₂ : List ByteArray} {u₁ u₂ : Cpu} (sa : Frame.SlotAgree m₁ m₂ a.type i s) (lvb : LvB lv u₁ u₂)
    (hbig₁ : 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch) (hbig₂ : 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch)
    (c₁ : AtF e₁ m₁ a lv w i s used acc₁ u₁) (c₂ : AtF e₂ m₂ a lv w i s used acc₂ u₂) :
    ∃ f₁ f₂, BTwo e₁ e₂ m₁ m₂ a u₁ f₁ u₂ f₂ ∧ f₁.rip = pcAt e₁.link 401 ∧ f₂.rip = pcAt e₂.link 401 ∧
      Cr e₁ m₁ a 1 lv w i s (used + 1) (acc₁ ++ [walkMixinWord (descriptorAt m₁ a.type) (refL m₁ a i s)]) f₁ ∧
      Cr e₂ m₂ a 1 lv w i s (used + 1) (acc₂ ++ [walkMixinWord (descriptorAt m₁ a.type) (refL m₁ a i s)]) f₂ ∧
      LvB lv f₁ f₂ := by
  obtain ⟨t₁, f₁, k₁, -, P₁, pc₁, cr₁, tr₁, rfl, l₁, X₁, Ad₁, en₁, inv₁, sb₁⟩ := pr.h₁.call_af hb₁ hbig₁ c₁
  obtain ⟨t₂, f₂, k₂, -, P₂, pc₂, cr₂, tr₂, rfl, l₂, X₂, Ad₂, en₂, inv₂, sb₂⟩ := pr.h₂.call_af hb₂ hbig₂ c₂
  rw [pr.wmw_same sa] at cr₂
  have nd : nodeAt m₂ a used = nodeAt m₁ a used := pr.nodeAt_same used
  have lvEq : levelAt (mcF u₂) lv = levelAt (mcF u₁) lv := by
    have s₂ := pr.h₂.mcF_lv hb₂ u₂ c₂
    have s₁ := pr.h₁.mcF_lv hb₁ u₁ c₁
    have : SameBytes (mcF u₁) (mcF u₂) lv 80 := fun j hj => by
      rw [s₁ j hj, s₂ j hj]; exact (lvb j hj)
    exact Frame.levelAt_same this
  have aE : afArgs a (mcF u₂) lv (nodeAt m₂ a used) = afArgs a (mcF u₁) lv (nodeAt m₁ a used) := by
    unfold afArgs; rw [nd, lvEq]
  rw [aE] at Ad₂ en₂
  have ag := pr.callF_agree hb₁ c₁ c₂ inv₁ inv₂
  have ceF : SameEnv (cenvF e₁ u₁) (cenvF e₂ u₂) :=
    ⟨pr.E.link, by rw [pr.h₁.cenvF_rsp u₁ c₁, pr.h₂.cenvF_rsp u₂ c₂, pr.E.rsp], rfl⟩
  have S := af_sameRun en₁ en₂ Ad₁ Ad₂ ceF ag X₁ X₂
  refine ⟨f₁, f₂, BTwo.call pr.E ceF rfl rfl rfl rfl (pr.h₁.cstackF_sub u₁ c₁) (pr.h₂.cstackF_sub u₂ c₂) ?_ ?_ S
    (l₁ ▸ P₁) (l₂ ▸ P₂), pc₁, pc₂, cr₁, cr₂, fun t ht => ?_⟩
  · rw [c396, accessOf_call, accessOf_call, c₁.mx.rsp, c₂.mx.rsp, pr.sp_eq]
  · simp only [callName, c396]; rw [c₁.rip, c₂.rip, pr.E.link]
  · exact (sb₂ t ht).trans ((lvb t ht).trans (sb₁ t ht).symm)


/-- An unconditional jump in both runs. -/
theorem Pr.jmp {j len t : Nat} {d : Val} (l : listed bp j [⟨.jmp (.rel d), len⟩] = true)
    (tgt : ∀ link : Link, pcAt link j + BitVec.ofNat 64 len + d = pcAt link t) (ht : t < 1309)
    {u₁ u₂ : Cpu} (a₁ : At e₁ j u₁) (a₂ : At e₂ j u₂) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ At e₁ t v₁ ∧ At e₂ t v₂ ∧ v₁.regs = u₁.regs ∧
      v₂.regs = u₂.regs ∧ v₁.mem = u₁.mem ∧ v₂.mem = u₂.mem := by
  obtain ⟨t₁, g₁, p₁, b₁, r₁, mm₁, f₁⟩ := pr.h₁.jmp_piece l (tgt _) ht a₁
  obtain ⟨t₂, g₂, p₂, b₂, r₂, mm₂, f₂⟩ := pr.h₂.jmp_piece l (tgt _) ht a₂
  exact ⟨g₁, g₂, BTwo.of_pt pr.E (pr.h₁.jmp_pt l a₁ p₁) (pr.h₂.jmp_pt l a₂ p₂), b₁, b₂, r₁, r₂, mm₁, mm₂⟩

/-- A left mixin turn, offsets 334 to 497, in both runs. -/
theorem Pr.mix_left (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc₁ acc₂ : List ByteArray} {u₁ u₂ : Cpu} (hP : P ≤ 1) (sa : Frame.SlotAgree m₁ m₂ a.type i s)
    (hbig₁ : P = 1 → 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch)
    (hbig₂ : P = 1 → 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch)
    (c₁ : Mx e₁ m₁ a P lv w i s used acc₁ u₁) (c₂ : Mx e₂ m₂ a P lv w i s used acc₂ u₂)
    (lvb : LvB lv u₁ u₂) (rip₁ : u₁.rip = pcAt e₁.link 334) (rip₂ : u₂.rip = pcAt e₂.link 334) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ v₁.rip = pcAt e₁.link 497 ∧ v₂.rip = pcAt e₂.link 497 ∧
      Cr e₁ m₁ a P lv w i s (used + 1) (acc₁ ++ [walkMixinWord (descriptorAt m₁ a.type) (refL m₁ a i s)]) v₁ ∧
      Cr e₂ m₂ a P lv w i s (used + 1) (acc₂ ++ [walkMixinWord (descriptorAt m₁ a.type) (refL m₁ a i s)]) v₂ ∧
      LvB lv v₁ v₂ := by
  obtain ⟨v₁, v₂, T1, lv1, k⟩ := pr.ml_pre hP sa c₁ c₂ lvb rip₁ rip₂
  rcases k with ⟨q, r₁, r₂, d₁, d₂⟩ | ⟨q, r₁, r₂, d₁, d₂⟩
  · exact ⟨v₁, v₂, T1, r₁, r₂, d₁, d₂, lv1⟩
  subst q
  have hb₁' := hbig₁ rfl
  have hb₂' := hbig₂ rfl
  obtain ⟨x₁, x₂, T2, lv2, k2⟩ := pr.ml_dis sa d₁ d₂ lv1 r₁ r₂
  rcases k2 with ⟨q2, r₁', r₂', d₁', d₂'⟩ | ⟨q2, r₁', r₂', d₁', d₂'⟩
  · obtain ⟨y₁, y₂, T3, r₁'', r₂'', e₁', e₂', lv3⟩ := pr.ml_len hb₁ hb₂ sa hb₁' hb₂' q2 d₁' d₂' lv2 r₁' r₂'
    exact ⟨y₁, y₂, (T1.append T2).append T3, r₁'', r₂'', e₁', e₂', lv3⟩
  · obtain ⟨y₁, y₂, T3, f₁, f₂, lv3⟩ := pr.af_args hb₁ hb₂ sa q2 d₁' d₂' lv2 r₁' r₂'
    obtain ⟨z₁, z₂, T4, rz₁, rz₂, cz₁, cz₂, lv4⟩ := pr.call_af hb₁ hb₂ sa lv3 hb₁' hb₂' f₁ f₂
    obtain ⟨j₁, j₂, T5, a₁, a₂, g₁, g₂, mj₁, mj₂⟩ := pr.jmp l_j401 (fun l => j401_target l) (by decide)
      (pr.h₁.Cr_at cz₁ rz₁) (pr.h₂.Cr_at cz₂ rz₂)
    exact ⟨j₁, j₂, (((T1.append T2).append T3).append T4).append T5, a₁.rip, a₂.rip,
      cz₁.same a₁.live a₁.df (fun g _ => by rw [g₁]) mj₁, cz₂.same a₂.live a₂.df (fun g _ => by rw [g₂]) mj₂,
      lv4.keep (LvK.of_mem mj₁) (LvK.of_mem mj₂)⟩

/-- Offsets 468 to 895 in both runs. -/
theorem Pr.mix_call (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc₁ acc₂ : List ByteArray} {u₁ u₂ : Cpu} (sa : Frame.SlotAgree m₁ m₂ a.type i s)
    (hd : (refL m₁ a i s).depth ≠ 64) (lvb : LvB lv u₁ u₂)
    (c₁ : AtS e₁ m₁ a lv w i s used acc₁ 0 (refL m₁ a i s).depth 468 u₁)
    (c₂ : AtS e₂ m₂ a lv w i s used acc₂ 0 (refL m₁ a i s).depth 468 u₂) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧
      At70 e₁ m₁ a 1 (acc₁ ++ [dataRoot (descriptorAt m₁ a.type) m₁ (valueFuel (descriptorAt m₁ a.type)) (refL m₁ a i s)]) v₁ ∧
      At70 e₂ m₂ a 1 (acc₂ ++ [dataRoot (descriptorAt m₁ a.type) m₁ (valueFuel (descriptorAt m₁ a.type)) (refL m₁ a i s)]) v₂ ∧
      LvB lv v₁ v₂ := by
  obtain ⟨f₁, f₂, T1, cr₁, cr₂, r₁, r₂, -, -, lv1⟩ := pr.call_sub hb₁ hb₂ (d := 0xfffffffffffff6d7) l_c468
    (c468_target) ⟨_, l_j473, rfl⟩ (by decide) sa lvb c₁ c₂
  obtain ⟨j₁, j₂, T2, a₁, a₂, g₁, g₂, mj₁, mj₂⟩ := pr.jmp l_j473 (fun l => j473_target l) (by decide)
    (pr.h₁.Cr_at cr₁ r₁) (pr.h₂.Cr_at cr₂ r₂)
  rw [dataRoot_sib m₁ a i s hd]
  exact ⟨j₁, j₂, T1.append T2, (cr₁.same a₁.live a₁.df (fun g' _ => by rw [g₁]) mj₁).at70 a₁.rip,
    (cr₂.same a₂.live a₂.df (fun g' _ => by rw [g₂]) mj₂).at70 a₂.rip,
    lv1.keep (LvK.of_mem mj₁) (LvK.of_mem mj₂)⟩

/-- Offsets 478 to 895 in both runs. -/
theorem Pr.mix_call_prog (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc₁ acc₂ : List ByteArray} {u₁ u₂ : Cpu} (sa : Frame.SlotAgree m₁ m₂ a.type i s)
    (hbig₁ : 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch) (hbig₂ : 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch)
    (hd : (refL m₁ a i s).depth = 64) (lvb : LvB lv u₁ u₂)
    (c₁ : AtS e₁ m₁ a lv w i s used acc₁ 0 (refL m₁ a i s).depth 478 u₁)
    (c₂ : AtS e₂ m₂ a lv w i s used acc₂ 0 (refL m₁ a i s).depth 478 u₂) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧
      At70 e₁ m₁ a 1 (acc₁ ++ [dataRoot (descriptorAt m₁ a.type) m₁ (valueFuel (descriptorAt m₁ a.type)) (refL m₁ a i s)]) v₁ ∧
      At70 e₂ m₂ a 1 (acc₂ ++ [dataRoot (descriptorAt m₁ a.type) m₁ (valueFuel (descriptorAt m₁ a.type)) (refL m₁ a i s)]) v₂ ∧
      LvB lv v₁ v₂ := by
  obtain ⟨z₁, z₂, T0, p₁, p₂, lv0⟩ := pr.zero_depth hb₁ hb₂ sa hbig₁ hbig₂ hd lvb c₁ c₂
  obtain ⟨f₁, f₂, T1, cr₁, cr₂, r₁, r₂, -, -, lv1⟩ := pr.call_prog hb₁ hb₂ (d := 0xfffffffffffff914) (d' := 0x18e)
    l_c487 (c487_target) l_j492 (by decide) sa lv0 p₁ p₂
  obtain ⟨j₁, j₂, T2, a₁, a₂, g₁, g₂, mj₁, mj₂⟩ := pr.jmp l_j492 (fun l => j492_target l) (by decide)
    (pr.h₁.Cr_at cr₁ r₁) (pr.h₂.Cr_at cr₂ r₂)
  rw [dataRoot_spine m₁ a i s hd]
  exact ⟨j₁, j₂, (T0.append T1).append T2, (cr₁.same a₁.live a₁.df (fun g' _ => by rw [g₁]) mj₁).at70 a₁.rip,
    (cr₂.same a₂.live a₂.df (fun g' _ => by rw [g₂]) mj₂).at70 a₂.rip,
    lv1.keep (LvK.of_mem mj₁) (LvK.of_mem mj₂)⟩

/-- **The mixin turn**, offsets 299 to 497/895/1265, in both runs. -/
theorem Pr.seg_mix (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc₁ acc₂ : List ByteArray} {u₁ u₂ : Cpu} (hP : P ≤ 1) (sa : Frame.SlotAgree m₁ m₂ a.type i s)
    (hbig₁ : P = 1 → 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch)
    (hbig₂ : P = 1 → 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch)
    (c₁ : Cr e₁ m₁ a P lv w i s used acc₁ u₁) (c₂ : Cr e₂ m₂ a P lv w i s used acc₂ u₂)
    (lvb : LvB lv u₁ u₂) (rip₁ : u₁.rip = pcAt e₁.link 299) (rip₂ : u₂.rip = pcAt e₂.link 299)
    (rcx₁ : u₁.regs.get .rcx = nv (dOf m₁ a - used)) (rcx₂ : u₂.regs.get .rcx = nv (dOf m₁ a - used))
    (ul : used < dOf m₁ a) (hmx₁ : (refL m₁ a i s).mixin ≠ 0) (hmx₂ : (refL m₂ a i s).mixin ≠ 0) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ LvB lv v₁ v₂ ∧
      ((idxBit (index m₁ a) (dOf m₁ a - used - 1) = 0 ∧ v₁.rip = pcAt e₁.link 497 ∧ v₂.rip = pcAt e₂.link 497 ∧
          Cr e₁ m₁ a P lv w i s (used + 1) (acc₁ ++ [walkMixinWord (descriptorAt m₁ a.type) (refL m₁ a i s)]) v₁ ∧
          Cr e₂ m₂ a P lv w i s (used + 1) (acc₂ ++ [walkMixinWord (descriptorAt m₁ a.type) (refL m₁ a i s)]) v₂) ∨
       (idxBit (index m₁ a) (dOf m₁ a - used - 1) = 1 ∧ dOf m₁ a - used - 1 ≠ 0 ∧
          At e₁ 1265 v₁ ∧ Inv e₁ m₁ a v₁.mem ∧ At e₂ 1265 v₂ ∧ Inv e₂ m₂ a v₂.mem) ∨
       (idxBit (index m₁ a) (dOf m₁ a - used - 1) = 1 ∧ dOf m₁ a - used - 1 = 0 ∧
          At70 e₁ m₁ a P (acc₁ ++ [dataRoot (descriptorAt m₁ a.type) m₁ (valueFuel (descriptorAt m₁ a.type)) (refL m₁ a i s)]) v₁ ∧
          At70 e₂ m₂ a P (acc₂ ++ [dataRoot (descriptorAt m₁ a.type) m₁ (valueFuel (descriptorAt m₁ a.type)) (refL m₁ a i s)]) v₂)) := by
  obtain ⟨v₁, v₂, T1, c1₁, c1₂, pc₁, pc₂, rx₁, rx₂, lv1⟩ := pr.mix_head c₁ c₂ lvb rip₁ rip₂ rcx₁ rcx₂ ul hmx₁ hmx₂
  obtain ⟨x₁, x₂, T2, c2₁, c2₂, hbit, lv2⟩ := pr.mix_test c1₁ c1₂ lv1 pc₁ pc₂ rx₁ rx₂
  rcases hbit with ⟨b0, q₁, q₂⟩ | ⟨b1, q₁, q₂⟩
  · obtain ⟨y₁, y₂, T3, r₁, r₂, d₁, d₂, lv3⟩ := pr.mix_left hb₁ hb₂ hP sa hbig₁ hbig₂ c2₁ c2₂ lv2 q₁ q₂
    exact ⟨y₁, y₂, (T1.append T2).append T3, lv3, Or.inl ⟨b0, r₁, r₂, d₁, d₂⟩⟩
  obtain ⟨y₁, y₂, T3, lv3, hr⟩ := pr.mix_right hb₁ hb₂ hP hbig₁ hbig₂ sa c2₁ c2₂ lv2 q₁ q₂
  rcases hr with ⟨q, a₁, i₁, a₂, i₂⟩ | ⟨q, rfl, a₁, a₂⟩ | ⟨q, rfl, hd, a₁, a₂⟩ | ⟨q, rfl, hd, a₁, a₂⟩
  · exact ⟨y₁, y₂, (T1.append T2).append T3, lv3, Or.inr (Or.inl ⟨b1, q, a₁, i₁, a₂, i₂⟩)⟩
  · exact ⟨y₁, y₂, (T1.append T2).append T3, lv3, Or.inr (Or.inr ⟨b1, q,
      ⟨a₁.live, a₁.df, a₁.rip, a₁.rsp, a₁.rbx, a₁.rbp, a₁.r15, a₁.inv, a₁.pass, a₁.head,
        fun h1 => absurd h1 (by decide)⟩,
      ⟨a₂.live, a₂.df, a₂.rip, a₂.rsp, a₂.rbx, a₂.rbp, a₂.r15, a₂.inv, a₂.pass, a₂.head,
        fun h1 => absurd h1 (by decide)⟩⟩)⟩
  · obtain ⟨z₁, z₂, T4, k₁, k₂, lv4⟩ := pr.mix_call hb₁ hb₂ sa hd lv3 a₁ a₂
    exact ⟨z₁, z₂, ((T1.append T2).append T3).append T4, lv4, Or.inr (Or.inr ⟨b1, q, k₁, k₂⟩)⟩
  · obtain ⟨z₁, z₂, T4, k₁, k₂, lv4⟩ := pr.mix_call_prog hb₁ hb₂ sa (hbig₁ rfl) (hbig₂ rfl) hd lv3 a₁ a₂
    exact ⟨z₁, z₂, ((T1.append T2).append T3).append T4, lv4, Or.inr (Or.inr ⟨b1, q, k₁, k₂⟩)⟩

end

end Ssz.X86_64.ssz_build_proof
