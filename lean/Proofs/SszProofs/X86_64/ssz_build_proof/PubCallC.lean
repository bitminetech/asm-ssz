import SszProofs.X86_64.ssz_build_proof.PubCallS

/-! The `ssz_child_level` call of both runs (offset 680): the callee memories agree on `RdCn`
(`Pr.callC_agree`) and the call part has equal observations (`Pr.call_child`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (ctxOf clArgs)

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

/-- The two `ssz_child_level` call memories agree on `RdCn`. -/
theorem Pr.callC_agree (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {P lv w i : Nat} {s : SlotRef} {used q : Nat}
    {acc₁ acc₂ : List ByteArray} {u₁ u₂ : Cpu}
    (c₁ : AtC e₁ m₁ a P lv w i s used acc₁ q u₁) (c₂ : AtC e₂ m₂ a P lv w i s used acc₂ q u₂)
    (sa : Frame.SlotAgree m₁ m₂ a.type i s) (lvb : LvB lv u₁ u₂)
    (inv₁ : Inv e₁ m₁ a (X86.step callC u₁).mem) (inv₂ : Inv e₂ m₂ a (X86.step callC u₂).mem)
    (sa₁ : Frame.SlotAgree m₁ (mcC u₁) a.type i s) (sa₂ : Frame.SlotAgree m₂ (mcC u₂) a.type i s)
    (qw₁ : (X86.step callC u₁).mem.readSize .q (nv (idxN e₁)) = nv q)
    (qw₂ : (X86.step callC u₂).mem.readSize .q (nv (idxN e₂)) = nv q) :
    ∀ p, ssz_child_level.RdCn (mcC u₁) (clArgs a lv w (idxN e₁) i s) p → mcC u₁ p = mcC u₂ p := by
  obtain ⟨s256, sfit, s8⟩ := pr.h₁.scr_big hb₁
  obtain ⟨lo', wq, we⟩ := st_fit c₁.cr.st
  have hD := pr.descSame
  have ix : idxN e₂ = idxN e₁ := by unfold idxN; rw [pr.E.rsp]
  have hdb₂ : descriptorBytes m₂ a.type = descriptorBytes m₁ a.type :=
    Frame.descriptorBytes_frame pr.h₁.desc_valid (fun p hp => (pr.ag p (Or.inl hp)).symm)
  have hdb₁ : descriptorBytes (mcC u₁) a.type = descriptorBytes m₁ a.type :=
    Frame.descriptorBytes_frame pr.h₁.desc_valid sa₁.desc
  intro p hp
  rcases hp with (hd | hc | hz) | hl | hr | hs
  · -- the descriptor
    have hd' : descriptorBytes m₁ a.type p := by rw [← hdb₁]; exact hd
    have h2 : descriptorBytes m₂ a.type p := by rw [hdb₂]; exact hd'
    exact (sa₁.desc p hd').trans ((pr.ag p (Or.inl hd')).trans (sa₂.desc p h2).symm)
  · -- the `Ctx` fields
    obtain ⟨hw0, hn0⟩ := hc
    have hw : Within (a.scratch + 96) 48 p := hw0
    have hn : ¬Within (a.scratch + 96 + 24) 8 p := hn0
    unfold Within at hw hn
    have cw₁ := inv₁.ctx
    have cw₂ := inv₂.ctx
    have W : ∀ k, (k = 0 ∨ k = 8 ∨ k = 16 ∨ k = 32 ∨ k = 40) →
        (X86.step callC u₁).mem.readSize .q (nv (a.scratch + 96 + k)) =
          (X86.step callC u₂).mem.readSize .q (nv (a.scratch + 96 + k)) := by
      intro k hk
      rcases hk with rfl | rfl | rfl | rfl | rfl
      · rw [Nat.add_zero, cw₁.nodes, cw₂.nodes, hD.nodesOffset]
      · rw [show a.scratch + 96 + 8 = a.scratch + 104 by omega, cw₁.fields, cw₂.fields, hD.fieldsOffset]
      · rw [show a.scratch + 96 + 16 = a.scratch + 112 by omega, cw₁.write, cw₂.write]
      · rw [show a.scratch + 96 + 32 = a.scratch + 128 by omega, cw₁.sha, cw₂.sha]
      · rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega, cw₁.zero, cw₂.zero, pr.E.link]
    have hk : (p.toNat - (a.scratch + 96)) / 8 * 8 = 0 ∨ (p.toNat - (a.scratch + 96)) / 8 * 8 = 8 ∨
        (p.toNat - (a.scratch + 96)) / 8 * 8 = 16 ∨ (p.toNat - (a.scratch + 96)) / 8 * 8 = 32 ∨
        (p.toNat - (a.scratch + 96)) / 8 * 8 = 40 := by omega
    have pe : p = nv (a.scratch + 96 + (p.toNat - (a.scratch + 96)) / 8 * 8) +
        BitVec.ofNat 64 ((p.toNat - (a.scratch + 96)) % 8) := by
      rw [nv_add]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]; have := p.isLt
      rw [Nat.mod_eq_of_lt (show (p.toNat - (a.scratch + 96)) % 8 < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    rw [pe]
    exact read_of_load (W _ hk) _ (by omega)
  · -- the zero roots
    have t := pr.h₁.adm.valid.text
    have ze := ssz_hash_tree_root.zero_end
    have z₁ := pr.h₁.zero_word hb₁ inv₁
    have hz' : Within (e₁.link.base.toNat + zeroHashesOffset) (65 * 32) p := by rw [← z₁]; exact hz
    unfold Within at hz'
    have pe : p = e₁.link.base + BitVec.ofNat 64 (zeroHashesOffset + (p.toNat - (e₁.link.base.toNat + zeroHashesOffset))) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    have hj : p.toNat - (e₁.link.base.toNat + zeroHashesOffset) < 2080 := by omega
    have z₂ := pr.h₂.zero_byte inv₂ _ hj
    rw [← pr.E.link] at z₂
    show (X86.step _ u₁).mem.read p = (X86.step _ u₂).mem.read p
    rw [pe, pr.h₁.zero_byte inv₁ _ hj, z₂]
  · -- the `Level`
    have hl' : Within lv 80 p := hl
    unfold Within at hl'
    have pe : p = nv (lv + (p.toNat - lv)) := by
      apply BitVec.eq_of_toNat_eq; simp only [nv, BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]; omega
    have n₁ : ¬stack e₁ p := by
      rw [pe]; exact pr.h₁.writable_not_stack (pr.h₁.scr_w (lv + (p.toNat - lv)) (by omega) (by omega))
    have n₂ : ¬stack e₂ p := fun s' => n₁ ((pr.E.stack p).mpr s')
    have e1 := pr.h₁.mcC_off u₁ c₁ p n₁
    have e2 := pr.h₂.mcC_off u₂ c₂ p n₂
    show (X86.step _ u₁).mem.read p = (X86.step _ u₂).mem.read p
    rw [show (X86.step callC u₁).mem.read p = mcC u₁ p from rfl, e1,
      show (X86.step callC u₂).mem.read p = mcC u₂ p from rfl, e2, pe]
    exact (lvb _ (by omega)).symm
  · -- the index word
    have hr' : Within (idxN e₁) 8 p := hr
    unfold Within at hr'
    have W0 : (X86.step callC u₁).mem.readSize .q (nv (idxN e₁)) =
        (X86.step callC u₂).mem.readSize .q (nv (idxN e₁)) := by rw [qw₁, ← ix, qw₂]
    have r := pr.h₁.room
    have pe : p = nv (idxN e₁) + BitVec.ofNat 64 (p.toNat - idxN e₁) := by
      rw [nv_add]; apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_ofNat]; have := p.isLt
      rw [Nat.mod_eq_of_lt (show p.toNat - idxN e₁ < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by unfold idxN at *; omega)]
      unfold idxN at *; omega
    rw [pe]; exact read_of_load W0 _ (by omega)
  · -- the slot span
    have e1 := sa₁.slotSame.span
    have hs0 : Ssz.Contract.L0.slotSpan (descriptorAt (mcC u₁) a.type) (mcC u₁) i s p := hs
    have hs' : Ssz.Contract.L0.slotSpan (descriptorAt m₁ a.type) m₁ i s p := by
      have := congrFun e1 p
      rw [this] at hs0; exact hs0
    have h2 : Ssz.Contract.L0.slotSpan (descriptorAt m₂ a.type) m₂ i s p := by
      have := congrFun sa.slotSame.span p
      rw [this]; exact hs'
    exact (sa₁.span p hs').trans ((sa.span p hs').symm.trans (sa₂.span p h2).symm)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The `ssz_child_level` call part of both runs. -/
theorem Pr.call_child (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {P lv w i : Nat} {s : SlotRef} {used q : Nat}
    {acc₁ acc₂ : List ByteArray} {u₁ u₂ : Cpu} (sa : Frame.SlotAgree m₁ m₂ a.type i s) (lvb : LvB lv u₁ u₂)
    (c₁ : AtC e₁ m₁ a P lv w i s used acc₁ q u₁) (c₂ : AtC e₂ m₂ a P lv w i s used acc₂ q u₂) :
    ∃ f₁ f₂, BTwo e₁ e₂ m₁ m₂ a u₁ f₁ u₂ f₂ ∧ AfterC e₁ m₁ a P lv w i s used acc₁ q u₁.mem f₁ ∧
      AfterC e₂ m₂ a P lv w i s used acc₂ q u₂.mem f₂ := by
  have ix : idxN e₂ = idxN e₁ := by unfold idxN; rw [pr.E.rsp]
  obtain ⟨t₁, f₁, k₁, kle₁, P₁, A₁, tr₁, rfl, l₁, X₁, Ad₁, en₁, inv₁, sa₁, qw₁⟩ := pr.h₁.call_child hb₁ u₁ c₁
  obtain ⟨t₂, f₂, k₂, kle₂, P₂, A₂, tr₂, rfl, l₂, X₂, Ad₂, en₂, inv₂, sa₂, qw₂⟩ := pr.h₂.call_child hb₂ u₂ c₂
  have ag := pr.callC_agree hb₁ hb₂ c₁ c₂ sa lvb inv₁ inv₂ sa₁ sa₂ qw₁ qw₂
  rw [ix] at Ad₂ en₂
  have ceE : SameEnv (cenvC e₁ u₁) (cenvC e₂ u₂) :=
    ⟨pr.E.link, by rw [pr.h₁.cenvC_rsp u₁ c₁, pr.h₂.cenvC_rsp u₂ c₂, pr.E.rsp], rfl⟩
  have S := ssz_child_level.publicTraceNT en₁ en₂ Ad₁ Ad₂ ceE ag X₁ X₂
  refine ⟨f₁, f₂, BTwo.call pr.E ceE rfl rfl rfl rfl (pr.h₁.cstackC_sub u₁ c₁) (pr.h₂.cstackC_sub u₂ c₂) ?_ ?_ S
    (l₁ ▸ P₁) (l₂ ▸ P₂), A₁, A₂⟩
  · rw [callC, accessOf_call, accessOf_call, c₁.cr.rsp, c₂.cr.rsp, pr.sp_eq]
  · simp only [callName, callC]; rw [c₁.rip, c₂.rip, pr.E.link]

end

end Ssz.X86_64.ssz_build_proof
