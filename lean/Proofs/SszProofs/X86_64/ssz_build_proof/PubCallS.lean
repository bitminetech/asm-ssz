import SszProofs.X86_64.ssz_build_proof.PubSeg38
import SszProofs.X86_64.ssz_build_proof.CallSRun
import SszProofs.X86_64.MerkleRecPubMain
import SszProofs.X86_64.ssz_build_proof.CallPRun

/-! The `ssz_subtree_root` call of both runs (offsets 468 and 703): the callee memories agree on `RdS`
(`Pr.callS_agree`), the call part has equal observations, and the `Level` bytes of the two final states
are equal (`PubS`, `qp_all`) (`Pr.call_sub`); the same for `ssz_progressive_root` (`Pr.call_prog`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (ctxOf stArgs prArgs)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- A byte of the zero hash table in a memory with `Inv`. -/
theorem zero_byte {M : Mem} (inv : Inv e m a M) (j : Nat) (hj : j < 2080) :
    M.read (e.link.base + BitVec.ofNat 64 (zeroHashesOffset + j)) = zeroHashes[j]!.toBitVec := by
  have t := h.adm.valid.text
  have ze := ssz_hash_tree_root.zero_end
  have hc : code e.link (e.link.base + BitVec.ofNat 64 (zeroHashesOffset + j)) := by
    left
    rw [show e.link.base + BitVec.ofNat 64 (zeroHashesOffset + j) - e.link.base =
      BitVec.ofNat 64 (zeroHashesOffset + j) by bv_omega, toNat_ofNat_lt (by omega)]
    omega
  rw [h.code_same inv _ hc]
  exact h.adm.loaded.zero j (by rw [ssz_hash_tree_root.zero_size]; exact hj)

end Setup

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

/-- The two `ssz_subtree_root` call memories agree on `RdS`. -/
theorem Pr.callS_agree (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {lv w i : Nat} {s : SlotRef} {k lo dp j : Nat} {d : Val}
    {acc₁ acc₂ : List ByteArray} {u₁ u₂ : Cpu}
    (c₁ : AtS e₁ m₁ a lv w i s k acc₁ lo dp j u₁) (c₂ : AtS e₂ m₂ a lv w i s k acc₂ lo dp j u₂)
    (tgt₁ : pcAt e₁.link j + BitVec.ofNat 64 5 + d = e₁.link.base + BitVec.ofNat 64 subtree_root.offset)
    (tgt₂ : pcAt e₂.link j + BitVec.ofNat 64 5 + d = e₂.link.base + BitVec.ofNat 64 subtree_root.offset)
    (sa : Frame.SlotAgree m₁ m₂ a.type i s) (lvb : LvB lv u₁ u₂)
    (inv₁ : Inv e₁ m₁ a (X86.step ⟨.call (.rel d), 5⟩ u₁).mem)
    (inv₂ : Inv e₂ m₂ a (X86.step ⟨.call (.rel d), 5⟩ u₂).mem)
    (sa₁ : Frame.SlotAgree m₁ (mcS ⟨.call (.rel d), 5⟩ u₁) a.type i s)
    (sa₂ : Frame.SlotAgree m₂ (mcS ⟨.call (.rel d), 5⟩ u₂) a.type i s)
    (lo₁ : (X86.step ⟨.call (.rel d), 5⟩ u₁).mem.readSize .q (nv (rgN e₁)) = nv lo)
    (dp₁ : (X86.step ⟨.call (.rel d), 5⟩ u₁).mem.readSize .q (nv (rgN e₁ + 8)) = nv dp)
    (lo₂ : (X86.step ⟨.call (.rel d), 5⟩ u₂).mem.readSize .q (nv (rgN e₂)) = nv lo)
    (dp₂ : (X86.step ⟨.call (.rel d), 5⟩ u₂).mem.readSize .q (nv (rgN e₂ + 8)) = nv dp) :
    ∀ p, RdS (mcS ⟨.call (.rel d), 5⟩ u₁) (stArgs a lv w (rgN e₁) (nodeAt m₁ a k) i s) p →
      mcS ⟨.call (.rel d), 5⟩ u₁ p = mcS ⟨.call (.rel d), 5⟩ u₂ p := by
  obtain ⟨s256, sfit, s8⟩ := pr.h₁.scr_big hb₁
  obtain ⟨lo', wq, we⟩ := st_fit c₁.st
  have hD := pr.descSame
  have rg : rgN e₂ = rgN e₁ := by unfold rgN; rw [pr.E.rsp]
  have hdb₂ : descriptorBytes m₂ a.type = descriptorBytes m₁ a.type :=
    Frame.descriptorBytes_frame pr.h₁.desc_valid (fun p hp => (pr.ag p (Or.inl hp)).symm)
  have hdb₁ : descriptorBytes (mcS ⟨.call (.rel d), 5⟩ u₁) a.type = descriptorBytes m₁ a.type :=
    Frame.descriptorBytes_frame pr.h₁.desc_valid sa₁.desc
  have ns (p : Val) (wp : writable m₁ a p) : ¬stack e₁ p := pr.h₁.writable_not_stack wp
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
        (X86.step ⟨.call (.rel d), 5⟩ u₁).mem.readSize .q (nv (a.scratch + 96 + k)) =
          (X86.step ⟨.call (.rel d), 5⟩ u₂).mem.readSize .q (nv (a.scratch + 96 + k)) := by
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
      rw [pe]; exact ns _ (pr.h₁.scr_w (lv + (p.toNat - lv)) (by omega) (by omega))
    have n₂ : ¬stack e₂ p := fun s' => n₁ ((pr.E.stack p).mpr s')
    show (X86.step _ u₁).mem.read p = (X86.step _ u₂).mem.read p
    have e1 := pr.h₁.mcS_off u₁ c₁ tgt₁ p n₁
    have e2 := pr.h₂.mcS_off u₂ c₂ tgt₂ p n₂
    rw [show (X86.step ⟨.call (.rel d), 5⟩ u₁).mem.read p = mcS ⟨.call (.rel d), 5⟩ u₁ p from rfl, e1,
      show (X86.step ⟨.call (.rel d), 5⟩ u₂).mem.read p = mcS ⟨.call (.rel d), 5⟩ u₂ p from rfl, e2, pe]
    exact (lvb _ (by omega)).symm
  · -- the range
    have hr' : Within (rgN e₁) 16 p := hr
    unfold Within at hr'
    have W0 : (X86.step ⟨.call (.rel d), 5⟩ u₁).mem.readSize .q (nv (rgN e₁)) =
        (X86.step ⟨.call (.rel d), 5⟩ u₂).mem.readSize .q (nv (rgN e₁)) := by rw [lo₁, ← rg, lo₂]
    have W1 : (X86.step ⟨.call (.rel d), 5⟩ u₁).mem.readSize .q (nv (rgN e₁ + 8)) =
        (X86.step ⟨.call (.rel d), 5⟩ u₂).mem.readSize .q (nv (rgN e₁ + 8)) := by rw [dp₁, ← rg, dp₂]
    have r := pr.h₁.room
    by_cases q : p.toNat < rgN e₁ + 8
    · have pe : p = nv (rgN e₁) + BitVec.ofNat 64 (p.toNat - rgN e₁) := by
        rw [nv_add]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]; have := p.isLt
        rw [Nat.mod_eq_of_lt (show p.toNat - rgN e₁ < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by unfold rgN at *; omega)]
        unfold rgN at *; omega
      rw [pe]; exact read_of_load W0 _ (by omega)
    · have pe : p = nv (rgN e₁ + 8) + BitVec.ofNat 64 (p.toNat - (rgN e₁ + 8)) := by
        rw [nv_add]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]; have := p.isLt
        rw [Nat.mod_eq_of_lt (show p.toNat - (rgN e₁ + 8) < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by unfold rgN at *; omega)]
        unfold rgN at *; omega
      rw [pe]; exact read_of_load W1 _ (by omega)
  · -- the slot span
    have e1 := sa₁.slotSame.span
    have hs0 : Ssz.Contract.L0.slotSpan (descriptorAt (mcS ⟨.call (.rel d), 5⟩ u₁) a.type)
        (mcS ⟨.call (.rel d), 5⟩ u₁) i s p := hs
    have hs' : Ssz.Contract.L0.slotSpan (descriptorAt m₁ a.type) m₁ i s p := by
      have := congrFun e1 p
      rw [this] at hs0; exact hs0
    have h2 : Ssz.Contract.L0.slotSpan (descriptorAt m₂ a.type) m₂ i s p := by
      have := congrFun sa.slotSame.span p
      rw [this]; exact hs'
    exact (sa₁.span p hs').trans ((sa.span p hs').symm.trans (sa₂.span p h2).symm)

/-- The two `ssz_progressive_root` call memories agree on `RdP`. -/
theorem Pr.callP_agree (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {lv w i : Nat} {s : SlotRef} {k lo dp j : Nat} {d : Val}
    {acc₁ acc₂ : List ByteArray} {u₁ u₂ : Cpu}
    (c₁ : AtP e₁ m₁ a lv w i s k acc₁ lo dp j u₁) (c₂ : AtP e₂ m₂ a lv w i s k acc₂ lo dp j u₂)
    (tgt₁ : pcAt e₁.link j + BitVec.ofNat 64 5 + d = e₁.link.base + BitVec.ofNat 64 progressive_root.offset)
    (tgt₂ : pcAt e₂.link j + BitVec.ofNat 64 5 + d = e₂.link.base + BitVec.ofNat 64 progressive_root.offset)
    (sa : Frame.SlotAgree m₁ m₂ a.type i s) (lvb : LvB lv u₁ u₂)
    (inv₁ : Inv e₁ m₁ a (X86.step ⟨.call (.rel d), 5⟩ u₁).mem)
    (inv₂ : Inv e₂ m₂ a (X86.step ⟨.call (.rel d), 5⟩ u₂).mem)
    (sa₁ : Frame.SlotAgree m₁ (mcS ⟨.call (.rel d), 5⟩ u₁) a.type i s)
    (sa₂ : Frame.SlotAgree m₂ (mcS ⟨.call (.rel d), 5⟩ u₂) a.type i s)
    (lo₁ : (X86.step ⟨.call (.rel d), 5⟩ u₁).mem.readSize .q (nv (rgN e₁)) = nv lo)
    (dp₁ : (X86.step ⟨.call (.rel d), 5⟩ u₁).mem.readSize .q (nv (rgN e₁ + 8)) = nv dp)
    (lo₂ : (X86.step ⟨.call (.rel d), 5⟩ u₂).mem.readSize .q (nv (rgN e₂)) = nv lo)
    (dp₂ : (X86.step ⟨.call (.rel d), 5⟩ u₂).mem.readSize .q (nv (rgN e₂ + 8)) = nv dp) :
    ∀ p, RdP (mcS ⟨.call (.rel d), 5⟩ u₁) (prArgs a lv w (rgN e₁) (nodeAt m₁ a k) i s) p →
      mcS ⟨.call (.rel d), 5⟩ u₁ p = mcS ⟨.call (.rel d), 5⟩ u₂ p := by
  obtain ⟨s256, sfit, s8⟩ := pr.h₁.scr_big hb₁
  obtain ⟨lo', wq, we⟩ := st_fit c₁.at_.st
  have hD := pr.descSame
  have rg : rgN e₂ = rgN e₁ := by unfold rgN; rw [pr.E.rsp]
  have hdb₂ : descriptorBytes m₂ a.type = descriptorBytes m₁ a.type :=
    Frame.descriptorBytes_frame pr.h₁.desc_valid (fun p hp => (pr.ag p (Or.inl hp)).symm)
  have hdb₁ : descriptorBytes (mcS ⟨.call (.rel d), 5⟩ u₁) a.type = descriptorBytes m₁ a.type :=
    Frame.descriptorBytes_frame pr.h₁.desc_valid sa₁.desc
  have ns (p : Val) (wp : writable m₁ a p) : ¬stack e₁ p := pr.h₁.writable_not_stack wp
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
        (X86.step ⟨.call (.rel d), 5⟩ u₁).mem.readSize .q (nv (a.scratch + 96 + k)) =
          (X86.step ⟨.call (.rel d), 5⟩ u₂).mem.readSize .q (nv (a.scratch + 96 + k)) := by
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
      rw [pe]; exact ns _ (pr.h₁.scr_w (lv + (p.toNat - lv)) (by omega) (by omega))
    have n₂ : ¬stack e₂ p := fun s' => n₁ ((pr.E.stack p).mpr s')
    show (X86.step _ u₁).mem.read p = (X86.step _ u₂).mem.read p
    have e1 := pr.h₁.mcP_off u₁ c₁.at_ tgt₁ p n₁
    have e2 := pr.h₂.mcP_off u₂ c₂.at_ tgt₂ p n₂
    rw [show (X86.step ⟨.call (.rel d), 5⟩ u₁).mem.read p = mcS ⟨.call (.rel d), 5⟩ u₁ p from rfl, e1,
      show (X86.step ⟨.call (.rel d), 5⟩ u₂).mem.read p = mcS ⟨.call (.rel d), 5⟩ u₂ p from rfl, e2, pe]
    exact (lvb _ (by omega)).symm
  · -- the range
    have hr' : Within (rgN e₁) 16 p := hr
    unfold Within at hr'
    have W0 : (X86.step ⟨.call (.rel d), 5⟩ u₁).mem.readSize .q (nv (rgN e₁)) =
        (X86.step ⟨.call (.rel d), 5⟩ u₂).mem.readSize .q (nv (rgN e₁)) := by rw [lo₁, ← rg, lo₂]
    have W1 : (X86.step ⟨.call (.rel d), 5⟩ u₁).mem.readSize .q (nv (rgN e₁ + 8)) =
        (X86.step ⟨.call (.rel d), 5⟩ u₂).mem.readSize .q (nv (rgN e₁ + 8)) := by rw [dp₁, ← rg, dp₂]
    have r := pr.h₁.room
    by_cases q : p.toNat < rgN e₁ + 8
    · have pe : p = nv (rgN e₁) + BitVec.ofNat 64 (p.toNat - rgN e₁) := by
        rw [nv_add]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]; have := p.isLt
        rw [Nat.mod_eq_of_lt (show p.toNat - rgN e₁ < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by unfold rgN at *; omega)]
        unfold rgN at *; omega
      rw [pe]; exact read_of_load W0 _ (by omega)
    · have pe : p = nv (rgN e₁ + 8) + BitVec.ofNat 64 (p.toNat - (rgN e₁ + 8)) := by
        rw [nv_add]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]; have := p.isLt
        rw [Nat.mod_eq_of_lt (show p.toNat - (rgN e₁ + 8) < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by unfold rgN at *; omega)]
        unfold rgN at *; omega
      rw [pe]; exact read_of_load W1 _ (by omega)
  · -- the slot span
    have e1 := sa₁.slotSame.span
    have hs0 : Ssz.Contract.L0.slotSpan (descriptorAt (mcS ⟨.call (.rel d), 5⟩ u₁) a.type)
        (mcS ⟨.call (.rel d), 5⟩ u₁) i s p := hs
    have hs' : Ssz.Contract.L0.slotSpan (descriptorAt m₁ a.type) m₁ i s p := by
      have := congrFun e1 p
      rw [this] at hs0; exact hs0
    have h2 : Ssz.Contract.L0.slotSpan (descriptorAt m₂ a.type) m₂ i s p := by
      have := congrFun sa.slotSame.span p
      rw [this]; exact hs'
    exact (sa₁.span p hs').trans ((sa.span p hs').symm.trans (sa₂.span p h2).symm)

theorem Pr.sibRoot_same {i : Nat} {s : SlotRef} (sa : Frame.SlotAgree m₁ m₂ a.type i s) (lo dp : Nat) :
    sibRoot m₂ a i s lo dp = sibRoot m₁ a i s lo dp := by
  unfold sibRoot
  rw [pr.refL_same sa, Frame.valueFuel_same pr.descSame]
  exact Frame.subtreeRoot_frame sa ⟨sa.slot, Or.inl rfl⟩ _ (Nat.le_of_succ_le (Frame.valueFuel_ge _)) lo dp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The `ssz_subtree_root` call part of both runs, with the `Level` bytes of the final states equal. -/
theorem Pr.call_sub (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {lv w i : Nat} {s : SlotRef} {k lo dp j : Nat}
    {acc₁ acc₂ : List ByteArray} {d : Val} {u₁ u₂ : Cpu}
    (l : listed bp j [⟨.call (.rel d), 5⟩] = true)
    (tgt : ∀ link : Link, pcAt link j + BitVec.ofNat 64 5 + d = link.base + BitVec.ofNat 64 subtree_root.offset)
    (ln : ∃ i' : Instr, listed bp (j + 5) [i'] = true ∧ Crypto.X86_64.isReturn i' = false) (hj : j + 5 < 1309)
    (sa : Frame.SlotAgree m₁ m₂ a.type i s) (lvb : LvB lv u₁ u₂)
    (c₁ : AtS e₁ m₁ a lv w i s k acc₁ lo dp j u₁) (c₂ : AtS e₂ m₂ a lv w i s k acc₂ lo dp j u₂) :
    ∃ f₁ f₂, BTwo e₁ e₂ m₁ m₂ a u₁ f₁ u₂ f₂ ∧
      Cr e₁ m₁ a 1 lv w i s (k + 1) (acc₁ ++ [sibRoot m₁ a i s lo dp]) f₁ ∧
      Cr e₂ m₂ a 1 lv w i s (k + 1) (acc₂ ++ [sibRoot m₁ a i s lo dp]) f₂ ∧
      f₁.rip = pcAt e₁.link (j + 5) ∧ f₂.rip = pcAt e₂.link (j + 5) ∧
      SameOff (SubMod e₁ m₁ a (nodeAt m₁ a k)) u₁.mem f₁.mem ∧
      SameOff (SubMod e₂ m₂ a (nodeAt m₁ a k)) u₂.mem f₂.mem ∧ LvB lv f₁ f₂ := by
  have nd : nodeAt m₂ a k = nodeAt m₁ a k := pr.nodeAt_same k
  have rg : rgN e₂ = rgN e₁ := by unfold rgN; rw [pr.E.rsp]
  obtain ⟨t₁, f₁, k₁, kle₁, P₁, cr₁, rip₁, tx₁, sm₁, tr₁, rfl, l₁, X₁, Ad₁, en₁, bl₁, inv₁, sa₁, lo₁, dp₁⟩ :=
    pr.h₁.call_sub hb₁ l (tgt _) ln hj u₁ c₁
  obtain ⟨t₂, f₂, k₂, kle₂, P₂, cr₂, rip₂, tx₂, sm₂, tr₂, rfl, l₂, X₂, Ad₂, en₂, bl₂, inv₂, sa₂, lo₂, dp₂⟩ :=
    pr.h₂.call_sub hb₂ l (tgt _) ln hj u₂ c₂
  rw [nd, rg] at X₂ Ad₂ en₂ bl₂
  rw [nd] at sm₂
  rw [pr.sibRoot_same sa] at cr₂
  have ag := pr.callS_agree hb₁ hb₂ c₁ c₂ (tgt _) (tgt _) sa lvb inv₁ inv₂ sa₁ sa₂ lo₁ dp₁ lo₂ dp₂
  have bEq : bSub (mcS ⟨.call (.rel d), 5⟩ u₂) (stArgs a lv w (rgN e₁) (nodeAt m₁ a k) i s) =
      bSub (mcS ⟨.call (.rel d), 5⟩ u₁) (stArgs a lv w (rgN e₁) (nodeAt m₁ a k) i s) := by
    unfold bSub subLv
    show tS (levelsOf (descriptorAt (mcS ⟨.call (.rel d), 5⟩ u₂) a.type) i) =
      tS (levelsOf (descriptorAt (mcS ⟨.call (.rel d), 5⟩ u₁) a.type) i)
    rw [levelsOf_same sa₂.same i, levelsOf_same pr.descSame i, ← levelsOf_same sa₁.same i]
  have ceE : SameEnv (cenvS e₁ ⟨.call (.rel d), 5⟩ u₁ (bSub (mcS ⟨.call (.rel d), 5⟩ u₁)
      (stArgs a lv w (rgN e₁) (nodeAt m₁ a k) i s)))
      (cenvS e₂ ⟨.call (.rel d), 5⟩ u₂ (bSub (mcS ⟨.call (.rel d), 5⟩ u₂)
      (stArgs a lv w (rgN e₁) (nodeAt m₁ a k) i s))) :=
    ⟨pr.E.link, by
      rw [pr.h₁.cenvS_rsp u₁ c₁ (tgt _), pr.h₂.cenvS_rsp u₂ c₂ (tgt _), pr.E.rsp], bEq.symm⟩
  have pub := (qp_all (Ssz.Proofs.Reference.CallSite.MeasureP.measure4
    (Ssz.Contract.SubtreeRoot.D (mcS ⟨.call (.rel d), 5⟩ u₁) (stArgs a lv w (rgN e₁) (nodeAt m₁ a k) i s))
    (stArgs a lv w (rgN e₁) (nodeAt m₁ a k) i s).node .subtree + 1)).2.1 _ _ en₁ (Nat.lt_succ_self _)
  have S := pub _ _ _ f₁ f₂ _ _ en₂ Ad₁ Ad₂ ceE ag X₁ X₂
  obtain ⟨lo', wq, we⟩ := st_fit c₁.st
  have wg := LevelState.work_ge pr.h₁.entry c₁.st
  obtain ⟨s256, sfit, s8⟩ := pr.h₁.scr_big hb₁
  have lvfit : lv + 80 < 2 ^ 64 := by omega
  have lvl : ∀ t < 80, f₂.mem.read (nv (lv + t)) = f₁.mem.read (nv (lv + t)) := fun t ht =>
    (S.2 (nv (lv + t)) (by show Within lv 80 (nv (lv + t)); unfold Within; rw [toNat_ofNat_lt (show lv + t < 2 ^ 64 by omega)]; omega)).symm
  refine ⟨f₁, f₂, BTwo.call pr.E ceE rfl rfl rfl rfl
    (pr.h₁.cstackS_sub u₁ c₁ (tgt _) _ bl₁) (pr.h₂.cstackS_sub u₂ c₂ (tgt _) _ bl₂) ?_ ?_ S.1
    (l₁ ▸ P₁) (l₂ ▸ P₂), cr₁, cr₂, rip₁, rip₂, sm₁, sm₂, lvl⟩
  · rw [accessOf_call, accessOf_call, c₁.rsp, c₂.rsp, pr.sp_eq]
  · simp only [callName]; rw [c₁.rip, c₂.rip, pr.E.link]

theorem Pr.spineRoot_same {i : Nat} {s : SlotRef} (sa : Frame.SlotAgree m₁ m₂ a.type i s) (lo dp : Nat) :
    spineRoot m₂ a i s lo dp = spineRoot m₁ a i s lo dp := by
  unfold spineRoot
  rw [pr.refL_same sa]
  exact Frame.proofSpineRoot_frame sa ⟨sa.slot, Or.inl rfl⟩ lo dp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- The `ssz_progressive_root` call part of both runs, with the `Level` bytes of the final states equal. -/
theorem Pr.call_prog (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {lv w i : Nat} {s : SlotRef} {k lo dp j : Nat}
    {acc₁ acc₂ : List ByteArray} {d d' : Val} {u₁ u₂ : Cpu}
    (l : listed bp j [⟨.call (.rel d), 5⟩] = true)
    (tgt : ∀ link : Link, pcAt link j + BitVec.ofNat 64 5 + d = link.base + BitVec.ofNat 64 progressive_root.offset)
    (ln : listed bp (j + 5) [⟨.jmp (.rel d'), 5⟩] = true) (hj : j + 5 < 1309)
    (sa : Frame.SlotAgree m₁ m₂ a.type i s) (lvb : LvB lv u₁ u₂)
    (c₁ : AtP e₁ m₁ a lv w i s k acc₁ lo dp j u₁) (c₂ : AtP e₂ m₂ a lv w i s k acc₂ lo dp j u₂) :
    ∃ f₁ f₂, BTwo e₁ e₂ m₁ m₂ a u₁ f₁ u₂ f₂ ∧
      Cr e₁ m₁ a 1 lv w i s (k + 1) (acc₁ ++ [spineRoot m₁ a i s lo dp]) f₁ ∧
      Cr e₂ m₂ a 1 lv w i s (k + 1) (acc₂ ++ [spineRoot m₁ a i s lo dp]) f₂ ∧
      f₁.rip = pcAt e₁.link (j + 5) ∧ f₂.rip = pcAt e₂.link (j + 5) ∧
      SameOff (SubMod e₁ m₁ a (nodeAt m₁ a k)) u₁.mem f₁.mem ∧
      SameOff (SubMod e₂ m₂ a (nodeAt m₁ a k)) u₂.mem f₂.mem ∧ LvB lv f₁ f₂ := by
  have nd : nodeAt m₂ a k = nodeAt m₁ a k := pr.nodeAt_same k
  have rg : rgN e₂ = rgN e₁ := by unfold rgN; rw [pr.E.rsp]
  obtain ⟨t₁, f₁, k₁, kle₁, P₁, cr₁, rip₁, tx₁, sm₁, tr₁, rfl, l₁, X₁, Ad₁, en₁, bl₁, inv₁, sa₁, lo₁, dp₁⟩ :=
    pr.h₁.call_prog hb₁ l (tgt _) ln hj u₁ c₁
  obtain ⟨t₂, f₂, k₂, kle₂, P₂, cr₂, rip₂, tx₂, sm₂, tr₂, rfl, l₂, X₂, Ad₂, en₂, bl₂, inv₂, sa₂, lo₂, dp₂⟩ :=
    pr.h₂.call_prog hb₂ l (tgt _) ln hj u₂ c₂
  rw [nd, rg] at X₂ Ad₂ en₂ bl₂
  rw [nd] at sm₂
  rw [pr.spineRoot_same sa] at cr₂
  have ag := pr.callP_agree hb₁ hb₂ c₁ c₂ (tgt _) (tgt _) sa lvb inv₁ inv₂ sa₁ sa₂ lo₁ dp₁ lo₂ dp₂
  have bEq : bProg (mcS ⟨.call (.rel d), 5⟩ u₂) (prArgs a lv w (rgN e₁) (nodeAt m₁ a k) i s) =
      bProg (mcS ⟨.call (.rel d), 5⟩ u₁) (prArgs a lv w (rgN e₁) (nodeAt m₁ a k) i s) := by
    unfold bProg progLv
    show tP (levelsOf (descriptorAt (mcS ⟨.call (.rel d), 5⟩ u₂) a.type) i) =
      tP (levelsOf (descriptorAt (mcS ⟨.call (.rel d), 5⟩ u₁) a.type) i)
    rw [levelsOf_same sa₂.same i, levelsOf_same pr.descSame i, ← levelsOf_same sa₁.same i]
  have ceE : SameEnv (cenvS e₁ ⟨.call (.rel d), 5⟩ u₁ (bProg (mcS ⟨.call (.rel d), 5⟩ u₁)
      (prArgs a lv w (rgN e₁) (nodeAt m₁ a k) i s)))
      (cenvS e₂ ⟨.call (.rel d), 5⟩ u₂ (bProg (mcS ⟨.call (.rel d), 5⟩ u₂)
      (prArgs a lv w (rgN e₁) (nodeAt m₁ a k) i s))) :=
    ⟨pr.E.link, by
      rw [pr.h₁.cenvP_rsp u₁ c₁.at_ (tgt _), pr.h₂.cenvP_rsp u₂ c₂.at_ (tgt _), pr.E.rsp], bEq.symm⟩
  have pub := (qp_all (Ssz.Proofs.Reference.CallSite.MeasureP.measure4
    (Ssz.Contract.ProgressiveRoot.D (mcS ⟨.call (.rel d), 5⟩ u₁) (prArgs a lv w (rgN e₁) (nodeAt m₁ a k) i s))
    (prArgs a lv w (rgN e₁) (nodeAt m₁ a k) i s).node .progressive + 1)).2.2.1 _ _ en₁ (Nat.lt_succ_self _)
  have S := pub _ _ _ f₁ f₂ _ _ en₂ Ad₁ Ad₂ ceE ag X₁ X₂
  obtain ⟨lo', wq, we⟩ := st_fit c₁.at_.st
  have wg := LevelState.work_ge pr.h₁.entry c₁.at_.st
  obtain ⟨s256, sfit, s8⟩ := pr.h₁.scr_big hb₁
  have lvfit : lv + 80 < 2 ^ 64 := by omega
  have lvl : ∀ t < 80, f₂.mem.read (nv (lv + t)) = f₁.mem.read (nv (lv + t)) := fun t ht =>
    (S.2 (nv (lv + t)) (by show Within lv 80 (nv (lv + t)); unfold Within; rw [toNat_ofNat_lt (show lv + t < 2 ^ 64 by omega)]; omega)).symm
  refine ⟨f₁, f₂, BTwo.call pr.E ceE rfl rfl rfl rfl
    (pr.h₁.cstackP_sub u₁ c₁.at_ (tgt _) _ bl₁) (pr.h₂.cstackP_sub u₂ c₂.at_ (tgt _) _ bl₂) ?_ ?_ S.1
    (l₁ ▸ P₁) (l₂ ▸ P₂), cr₁, cr₂, rip₁, rip₂, sm₁, sm₂, lvl⟩
  · rw [accessOf_call, accessOf_call, c₁.at_.rsp, c₂.at_.rsp, pr.sp_eq]
  · simp only [callName]; rw [c₁.at_.rip, c₂.at_.rip, pr.E.link]

end

end Ssz.X86_64.ssz_build_proof
