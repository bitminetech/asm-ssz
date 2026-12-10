import SszProofs.X86_64.ssz_build_proof.PubSeg31
import SszProofs.X86_64.ssz_level_leaf.PubAgree

/-! The block after the `ssz_child_level` call (offsets 867 to 890) for both runs: `next_pt` (the exact
piece of `seg_next`) and `Pr.next`. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_level_root (rip_add plain_of)
open Crypto.ARM64.Imported (DataAccess)
open Ssz.X86_64.ssz_child_level (PT)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem next_pt (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {q : Nat}
    {u f : Cpu} (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : AtC e m a P lv w i s used acc q u) (hf : AfterC e m a P lv w i s used acc q 867 u.mem f)
    (hg : childGap (descriptorAt m a.type) (levelAt (fun p => u.mem.read p) lv) q = false) :
    ∃ v tr,
      At31 e m a P (w + 8) (w + 104)
        (ChildSlot.childSlot (descriptorAt m a.type) m (levelAt (fun p => u.mem.read p) lv) q).1
        (ChildSlot.childSlot (descriptorAt m a.type) m (levelAt (fun p => u.mem.read p) lv) q).2 used acc v ∧
      HoldsLevel (fun p => v.mem.read p) (w + 8)
        (childLevel (descriptorAt m a.type) m (levelAt (fun p => u.mem.read p) lv) q).1 ∧
      PT e f v tr (b867.length + 1) (accessList (observe f b867)) [] := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have r := h.room
  have cr := c.cr
  obtain ⟨lo, wq, we⟩ := st_fit cr.st
  obtain ⟨m0, c0, _, _, _, _, _⟩ := SubtreeContract.walkOf_same _ _ _ cr.st.level.2
  have hmode : (levelAt (fun p => u.mem.read p) lv).mode ≠ modePacked := by rw [m0]; exact c.mode
  have hq : q < (levelAt (fun p => u.mem.read p) lv).count := by rw [c0]; exact c.qlt
  have wc := CallSite.BuildProofCall.work_child h.entry cr.st hmode hq hg
  obtain ⟨_, hcv, _⟩ := ChildPositions.child_slot_any m a.type i s _ q h.entry.1.1 cr.st.level hmode hq hg
  have cw72 := work_need_ge h.entry.1.1 hcv.1
  have wsl : workSize (fun p => u.mem.read p) w < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have hw0 : f.mem.readSize .q (nv w) = nv (workSize (fun p => u.mem.read p) w) := by
    rw [show f.mem.readSize .q (nv w) = u.mem.readSize .q (nv w) from
      load_congr _ _ _ (fun j hj => hf.same' _
        (by unfold Within levelSize; rw [← BitVec.ofNat_add, toNat_ofNat_lt (by omega)]; omega)
        (by unfold Ssz.Contract.L0.walkBytes Within; rw [← BitVec.ofNat_add, toNat_ofNat_lt (by omega)]; omega)
        (fun q' => h.writable_not_stack (h.scr_w (w + j) (by omega) (by omega)) (by
          rw [← BitVec.ofNat_add] at q'; exact q'.1)))]
    exact lv_word w 0
  have r13 : f.regs.get .r13 = nv w := hf.r13
  have a8 : f.regs.get .r13 + 8 + 0x60 = nv (w + 104) := by rw [r13, ofNat_add_lit, ofNat_add_lit]
  have wW : ∀ k < 8, writable m a (nv (w + 104 + k)) := fun k hk => h.scr_w _ (by omega) (by omega)
  obtain ⟨t1, p1⟩ := pt_block e 867 b867 l_b867 f hf.rip
    (nextB_straight f hf.live e.link hf.text (by rw [a8]; exact h.textApart_writable _ (by omega) wW))
    (plain_of _ (by decide))
  obtain ⟨l1, rip1, mem1, df1, r12', r13', rest⟩ := nextB_facts f hf.live
  generalize hs1 : runBlock b867 f = g1 at p1 l1 rip1 mem1 df1 r12' r13' rest
  have vW : f.mem.readSize .q (f.regs.get .r13 + 0) - 0x68 = nv (workSize (fun p => u.mem.read p) w - 104) := by
    rw [add0, r13, hw0]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, toNat_ofNat_lt wsl, toNat_ofNat_lt (by omega)]
    show (2 ^ 64 - 104 + workSize (fun p => u.mem.read p) w) % 2 ^ 64 = _
    omega
  have M1eq : g1.mem = f.mem.writeSize .q (nv (w + 104)) (nv (workSize (fun p => u.mem.read p) w - 104)) := by
    rw [mem1, add0, a8, vW]
  have modS : SameOff (ScrMod e m a) u.mem g1.mem := by
    rw [M1eq]; exact hf.same.trans (h.store_scr _ (by omega) (by omega) _)
  have hold' : HoldsLevel (fun p => g1.mem.read p) (w + 8)
      (childLevel (descriptorAt m a.type) m (levelAt (fun p => u.mem.read p) lv) q).1 :=
    holds_same (hf.hold hg) (by
      rw [M1eq]; intro j hj
      exact store_nat_outside _ _ (by omega) _ _ (by rw [toNat_ofNat_lt (by omega)]; omega))
  have work' : HoldsU64 (fun p => g1.mem.read p) (w + 104) (workSize (fun p => u.mem.read p) w - 104) := by
    rw [M1eq]
    have := ssz_value_level.holds_read (f.mem.writeSize .q (nv (w + 104)) (nv (workSize (fun p => u.mem.read p) w - 104)))
      (w + 104) 0 (workSize (fun p => u.mem.read p) w - 104) (by simp; omega) (by omega)
      (by rw [add0]; exact load_store _ _ _)
    simpa using this
  have stt := CallSite.BuildProofCall.nextState h.entry cr.st hmode hq hg hold' work'
  have g1r (g : GPR) (n1 : g ≠ .rax) (n2 : g ≠ .rcx) (n3 : g ≠ .r12) (n4 : g ≠ .r13) : g1.regs.get g = f.regs.get g :=
    rest g n1 n2 n3 n4
  have inv1 : Inv e m a g1.mem := h.inv_frame hb cr.inv modS
  have a1 : At e 890 g1 := ⟨l1, h.inv_text inv1, by rw [df1]; exact hf.df, by rw [rip1, hf.rip, pcOf_next],
    by rw [g1r _ (by decide) (by decide) (by decide) (by decide)]; exact hf.rsp, inv1.saved⟩
  obtain ⟨t2, g2, p2, a2, rg2, mm2, fl2⟩ := h.jmp_piece l_j890 (j890_target e.link) (by decide) a1
  have q2 := p2.pt ((pt_one e 890 j890 l_j890 g1 a1.rip a1.live a1.text rfl rfl).congr rfl rfl
    (by simp [j890, accessOf_jmp] : accessOf j890 g1 = []) rfl)
  have qq : PT e f g2 _ (b867.length + 1) (accessList (observe f b867)) [] :=
    (p1.append q2).congr rfl rfl (by simp) (by simp)
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  refine ⟨_, _, ⟨a2.live, a2.df, a2.rip, a2.rsp,
    by rw [rg2, g1r _ (by decide) (by decide) (by decide) (by decide)]; exact hf.rbx,
    by rw [rg2, g1r _ (by decide) (by decide) (by decide) (by decide)]; exact hf.rbp,
    by rw [rg2, g1r _ (by decide) (by decide) (by decide) (by decide)]; exact hf.r15,
    by rw [rg2, r12', r13, ofNat_add_lit],
    by rw [rg2, r13', r13, ofNat_add_lit, ofNat_add_lit],
    by rw [rg2, g1r _ (by decide) (by decide) (by decide) (by decide)]; exact hf.r14,
    by rw [mm2]; exact inv1, ?_, ?_, by rw [mm2]; exact stt, cr.usedLe, cr.len, ?_⟩, by rw [mm2]; exact hold', qq⟩
  · rw [mm2, show (0x38 : Val) = BitVec.ofNat 64 56 from rfl, h.frame_word modS 56 (by omega)]; exact cr.pass
  · intro hP
    obtain ⟨w8, w16⟩ := cr.head hP
    rw [mm2]
    exact ⟨(h.branch_same modS _ (by omega) (by omega)).trans w8, (h.branch_same modS _ (by omega) (by omega)).trans w16⟩
  · intro hP
    rw [mm2]
    exact h.written_same (hbig hP) (fun p wp => modS p (fun q' => by
      rcases q' with cw | ⟨st', _⟩
      · obtain ⟨_, _, _, _, apBS, _⟩ := h.entry
        unfold Apart at apBS; unfold Within at cw wp; omega
      · exact h.writable_not_stack (Or.inl wp) st')) (by rw [cr.len hP]; exact cr.usedLe) (cr.nodes hP)

end Setup

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

/-- The block after the child call in both runs. -/
theorem Pr.next {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc₁ acc₂ : List ByteArray} {q : Nat}
    {u₁ u₂ f₁ f₂ : Cpu} (hb₁ : Big m₁ a) (hb₂ : Big m₂ a)
    (hbig₁ : P = 1 → 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch)
    (hbig₂ : P = 1 → 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch)
    (c₁ : AtC e₁ m₁ a P lv w i s used acc₁ q u₁) (c₂ : AtC e₂ m₂ a P lv w i s used acc₂ q u₂)
    (hf₁ : AfterC e₁ m₁ a P lv w i s used acc₁ q 867 u₁.mem f₁) (hf₂ : AfterC e₂ m₂ a P lv w i s used acc₂ q 867 u₂.mem f₂)
    (hg₁ : childGap (descriptorAt m₁ a.type) (levelAt (fun p => u₁.mem.read p) lv) q = false)
    (hg₂ : childGap (descriptorAt m₂ a.type) (levelAt (fun p => u₂.mem.read p) lv) q = false)
    (sa : Frame.SlotAgree m₁ m₂ a.type i s) (lvb : LvB lv u₁ u₂) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a f₁ v₁ f₂ v₂ ∧
      At31 e₁ m₁ a P (w + 8) (w + 104)
        (ChildSlot.childSlot (descriptorAt m₁ a.type) m₁ (levelAt (fun p => u₁.mem.read p) lv) q).1
        (ChildSlot.childSlot (descriptorAt m₁ a.type) m₁ (levelAt (fun p => u₁.mem.read p) lv) q).2 used acc₁ v₁ ∧
      At31 e₂ m₂ a P (w + 8) (w + 104)
        (ChildSlot.childSlot (descriptorAt m₂ a.type) m₂ (levelAt (fun p => u₂.mem.read p) lv) q).1
        (ChildSlot.childSlot (descriptorAt m₂ a.type) m₂ (levelAt (fun p => u₂.mem.read p) lv) q).2 used acc₂ v₂ ∧
      LvB (w + 8) v₁ v₂ := by
  obtain ⟨v₁, x₁, A₁, H₁, X₁⟩ := pr.h₁.next_pt hb₁ hbig₁ c₁ hf₁ hg₁
  obtain ⟨v₂, x₂, A₂, H₂, X₂⟩ := pr.h₂.next_pt hb₂ hbig₂ c₂ hf₂ hg₂
  have lvl : levelAt (fun p => u₂.mem.read p) lv = levelAt (fun p => u₁.mem.read p) lv :=
    Frame.levelAt_same (fun j hj => lvb j hj)
  have cr₁ := c₁.cr
  obtain ⟨m0, c0, _⟩ := SubtreeContract.walkOf_same _ _ _ cr₁.st.level.2
  have hmode : (levelAt (fun p => u₁.mem.read p) lv).mode ≠ modePacked := by rw [m0]; exact c₁.mode
  have hq : q < (levelAt (fun p => u₁.mem.read p) lv).count := by rw [c0]; exact c₁.qlt
  have cf := Frame.childLevel_frame sa cr₁.st.level hmode hq
  have cf1 : (childLevel (descriptorAt m₂ a.type) m₂ (levelAt (fun p => u₂.mem.read p) lv) q).1 =
      (childLevel (descriptorAt m₁ a.type) m₁ (levelAt (fun p => u₁.mem.read p) lv) q).1 := by
    rw [lvl]; exact congrArg Prod.fst cf
  rw [cf1] at H₂
  refine ⟨v₁, v₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl ?_ rfl), A₁, A₂,
    fun j hj => (ssz_level_leaf.holdsLevel_bytes H₁ H₂ j hj).symm⟩
  rw [nextB_access f₁ hf₁.live, nextB_access f₂ hf₂.live, hf₁.r13, hf₂.r13]

end

end Ssz.X86_64.ssz_build_proof
