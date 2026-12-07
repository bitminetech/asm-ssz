import SszProofs.X86_64.ssz_build_proof.PubPT

/-! The end of pass 0 (label 70, pass word 0) as an exact piece (`seg0_pt`, the proof of
`Setup.seg70_zero` with `PT` in place of the safety facts), and `Pr.seg0` (`Seg70ZeroPair`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_level_root (rip_add plain_of)
open Crypto.ARM64.Imported (DataAccess)
open Ssz.X86_64.ssz_child_level (PT)

/-- The accesses of label 70 in pass 0 up to the size check: the pass word, the branch pointer slot,
the branch `size` word. -/
def seg0A (e : Env) (a : Args) : List DataAccess :=
  [⟨false, SP e + 0x38, 8⟩, ⟨false, SP e + 0x68, 8⟩, ⟨false, nv a.branch, 8⟩]

/-- The writes of the branch header and of the pass word. -/
def seg0B (e : Env) (a : Args) : List DataAccess :=
  [⟨true, nv a.branch + 8, 8⟩, ⟨true, nv a.branch + 0x10, 8⟩, ⟨true, SP e + 0x38, 8⟩]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem seg0_pt (hb : Big m a) {acc : List ByteArray} {u : Cpu} (hu : At70 e m a 0 acc u) :
    ∃ v tr,
      (branchSize m a.branch < 24 + 32 * dOf m a ∧ At e 772 v ∧ Inv e m a v.mem ∧
        PT e u v tr (3 + sizeE.length) (seg0A e a) []) ∨
      (24 + 32 * dOf m a ≤ branchSize m a.branch ∧ At30 e m a 1 v ∧
        PT e u v tr (4 + sizeE.length + headB.length) (seg0A e a ++ seg0B e a) []) := by
  have dsp := h.dsp
  have r := h.room
  have dl := h.d_lt
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  obtain ⟨t1, g1, p1, a1, rg1, mm1, _, n1⟩ := h.pass_cmp (Nat.zero_le 1) l_endT (h.at70_frm hu) hu.pass
  have q1 := p1.pt (pt_one e 713 endT l_endT u hu.rip hu.live (h.at70_frm hu).text rfl rfl)
  obtain ⟨t2, g2, p2, l2, pc2, rg2, mm2, fl2⟩ := h.jcc_piece l_jne79 (jne79_target e.link) (by decide) a1
  have q2 := p2.pt (pt_one e 719 jne79 l_jne79 g1 a1.rip a1.live a1.text rfl rfl)
  rw [n1, show decide ((0 : Nat) = 0) = true from rfl, Bool.not_true, if_neg (by decide)] at pc2
  have a2 : At e 721 g2 := h.at_of a1 l2 pc2 (by rw [rg2]) mm2 (by rw [fl2])
  have mm2' : g2.mem = u.mem := by rw [mm2, mm1]
  have rg2' : g2.regs = u.regs := by rw [rg2, rg1]
  have hbr : g2.mem.readSize .q (g2.regs.get .rsp + 0x68) = nv a.branch := by
    rw [a2.rsp, mm2']; exact hu.inv.slots.branch
  obtain ⟨t3, q3⟩ := pt_block e 721 sizeE l_sizeE g2 a2.rip (sizeE_straight g2 a2.live e.link a2.text)
    (plain_of _ (by decide))
  obtain ⟨l3, rip3, mem3, df3, rdx3, ca3, rest3⟩ := sizeE_facts g2 a2.live
  have acc3 : accessList (observe g2 sizeE) = [⟨false, SP e + 0x68, 8⟩, ⟨false, nv a.branch, 8⟩] := by
    rw [sizeE_access g2 a2.live, hbr, add0, a2.rsp]
  generalize hs3 : runBlock sizeE g2 = s3 at q3 l3 rip3 mem3 df3 rdx3 ca3 rest3
  have a3 : At e 740 s3 := h.at_of a2 l3 (by rw [rip3, a2.rip, pcOf_next]) (by rw [rest3 _ (by decide) (by decide)])
    mem3 df3
  have bsz : branchSize m a.branch < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have cond : Cc.a.eval s3.flags = decide (branchSize m a.branch < 24 + 32 * dOf m a) := by
    rw [ca3, hbr, add0, mm2', h.branch_size_word hu.inv, rg2', hu.rbp]
    have : ((nv (dOf m a)) <<< 5 + 0x18 : Val).toNat = 24 + 32 * dOf m a := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, toNat_ofNat_lt (by omega), Nat.shiftLeft_eq]
      show (dOf m a * 2 ^ 5 % 2 ^ 64 + 24) % 2 ^ 64 = _
      omega
    rw [this, toNat_ofNat_lt bsz]
  obtain ⟨t4, g4, p4, l4, pc4, rg4, mm4, fl4⟩ := h.jcc_piece l_ja80 (ja80_target e.link) (by decide) a3
  have q4 := p4.pt (pt_one e 740 ja80 l_ja80 s3 a3.rip a3.live a3.text rfl rfl)
  have mm4' : g4.mem = u.mem := by rw [mm4, mem3, mm2']
  have acA : accessOf endT u = [⟨false, SP e + 0x38, 8⟩] := by
    simp only [endT, accessOf_cmpMem]; rw [hu.rsp]
  have acJ1 : accessOf jne79 g1 = [] := by simp [jne79, accessOf_jcc]
  have acJ2 : accessOf ja80 s3 = [] := by simp [ja80, accessOf_jcc]
  have q123 := ((q1.append q2).append q3).append q4
  by_cases q : branchSize m a.branch < 24 + 32 * dOf m a
  · rw [cond, decide_eq_true q, if_pos rfl] at pc4
    have hA : accessOf endT u ++ accessOf jne79 g1 ++ accessList (observe g2 sizeE) ++ accessOf ja80 s3 =
        seg0A e a := by
      rw [acA, acJ1, acc3, acJ2]; simp [seg0A]
    exact ⟨g4, _, Or.inl ⟨q, h.at_of a3 l4 pc4 (by rw [rg4]) mm4 (by rw [fl4]), by rw [mm4']; exact hu.inv,
      q123.congr rfl (by omega) hA (by simp)⟩⟩
  rw [cond, decide_eq_false q, if_neg (by decide)] at pc4
  have a4 : At e 742 g4 := h.at_of a3 l4 pc4 (by rw [rg4]) mm4 (by rw [fl4])
  have rdx4 : g4.regs.get .rdx = nv a.branch := by rw [rg4, rdx3, hbr]
  have reg4 (g : GPR) (n1 : g ≠ .rax) (n2 : g ≠ .rdx) : g4.regs.get g = u.regs.get g := by
    rw [rg4, rest3 g n1 n2, rg2']
  have wB (x : Nat) (lo : a.branch + 8 ≤ x) (hi : x + 8 ≤ a.branch + branchSize m a.branch) :
      ∀ k < 8, writable m a (nv (x + k)) := fun k hk =>
    Or.inl (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega)
  have b8 : g4.regs.get .rdx + 8 = nv (a.branch + 8) := by rw [rdx4, ofNat_add_lit]
  have b16 : g4.regs.get .rdx + 0x10 = nv (a.branch + 16) := by rw [rdx4, ofNat_add_lit]
  obtain ⟨t5, q5⟩ := pt_block e 742 headB l_headB g4 a4.rip
    (headB_straight g4 l4 e.link a4.text (by rw [b8]; exact h.textApart_writable _ (by omega) (wB _ (by omega) (by omega)))
      (by rw [b16]; exact h.textApart_writable _ (by omega) (wB _ (by omega) (by omega))))
    (plain_of _ (by decide))
  have acc5 : accessList (observe g4 headB) =
      [⟨true, nv a.branch + 8, 8⟩, ⟨true, nv a.branch + 0x10, 8⟩, ⟨true, SP e + 0x38, 8⟩] := by
    rw [headB_access g4 l4, rdx4, a4.rsp]
  obtain ⟨l5, rip5, mem5, fl5, rg5⟩ := headB_facts g4 l4
  generalize hs5 : runBlock headB g4 = s5 at q5 l5 rip5 mem5 fl5 rg5
  have mem5' : s5.mem = ((u.mem.writeSize .q (nv (a.branch + 8)) 0x18).writeSize .q (nv (a.branch + 16))
      (nv (dOf m a))).writeSize .q (SP e + BitVec.ofNat 64 56) 1 := by
    rw [mem5, b8, b16, mm4', reg4 .rbp (by decide) (by decide), hu.rbp, a4.rsp]; rfl
  have inv5 : Inv e m a s5.mem := by
    rw [mem5']
    exact h.inv_store (h.store_branch hb (h.store_branch hb hu.inv _ (by omega) (by omega) _) _ (by omega) (by omega) _)
      hb 56 (by omega) _
  have a5 : At e 763 s5 := ⟨l5, h.inv_text inv5, by rw [fl5]; exact a4.df, by rw [rip5, a4.rip, pcOf_next],
    by rw [rg5]; exact a4.rsp, inv5.saved⟩
  obtain ⟨t6, g6, p6, a6, rg6, mm6, fl6⟩ := h.jmp_piece l_jmp30 (jmp30_target e.link) (by decide) a5
  have q6 := p6.pt (pt_one e 763 jmp30 l_jmp30 s5 a5.rip a5.live a5.text rfl rfl)
  have acJ3 : accessOf jmp30 s5 = [] := by simp [jmp30, accessOf_jmp]
  have reg6 (g : GPR) (n1 : g ≠ .rax) (n2 : g ≠ .rdx) : g6.regs.get g = u.regs.get g := by
    rw [rg6, rg5, reg4 g n1 n2]
  have bns (x : Nat) (hx : a.branch ≤ x ∧ x + 8 ≤ a.branch + 24) : ∀ j < 8, ¬stack e (nv (x + j)) := fun j hj =>
    h.writable_not_stack (Or.inl (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega))
  have hA : accessOf endT u ++ accessOf jne79 g1 ++ accessList (observe g2 sizeE) ++ accessOf ja80 s3 ++
      accessList (observe g4 headB) ++ accessOf jmp30 s5 = seg0A e a ++ seg0B e a := by
    rw [acA, acJ1, acc3, acJ2, acc5, acJ3]; simp [seg0A, seg0B]
  have qq : PT e u g6 _ (4 + sizeE.length + headB.length) (seg0A e a ++ seg0B e a) [] :=
    ((q123.append q5).append q6).congr rfl (by omega) hA (by simp)
  refine ⟨g6, _, Or.inr ⟨by omega, ⟨a6.live, a6.df, a6.rip, a6.rsp, by rw [reg6 _ (by decide) (by decide)]; exact hu.rbx,
      by rw [reg6 _ (by decide) (by decide)]; exact hu.rbp, by rw [reg6 _ (by decide) (by decide)]; exact hu.r15,
      by rw [mm6]; exact inv5, ?_, fun _ => ⟨?_, ?_⟩⟩, qq⟩⟩
  · rw [mm6, mem5', show (0x38 : Val) = BitVec.ofNat 64 56 from rfl, load_store]; rfl
  · rw [mm6, mem5', h.off_store 56 (by omega) _ _ (by omega) (bns _ (by omega)),
      rd_over' _ _ _ _ (by omega) (by omega) (by omega), load_store]; rfl
  · rw [mm6, mem5', h.off_store 56 (by omega) _ _ (by omega) (bns _ (by omega)), load_store]

end Setup

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

/-- **`Seg70ZeroPair`**: the end of pass 0 in both runs. -/
theorem Pr.seg0 : Seg70ZeroPair e₁ e₂ m₁ m₂ a := by
  intro acc₁ acc₂ u₁ u₂ hb₁ hb₂ hu₁ hu₂
  have sp := pr.sp_eq
  have bs := pr.branchSize_same
  have dd := pr.dOf_same
  obtain ⟨v₁, x₁, c₁⟩ := pr.h₁.seg0_pt hb₁ hu₁
  obtain ⟨v₂, x₂, c₂⟩ := pr.h₂.seg0_pt hb₂ hu₂
  rcases c₁ with ⟨s₁, f₁, -, X₁⟩ | ⟨b₁, f₁, X₁⟩ <;> rcases c₂ with ⟨s₂, f₂, -, X₂⟩ | ⟨b₂, f₂, X₂⟩
  · exact ⟨v₁, v₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl (by unfold seg0A; rw [sp]) rfl), Or.inl ⟨s₁, s₂, f₁, f₂⟩⟩
  · exfalso; rw [bs, dd] at b₂; omega
  · exfalso; rw [bs, dd] at s₂; omega
  · exact ⟨v₁, v₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl (by unfold seg0A seg0B; rw [sp]) rfl),
      Or.inr ⟨b₁, b₂, f₁, f₂⟩⟩

end

end Ssz.X86_64.ssz_build_proof
