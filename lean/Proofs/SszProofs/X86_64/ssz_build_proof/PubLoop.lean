import SszProofs.X86_64.ssz_build_proof.PubMix2
import SszProofs.X86_64.ssz_build_proof.PubTree
import SszProofs.X86_64.ssz_build_proof.PubSeg38
import SszProofs.X86_64.ssz_build_proof.PubCallC

/-! The tree loop of `ssz_build_proof` for both runs, with the `ssz_subtree_root` calls: the mixin call
one turn of the tree loop (`Pr.tree_turn`), the loop (`Pr.tree_loop`) and the whole
tree of a level (`Pr.tree_run`). The `Level` bytes of the two runs stay equal (`LvB`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The frame words survive the write of node `k0` by a call. -/
theorem fw_sub (hb : Big m a) (hbig : 24 + 32 * dOf m a ≤ branchSize m a.branch) {x f z : Cpu} {k0 : Nat}
    (kl : k0 < dOf m a) (sm : SameOff (SubMod e m a (nodeAt m a k0)) x.mem f.mem) (mm : z.mem = f.mem)
    (k : Nat) (hk : k + 8 ≤ 200) :
    z.mem.readSize .q (SP e + BitVec.ofNat 64 k) = x.mem.readSize .q (SP e + BitVec.ofNat 64 k) := by
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  have hn : nodeAt m a k0 = a.branch + 24 + 32 * (dOf m a - 1 - k0) := rfl
  have oLo : a.branch + 24 ≤ nodeAt m a k0 := by omega
  have oHi : nodeAt m a k0 + 32 ≤ a.branch + branchSize m a.branch := by
    rw [hn]
    have : 32 * (dOf m a - 1 - k0) + 32 ≤ 32 * dOf m a := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  rw [mm]; exact h.sub_word hb _ oLo oHi sm k hk

end Setup

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

/-- A jump after a piece, in both runs, keeps `Cr` and the memory. -/
theorem Pr.jmp_cr {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc₁ acc₂ : List ByteArray} {j t len : Nat} {d : Val}
    (l : listed bp j [⟨.jmp (.rel d), len⟩] = true)
    (tgt : ∀ link : Link, pcAt link j + BitVec.ofNat 64 len + d = pcAt link t) (ht : t < 1309)
    {u₁ u₂ : Cpu} (c₁ : Cr e₁ m₁ a P lv w i s used acc₁ u₁) (c₂ : Cr e₂ m₂ a P lv w i s used acc₂ u₂)
    (r₁ : u₁.rip = pcAt e₁.link j) (r₂ : u₂.rip = pcAt e₂.link j) :
    ∃ g₁ g₂, BTwo e₁ e₂ m₁ m₂ a u₁ g₁ u₂ g₂ ∧ Cr e₁ m₁ a P lv w i s used acc₁ g₁ ∧
      Cr e₂ m₂ a P lv w i s used acc₂ g₂ ∧ g₁.rip = pcAt e₁.link t ∧ g₂.rip = pcAt e₂.link t ∧
      g₁.mem = u₁.mem ∧ g₂.mem = u₂.mem := by
  have a₁ := pr.h₁.Cr_at c₁ r₁
  have a₂ := pr.h₂.Cr_at c₂ r₂
  obtain ⟨t₁, g₁, p₁, b₁, rg₁, mm₁, _⟩ := pr.h₁.jmp_piece l (tgt _) ht a₁
  obtain ⟨t₂, g₂, p₂, b₂, rg₂, mm₂, _⟩ := pr.h₂.jmp_piece l (tgt _) ht a₂
  exact ⟨g₁, g₂, BTwo.one pr.E p₁ p₂ l a₁.rip a₂.rip a₁.live a₂.live a₁.text a₂.text rfl (by simp [accessOf_jmp]),
    c₁.same b₁.live b₁.df (fun g' _ => by rw [rg₁]) mm₁, c₂.same b₂.live b₂.df (fun g' _ => by rw [rg₂]) mm₂,
    b₁.rip, b₂.rip, mm₁, mm₂⟩

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **One turn of the tree loop** in both runs: label 36 to label 36. -/
theorem Pr.tree_turn (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {P lv w i : Nat} {s : SlotRef} {used0 : Nat}
    {acc₁ acc₂ : List ByteArray} {T step q TD base : Nat} {u₁ u₂ : Cpu} (hP : P ≤ 1)
    (hbig₁ : P = 1 → 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch)
    (hbig₂ : P = 1 → 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch) (sa : Frame.SlotAgree m₁ m₂ a.type i s)
    (c₁ : At36 e₁ m₁ a P lv w i s used0 acc₁ T step q TD base u₁)
    (c₂ : At36 e₂ m₂ a P lv w i s used0 acc₂ T step q TD base u₂)
    (lvb : LvB lv u₁ u₂) (hs : step < T) (hdp : step < TD) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧
      At36 e₁ m₁ a P lv w i s used0
        (acc₁ ++ [sibRoot m₁ a i s (sibLo m₁ a T step q TD base) (TD - (step + 1))])
        T (step + 1) (qNext m₁ a T step q) TD base v₁ ∧
      At36 e₂ m₂ a P lv w i s used0
        (acc₂ ++ [sibRoot m₁ a i s (sibLo m₁ a T step q TD base) (TD - (step + 1))])
        T (step + 1) (qNext m₁ a T step q) TD base v₂ ∧ LvB lv v₁ v₂ := by
  have rl := pr.refL_same sa
  have hT := c₁.hT
  have hT₂ := c₂.hT
  have qlt := c₁.qlt
  have q2 : qNext m₁ a T step q < 2 ^ (step + 1) :=
    MerkleWalkBounds.q_step_lt _ _ _ qlt (Nat.mod_lt _ (by decide))
  obtain ⟨v₁, v₂, cv₁, cv₂, mv₁, mv₂, rip₁, rip₂, rax₁, rax₂, T1⟩ := pr.tree_go sa c₁ c₂ hs hdp
  have lv1 : LvB lv v₁ v₂ := lvb.keep (LvK.of_mem mv₁) (LvK.of_mem mv₂)
  obtain ⟨g₁, g₂, T2, cg₁, cg₂, ripg₁, ripg₂, raxg₁, raxg₂, w64₁, w64₂, w72₁, w72₂, w80₁, w80₂, w88₁, w88₂,
    w128₁, w128₂, K₁, K₂⟩ := pr.turn_core hb₁ hb₂ hbig₁ hbig₂ sa c₁ c₂ hs hdp cv₁ cv₂ mv₁ mv₂ rip₁ rip₂ rax₁ rax₂
  have lv2 := lv1.keep K₁ K₂
  obtain ⟨x₁, x₂, T3, cx₁, cx₂, mx₁, mx₂, rgx₁, rgx₂, ripx₁, ripx₂⟩ := pr.turn_cond hP cg₁ cg₂ ripg₁ ripg₂
  have lv3 := lv2.keep (LvK.of_mem mx₁) (LvK.of_mem mx₂)
  have T123 := (T1.append T2).append T3
  by_cases qP : P = 0
  · rw [if_pos qP] at ripx₁ ripx₂
    exact ⟨x₁, x₂, T123, ⟨cx₁.cr0 qP _, ripx₁, by rw [mx₁]; exact w80₁, by rw [mx₁]; exact w88₁,
        by rw [mx₁]; exact w128₁, by rw [mx₁]; exact w64₁, by rw [mx₁]; exact w72₁, hT, by omega, by omega, q2,
        c₁.df, c₁.bf, c₁.ok, c₁.tdl⟩,
      ⟨cx₂.cr0 qP _, ripx₂, by rw [mx₂]; exact w80₂, by rw [mx₂]; exact w88₂, by rw [mx₂]; exact w128₂,
        by rw [mx₂]; exact w64₂, by rw [mx₂]; exact w72₂, hT₂, by omega, by omega, q2,
        c₂.df, c₂.bf, c₂.ok, c₂.tdl⟩, lv3⟩
  · have q1 : P = 1 := by omega
    subst q1
    rw [if_neg (by decide)] at ripx₁ ripx₂
    have hb1 := hbig₁ rfl
    have hb2 := hbig₂ rfl
    have tdl := c₁.tdl
    obtain ⟨p₁, p₂, T4, cp₁, cp₂, mp₁, mp₂, rcx₁, rcx₂, K4₁, K4₂, kk⟩ := pr.sib_pre cx₁ cx₂ ripx₁ ripx₂
      (by rw [mx₁]; exact w72₁) (by rw [mx₂]; exact w72₂) (by rw [mx₁]; exact w88₁) (by rw [mx₂]; exact w88₂)
      (by rw [mx₁]; exact w128₁) (by rw [mx₂]; exact w128₂)
      (by rw [rgx₁]; exact raxg₁) (by rw [rgx₂]; exact raxg₂) q2 (by omega) tdl c₁.bf
    have lv4 := lv3.keep K4₁ K4₂
    rcases kk with ⟨cy, r₁, r₂⟩ | ⟨cy, r₁, r₂, ra₁, ra₂⟩
    · obtain ⟨z₁, z₂, T5, zc₁, zc₂, zr₁, zr₂, K5₁, K5₂, fz₁, fz₂⟩ := pr.sib_zero hb₁ hb₂ hb1 hb2 cp₁ cp₂ r₁ r₂
        rcx₁ rcx₂ (by omega)
      have lv5 := lv4.keep K5₁ K5₂
      obtain ⟨j₁, j₂, T6, d₁, d₂, rj₁, rj₂, mj₁, mj₂⟩ := pr.jmp_cr l_j775 j775_target (by decide) zc₁ zc₂ zr₁ zr₂
      have zr : sibRoot m₁ a i s (sibLo m₁ a T step q TD base) (TD - (step + 1)) =
          EthLib.Serialization.Ssz.zeroSubtree (TD - (step + 1)) := by
        unfold sibRoot subtreeRoot
        rw [Ssz.Proofs.Progressive.subtreeWith_zero_of_le]
        have cl : (refL m₁ a i s).count < 2 ^ 64 := by
          rw [← (lv_fields cv₁.st).2.1]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
        have : sibLo m₁ a T step q TD base = base + ((qNext m₁ a T step q ^^^ 1) <<< (TD - (step + 1))) := rfl
        rw [this]; omega
      rw [zr]
      have fw₁ : ∀ k, k + 8 ≤ 200 → j₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 k) =
          g₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 k) := fun k hk => by
        rw [mj₁, fz₁ k hk, mp₁, mx₁]
      have fw₂ : ∀ k, k + 8 ≤ 200 → j₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 k) =
          g₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 k) := fun k hk => by
        rw [mj₂, fz₂ k hk, mp₂, mx₂]
      exact ⟨j₁, j₂, ((T123.append T4).append T5).append T6,
        ⟨d₁, rj₁, by rw [fw₁ 80 (by omega)]; exact w80₁, by rw [fw₁ 88 (by omega)]; exact w88₁,
          by rw [fw₁ 128 (by omega)]; exact w128₁, by rw [fw₁ 64 (by omega)]; exact w64₁,
          by rw [fw₁ 72 (by omega)]; exact w72₁, hT, by omega, by omega, q2, c₁.df, c₁.bf, c₁.ok, c₁.tdl⟩,
        ⟨d₂, rj₂, by rw [fw₂ 80 (by omega)]; exact w80₂, by rw [fw₂ 88 (by omega)]; exact w88₂,
          by rw [fw₂ 128 (by omega)]; exact w128₂, by rw [fw₂ 64 (by omega)]; exact w64₂,
          by rw [fw₂ 72 (by omega)]; exact w72₂, hT₂, by omega, by omega, q2, c₂.df, c₂.bf,
          c₂.ok, c₂.tdl⟩,
        lv5.keep (LvK.of_mem mj₁) (LvK.of_mem mj₂)⟩
    · have sibEq : sibLo m₁ a T step q TD base = base + ((qNext m₁ a T step q ^^^ 1) <<< (TD - (step + 1))) := rfl
      have qlt2 : qNext m₁ a T step q < 2 ^ 64 :=
        Nat.lt_of_lt_of_le q2 (Nat.pow_le_pow_right (by decide) (by omega))
      have yq : qNext m₁ a T step q ^^^ 1 < 2 ^ (step + 1) :=
        Nat.xor_lt_two_pow (n := step + 1) q2 (show 1 < 2 ^ (step + 1) by
          calc 1 < 2 := by decide
            _ ≤ 2 ^ (step + 1) := Nat.le_self_pow (by omega) 2)
      have al : Ssz.Contract.L0.RangeStart (refL m₁ a i s).depth (sibLo m₁ a T step q TD base) (TD - (step + 1)) :=
        tree_rs c₁.ok yq (by omega)
      have dpLe : TD - (step + 1) ≤ (refL m₁ a i s).depth := by
        rcases c₁.ok with ⟨-, hTD⟩ | ⟨hd, k, hk, hTD, rfl⟩
        · omega
        · rw [hd]; unfold depthSpine; omega
      have raxE : ∀ n, n = base + (qNext m₁ a T step q ^^^ 1) <<< (TD - (step + 1)) → n = sibLo m₁ a T step q TD base :=
        fun n hn => by rw [sibEq]; exact hn
      obtain ⟨y₁, y₂, T5, as₁, as₂, K5₁, K5₂, fa₁, fa₂⟩ := pr.sib_args hb₁ hb₂ sa hb1 hb2 cp₁ cp₂ r₁ r₂
        (lo := sibLo m₁ a T step q TD base) (by rw [ra₁, sibEq]) (by rw [ra₂, sibEq]) rcx₁ rcx₂ (by omega) dpLe al
      have lv5 := lv4.keep K5₁ K5₂
      obtain ⟨f₁, f₂, T6, cr₁, cr₂, rp₁, rp₂, sm₁, sm₂, lv6⟩ := pr.call_sub hb₁ hb₂ (d := 0xfffffffffffff5ea)
        l_c705 c705_target ⟨_, l_j710, rfl⟩ (by decide) sa lv5 as₁ as₂
      obtain ⟨z₁, z₂, T7, d₁, d₂, rz₁, rz₂, mz₁, mz₂⟩ := pr.jmp_cr l_j710 j710_target (by decide) cr₁ cr₂ rp₁ rp₂
      have fw₁ : ∀ k, 48 ≤ k → k + 8 ≤ 200 → z₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 k) =
          g₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 k) := fun k h1 hk => by
        rw [pr.h₁.fw_sub hb₁ hb1 as₁.kLt sm₁ mz₁ k hk, fa₁ k h1 hk, mp₁, mx₁]
      have fw₂ : ∀ k, 48 ≤ k → k + 8 ≤ 200 → z₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 k) =
          g₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 k) := fun k h1 hk => by
        rw [pr.h₂.fw_sub hb₂ hb2 as₂.kLt (by rw [pr.nodeAt_same]; exact sm₂) mz₂ k hk, fa₂ k h1 hk, mp₂, mx₂]
      exact ⟨z₁, z₂, (((T123.append T4).append T5).append T6).append T7,
        ⟨d₁, rz₁, by rw [fw₁ 80 (by omega) (by omega)]; exact w80₁, by rw [fw₁ 88 (by omega) (by omega)]; exact w88₁,
          by rw [fw₁ 128 (by omega) (by omega)]; exact w128₁, by rw [fw₁ 64 (by omega) (by omega)]; exact w64₁,
          by rw [fw₁ 72 (by omega) (by omega)]; exact w72₁, hT, by omega, by omega, q2, c₁.df, c₁.bf, c₁.ok, c₁.tdl⟩,
        ⟨d₂, rz₂, by rw [fw₂ 80 (by omega) (by omega)]; exact w80₂, by rw [fw₂ 88 (by omega) (by omega)]; exact w88₂,
          by rw [fw₂ 128 (by omega) (by omega)]; exact w128₂, by rw [fw₂ 64 (by omega) (by omega)]; exact w64₂,
          by rw [fw₂ 72 (by omega) (by omega)]; exact w72₂, hT₂, by omega, by omega, q2, c₂.df, c₂.bf,
          c₂.ok, c₂.tdl⟩,
        lv6.keep (LvK.of_mem mz₁) (LvK.of_mem mz₂)⟩

/-- `treeLoop` in both runs: label 36 to label 38. -/
theorem Pr.tree_loop (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {P lv w i : Nat} {s : SlotRef} {used0 T TD base : Nat}
    (hP : P ≤ 1)
    (hbig₁ : P = 1 → 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch)
    (hbig₂ : P = 1 → 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch) (sa : Frame.SlotAgree m₁ m₂ a.type i s) :
    ∀ (n : Nat) {acc₁ acc₂ : List ByteArray} {step q : Nat} {u₁ u₂ : Cpu}, T - step = n →
      At36 e₁ m₁ a P lv w i s used0 acc₁ T step q TD base u₁ →
      At36 e₂ m₂ a P lv w i s used0 acc₂ T step q TD base u₂ → LvB lv u₁ u₂ →
      ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧
        At38 e₁ m₁ a P lv w i s (used0 + min T TD) (treeRef m₁ a i s base T TD step q acc₁).2
          (treeRef m₁ a i s base T TD step q acc₁).1 T TD base v₁ ∧
        At38 e₂ m₂ a P lv w i s (used0 + min T TD) (treeRef m₁ a i s base T TD step q acc₂).2
          (treeRef m₁ a i s base T TD step q acc₂).1 T TD base v₂ ∧ LvB lv v₁ v₂ := by
  intro n
  induction n with
  | zero =>
    intro acc₁ acc₂ step q u₁ u₂ hk c₁ c₂ lvb
    have sT := c₁.sT
    have hn : ¬(step < T ∧ step < TD) := by omega
    obtain ⟨v₁, v₂, T1, a₁, a₂, K₁, K₂⟩ := pr.tree_exit sa c₁ c₂ hn
    have e1 : ∀ acc, treeRef m₁ a i s base T TD step q acc = (q, acc) := fun acc => by
      unfold treeRef; rw [treeLoop, if_neg hn]
    have e2 : used0 + min T TD = used0 + step := by have := c₁.sD; omega
    rw [e1, e1, e2]
    exact ⟨v₁, v₂, T1, a₁, a₂, lvb.keep K₁ K₂⟩
  | succ n ih =>
    intro acc₁ acc₂ step q u₁ u₂ hk c₁ c₂ lvb
    have sT := c₁.sT
    by_cases hd : step < TD
    · have hs : step < T := by omega
      obtain ⟨v₁, v₂, T1, d₁, d₂, lv1⟩ := pr.tree_turn hb₁ hb₂ hP hbig₁ hbig₂ sa c₁ c₂ lvb hs hd
      obtain ⟨w₁, w₂, T2, a₁, a₂, lv2⟩ := ih (by omega) d₁ d₂ lv1
      have e1 : ∀ acc, treeRef m₁ a i s base T TD step q acc = treeRef m₁ a i s base T TD (step + 1)
          (qNext m₁ a T step q)
          (acc ++ [sibRoot m₁ a i s (sibLo m₁ a T step q TD base) (TD - (step + 1))]) :=
        fun acc => by unfold treeRef; rw [treeLoop, if_pos ⟨hs, hd⟩]
      rw [e1, e1]
      exact ⟨w₁, w₂, T1.append T2, a₁, a₂, lv2⟩
    · have hn : ¬(step < T ∧ step < TD) := fun q' => hd q'.2
      obtain ⟨v₁, v₂, T1, a₁, a₂, K₁, K₂⟩ := pr.tree_exit sa c₁ c₂ hn
      have e1 : ∀ acc, treeRef m₁ a i s base T TD step q acc = (q, acc) := fun acc => by
        unfold treeRef; rw [treeLoop, if_neg hn]
      have e2 : used0 + min T TD = used0 + step := by have := c₁.sD; omega
      rw [e1, e1, e2]
      exact ⟨v₁, v₂, T1, a₁, a₂, lvb.keep K₁ K₂⟩

/-- Label 37 to label 38: the whole tree of depth `TD` from leaf `base`, in both runs. -/
theorem Pr.tree_run37 (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {P lv w i : Nat} {s : SlotRef} {used base TD : Nat}
    {acc₁ acc₂ : List ByteArray} {u₁ u₂ : Cpu} (hP : P ≤ 1)
    (hbig₁ : P = 1 → 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch)
    (hbig₂ : P = 1 → 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch) (sa : Frame.SlotAgree m₁ m₂ a.type i s)
    (c₁ : At37 e₁ m₁ a P lv w i s used acc₁ base TD u₁) (c₂ : At37 e₂ m₂ a P lv w i s used acc₂ base TD u₂)
    (lvb : LvB lv u₁ u₂) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧
      At38 e₁ m₁ a P lv w i s (used + min (dOf m₁ a - used) TD)
        (treeRef m₁ a i s base (dOf m₁ a - used) TD 0 0 acc₁).2 (treeRef m₁ a i s base (dOf m₁ a - used) TD 0 0 acc₁).1
        (dOf m₁ a - used) TD base v₁ ∧
      At38 e₂ m₂ a P lv w i s (used + min (dOf m₁ a - used) TD)
        (treeRef m₁ a i s base (dOf m₁ a - used) TD 0 0 acc₂).2 (treeRef m₁ a i s base (dOf m₁ a - used) TD 0 0 acc₂).1
        (dOf m₁ a - used) TD base v₂ ∧ LvB lv v₁ v₂ := by
  obtain ⟨x₁, x₂, T1, a₁, a₂, K₁, K₂⟩ := pr.tree_entry37 hb₁ hb₂ hbig₁ hbig₂ c₁ c₂
  rw [pr.dOf_same] at a₂
  obtain ⟨y₁, y₂, T2, b₁, b₂, lv2⟩ := pr.tree_loop hb₁ hb₂ hP hbig₁ hbig₂ sa _ rfl a₁ a₂ (lvb.keep K₁ K₂)
  exact ⟨y₁, y₂, T1.append T2, b₁, b₂, lv2⟩

end

end Ssz.X86_64.ssz_build_proof
