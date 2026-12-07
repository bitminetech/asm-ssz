import SszProofs.X86_64.ssz_build_proof.PubCallS

/-! The tree loop of `ssz_build_proof` for both runs, with the `ssz_subtree_root` calls: the mixin call
(`Pr.mix_call`), one turn of the tree loop (`Pr.tree_turn`), the loop (`Pr.tree_loop`) and the whole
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
    (k : Nat) (hk : k + 8 ≤ 184) :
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
    (tgt : ∀ link : Link, pcAt link j + BitVec.ofNat 64 len + d = pcAt link t) (ht : t < 830)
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

/-- Offsets 433 to 713: the `ssz_subtree_root` call for the right mixin node and the jump, in both runs. -/
theorem Pr.mix_call (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc₁ acc₂ : List ByteArray} {u₁ u₂ : Cpu} (sa : Frame.SlotAgree m₁ m₂ a.type i s) (lvb : LvB lv u₁ u₂)
    (c₁ : AtS e₁ m₁ a lv w i s used acc₁ 0 (refL m₁ a i s).depth 433 u₁)
    (c₂ : AtS e₂ m₂ a lv w i s used acc₂ 0 (refL m₁ a i s).depth 433 u₂) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧
      At70 e₁ m₁ a 1 (acc₁ ++ [sibRoot m₁ a i s 0 (refL m₁ a i s).depth]) v₁ ∧
      At70 e₂ m₂ a 1 (acc₂ ++ [sibRoot m₁ a i s 0 (refL m₁ a i s).depth]) v₂ := by
  obtain ⟨f₁, f₂, T1, cr₁, cr₂, r₁, r₂, -, -, -⟩ := pr.call_sub hb₁ hb₂ (d := 0xfffffffffffff8ea) (d' := 0x10e)
    l_callS1 callS1_target l_jmp70 (by decide) sa lvb c₁ c₂
  obtain ⟨g₁, g₂, T2, d₁, d₂, ra₁, ra₂, -, -⟩ := pr.jmp_cr l_jmp70 jmp70_target (by decide) cr₁ cr₂ r₁ r₂
  rw [pr.sibRoot_same sa] at d₂
  exact ⟨g₁, g₂, T1.append T2, d₁.at70 ra₁, d₂.at70 ra₂⟩

set_option maxHeartbeats 4000000 in
/-- **One turn of the tree loop** in both runs: label 36 to label 36. -/
theorem Pr.tree_turn (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {P lv w i : Nat} {s : SlotRef} {used0 : Nat}
    {acc₁ acc₂ : List ByteArray} {T step q : Nat} {u₁ u₂ : Cpu} (hP : P ≤ 1)
    (hbig₁ : P = 1 → 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch)
    (hbig₂ : P = 1 → 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch) (sa : Frame.SlotAgree m₁ m₂ a.type i s)
    (c₁ : At36 e₁ m₁ a P lv w i s used0 acc₁ T step q u₁) (c₂ : At36 e₂ m₂ a P lv w i s used0 acc₂ T step q u₂)
    (lvb : LvB lv u₁ u₂) (hs : step < T) (hdp : step < (refL m₁ a i s).depth) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧
      At36 e₁ m₁ a P lv w i s used0
        (acc₁ ++ [sibRoot m₁ a i s (sibLo m₁ a i s T step q) ((refL m₁ a i s).depth - (step + 1))])
        T (step + 1) (qNext m₁ a T step q) v₁ ∧
      At36 e₂ m₂ a P lv w i s used0
        (acc₂ ++ [sibRoot m₁ a i s (sibLo m₁ a i s T step q) ((refL m₁ a i s).depth - (step + 1))])
        T (step + 1) (qNext m₁ a T step q) v₂ ∧ LvB lv v₁ v₂ := by
  have rl := pr.refL_same sa
  have hT := c₁.hT
  have hT₂ := c₂.hT
  have qlt := c₁.qlt
  have q2 : qNext m₁ a T step q < 2 ^ (step + 1) :=
    MerkleWalkBounds.q_step_lt _ _ _ qlt (Nat.mod_lt _ (by decide))
  obtain ⟨v₁, v₂, cv₁, cv₂, mv₁, mv₂, rip₁, rip₂, rax₁, rax₂, T1⟩ := pr.tree_go sa c₁ c₂ hs hdp
  have lv1 : LvB lv v₁ v₂ := lvb.keep (LvK.of_mem mv₁) (LvK.of_mem mv₂)
  obtain ⟨g₁, g₂, T2, cg₁, cg₂, ripg₁, ripg₂, raxg₁, raxg₂, w64₁, w64₂, w72₁, w72₂, w80₁, w80₂, w88₁, w88₂,
    K₁, K₂⟩ := pr.turn_core hb₁ hb₂ hbig₁ hbig₂ sa c₁ c₂ hs hdp cv₁ cv₂ mv₁ mv₂ rip₁ rip₂ rax₁ rax₂
  have lv2 := lv1.keep K₁ K₂
  obtain ⟨x₁, x₂, T3, cx₁, cx₂, mx₁, mx₂, rgx₁, rgx₂, ripx₁, ripx₂⟩ := pr.turn_cond hP cg₁ cg₂ ripg₁ ripg₂
  have lv3 := lv2.keep (LvK.of_mem mx₁) (LvK.of_mem mx₂)
  have T123 := (T1.append T2).append T3
  by_cases qP : P = 0
  · rw [if_pos qP] at ripx₁ ripx₂
    exact ⟨x₁, x₂, T123, ⟨cx₁.cr0 qP _, ripx₁, by rw [mx₁]; exact w80₁, by rw [mx₁]; exact w88₁,
        by rw [mx₁]; exact w64₁, by rw [mx₁]; exact w72₁, hT, by omega, by omega, q2⟩,
      ⟨cx₂.cr0 qP _, ripx₂, by rw [mx₂]; exact w80₂, by rw [mx₂, w88₂, rl], by rw [mx₂]; exact w64₂,
        by rw [mx₂]; exact w72₂, hT₂, by omega, by rw [rl]; omega, q2⟩, lv3⟩
  · have q1 : P = 1 := by omega
    subst q1
    rw [if_neg (by decide)] at ripx₁ ripx₂
    obtain ⟨y₁, y₂, T4, as₁, as₂, y64₁, y64₂, y72₁, y72₂, y80₁, y80₂, y88₁, y88₂, K4₁, K4₂⟩ :=
      pr.sib_args hb₁ hb₂ sa (hbig₁ rfl) (hbig₂ rfl) cx₁ cx₂ ripx₁ ripx₂ hs hdp hT qlt
        (by rw [rgx₁]; exact raxg₁) (by rw [rgx₂]; exact raxg₂)
        (by rw [mx₁]; exact w64₁) (by rw [mx₂]; exact w64₂) (by rw [mx₁]; exact w72₁) (by rw [mx₂]; exact w72₂)
        (by rw [mx₁]; exact w80₁) (by rw [mx₂]; exact w80₂) (by rw [mx₁]; exact w88₁) (by rw [mx₂]; exact w88₂)
    have lv4 := lv3.keep K4₁ K4₂
    obtain ⟨f₁, f₂, T5, cr₁, cr₂, rp₁, rp₂, sm₁, sm₂, lv5⟩ := pr.call_sub hb₁ hb₂ (d := 0xfffffffffffff838)
      (d' := 0xffffffffffffff75) l_callS2 callS2_target l_jmp36 (by decide) sa lv4 as₁ as₂
    obtain ⟨z₁, z₂, T6, d₁, d₂, rz₁, rz₂, mz₁, mz₂⟩ := pr.jmp_cr l_jmp36 jmp36_target (by decide) cr₁ cr₂ rp₁ rp₂
    rw [pr.sibRoot_same sa] at d₂
    have fw₁ := fun k hk => pr.h₁.fw_sub hb₁ (hbig₁ rfl) as₁.kLt sm₁ mz₁ k hk
    have fw₂ := fun k hk => pr.h₂.fw_sub hb₂ (hbig₂ rfl) as₂.kLt (by rw [pr.nodeAt_same]; exact sm₂) mz₂ k hk
    exact ⟨z₁, z₂, (((T123.append T4).append T5).append T6),
      ⟨d₁, rz₁, by rw [fw₁ 80 (by omega)]; exact y80₁, by rw [fw₁ 88 (by omega)]; exact y88₁,
        by rw [fw₁ 64 (by omega)]; exact y64₁, by rw [fw₁ 72 (by omega)]; exact y72₁, hT, by omega, by omega, q2⟩,
      ⟨d₂, rz₂, by rw [fw₂ 80 (by omega)]; exact y80₂, by rw [fw₂ 88 (by omega), y88₂, rl],
        by rw [fw₂ 64 (by omega)]; exact y64₂, by rw [fw₂ 72 (by omega)]; exact y72₂, hT₂, by omega,
        by rw [rl]; omega, q2⟩, lv5.keep (LvK.of_mem mz₁) (LvK.of_mem mz₂)⟩

/-- `treeLoop` in both runs: label 36 to label 38. -/
theorem Pr.tree_loop (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {P lv w i : Nat} {s : SlotRef} {used0 T : Nat} (hP : P ≤ 1)
    (hbig₁ : P = 1 → 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch)
    (hbig₂ : P = 1 → 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch) (sa : Frame.SlotAgree m₁ m₂ a.type i s) :
    ∀ (n : Nat) {acc₁ acc₂ : List ByteArray} {step q : Nat} {u₁ u₂ : Cpu}, T - step = n →
      At36 e₁ m₁ a P lv w i s used0 acc₁ T step q u₁ → At36 e₂ m₂ a P lv w i s used0 acc₂ T step q u₂ →
      LvB lv u₁ u₂ →
      ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧
        At38 e₁ m₁ a P lv w i s (used0 + min T (refL m₁ a i s).depth) (treeRef m₁ a i s T step q acc₁).2
          (treeRef m₁ a i s T step q acc₁).1 T v₁ ∧
        At38 e₂ m₂ a P lv w i s (used0 + min T (refL m₁ a i s).depth) (treeRef m₁ a i s T step q acc₂).2
          (treeRef m₁ a i s T step q acc₂).1 T v₂ ∧ LvB lv v₁ v₂ := by
  intro n
  induction n with
  | zero =>
    intro acc₁ acc₂ step q u₁ u₂ hk c₁ c₂ lvb
    have sT := c₁.sT
    have hn : ¬(step < T ∧ step < (refL m₁ a i s).depth) := by omega
    obtain ⟨v₁, v₂, T1, a₁, a₂, K₁, K₂⟩ := pr.tree_exit sa c₁ c₂ hn
    have e1 : ∀ acc, treeRef m₁ a i s T step q acc = (q, acc) := fun acc => by
      unfold treeRef; rw [treeLoop, if_neg hn]
    have e2 : used0 + min T (refL m₁ a i s).depth = used0 + step := by have := c₁.sD; omega
    rw [e1, e1, e2]
    exact ⟨v₁, v₂, T1, a₁, a₂, lvb.keep K₁ K₂⟩
  | succ n ih =>
    intro acc₁ acc₂ step q u₁ u₂ hk c₁ c₂ lvb
    have sT := c₁.sT
    by_cases hd : step < (refL m₁ a i s).depth
    · have hs : step < T := by omega
      obtain ⟨v₁, v₂, T1, d₁, d₂, lv1⟩ := pr.tree_turn hb₁ hb₂ hP hbig₁ hbig₂ sa c₁ c₂ lvb hs hd
      obtain ⟨w₁, w₂, T2, a₁, a₂, lv2⟩ := ih (by omega) d₁ d₂ lv1
      have e1 : ∀ acc, treeRef m₁ a i s T step q acc = treeRef m₁ a i s T (step + 1) (qNext m₁ a T step q)
          (acc ++ [sibRoot m₁ a i s (sibLo m₁ a i s T step q) ((refL m₁ a i s).depth - (step + 1))]) :=
        fun acc => by unfold treeRef; rw [treeLoop, if_pos ⟨hs, hd⟩]
      rw [e1, e1]
      exact ⟨w₁, w₂, T1.append T2, a₁, a₂, lv2⟩
    · have hn : ¬(step < T ∧ step < (refL m₁ a i s).depth) := fun q' => hd q'.2
      obtain ⟨v₁, v₂, T1, a₁, a₂, K₁, K₂⟩ := pr.tree_exit sa c₁ c₂ hn
      have e1 : ∀ acc, treeRef m₁ a i s T step q acc = (q, acc) := fun acc => by
        unfold treeRef; rw [treeLoop, if_neg hn]
      have e2 : used0 + min T (refL m₁ a i s).depth = used0 + step := by have := c₁.sD; omega
      rw [e1, e1, e2]
      exact ⟨v₁, v₂, T1, a₁, a₂, lvb.keep K₁ K₂⟩

/-- Label 35 to label 38: the whole tree of a level, in both runs. -/
theorem Pr.tree_run (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc₁ acc₂ : List ByteArray} {u₁ u₂ : Cpu} (hP : P ≤ 1)
    (hbig₁ : P = 1 → 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch)
    (hbig₂ : P = 1 → 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch) (sa : Frame.SlotAgree m₁ m₂ a.type i s)
    (c₁ : Cr e₁ m₁ a P lv w i s used acc₁ u₁) (c₂ : Cr e₂ m₂ a P lv w i s used acc₂ u₂) (lvb : LvB lv u₁ u₂)
    (rip₁ : u₁.rip = pcAt e₁.link 443) (rip₂ : u₂.rip = pcAt e₂.link 443) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧
      At38 e₁ m₁ a P lv w i s (used + min (dOf m₁ a - used) (refL m₁ a i s).depth)
        (treeRef m₁ a i s (dOf m₁ a - used) 0 0 acc₁).2 (treeRef m₁ a i s (dOf m₁ a - used) 0 0 acc₁).1
        (dOf m₁ a - used) v₁ ∧
      At38 e₂ m₂ a P lv w i s (used + min (dOf m₁ a - used) (refL m₁ a i s).depth)
        (treeRef m₁ a i s (dOf m₁ a - used) 0 0 acc₂).2 (treeRef m₁ a i s (dOf m₁ a - used) 0 0 acc₂).1
        (dOf m₁ a - used) v₂ ∧ LvB lv v₁ v₂ := by
  obtain ⟨x₁, x₂, T1, a₁, a₂, K₁, K₂⟩ := pr.tree_entry hb₁ hb₂ hbig₁ hbig₂ c₁ c₂ rip₁ rip₂
  rw [pr.dOf_same] at a₂
  obtain ⟨y₁, y₂, T2, b₁, b₂, lv2⟩ := pr.tree_loop hb₁ hb₂ hP hbig₁ hbig₂ sa _ rfl a₁ a₂ (lvb.keep K₁ K₂)
  exact ⟨y₁, y₂, T1.append T2, b₁, b₂, lv2⟩

end

end Ssz.X86_64.ssz_build_proof
