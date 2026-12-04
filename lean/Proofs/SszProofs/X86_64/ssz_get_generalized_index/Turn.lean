import SszProofs.X86_64.ssz_get_generalized_index.Valid

/-! One loop turn of `ssz_get_generalized_index`, from label 1 to label 1 (the next
step), to label 90 (the length step), or to label 99 (a refusal), as `asmStep`
says. -/
namespace Ssz.X86_64.ssz_get_generalized_index
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.GetGeneralizedIndex
open Crypto.ARM64.Imported (DataAccess)

def turnAcc (P S : Nat) (D : Descriptor) (st : GState) (step : Nat) (last : Bool) : List DataAccess :=
  if st.packed then [rd S] else
  if (nodeRec D st.node).kind ≤ kindBoolean then [rd S, rd (D.nodeAddr st.node)] else
  if step = stepLength then [rd S, rd (D.nodeAddr st.node)] ++
    (if isListKind (nodeRec D st.node).kind ∧ last = true then [rd (P + 16), wr (P + 16)] else [])
  else [rd S, rd (D.nodeAddr st.node)] ++ posAcc P D st.node step ++
    (match gindexLeaf D st (nodeRec D st.node) step with
     | .error _ => []
     | .ok _ => tailAcc P (nodeRec D st.node).kind (treeDepth (nodeRec D st.node).chunks))

def turnLen (D : Descriptor) (st : GState) (step : Nat) (last : Bool) : Nat :=
  if st.packed then 7 else
  if (nodeRec D st.node).kind ≤ kindBoolean then 10 else
  if step = stepLength then 10 + lkN (nodeRec D st.node).kind +
    (if isListKind (nodeRec D st.node).kind then 3 + (if last then 5 else 2) else 2)
  else 10 + posLen D st.node step +
    (match gindexLeaf D st (nodeRec D st.node) step with
     | .error _ => 0
     | .ok _ => tailLen (nodeRec D st.node).kind (treeDepth (nodeRec D st.node).chunks))

/-- Where a turn ends. -/
def TurnOut (e : Env) (m : Bytes) (a : Args) (k : Nat) : GOut → Cpu → Prop
  | .next st', t => Head e m a (k + 1) st' t ∧ WalkOk (dOf m a) st'
  | .stop st', t => Com e m a k t ∧ t.rip = pcAt e.link 441 ∧ t.regs.get .r8 = nv st'.index ∧
      t.mem.readSize .q (nv (sp e + 16)) = nv (if st'.over then 1 else 0) ∧ st'.index < 2 ^ 64
  | .fail c, t => Com e m a k t ∧ t.rip = pcAt e.link 500 ∧ t.regs.get .rax = nv c

theorem asm_pos (D : Descriptor) (st : GState) (step : Nat) (last : Bool) (hp : st.packed = false)
    (hb : ¬ (nodeRec D st.node).kind ≤ kindBoolean) (hs : step ≠ stepLength) :
    asmStep D st step last =
      match gindexLeaf D st (nodeRec D st.node) step with
      | .error c => .fail c
      | .ok (leaf, nxt, pk) => .next ⟨nxt, (splice (isListKind (nodeRec D st.node).kind)
          (treeDepth (nodeRec D st.node).chunks) leaf st.index st.over).1, pk,
          (splice (isListKind (nodeRec D st.node).kind) (treeDepth (nodeRec D st.node).chunks) leaf st.index st.over).2⟩ := by
  dsimp only [asmStep]
  generalize nodeRec D st.node = n at hb ⊢
  generalize gindexLeaf D st n step = L
  simp only [hp, Bool.false_eq_true, if_false, hb, hs]
  cases L with
  | error c => rfl
  | ok v =>
    obtain ⟨leaf, nxt, pk⟩ := v
    simp only
    generalize isListKind n.kind = b
    generalize treeDepth n.chunks = d
    cases b <;> by_cases hd : d = 0 <;> simp [splice, hd]

theorem allValid {m : Bytes} {a : Args} (hv : DescriptorValid m a.type) :
    Ssz.Proofs.Reference.MerkleSeq.AllValid (dOf m a) := by
  obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hv
  exact hN

section
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem turn {k : Nat} {st : GState} {s : Cpu} (hd : Head e m a k st s) (hw : WalkOk (dOf m a) st)
    (hk : k < cnt m a) :
    ∃ tr t, Piece e s t tr (turnAcc (sp e) (stepsBase m a + 8 * k) (dOf m a) st (stepAt m a k) (decide (k + 1 = cnt m a)))
      (turnLen (dOf m a) st (stepAt m a k) (decide (k + 1 = cnt m a))) ∧
      TurnOut e m a k (asmStep (dOf m a) st (stepAt m a k) (decide (k + 1 = cnt m a))) t := by
  have hc := u64_lt m (a.path + 16)
  have hcn : cnt m a < 2 ^ 64 := hc
  have hsl : stepAt m a k < 2 ^ 64 := u64_lt _ _
  obtain ⟨tr1, t1, p1, rp1, g1, m1, l1⟩ := seg_head h hd.com hd.rip hk
  have c1 := hd.com.frame l1 (fun g _ => by rw [g1]) m1
  obtain ⟨tr2, t2, p2, rp2, g2, m2, l2⟩ := seg_h2 h c1 rp1 hk st.packed (by rw [g1, hd.r9])
  have c2 := c1.set l2 .r10 _ (by simp [comRegs]) g2 m2
  have o2 : ∀ g, g ≠ .r10 → t2.regs.get g = s.regs.get g := by
    intro g hg; rw [g2, Regs.get_set_ne _ _ _ _ (Ne.symm hg), g1]
  cases hpk : st.packed
  case true =>
    rw [hpk, if_pos rfl] at rp2
    obtain ⟨tr3, t3, p3, c3, rp3, rax3, m3⟩ := seg_err h c2 460 0x12 0x21 (by simp) rp2
    refine ⟨tr1 ++ tr2 ++ tr3, t3, ?_, ?_⟩
    · have := (p1.append p2).append p3
      simpa [turnAcc, turnLen, hpk] using this
    · have : asmStep (dOf m a) st (stepAt m a k) (decide (k + 1 = cnt m a)) = .fail Status.NO_PARTS := by
        dsimp only [asmStep]; rw [hpk]; rfl
      rw [this]; exact ⟨c3, rp3, by rw [rax3]; rfl⟩
  rw [hpk] at rp2
  simp only [Bool.false_eq_true, if_false] at rp2
  obtain ⟨tr3, t3, p3, rp3, g3, m3, l3⟩ := seg_h3 h c2 rp2 st.node hw.1 (by rw [o2 _ (by decide), hd.r14])
  have c3 := c2.set l3 .r11 _ (by simp [comRegs]) g3 m3
  set D := dOf m a with hD
  set n := nodeRec D st.node with hn
  have hkl : n.kind < 2 ^ 64 := u64_lt _ _
  by_cases hb : n.kind ≤ kindBoolean
  · rw [if_pos hb] at rp3
    obtain ⟨tr4, t4, p4, c4, rp4, rax4, m4⟩ := seg_err h c3 460 0x12 0x21 (by simp) rp3
    refine ⟨tr1 ++ tr2 ++ tr3 ++ tr4, t4, ?_, ?_⟩
    · have := ((p1.append p2).append p3).append p4
      have eA : turnAcc (sp e) (stepsBase m a + 8 * k) D st (stepAt m a k) (decide (k + 1 = cnt m a)) =
          [rd (stepsBase m a + 8 * k), rd (D.nodeAddr st.node)] := by
        unfold turnAcc; rw [hpk, ← hn, if_neg (by simp), if_pos hb]
      have eL : turnLen D st (stepAt m a k) (decide (k + 1 = cnt m a)) = 10 := by
        unfold turnLen; rw [hpk, ← hn, if_neg (by simp), if_pos hb]
      rw [eA, eL]; simpa using this
    · have : asmStep D st (stepAt m a k) (decide (k + 1 = cnt m a)) = .fail Status.NO_PARTS := by
        dsimp only [asmStep]; rw [hpk, ← hn, if_neg (by simp), if_pos hb]
      rw [this]; exact ⟨c4, rp4, by rw [rax4]; rfl⟩
  rw [if_neg hb] at rp3
  have r10_3 : t3.regs.get .r10 = nv (stepAt m a k) := by
    rw [g3, Regs.get_set_ne _ _ _ _ (by decide), g2, Regs.get_set_same]
  obtain ⟨tr4, t4, p4, rp4, g4, m4, l4⟩ := seg_h4 h c3 rp3 (stepAt m a k) r10_3 hsl
  have c4 := c3.frame l4 (fun g _ => by rw [g4]) m4
  have r11_4 : t4.regs.get .r11 = nv n.kind := by rw [g4, g3, Regs.get_set_same]
  have o4 : ∀ g, g ≠ .r10 → g ≠ .r11 → t4.regs.get g = s.regs.get g := by
    intro g h10 h11; rw [g4, g3, Regs.get_set_ne _ _ _ _ (Ne.symm h11), o2 g h10]
  have pre : ∀ (A : List DataAccess) (N : Nat) (t : Cpu) (tr : List (Val × Instr)), Piece e t4 t tr A N →
      Piece e s t (tr1 ++ tr2 ++ tr3 ++ tr4 ++ tr) ([rd (stepsBase m a + 8 * k), rd (D.nodeAddr st.node)] ++ A) (10 + N) := by
    intro A N t tr p
    have := (((p1.append p2).append p3).append p4).append p
    simpa [Nat.add_assoc] using this
  by_cases hs : stepAt m a k = stepLength
  · -- the length step
    rw [if_pos hs] at rp4
    have asmL : asmStep D st (stepAt m a k) (decide (k + 1 = cnt m a)) =
        if isListKind n.kind then
          (if !(decide (k + 1 = cnt m a)) then .fail Status.NO_PARTS_MIXIN
          else .stop { st with index := st.index * 2 % 2 ^ 64 + 1, over := st.over || decide (2 ^ 63 ≤ st.index) })
        else .fail Status.NO_MIXIN := by
      dsimp only [asmStep]; rw [hpk, ← hn, if_neg (by simp), if_neg hb, if_pos hs]
    obtain ⟨tr5, t5, p5, g5, m5, l5, rp5⟩ := seg_lkind h c4 rp4 n.kind r11_4 hkl
    have c5 := c4.frame l5 (fun g _ => by rw [g5]) m5
    by_cases hL : isListKind n.kind = true
    · rw [if_pos hL] at rp5
      obtain ⟨tr6, t6, p6, g6, m6, l6, rp6⟩ := seg_lenA h c5 rp5 hk
      have c6 := c5.set l6 .rax _ (by simp [comRegs]) g6 m6
      by_cases hlast : k + 1 = cnt m a
      · rw [if_pos hlast] at rp6
        obtain ⟨tr7, t7, p7, c7, rp7, r87, fl7⟩ := seg_lenB h c6 rp6 st.index st.over hw.2
          (by rw [g6, Regs.get_set_ne _ _ _ _ (by decide), g5, o4 _ (by decide) (by decide), hd.r8])
          (by rw [m6, m5, m4, m3, m2, m1, hd.flag])
        refine ⟨tr1 ++ tr2 ++ tr3 ++ tr4 ++ (tr5 ++ tr6 ++ tr7), t7, ?_, ?_⟩
        · have := pre _ _ _ _ ((p5.append p6).append p7)
          have eA : turnAcc (sp e) (stepsBase m a + 8 * k) D st (stepAt m a k) (decide (k + 1 = cnt m a)) =
              [rd (stepsBase m a + 8 * k), rd (D.nodeAddr st.node)] ++ [rd (sp e + 16), wr (sp e + 16)] := by
            unfold turnAcc; rw [hpk, ← hn, if_neg (by simp), if_neg hb, if_pos hs, if_pos ⟨hL, by simp [hlast]⟩]
          have eL : turnLen D st (stepAt m a k) (decide (k + 1 = cnt m a)) = 10 + (lkN n.kind + 3 + 5) := by
            unfold turnLen; rw [hpk, ← hn, if_neg (by simp), if_neg hb, if_pos hs, if_pos hL]; simp [hlast]; omega
          rw [eA, eL]; simpa [Nat.add_assoc] using this
        · rw [asmL, if_pos hL]
          simp only [hlast, decide_true, Bool.not_true, Bool.false_eq_true, if_false]
          exact ⟨c7, rp7, r87, fl7, by show st.index * 2 % 2 ^ 64 + 1 < 2 ^ 64; omega⟩
      · rw [if_neg hlast] at rp6
        obtain ⟨tr7, t7, p7, c7, rp7, rax7, m7⟩ := seg_err h c6 474 0x14 0x13 (by simp) rp6
        refine ⟨tr1 ++ tr2 ++ tr3 ++ tr4 ++ (tr5 ++ tr6 ++ tr7), t7, ?_, ?_⟩
        · have := pre _ _ _ _ ((p5.append p6).append p7)
          have eA : turnAcc (sp e) (stepsBase m a + 8 * k) D st (stepAt m a k) (decide (k + 1 = cnt m a)) =
              [rd (stepsBase m a + 8 * k), rd (D.nodeAddr st.node)] ++ [] := by
            unfold turnAcc; rw [hpk, ← hn, if_neg (by simp), if_neg hb, if_pos hs, if_neg (by simp [hlast])]
          have eL : turnLen D st (stepAt m a k) (decide (k + 1 = cnt m a)) = 10 + (lkN n.kind + 3 + 2) := by
            unfold turnLen; rw [hpk, ← hn, if_neg (by simp), if_neg hb, if_pos hs, if_pos hL]; simp [hlast]; omega
          rw [eA, eL]; simpa [Nat.add_assoc] using this
        · rw [asmL, if_pos hL]
          simp only [hlast, decide_false, Bool.not_false, if_true]
          exact ⟨c7, rp7, by rw [rax7]; rfl⟩
    · rw [if_neg hL] at rp5
      obtain ⟨tr6, t6, p6, c6, rp6, rax6, m6⟩ := seg_err h c5 467 0x13 0x1a (by simp) rp5
      refine ⟨tr1 ++ tr2 ++ tr3 ++ tr4 ++ (tr5 ++ tr6), t6, ?_, ?_⟩
      · have := pre _ _ _ _ (p5.append p6)
        have eA : turnAcc (sp e) (stepsBase m a + 8 * k) D st (stepAt m a k) (decide (k + 1 = cnt m a)) =
            [rd (stepsBase m a + 8 * k), rd (D.nodeAddr st.node)] ++ [] := by
          unfold turnAcc; rw [hpk, ← hn, if_neg (by simp), if_neg hb, if_pos hs, if_neg (by simp [hL])]
        have eL : turnLen D st (stepAt m a k) (decide (k + 1 = cnt m a)) = 10 + (lkN n.kind + 2) := by
          unfold turnLen; rw [hpk, ← hn, if_neg (by simp), if_neg hb, if_pos hs, if_neg hL]; omega
        rw [eA, eL]; simpa [Nat.add_assoc] using this
      · rw [asmL, if_neg hL]
        exact ⟨c6, rp6, by rw [rax6]; rfl⟩
  · -- a position step
    rw [if_neg hs] at rp4
    obtain ⟨k1, k9, hvl, hct⟩ := node_facts D (allValid h.dvalid) st.node hw.1
    rw [← hn] at k1 k9 hvl hct
    have helem : ¬ isPacked n.kind → n.kind ≠ kindContainer → n.element < D.nodesCount := by
      intro hP h9
      apply hvl
      unfold isPacked at hP; unfold kindBoolean at hb; unfold kindContainer at h9; unfold kindVector kindList
      omega
    obtain ⟨tr5, t5, p5, c5, lo⟩ := seg_position h c4 rp4 st (stepAt m a k) hw.1 hsl hpk hw.2
      (by rw [o4 _ (by decide) (by decide), hd.r14]) (by rw [g4, r10_3]) r11_4
      (by rw [o4 _ (by decide) (by decide), hd.r8]) (by rw [o4 _ (by decide) (by decide), hd.r9, hpk]; rfl)
      (by rw [m4, m3, m2, m1, hd.flag]) hct helem
    have asmP := asm_pos D st (stepAt m a k) (decide (k + 1 = cnt m a)) hpk hb hs
    have eA : turnAcc (sp e) (stepsBase m a + 8 * k) D st (stepAt m a k) (decide (k + 1 = cnt m a)) =
        [rd (stepsBase m a + 8 * k), rd (D.nodeAddr st.node)] ++ (posAcc (sp e) D st.node (stepAt m a k) ++
          (match gindexLeaf D st n (stepAt m a k) with
           | .error _ => []
           | .ok _ => tailAcc (sp e) n.kind (treeDepth n.chunks))) := by
      unfold turnAcc; rw [hpk, ← hn, if_neg (by simp), if_neg hb, if_neg hs, List.append_assoc]
    have eL : turnLen D st (stepAt m a k) (decide (k + 1 = cnt m a)) =
        10 + (posLen D st.node (stepAt m a k) +
          (match gindexLeaf D st n (stepAt m a k) with
           | .error _ => 0
           | .ok _ => tailLen n.kind (treeDepth n.chunks))) := by
      unfold turnLen; rw [hpk, ← hn, if_neg (by simp), if_neg hb, if_neg hs, Nat.add_assoc]
    rw [eA, eL]
    rw [← hD, ← hn] at lo
    revert asmP lo
    generalize gindexLeaf D st n (stepAt m a k) = L
    intro lo asmP
    rw [asmP]
    cases L with
    | error cd =>
      obtain ⟨rp5, rax5⟩ := lo
      refine ⟨tr1 ++ tr2 ++ tr3 ++ tr4 ++ tr5, t5, ?_, c5, rp5, rax5⟩
      have := pre _ _ _ _ p5
      simpa using this
    | ok v =>
      obtain ⟨leaf, nxt, pk⟩ := v
      obtain ⟨rp5, r115, dep5, r85, fl5, rsi5, rdi5, r95, hlf, hnx⟩ := lo
      have hdep : treeDepth n.chunks ≤ 64 := treeDepth_le _ (u64_lt _ _)
      obtain ⟨tr6, t6, p6, hd6⟩ := seg_tailLoop h c5 rp5 n.kind (treeDepth n.chunks) leaf st.index st.over pk nxt
        hkl hdep hlf hw.2 (by omega) r115 dep5 r85 fl5 rsi5 rdi5 r95
      refine ⟨tr1 ++ tr2 ++ tr3 ++ tr4 ++ (tr5 ++ tr6), t6, ?_, ?_⟩
      · have := pre _ _ _ _ (p5.append p6)
        exact this
      · show Head e m a (k + 1) _ t6 ∧ WalkOk (dOf m a) _
        rw [← hD, ← hn]
        refine ⟨hd6, ?_⟩
        constructor
        · exact hnx
        · have sl := splice_lt (isListKind n.kind) (treeDepth n.chunks) leaf st.index st.over hw.2 hlf
          dsimp only
          exact sl

end

end Ssz.X86_64.ssz_get_generalized_index
