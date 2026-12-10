import SszProofs.X86_64.ssz_get_generalized_index.Tail

/-! A position step from offset 201 to label 50 (offset 401) or to a refusal at label 99 (offset 680). -/
namespace Ssz.X86_64.ssz_get_generalized_index
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.GetGeneralizedIndex
open Crypto.ARM64.Imported (DataAccess)

def isPacked (k : Nat) : Prop := k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6

instance (k : Nat) : Decidable (isPacked k) := by unfold isPacked; infer_instance

def posAcc (P : Nat) (D : Descriptor) (i step : Nat) : List DataAccess :=
  let n := nodeRec D i
  let Nd := D.nodeAddr i
  [rd (Nd + 56), wr (P + 8), rd (Nd + 8)] ++
  (if n.kind = kindContainer then
    (if n.length ≤ step then []
     else [rd (Nd + 16), rd (D.fieldAddr (n.element + step)), rd (Nd + 56)] ++
       (if n.chunks = chunksSpine then [rd (D.fieldAddr (n.element + step) + 24)] else []))
   else [rd (Nd + 56)] ++
    (if n.chunks ≠ chunksSpine ∧ n.length ≤ step then []
     else if isPacked n.kind then []
     else [rd (Nd + 16), rd (D.nodeAddr n.element)] ++
       (if (nodeRec D n.element).kind ≤ kindBoolean then [rd (D.nodeAddr n.element + 24)] else [])))

def posLen (D : Descriptor) (i step : Nat) : Nat :=
  let n := nodeRec D i
  depN n.chunks + 4 +
  (if n.kind = kindContainer then 2 + (if n.length ≤ step then 2 else (if n.chunks = chunksSpine then 13 else 10))
   else (if n.chunks = chunksSpine then 2 else 4) +
     (if n.chunks ≠ chunksSpine ∧ n.length ≤ step then 2 else kdN n.kind +
       (if isPacked n.kind then 5 else (if (nodeRec D n.element).kind ≤ kindBoolean then 7 else 6) + 3)))

/-- What label 50 needs, or the refusal at label 99. -/
def LeafOut (e : Env) (m : Bytes) (a : Args) (k : Nat) (st : GState) (step : Nat) (t : Cpu) : Prop :=
  Com e m a k t ∧
  match gindexLeaf (dOf m a) st (nodeRec (dOf m a) st.node) step with
  | .error c => t.rip = pcAt e.link 680 ∧ t.regs.get .rax = nv c
  | .ok (leaf, nxt, pk) => t.rip = pcAt e.link 401 ∧
      t.regs.get .r11 = nv (nodeRec (dOf m a) st.node).kind ∧
      t.mem.readSize .q (nv (sp e + 8)) = nv (treeDepth (nodeRec (dOf m a) st.node).chunks) ∧
      t.regs.get .r8 = nv st.index ∧
      t.mem.readSize .q (nv (sp e + 16)) = nv (if st.over then 1 else 0) ∧
      t.regs.get .rsi = nv leaf ∧ t.regs.get .rdi = nv ((dOf m a).nodeAddr nxt) ∧
      t.regs.get .r9 = nv (if pk then 1 else 0) ∧ leaf < 2 ^ 64 ∧ nxt < (dOf m a).nodesCount ∧
      t.regs.get .r14 = nv ((dOf m a).nodeAddr st.node)

section
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 1000000 in
theorem seg_position {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 201) (st : GState) (step : Nat)
    (hi : st.node < (dOf m a).nodesCount) (hs : step < 2 ^ 64) (hpk : st.packed = false) (hix : st.index < 2 ^ 64)
    (r14 : u.regs.get .r14 = nv ((dOf m a).nodeAddr st.node)) (r10 : u.regs.get .r10 = nv step)
    (r11 : u.regs.get .r11 = nv (nodeRec (dOf m a) st.node).kind) (r8 : u.regs.get .r8 = nv st.index)
    (r9 : u.regs.get .r9 = nv 0)
    (flag : u.mem.readSize .q (nv (sp e + 16)) = nv (if st.over then 1 else 0))
    (hcont : (nodeRec (dOf m a) st.node).kind = kindContainer →
      (nodeRec (dOf m a) st.node).element + (nodeRec (dOf m a) st.node).length ≤ (dOf m a).fieldsCount ∧
      ∀ x, x < (nodeRec (dOf m a) st.node).length →
        (fieldRec (dOf m a) ((nodeRec (dOf m a) st.node).element + x)).node < (dOf m a).nodesCount)
    (helem : ¬ isPacked (nodeRec (dOf m a) st.node).kind → (nodeRec (dOf m a) st.node).kind ≠ kindContainer →
      (nodeRec (dOf m a) st.node).element < (dOf m a).nodesCount) :
    ∃ tr t, Piece e u t tr (posAcc (sp e) (dOf m a) st.node step) (posLen (dOf m a) st.node step) ∧
      LeafOut e m a k st step t := by
  have room := h.room
  set D := dOf m a with hD
  set i := st.node with hi'
  set n := nodeRec D i with hn
  have hkl : n.kind < 2 ^ 64 := u64_lt _ _
  have hll : n.length < 2 ^ 64 := u64_lt _ _
  have hcl : n.chunks < 2 ^ 64 := u64_lt _ _
  obtain ⟨tr1, u1, p1, rcx1, oth1, m1, l1, rp1⟩ := seg_depth h c pc i hi r14
  have c1 := c.frame l1 (fun g hg => by
    simp only [comRegs, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> exact oth1 _ (by decide) (by decide)) m1
  obtain ⟨tr2, u2, p2, c2, g2, m2, rp2⟩ := seg_posC h c1 rp1 i hi (by rw [oth1 _ (by decide) (by decide), r14])
    (treeDepth n.chunks) n.kind rcx1 (by rw [oth1 _ (by decide) (by decide), r11]) hkl
  -- registers and locals kept from here on
  have o2 : ∀ g, g ≠ .rax → g ≠ .rcx → u2.regs.get g = u.regs.get g := by
    intro g ha hc; rw [g2, Regs.get_set_ne _ _ _ _ (Ne.symm ha), oth1 g ha hc]
  have dep2 : u2.mem.readSize .q (nv (sp e + 8)) = nv (treeDepth n.chunks) := by rw [m2, load_store]
  have fl2 : u2.mem.readSize .q (nv (sp e + 16)) = nv (if st.over then 1 else 0) := by
    rw [m2, Ssz.X86_64.ssz_hash_pair.load_through _ _ _ (by simp only [sp]; omega) (by simp only [sp]; omega)
      (by omega), m1, flag]
  have rax2 : u2.regs.get .rax = nv n.length := by rw [g2, Regs.get_set_same]
  have r10_2 : u2.regs.get .r10 = nv step := by rw [o2 _ (by decide) (by decide), r10]
  have pre : ∀ (A : List DataAccess) (N : Nat) (t : Cpu) (tr : List (Val × Instr)), Piece e u2 t tr A N →
      Piece e u t (tr1 ++ tr2 ++ tr) ([rd (D.nodeAddr i + 56), wr (sp e + 8), rd (D.nodeAddr i + 8)] ++ A)
        (depN n.chunks + 4 + N) := by
    intro A N t tr p; simpa using (p1.append p2).append p
  have leafEq : ∀ v, gindexLeaf D st n step = v → gindexLeaf D st n step = v := fun _ x => x
  by_cases h9 : n.kind = kindContainer
  · rw [if_pos h9] at rp2
    obtain ⟨hfc, hfn⟩ := hcont h9
    obtain ⟨tr3, u3, p3, g3, m3, l3, rp3⟩ := seg_contA h c2 rp2 step n.length hs hll r10_2 rax2
    have c3 := c2.frame l3 (fun g _ => by rw [g3]) m3
    by_cases hl : n.length ≤ step
    · rw [if_pos hl] at rp3
      obtain ⟨tr4, u4, p4, c4, rp4, rax4, m4⟩ := seg_err h c3 661 0x15 0xc (by simp) rp3
      refine ⟨tr1 ++ tr2 ++ (tr3 ++ tr4), u4, ?_, c4, ?_⟩
      · have := pre _ _ _ _ (p3.append p4)
        simpa [posAcc, posLen, h9, hl, ← hn] using this
      · rw [gindexLeaf, show nodeRec (dOf m a) st.node = n from hn.symm, if_pos h9, if_pos hl]
        exact ⟨rp4, by rw [rax4]; rfl⟩
    · rw [if_neg hl] at rp3
      obtain ⟨tr4, u4, p4, c4, rdi4, rsi4, oth4, m4, rp4⟩ := seg_contB h c3 rp3 i hi
        (by rw [g3, o2 _ (by decide) (by decide), r14]) step (by rw [g3, r10_2])
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (Nat.lt_of_not_le hl) _) hfc)
      refine ⟨tr1 ++ tr2 ++ (tr3 ++ tr4), u4, ?_, c4, ?_⟩
      · have := pre _ _ _ _ (p3.append p4)
        simpa [posAcc, posLen, h9, hl, ← hn] using this
      · rw [gindexLeaf, show nodeRec (dOf m a) st.node = n from hn.symm, if_pos h9, if_neg hl]
        have o4 : ∀ g, g ≠ .rax → g ≠ .rdi → g ≠ .rsi → g ≠ .rcx → u4.regs.get g = u.regs.get g := by
          intro g ha hd hs' hc; rw [oth4 g ha hd hs', g3, o2 g ha hc]
        rw [← hD, ← hn] at rsi4
        have hfl : (fieldRec D (n.element + step)).flags < 2 ^ 64 := u64_lt _ _
        have rsiL : u4.regs.get .rsi = nv (if n.chunks = chunksSpine then
            (fieldRec D (n.element + step)).flags >>> fieldPositionShift else step) := by
          rw [rsi4]
          by_cases hc : n.chunks = chunksSpine
          · simp only [hc, if_true]; unfold fieldPositionShift; rw [Nat.shiftRight_eq_div_pow]
          · simp only [hc, if_false]
        have hleaf : (if n.chunks = chunksSpine then (fieldRec D (n.element + step)).flags >>> fieldPositionShift
            else step) < 2 ^ 64 := by
          by_cases hc : n.chunks = chunksSpine
          · simp only [hc, if_true]
            unfold fieldPositionShift
            rw [Nat.shiftRight_eq_div_pow]
            have := Nat.div_le_self (fieldRec D (n.element + step)).flags (2 ^ 8)
            omega
          · simp only [hc, if_false]; exact hs
        refine ⟨rp4, by rw [o4 _ (by decide) (by decide) (by decide) (by decide), r11],
          by rw [m4, m3, dep2], by rw [o4 _ (by decide) (by decide) (by decide) (by decide), r8],
          by rw [m4, m3, fl2], rsiL, rdi4, by rw [o4 _ (by decide) (by decide) (by decide) (by decide), r9]; rfl,
          hleaf, hfn step (Nat.lt_of_not_le hl),
          by rw [o4 _ (by decide) (by decide) (by decide) (by decide), r14]⟩
  · rw [if_neg h9] at rp2
    obtain ⟨tr3, u3, p3, g3, m3, l3, rp3⟩ := seg_posD h c2 rp2 i hi (by rw [o2 _ (by decide) (by decide), r14]) step
      n.length hs hll r10_2 rax2
    have c3 := c2.frame l3 (fun g _ => by rw [g3]) m3
    rw [← hD, ← hn] at rp3
    by_cases hl : n.chunks ≠ chunksSpine ∧ n.length ≤ step
    · rw [if_pos hl] at rp3
      obtain ⟨tr4, u4, p4, c4, rp4, rax4, m4⟩ := seg_err h c3 668 0x16 5 (by simp) rp3
      refine ⟨tr1 ++ tr2 ++ (tr3 ++ tr4), u4, ?_, c4, ?_⟩
      · have := pre _ _ _ _ (p3.append p4)
        have eA : posAcc (sp e) D i step = [rd (D.nodeAddr i + 56), wr (sp e + 8), rd (D.nodeAddr i + 8)] ++
            ([rd (D.nodeAddr i + 56)] ++ []) := by
          dsimp only [posAcc]; rw [← hn, if_neg h9, if_pos hl]
        have eL : posLen D i step = depN n.chunks + 4 + ((if n.chunks = chunksSpine then 2 else 4) + 2) := by
          dsimp only [posLen]; rw [← hn, if_neg h9, if_pos hl]
        rw [eA, eL]
        simpa [Nat.add_assoc] using this
      · rw [gindexLeaf, show nodeRec (dOf m a) st.node = n from hn.symm, if_neg h9, if_pos hl]
        exact ⟨rp4, by rw [rax4]; rfl⟩
    rw [if_neg hl] at rp3
    obtain ⟨tr4, u4, p4, g4, m4, l4, rp4⟩ := seg_kind h c3 rp3 n.kind
      (by rw [g3, o2 _ (by decide) (by decide), r11]) hkl
    have c4 := c3.frame l4 (fun g _ => by rw [g4]) m4
    have o4 : ∀ g, g ≠ .rax → g ≠ .rcx → u4.regs.get g = u.regs.get g := by
      intro g ha hc; rw [g4, g3, o2 g ha hc]
    have mm4 : u4.mem = u2.mem := by rw [m4, m3]
    by_cases hb : n.kind = 3 ∨ n.kind = 4
    · rw [if_pos hb] at rp4
      obtain ⟨tr5, u5, p5, c5, rsi5, r95, rdi5, oth5, m5, rp5⟩ := seg_packed h c4 316 5 0x43 (Or.inl ⟨rfl, rfl, rfl⟩)
        rp4 step hs (by rw [o4 _ (by decide) (by decide), r10])
      refine ⟨tr1 ++ tr2 ++ (tr3 ++ tr4 ++ tr5), u5, ?_, c5, ?_⟩
      · have := pre _ _ _ _ ((p3.append p4).append p5)
        have hP : isPacked n.kind := Or.elim hb (fun x => Or.inl x) (fun x => Or.inr (Or.inl x))
        have eA : posAcc (sp e) D i step = [rd (D.nodeAddr i + 56), wr (sp e + 8), rd (D.nodeAddr i + 8)] ++
            ([rd (D.nodeAddr i + 56)] ++ []) := by
          dsimp only [posAcc]; rw [← hn, if_neg h9, if_neg hl, if_pos hP]
        have eL : posLen D i step = depN n.chunks + 4 + ((if n.chunks = chunksSpine then 2 else 4) + (kdN n.kind + 5)) := by
          dsimp only [posLen]; rw [← hn, if_neg h9, if_neg hl, if_pos hP]
        rw [eA, eL]
        simpa [Nat.add_assoc] using this
      · rw [gindexLeaf, show nodeRec (dOf m a) st.node = n from hn.symm, if_neg h9, if_neg hl,
          if_pos (show n.kind = kindByteVector ∨ n.kind = kindByteList from hb)]
        have o5 : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rsi → g ≠ .r9 → g ≠ .rdi → u5.regs.get g = u.regs.get g := by
          intro g ha hc hs' h9' hd; rw [oth5 g hs' h9' hd, o4 g ha hc]
        refine ⟨rp5, by rw [o5 _ (by decide) (by decide) (by decide) (by decide) (by decide), r11],
          by rw [m5, mm4, dep2], by rw [o5 _ (by decide) (by decide) (by decide) (by decide) (by decide), r8],
          by rw [m5, mm4, fl2], by rw [rsi5]; rfl, by rw [rdi5, o4 _ (by decide) (by decide), r14], by rw [r95]; rfl,
          by have := Nat.div_le_self step 32; omega, hi,
          by rw [o5 _ (by decide) (by decide) (by decide) (by decide) (by decide), r14]⟩
    rw [if_neg hb] at rp4
    by_cases hb2 : n.kind = 5 ∨ n.kind = 6
    · rw [if_pos hb2] at rp4
      obtain ⟨tr5, u5, p5, c5, rsi5, r95, rdi5, oth5, m5, rp5⟩ := seg_packed h c4 346 8 0x25 (Or.inr ⟨rfl, rfl, rfl⟩)
        rp4 step hs (by rw [o4 _ (by decide) (by decide), r10])
      have hnb : ¬ (n.kind = kindByteVector ∨ n.kind = kindByteList) := hb
      refine ⟨tr1 ++ tr2 ++ (tr3 ++ tr4 ++ tr5), u5, ?_, c5, ?_⟩
      · have := pre _ _ _ _ ((p3.append p4).append p5)
        have hP : isPacked n.kind := Or.elim hb2 (fun x => Or.inr (Or.inr (Or.inl x))) (fun x => Or.inr (Or.inr (Or.inr x)))
        have eA : posAcc (sp e) D i step = [rd (D.nodeAddr i + 56), wr (sp e + 8), rd (D.nodeAddr i + 8)] ++
            ([rd (D.nodeAddr i + 56)] ++ []) := by
          dsimp only [posAcc]; rw [← hn, if_neg h9, if_neg hl, if_pos hP]
        have eL : posLen D i step = depN n.chunks + 4 + ((if n.chunks = chunksSpine then 2 else 4) + (kdN n.kind + 5)) := by
          dsimp only [posLen]; rw [← hn, if_neg h9, if_neg hl, if_pos hP]
        rw [eA, eL]
        simpa [Nat.add_assoc] using this
      · rw [gindexLeaf, show nodeRec (dOf m a) st.node = n from hn.symm, if_neg h9, if_neg hl, if_neg hnb,
          if_pos (show n.kind = kindBitVector ∨ n.kind = kindBitList from hb2)]
        have o5 : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rsi → g ≠ .r9 → g ≠ .rdi → u5.regs.get g = u.regs.get g := by
          intro g ha hc hs' h9' hd; rw [oth5 g hs' h9' hd, o4 g ha hc]
        refine ⟨rp5, by rw [o5 _ (by decide) (by decide) (by decide) (by decide) (by decide), r11],
          by rw [m5, mm4, dep2], by rw [o5 _ (by decide) (by decide) (by decide) (by decide) (by decide), r8],
          by rw [m5, mm4, fl2], by rw [rsi5]; rfl, by rw [rdi5, o4 _ (by decide) (by decide), r14], by rw [r95]; rfl,
          by have := Nat.div_le_self step 256; omega, hi,
          by rw [o5 _ (by decide) (by decide) (by decide) (by decide) (by decide), r14]⟩
    rw [if_neg hb2] at rp4
    have hP : ¬ isPacked n.kind := by unfold isPacked; omega
    have hel := helem hP h9
    obtain ⟨tr5, u5, p5, c5, rdi5, rax5, oth5, m5, rp5⟩ := seg_elemA h c4 rp4 i hi
      (by rw [o4 _ (by decide) (by decide), r14]) hel
    have hz : eSize D n.element < 2 ^ 64 := by
      unfold eSize; split
      · exact u64_lt _ _
      · decide
    obtain ⟨tr6, u6, p6, c6, rsi6, oth6, m6, rp6⟩ := seg_elemC h c5 rp5 step (eSize D n.element) hs hz
      (by rw [oth5 _ (by decide) (by decide), o4 _ (by decide) (by decide), r10]) rax5
    have hnb : ¬ (n.kind = kindByteVector ∨ n.kind = kindByteList) := hb
    have hnb2 : ¬ (n.kind = kindBitVector ∨ n.kind = kindBitList) := hb2
    refine ⟨tr1 ++ tr2 ++ (tr3 ++ tr4 ++ (tr5 ++ tr6)), u6, ?_, c6, ?_⟩
    · have := pre _ _ _ _ ((p3.append p4).append (p5.append p6))
      have hk3 : n.kind ≠ 3 := fun x => hb (Or.inl x)
      have hk4 : n.kind ≠ 4 := fun x => hb (Or.inr x)
      have hk5 : n.kind ≠ 5 := fun x => hb2 (Or.inl x)
      have hk6 : n.kind ≠ 6 := fun x => hb2 (Or.inr x)
      have eA : posAcc (sp e) D i step = [rd (D.nodeAddr i + 56), wr (sp e + 8), rd (D.nodeAddr i + 8)] ++
          ([rd (D.nodeAddr i + 56)] ++ ([rd (D.nodeAddr i + 16), rd (D.nodeAddr n.element)] ++
            (if (nodeRec D n.element).kind ≤ kindBoolean then [rd (D.nodeAddr n.element + 24)] else []))) := by
        dsimp only [posAcc]; rw [← hn, if_neg h9, if_neg hl, if_neg hP]
      have eL : posLen D i step = depN n.chunks + 4 + ((if n.chunks = chunksSpine then 2 else 4) + (kdN n.kind +
          ((if (nodeRec D n.element).kind ≤ kindBoolean then 7 else 6) + 3))) := by
        dsimp only [posLen]; rw [← hn, if_neg h9, if_neg hl, if_neg hP]
      rw [eA, eL]
      simpa [Nat.add_assoc] using this
    · rw [gindexLeaf, show nodeRec (dOf m a) st.node = n from hn.symm, if_neg h9, if_neg hl, if_neg hnb, if_neg hnb2]
      have o6 : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rsi → g ≠ .rdx → g ≠ .rdi → u6.regs.get g = u.regs.get g := by
        intro g ha hc hs' hdx hd; rw [oth6 g ha hdx hs', oth5 g ha hd, o4 g ha hc]
      refine ⟨rp6, by rw [o6 _ (by decide) (by decide) (by decide) (by decide) (by decide), r11],
        by rw [m6, m5, mm4, dep2], by rw [o6 _ (by decide) (by decide) (by decide) (by decide) (by decide), r8],
        by rw [m6, m5, mm4, fl2], by rw [rsi6]; rfl, by rw [oth6 _ (by decide) (by decide) (by decide), rdi5],
        by rw [o6 _ (by decide) (by decide) (by decide) (by decide) (by decide), r9]; rfl,
        Nat.mod_lt _ (by decide), hel,
        by rw [o6 _ (by decide) (by decide) (by decide) (by decide) (by decide), r14]⟩

end

end Ssz.X86_64.ssz_get_generalized_index
