import SszProofs.X86_64.ssz_get_generalized_index.Init

/-! From label 50 (offset 401) to label 1: the list shift, the depth splice and the next step,
composed. -/
namespace Ssz.X86_64.ssz_get_generalized_index
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.GetGeneralizedIndex
open Crypto.ARM64.Imported (DataAccess)

def tailAcc0 (P kind depth : Nat) : List DataAccess :=
  (if isListKind kind then [rd (P + 16), wr (P + 16)] else []) ++ [rd (P + 8)] ++
    (if depth = 0 then [] else [rd (P + 16), wr (P + 16)])

def tailLen0 (kind depth : Nat) : Nat :=
  lsN kind + (if isListKind kind then 4 else 0) + 3 + (if depth = 0 then 0 else 11) + 3

/-- The accesses of the tail of a position step from label 50: the progressive test, then the
spine step or the list shift and the depth splice. -/
def tailAcc (P Nd : Nat) (n : TypeNode) (st : GState) (leaf : Nat) : List DataAccess :=
  [rd (Nd + 56)] ++ (if n.chunks = chunksSpine then spineAcc P st.index st.over leaf
    else tailAcc0 P n.kind (treeDepth n.chunks))

/-- The instructions of the tail of a position step from label 50, up to label 1. -/
def tailLen (n : TypeNode) (st : GState) (leaf : Nat) : Nat :=
  2 + (if n.chunks = chunksSpine then spineLen st.index st.over leaf + 3 else tailLen0 n.kind (treeDepth n.chunks))

theorem afterLeaf_spine (st : GState) (n : TypeNode) (leaf nxt : Nat) (pk : Bool) (hsp : n.chunks = chunksSpine) :
    afterLeaf st n leaf nxt pk = ⟨nxt, (spineRes st.index st.over leaf).1, pk, (spineRes st.index st.over leaf).2⟩ := by
  unfold afterLeaf
  rw [if_pos hsp, spineTurn_eq]

theorem afterLeaf_other (st : GState) (n : TypeNode) (leaf nxt : Nat) (pk : Bool) (hsp : ¬ n.chunks = chunksSpine) :
    afterLeaf st n leaf nxt pk = ⟨nxt, (splice (isListKind n.kind) (treeDepth n.chunks) leaf st.index st.over).1, pk,
      (splice (isListKind n.kind) (treeDepth n.chunks) leaf st.index st.over).2⟩ := by
  unfold afterLeaf
  rw [if_neg hsp]

theorem afterLeaf_ok (D : Descriptor) (st : GState) (n : TypeNode) (leaf nxt : Nat) (pk : Bool)
    (hn : nxt < D.nodesCount) (hw : WalkOk D st) (hl : leaf < 2 ^ 64) (hcl : n.chunks < 2 ^ 64) :
    WalkOk D (afterLeaf st n leaf nxt pk) := by
  by_cases hsp : n.chunks = chunksSpine
  · rw [afterLeaf_spine st n leaf nxt pk hsp]
    exact ⟨hn, spineRes_lt _ _ _ hw.2.1 hl hw.2.2, spineRes_pos _ _ _ hw.2.1 hl hw.2.2⟩
  · rw [afterLeaf_other st n leaf nxt pk hsp]
    exact ⟨hn, splice_lt _ _ _ _ _ hw.2.1 hl, splice_pos _ _ _ _ _ hw.2.1 (treeDepth_le _ hcl) hw.2.2⟩

theorem t50_listed : listed gi 401 [cmpCh, jc .e 0x5b 2] = true := by decide +kernel

section
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem seg_tailLoop {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 408) (kind depth leaf idx : Nat)
    (o packed : Bool) (nxt : Nat) (hk : kind < 2 ^ 64) (hd : depth ≤ 64) (hl : leaf < 2 ^ 64) (hi : idx < 2 ^ 64)
    (hk1 : k + 1 < 2 ^ 64)
    (r11 : u.regs.get .r11 = nv kind) (dep : u.mem.readSize .q (nv (sp e + 8)) = nv depth)
    (r8 : u.regs.get .r8 = nv idx) (flag : u.mem.readSize .q (nv (sp e + 16)) = nv (if o then 1 else 0))
    (rsi : u.regs.get .rsi = nv leaf) (rdi : u.regs.get .rdi = nv ((dOf m a).nodeAddr nxt))
    (r9 : u.regs.get .r9 = nv (if packed then 1 else 0)) :
    ∃ tr t, Piece e u t tr (tailAcc0 (sp e) kind depth) (tailLen0 kind depth) ∧
      Head e m a (k + 1) ⟨nxt, (splice (isListKind kind) depth leaf idx o).1, packed,
        (splice (isListKind kind) depth leaf idx o).2⟩ t := by
  have room := h.room
  obtain ⟨tr1, u1, p1, g1, m1, l1, rp1⟩ := seg_lst h c pc kind r11 hk
  have c1 := c.frame l1 (fun g _ => by rw [g1]) m1
  -- the list shift
  obtain ⟨tr2, u2, i1, o1, p2, c2, rp2, r82, oth2, fl2, dep2, hi1, hp1⟩ : ∃ tr2 u2 i1 o1,
      Piece e u1 u2 tr2 (if isListKind kind then [rd (sp e + 16), wr (sp e + 16)] else [])
        (if isListKind kind then 4 else 0) ∧ Com e m a k u2 ∧ u2.rip = pcAt e.link 441 ∧ u2.regs.get .r8 = nv i1 ∧
      (∀ g, g ≠ .rax → g ≠ .r8 → u2.regs.get g = u.regs.get g) ∧
      u2.mem.readSize .q (nv (sp e + 16)) = nv (if o1 then 1 else 0) ∧
      u2.mem.readSize .q (nv (sp e + 8)) = nv depth ∧ i1 < 2 ^ 64 ∧
      splice1 (isListKind kind) idx o = (i1, o1) := by
    by_cases hL : isListKind kind = true
    · rw [if_pos hL] at rp1
      obtain ⟨tr2, u2, p2, c2, rp2, r82, oth, mm⟩ := seg_lstD h c1 rp1 idx o hi (by rw [g1, r8])
        (by rw [m1, flag])
      refine ⟨tr2, u2, idx * 2 % 2 ^ 64, o || decide (2 ^ 63 ≤ idx), by simpa [hL] using p2, c2, rp2, r82, fun g ha h8 => by rw [oth g ha h8, g1], ?_, ?_,
        Nat.mod_lt _ (by decide), by simp [hL, splice1]⟩
      · rw [mm, load_store]
      · rw [mm, Ssz.X86_64.ssz_hash_pair.load_through _ _ _ (by simp only [sp]; omega) (by simp only [sp]; omega)
          (by omega), m1, dep]
    · rw [if_neg hL] at rp1
      exact ⟨[], u1, idx, o, by simpa [hL] using Piece.nil e u1, c1, rp1, by rw [g1, r8],
        fun g _ _ => by rw [g1], by rw [m1, flag], by rw [m1, dep], hi, by simp [hL, splice1]⟩
  have sp_eq : splice (isListKind kind) depth leaf idx o =
      if depth = 0 then (i1, o1)
      else ((i1 <<< (depth % 64)) % 2 ^ 64 ||| leaf, o1 || decide (i1 >>> (64 - depth) ≠ 0)) := by
    unfold splice; rw [hp1]
  obtain ⟨tr3, u3, p3, g3, m3, l3, rp3⟩ := seg_depA h c2 rp2 depth (by omega) dep2
  have c3 := c2.set l3 .r11 _ (by simp [comRegs]) g3 m3
  -- the depth splice
  obtain ⟨tr4, u4, p4, c4, rp4, r84, oth4, fl4⟩ : ∃ tr4 u4,
      Piece e u3 u4 tr4 (if depth = 0 then [] else [rd (sp e + 16), wr (sp e + 16)]) (if depth = 0 then 0 else 11) ∧
      Com e m a k u4 ∧ u4.rip = pcAt e.link 488 ∧
      u4.regs.get .r8 = nv (splice (isListKind kind) depth leaf idx o).1 ∧
      (∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .r8 → g ≠ .r11 → u4.regs.get g = u.regs.get g) ∧
      u4.mem.readSize .q (nv (sp e + 16)) = nv (if (splice (isListKind kind) depth leaf idx o).2 then 1 else 0) := by
    have o3 : ∀ g, g ≠ .rax → g ≠ .r8 → g ≠ .r11 → u3.regs.get g = u.regs.get g := by
      intro g ha h8 h11; rw [g3, Regs.get_set_ne _ _ _ _ (Ne.symm h11), oth2 g ha h8]
    by_cases hz : depth = 0
    · rw [if_pos hz] at rp3
      refine ⟨[], u3, by simpa [hz] using Piece.nil e u3, c3, rp3, ?_, fun g ha _ h8 h11 => o3 g ha h8 h11, ?_⟩
      · rw [sp_eq, if_pos hz, g3, Regs.get_set_ne _ _ _ _ (by decide), r82]
      · rw [sp_eq, if_pos hz, m3, fl2]
    · rw [if_neg hz] at rp3
      obtain ⟨tr4, u4, p4, c4, rp4, r84, oth, mm⟩ := seg_depB h c3 rp3 depth i1 leaf o1 (by omega) hd hi1 hl
        (by rw [g3, Regs.get_set_same]) (by rw [g3, Regs.get_set_ne _ _ _ _ (by decide), r82])
        (by rw [o3 _ (by decide) (by decide) (by decide), rsi]) (by rw [m3, fl2])
      refine ⟨tr4, u4, by simpa [hz] using p4, c4, rp4, by rw [r84, sp_eq, if_neg hz], ?_, ?_⟩
      · intro g ha hc h8 h11; rw [oth g ha hc h8, o3 g ha h8 h11]
      · rw [mm, load_store, sp_eq, if_neg hz]
  obtain ⟨tr5, t5, p5, c5, rp5, r145, oth5, m5⟩ := seg_nxt h c4 rp4 hk1
  refine ⟨tr1 ++ tr2 ++ tr3 ++ tr4 ++ tr5, t5, ?_, ⟨c5, rp5, ?_, ?_, ?_, ?_⟩⟩
  · have := (((p1.append p2).append p3).append p4).append p5
    simp only [tailAcc0, tailLen0]
    convert this using 1
    · simp
  · rw [r145, oth4 _ (by decide) (by decide) (by decide) (by decide), rdi]
  · rw [oth5 _ (by decide) (by decide), r84]
  · rw [oth5 _ (by decide) (by decide), oth4 _ (by decide) (by decide) (by decide) (by decide), r9]
  · rw [m5, fl4]

/-- Label 50 (offset 401): a progressive node places the leaf on its spine, any other node shifts the
index; then the next type and the next step, back to label 1. -/
theorem seg_tail50 {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 401) (st : GState)
    (leaf nxt : Nat) (packed : Bool) (hnode : st.node < (dOf m a).nodesCount) (hk1 : k + 1 < 2 ^ 64)
    (hl : leaf < 2 ^ 64) (hi : st.index < 2 ^ 64) (hpos : st.over = false → 1 ≤ st.index)
    (r14 : u.regs.get .r14 = nv ((dOf m a).nodeAddr st.node))
    (r11 : u.regs.get .r11 = nv (nodeRec (dOf m a) st.node).kind)
    (dep : u.mem.readSize .q (nv (sp e + 8)) = nv (treeDepth (nodeRec (dOf m a) st.node).chunks))
    (r8 : u.regs.get .r8 = nv st.index)
    (flag : u.mem.readSize .q (nv (sp e + 16)) = nv (if st.over then 1 else 0))
    (rsi : u.regs.get .rsi = nv leaf) (rdi : u.regs.get .rdi = nv ((dOf m a).nodeAddr nxt))
    (r9 : u.regs.get .r9 = nv (if packed then 1 else 0)) :
    ∃ tr t, Piece e u t tr (tailAcc (sp e) ((dOf m a).nodeAddr st.node) (nodeRec (dOf m a) st.node) st leaf)
      (tailLen (nodeRec (dOf m a) st.node) st leaf) ∧
      Head e m a (k + 1) (afterLeaf st (nodeRec (dOf m a) st.node) leaf nxt packed) t := by
  have room := h.room
  have v := h.adm.valid
  set n := nodeRec (dOf m a) st.node with hn
  have hcl : n.chunks < 2 ^ 64 := u64_lt _ _
  have hkl : n.kind < 2 ^ 64 := u64_lt _ _
  have rdc : u.mem.readSize .q (u.regs.get .r14 + 0x38) = nv n.chunks := by
    rw [r14, ofNat_add_lit]
    have := h.node_u64 c.keep st.node hnode 56 (by omega)
    rw [← nodeAddr_eq] at this
    exact this
  obtain ⟨tr1, t1, p1, g1, m1, l1, r1⟩ := flag_jump' e room.1 v 401 cmpCh .e 0x5b 2 t50_listed 499 (by decide)
    (by decide +kernel) u pc c.live (c.text h) c.rsp rfl rfl _ _ (cmpMI_step u c.live .r14 0x38 0xffffffffffffffff 5)
  rw [cmpCh, acc_cmpMI, r14, ofNat_add_lit] at p1
  rw [e_sub, rdc, nv_eq_spine n.chunks hcl] at r1
  have c1 := c.frame (t := t1) l1 (fun g _ => by rw [g1]) m1
  by_cases hsp : n.chunks = chunksSpine
  · simp only [hsp, decide_true, if_true] at r1
    obtain ⟨tr2, t2, p2, c2, rp2, r82, oth2, fl2⟩ := seg_spine h c1 r1 st.index leaf st.over hi hpos hl
      (by rw [g1, r8]) (by rw [g1, rsi]) (by rw [m1, flag])
    obtain ⟨tr3, t3, p3, c3, rp3, r143, oth3, m3⟩ := seg_nxt h c2 rp2 hk1
    have rdi2 : t2.regs.get .rdi = nv ((dOf m a).nodeAddr nxt) := by
      rw [oth2 _ (by decide) (by decide) (by decide) (by decide) (by decide), g1, rdi]
    have r92 : t2.regs.get .r9 = nv (if packed then 1 else 0) := by
      rw [oth2 _ (by decide) (by decide) (by decide) (by decide) (by decide), g1, r9]
    rw [afterLeaf_spine st n leaf nxt packed hsp]
    refine ⟨tr1 ++ tr2 ++ tr3, t3, ?_, ⟨c3, rp3, ?_, ?_, ?_, ?_⟩⟩
    · have hP := (p1.append p2).append p3
      have hl2 : 2 + spineLen st.index st.over leaf + 3 = tailLen n st leaf := by
        simp only [tailLen, hsp, if_true]; omega
      rw [hl2] at hP
      simpa [tailAcc, hsp, rd] using hP
    · rw [r143, rdi2]
    · rw [oth3 _ (by decide) (by decide), r82]
    · rw [oth3 _ (by decide) (by decide), r92]
    · rw [m3, fl2]
  · have hsp' : ¬ n.chunks = chunksSpine := hsp
    simp only [hsp', decide_false, Bool.false_eq_true, if_false] at r1
    have hdep : treeDepth n.chunks ≤ 64 := treeDepth_le _ hcl
    obtain ⟨tr2, t2, p2, hd2⟩ := seg_tailLoop h c1 r1 n.kind (treeDepth n.chunks) leaf st.index st.over packed nxt hkl
      hdep hl hi hk1 (by rw [g1, r11]) (by rw [m1, dep]) (by rw [g1, r8]) (by rw [m1, flag]) (by rw [g1, rsi])
      (by rw [g1, rdi]) (by rw [g1, r9])
    rw [afterLeaf_other st n leaf nxt packed hsp']
    refine ⟨tr1 ++ tr2, t2, ?_, hd2⟩
    have hP := p1.append p2
    have hl2 : 2 + tailLen0 n.kind (treeDepth n.chunks) = tailLen n st leaf := by
      simp only [tailLen, hsp', Bool.false_eq_true, if_false]
    rw [hl2] at hP
    simpa [tailAcc, hsp', rd] using hP

end

end Ssz.X86_64.ssz_get_generalized_index
