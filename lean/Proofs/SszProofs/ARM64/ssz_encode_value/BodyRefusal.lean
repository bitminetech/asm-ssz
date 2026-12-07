import SszProofs.ARM64.ssz_encode_value.Equal
import SszProofs.ARM64.ssz_encode_value.ContRefusal
import SszProofs.ARM64.ssz_encode_value.VarRefusal

/-! A refused call reaches the first failing offset or child, rolls back its
cursor, and returns RANGE. The entry dispatch uses the native segment proofs. -/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (pev aev)
open Ssz.Layout (u64At TypeNode kindContainer kindVector kindByteList kindBitList formPlace partCount partOffset)
open Ssz.Reference (nodeRec)
open Ssz.Proofs.Reference.CallSite.EncodeChild (PartAt encBody partBody)

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem elems_refused (he : entry m a) (A : Adm e m a) (ih : IHyp m a) (refuses : ¬Accepted m a)
    {E c v : Nat} {u : State} {evs : List Event}
    (h : At e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 4320)
    (x25 : u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((D m a).nodeAddr E))
    (x26 : u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 c)
    (x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 v)
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems E c v)
    (hc64 : c < 2 ^ 64) (hm : u.mem = M1 e m a) (hlen : evs.length ≤ 40) :
    ∃ f L, Refused e m a f L := by
  have hE := elem_lt he hb
  obtain ⟨okS, vS, fS⟩ := efld he A hE 24 (by omega)
  obtain ⟨okK, _, _⟩ := efld he A hE 0 (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl] at okK
  have l := low0' he A
  have vS' : (T0 e).mem.read64 (BitVec.ofNat 64 ((D m a).nodeAddr E) + 24#64) =
      BitVec.ofNat 64 (nodeRec (D m a) E).sszSize := by rw [vS]; rfl
  obtain ⟨z, _⟩ := label60 (ret := ret e) h.ctx pc rfl rfl x25 okS okK
  have hs : (nodeRec (D m a) E).sszSize = 0 := by
    by_contra wrong
    exact refuses (accepted_fixed_elems he hb wrong)
  obtain ⟨u1, s1, c1, pc1, m1, r1⟩ := z (by rw [vS', hs])
  have g1 : GoodE e m a [aev e.base 4320 (T0 e).sp false (BitVec.ofNat 64 ((D m a).nodeAddr E) + 24#64),
      pev e.base 4324 (T0 e).sp] := by
    apply good_of_own
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨ok_rd l fS, ok_pev l⟩
  have h1 := h.ext s1 c1 g1 (fun j hj => r1 j (by rcases hj with rfl | rfl | rfl <;> decide))
  exact var_refused he A ih refuses h1 pc1 (by rw [r1 _ (by decide), x25]) (by rw [r1 _ (by decide), x26])
    (by rw [r1 _ (by decide), x27]) hb hs hc64 (by rw [m1, hm]) (by simp; omega)

theorem part_refused (he : entry m a) (A : Adm e m a) (ih : IHyp m a) (refuses : ¬Accepted m a)
    {r b : Nat} {u : State} {evs : List Event} (h : At e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 3824)
    (x22 : u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 r) (x23 : u.readReg64 (.gpr 23#5) = BitVec.ofNat 64 b)
    (x24 : u.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nd m a).kind)
    (hrb : PartAt (slotRef m a) (nd m a) r b) (hm : u.mem = M1 e m a) (hlen : evs.length ≤ 15) :
    ∃ f L, Refused e m a f L := by
  obtain ⟨rf, rr⟩ := partRef_rdv he hrb
  have p0 : BitVec.ofNat 64 r + 0#64 = BitVec.ofNat 64 r := BitVec.add_zero _
  have p8 : BitVec.ofNat 64 r + 8#64 = BitVec.ofNat 64 (r + 8) := ofNat_add _ _
  obtain ⟨okO, vO, fO⟩ := rd3 he A (x := r) (by omega) fun q hq => rr q (by unfold Ssz.Layout.Within at hq ⊢; omega)
  obtain ⟨okC, vC, fC⟩ := rd3 he A (x := r + 8) (by omega) fun q hq => rr q (by unfold Ssz.Layout.Within at hq ⊢; omega)
  rw [← p0] at okO vO fO; rw [← p8] at okC vC fC
  obtain ⟨u1, s1, c1, m1, x27, x26, r1, pc1⟩ := label30 (ret := ret e) h.ctx pc rfl rfl rfl x22 okO okC
  rw [vO, x23, ofNat_add] at x27
  rw [vC] at x26
  have n_lt_k := (nd_lt he).1
  have l := low0' he A
  have g1 : GoodE e m a [aev e.base 3824 (T0 e).sp false (BitVec.ofNat 64 r + 0#64), pev e.base 3828 (T0 e).sp,
      aev e.base 3832 (T0 e).sp false (BitVec.ofNat 64 r + 8#64), pev e.base 3836 (T0 e).sp, pev e.base 3840 (T0 e).sp] := by
    apply good_of_own
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨ok_rd l fO, ok_pev l, ok_rd l fC, ok_pev l, ok_pev l⟩
  have h1 := h.ext s1 c1 g1 (fun j hj => r1 j (by rcases hj with rfl | rfl | rfl <;> decide)
    (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide))
  have k1 : u1.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nd m a).kind := by rw [r1 _ (by decide) (by decide) (by decide), x24]
  have hB := body_part (m := m) hrb
  by_cases hc : (nd m a).kind = kindContainer
  · rw [if_pos (by rw [x24, hc]; rfl)] at pc1
    obtain ⟨u2, s2, c2, pc2, mm2, x22', r2⟩ := at204 (ret := ret e) c1 pc1 rfl
    have g2 : GoodE e m a [pev e.base 3844 (T0 e).sp, pev e.base 3848 (T0 e).sp] := by
      apply good_of_own
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨ok_pev l, ok_pev l⟩
    have h2 := h1.ext s2 c2 g2 (fun j hj => r2 j (by rcases hj with rfl | rfl | rfl <;> decide))
    refine cont_refused he A ih refuses h2 pc2 (by rw [x22', x27]) ?_ (by rw [mm2, m1, hm]) (by simp; omega)
    rw [hB]; unfold partBody; rw [if_pos hc]; rfl
  have n9 : u.readReg64 (.gpr 24#5) ≠ 9#64 := by rw [x24]; exact lt64 _ n_lt_k 9 hc (by decide)
  rw [if_neg n9] at pc1
  obtain ⟨u2, s2, c2, t2⟩ := at212 (ret := ret e) c1 pc1
  have g2 : GoodE e m a [pev e.base 3852 (T0 e).sp, pev e.base 3856 (T0 e).sp] := by
    apply good_of_own
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨ok_pev l, ok_pev l⟩
  have h2 := h1.ext s2 c2 g2 (fun j _ => t2.regs j)
  have cnt_lt : partCount m r < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  by_cases h4 : (nd m a).kind = kindByteList
  · apply False.elim (refuses (accepted_leaf he ?_))
    rw [hB]
    unfold partBody
    rw [if_neg hc, if_pos h4]
  · have pc2 : u2.pc = e.base + BitVec.ofNat 64 3912 := by
      have := t2.pc; rwa [if_neg (by rw [k1]; exact lt64 _ n_lt_k 4 h4 (by decide))] at this
    obtain ⟨u3, s3, c3, t3⟩ := at272 (ret := ret e) c2 pc2
    have g3 : GoodE e m a [pev e.base 3912 (T0 e).sp, pev e.base 3916 (T0 e).sp] := by
      apply good_of_own
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨ok_pev l, ok_pev l⟩
    have h3 := h2.ext s3 c3 g3 (fun j _ => t3.regs j)
    have k2 : u2.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nd m a).kind := by rw [t2.regs, k1]
    have x27' : u3.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (b + partOffset m r) := by rw [t3.regs, t2.regs, x27]; rfl
    have x26' : u3.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (partCount m r) := by rw [t3.regs, t2.regs, x26]; rfl
    by_cases h6 : (nd m a).kind = kindBitList
    · apply False.elim (refuses (accepted_leaf he ?_))
      rw [hB]
      unfold partBody
      rw [if_neg hc, if_neg h4, if_pos h6]
    · have pc3 : u3.pc = e.base + BitVec.ofNat 64 4040 := by
        have := t3.pc; rwa [if_neg (by rw [k2]; exact lt64 _ n_lt_k 6 h6 (by decide))] at this
      obtain ⟨okE, vE, fE⟩ := nfld he A 16 (by omega)
      obtain ⟨okD, vD, fD⟩ := nodes_T0 he A
      have r3 : ∀ j : BitVec 5, j ≠ 11#5 → j ≠ 26#5 → j ≠ 27#5 → u3.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
        fun j a1 a2 a3 => by rw [t3.regs, t2.regs, r1 j a1 a2 a3]
      obtain ⟨u4, s4, c4, pc4, mm4, x25, r4⟩ := label33 (ret := ret e) c3 pc3 rfl rfl rfl rfl
        (by rw [r3 _ (by decide) (by decide) (by decide), h.x20])
        (by rw [r3 _ (by decide) (by decide) (by decide), h.x19]) okE okD
      have g4 : GoodE e m a [aev e.base 4040 (T0 e).sp false (BitVec.ofNat 64 a.node + 16#64),
          aev e.base 4044 (T0 e).sp false (Xc a + 0#64), pev e.base 4048 (T0 e).sp, pev e.base 4052 (T0 e).sp,
          pev e.base 4056 (T0 e).sp] := by
        apply good_of_own
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        exact ⟨ok_rd l fE, ok_rd l fD, ok_pev l, ok_pev l, ok_pev l⟩
      have h4' := h3.ext s4 c4 g4 (fun j hj => r4 j (by rcases hj with rfl | rfl | rfl <;> decide)
        (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
        (by rcases hj with rfl | rfl | rfl <;> decide))
      have el : u64At m (a.node + 16) = (nd m a).element := by
        rw [show nd m a = Ssz.Layout.nodeAt m a.node from (node_of he).2.2]; rfl
      rw [vD, vE, el, naddr] at x25
      refine elems_refused he A ih refuses h4' pc4 x25
        (by rw [r4 _ (by decide) (by decide) (by decide) (by decide), x26'])
        (by rw [r4 _ (by decide) (by decide) (by decide) (by decide), x27']) ?_ cnt_lt
        (by rw [mm4, t3.mem, t2.mem, m1, hm]) (by simp; omega)
      rw [hB]; unfold partBody; rw [if_neg hc, if_neg h4, if_neg h6]

theorem body_refused (he : entry m a) (A : Adm e m a) (ih : IHyp m a) (refuses : ¬Accepted m a) :
    ∃ f L, Refused e m a f L := by
  obtain ⟨u0, h0, pc0, mem0, x22, x23, x9, x24⟩ := pro_at he A
  have hl0 : (proTr e.base (T0 e).sp (BitVec.ofNat 64 a.node) (BitVec.ofNat 64 a.slot) (BitVec.ofNat 64 a.cursor)).length = 9 := rfl
  obtain ⟨n_lt_k, n_lt_s, n_lt_l, n_lt_e⟩ := nd_lt he
  obtain ⟨f_lt, _⟩ := slot_lt (m := m) (a := a)
  have l := low0' he A
  by_cases hf : (slotRef m a).form = formPlace
  · have z9 : u0.readReg64 (.gpr 9#5) = 0#64 := by rw [x9, hf]; rfl
    obtain ⟨ok24, v24, f24⟩ := nfld he A 24 (by omega)
    have v24' : (T0 e).mem.read64 (BitVec.ofNat 64 a.node + 24#64) = BitVec.ofNat 64 (nd m a).sszSize := by
      rw [v24]; show _ = BitVec.ofNat 64 (nodeRec (D m a) (nodeIndex m a)).sszSize; rw [(node_of he).2.2]; rfl
    by_cases hs : (nd m a).sszSize = 0
    · obtain ⟨u1, s1, c1, pc1, m1, r1⟩ := to30_place (ret := ret e) h0.ctx pc0 rfl z9 h0.x20 ok24 (by rw [v24', hs])
      have g1 : GoodE e m a [pev e.base 3696 (T0 e).sp, aev e.base 3720 (T0 e).sp false (BitVec.ofNat 64 a.node + 24#64),
          pev e.base 3724 (T0 e).sp] := by
        apply good_of_own
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        exact ⟨ok_pev l, ok_rd l f24, ok_pev l⟩
      have h1 := h0.ext s1 c1 g1 (fun j hj => r1 j (by rcases hj with rfl | rfl | rfl <;> decide))
      exact part_refused he A ih refuses h1 pc1 (by rw [r1 _ (by decide), x22]) (by rw [r1 _ (by decide), x23])
        (by rw [r1 _ (by decide), x24]) (Or.inr ⟨hf, hs, rfl, rfl⟩) (by rw [m1, mem0]) (by simp [hl0])
    · obtain ⟨u1, s1, c1, m1, x10, r1, pc1⟩ := place_sized (ret := ret e) h0.ctx pc0 rfl z9 h0.x20 ok24
        (by rw [v24']; exact lt64 _ n_lt_s 0 hs (by decide))
      have g1 : GoodE e m a [pev e.base 3696 (T0 e).sp, aev e.base 3720 (T0 e).sp false (BitVec.ofNat 64 a.node + 24#64),
          pev e.base 3724 (T0 e).sp, pev e.base 3728 (T0 e).sp, pev e.base 3732 (T0 e).sp] := by
        apply good_of_own
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        exact ⟨ok_pev l, ok_rd l f24, ok_pev l, ok_pev l, ok_pev l⟩
      have h1 := h0.ext s1 c1 g1 (fun j hj => r1 j (by rcases hj with rfl | rfl | rfl <;> decide))
      by_cases hc : (nd m a).kind = kindContainer
      · rw [if_pos (by rw [x24, hc]; rfl)] at pc1
        refine cont_refused he A ih refuses h1 pc1 (by rw [r1 _ (by decide), x22]) ?_ (by rw [m1, mem0])
          (by simp [hl0])
        unfold encBody
        rw [if_neg (by rw [hf]; exact fun h => h rfl), if_neg hs, if_pos hc]
      · rw [if_neg (by rw [x24]; exact lt64 _ n_lt_k 9 hc (by decide))] at pc1
        by_cases hv : (nd m a).kind = kindVector
        · obtain ⟨u2, s2, c2, t2⟩ := at96 (ret := ret e) c1 pc1
          have pc2 : u2.pc = e.base + BitVec.ofNat 64 3796 := by
            have := t2.pc; rwa [if_pos (by rw [r1 _ (by decide), x24, hv]; rfl)] at this
          have h2 := h1.ext s2 c2 (good_pevs he A [3736, 3740]) (fun j _ => t2.regs j)
          obtain ⟨okE, vE, fE⟩ := nfld he A 16 (by omega)
          obtain ⟨okL, vL, fL⟩ := nfld he A 8 (by omega)
          obtain ⟨okD, vD, fD⟩ := nodes_T0 he A
          obtain ⟨u3, s3, c3, pc3, mm3, x25, x26, x27, r3⟩ := label20 (ret := ret e) c2 pc2 rfl rfl rfl rfl rfl rfl
            (by rw [t2.regs, r1 _ (by decide), h0.x20]) (by rw [t2.regs, r1 _ (by decide), h0.x19]) okE okD okL
          have g3 : GoodE e m a [aev e.base 3796 (T0 e).sp false (BitVec.ofNat 64 a.node + 16#64),
              aev e.base 3800 (T0 e).sp false (Xc a + 0#64), pev e.base 3804 (T0 e).sp, pev e.base 3808 (T0 e).sp,
              aev e.base 3812 (T0 e).sp false (BitVec.ofNat 64 a.node + 8#64), pev e.base 3816 (T0 e).sp,
              pev e.base 3820 (T0 e).sp] := by
            apply good_of_own
            simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
            exact ⟨ok_rd l fE, ok_rd l fD, ok_pev l, ok_pev l, ok_rd l fL, ok_pev l, ok_pev l⟩
          have h3 := h2.ext s3 c3 g3 (fun j hj => r3 j (by rcases hj with rfl | rfl | rfl <;> decide)
            (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
            (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
            (by rcases hj with rfl | rfl | rfl <;> decide))
          have nn : nd m a = Ssz.Layout.nodeAt m a.node := (node_of he).2.2
          have el : u64At m (a.node + 16) = (nd m a).element := by rw [nn]; rfl
          have ln : u64At m (a.node + 8) = (nd m a).length := by rw [nn]; rfl
          rw [vD, vE, el, naddr] at x25
          rw [vL, ln] at x26
          refine elems_refused he A ih refuses h3 pc3 x25 x26
            (by rw [x27, t2.regs, r1 _ (by decide), x22]) ?_ n_lt_l (by rw [mm3, t2.mem, m1, mem0]) (by simp [hl0])
          unfold encBody
          rw [if_neg (by rw [hf]; exact fun h => h rfl), if_neg hs, if_neg hc, if_pos hv]
        · apply False.elim (refuses (accepted_leaf he ?_))
          unfold encBody
          rw [if_neg (by rw [hf]; exact fun h => h rfl), if_neg hs, if_neg hc, if_neg hv]
  · have n9 : u0.readReg64 (.gpr 9#5) ≠ 0#64 := by
      rw [x9]; exact lt64 _ f_lt 0 hf (by decide)
    by_cases hc : (nd m a).kind = kindContainer
    · obtain ⟨u1, s1, c1, t1⟩ := to40_top (ret := ret e) h0.ctx pc0 n9 (by rw [x24, hc]; rfl)
      have h1 := h0.ext s1 c1 (good_pevs he A [3696, 3700, 3704]) (fun j _ => t1.regs j)
      refine cont_refused he A ih refuses h1 t1.pc (by rw [t1.regs, x22]) ?_ (by rw [t1.mem, mem0]) (by simp [hl0])
      unfold encBody
      rw [if_pos hf, if_pos hc]
    · obtain ⟨u1, s1, c1, pc1, m1, x23', x22', r1⟩ := to30_top (ret := ret e) h0.ctx pc0 rfl rfl n9
        (by rw [x24]; exact lt64 _ n_lt_k 9 hc (by decide))
      have h1 := h0.ext s1 c1 (good_pevs he A [3696, 3700, 3704, 3708, 3712, 3716])
        (fun j hj => r1 j (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide))
      exact part_refused he A ih refuses h1 pc1 (by rw [x22', x22, ofNat_add]) (by rw [x23', x22])
        (by rw [r1 _ (by decide) (by decide), x24]) (Or.inl ⟨hf, hc, rfl, rfl⟩) (by rw [m1, mem0]) (by simp [hl0])

end

theorem refusalStep : RefusalStep := by
  intro e m a he refuses adm ih
  exact equalAt_of_refused he adm refuses (body_refused he adm ih refuses)

theorem equal : spec.Equal .arm64 stepBound machine := equal_of_refusal refusalStep

end Ssz.ARM64.ssz_encode_value
