import SszProofs.ARM64.ssz_encode_value.Part30

/-!
The dispatch of one call (56 to the labels): `body` reaches `Done` from ENTER, given
the continuations at label 40 (`J40`), at 280 (`JBits`) and at label 60 (`J60`).
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At TypeNode kindContainer kindVector formPlace)
open Ssz.Reference (nodeRec)
open Ssz.Proofs.Reference.CallSite.EncodeChild (PartAt encBody)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem good_pevs (he : entry m a) (A : Adm e m a) (os : List Nat) :
    GoodE e m a (os.map fun o => pev e.base o (T0 e).sp) := by
  apply good_of_own
  intro ev hev
  obtain ⟨o, _, rfl⟩ := List.mem_map.mp hev
  exact ok_pev (low0' he A)

theorem slot_lt : (slotRef m a).form < 2 ^ 64 ∧ (slotRef m a).p < 2 ^ 64 :=
  ⟨Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _, Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _⟩

theorem body (he : EntryK m a) (A : Adm e m a) (j40 : J40 e m a) (jb : JBits e m a) (j60 : J60 e m a) :
    ∃ u evs, Done e m a u evs := by
  obtain ⟨u0, h0, pc0, mem0, x22, x23, x9, x24⟩ := pro_at he.entry A
  have hl0 : (proTr e.base (T0 e).sp (BitVec.ofNat 64 a.node) (BitVec.ofNat 64 a.slot) (BitVec.ofNat 64 a.cursor)).length = 9 := rfl
  obtain ⟨n_lt_k, n_lt_s, n_lt_l, n_lt_e⟩ := nd_lt he.entry
  obtain ⟨f_lt, _⟩ := slot_lt (m := m) (a := a)
  have l := low0' he A
  by_cases hf : (slotRef m a).form = formPlace
  · have z9 : u0.readReg64 (.gpr 9#5) = 0#64 := by rw [x9, hf]; rfl
    obtain ⟨ok24, v24, f24⟩ := nfld he.entry A 24 (by omega)
    have v24' : (T0 e).mem.read64 (BitVec.ofNat 64 a.node + 24#64) = BitVec.ofNat 64 (nd m a).sszSize := by
      rw [v24]; show _ = BitVec.ofNat 64 (nodeRec (D m a) (nodeIndex m a)).sszSize; rw [(node_of he.entry).2.2]; rfl
    by_cases hs : (nd m a).sszSize = 0
    · obtain ⟨u1, s1, c1, pc1, m1, r1⟩ := to30_place (ret := ret e) h0.ctx pc0 rfl z9 h0.x20 ok24 (by rw [v24', hs])
      have g1 : GoodE e m a [pev e.base 4944 (T0 e).sp, aev e.base 4968 (T0 e).sp false (BitVec.ofNat 64 a.node + 24#64),
          pev e.base 4972 (T0 e).sp] := by
        apply good_of_own
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        exact ⟨ok_pev l, ok_rd l f24, ok_pev l⟩
      have h1 := h0.ext s1 c1 g1 (fun j hj => r1 j (by rcases hj with rfl | rfl | rfl <;> decide))
      exact part_done he A j40 jb j60 h1 pc1 (by rw [r1 _ (by decide), x22]) (by rw [r1 _ (by decide), x23])
        (by rw [r1 _ (by decide), x24]) (Or.inr ⟨hf, hs, rfl, rfl⟩) (by rw [m1, mem0]) (by simp [hl0])
    · obtain ⟨u1, s1, c1, m1, x10, r1, pc1⟩ := place_sized (ret := ret e) h0.ctx pc0 rfl z9 h0.x20 ok24
        (by rw [v24']; exact lt64 _ n_lt_s 0 hs (by decide))
      have g1 : GoodE e m a [pev e.base 4944 (T0 e).sp, aev e.base 4968 (T0 e).sp false (BitVec.ofNat 64 a.node + 24#64),
          pev e.base 4972 (T0 e).sp, pev e.base 4976 (T0 e).sp, pev e.base 4980 (T0 e).sp] := by
        apply good_of_own
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        exact ⟨ok_pev l, ok_rd l f24, ok_pev l, ok_pev l, ok_pev l⟩
      have h1 := h0.ext s1 c1 g1 (fun j hj => r1 j (by rcases hj with rfl | rfl | rfl <;> decide))
      by_cases hc : (nd m a).kind = kindContainer
      · rw [if_pos (by rw [x24, hc]; rfl)] at pc1
        refine j40 (slotRef m a).p u1 _ h1 pc1 (by rw [r1 _ (by decide), x22]) ?_ (by rw [m1, mem0])
          (by simp [hl0])
        unfold encBody
        rw [if_neg (by rw [hf]; exact fun h => h rfl), if_neg hs, if_pos hc]
      · rw [if_neg (by rw [x24]; exact lt64 _ n_lt_k 9 hc (by decide))] at pc1
        by_cases hv : (nd m a).kind = kindVector
        · obtain ⟨u2, s2, c2, t2⟩ := at96 (ret := ret e) c1 pc1
          have pc2 : u2.pc = e.base + BitVec.ofNat 64 5044 := by
            have := t2.pc; rwa [if_pos (by rw [r1 _ (by decide), x24, hv]; rfl)] at this
          have h2 := h1.ext s2 c2 (good_pevs he.entry A [4984, 4988]) (fun j _ => t2.regs j)
          obtain ⟨okE, vE, fE⟩ := nfld he.entry A 16 (by omega)
          obtain ⟨okL, vL, fL⟩ := nfld he.entry A 8 (by omega)
          obtain ⟨okD, vD, fD⟩ := nodes_T0 he.entry A
          obtain ⟨u3, s3, c3, pc3, mm3, x25, x26, x27, r3⟩ := label20 (ret := ret e) c2 pc2 rfl rfl rfl rfl rfl rfl
            (by rw [t2.regs, r1 _ (by decide), h0.x20]) (by rw [t2.regs, r1 _ (by decide), h0.x19]) okE okD okL
          have g3 : GoodE e m a [aev e.base 5044 (T0 e).sp false (BitVec.ofNat 64 a.node + 16#64),
              aev e.base 5048 (T0 e).sp false (Xc a + 0#64), pev e.base 5052 (T0 e).sp, pev e.base 5056 (T0 e).sp,
              aev e.base 5060 (T0 e).sp false (BitVec.ofNat 64 a.node + 8#64), pev e.base 5064 (T0 e).sp,
              pev e.base 5068 (T0 e).sp] := by
            apply good_of_own
            simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
            exact ⟨ok_rd l fE, ok_rd l fD, ok_pev l, ok_pev l, ok_rd l fL, ok_pev l, ok_pev l⟩
          have h3 := h2.ext s3 c3 g3 (fun j hj => r3 j (by rcases hj with rfl | rfl | rfl <;> decide)
            (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
            (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
            (by rcases hj with rfl | rfl | rfl <;> decide))
          have nn : nd m a = Ssz.Layout.nodeAt m a.node := (node_of he.entry).2.2
          have el : u64At m (a.node + 16) = (nd m a).element := by rw [nn]; rfl
          have ln : u64At m (a.node + 8) = (nd m a).length := by rw [nn]; rfl
          rw [vD, vE, el, naddr] at x25
          rw [vL, ln] at x26
          refine j60 (nd m a).element (nd m a).length (slotRef m a).p u3 _ h3 pc3 x25 x26
            (by rw [x27, t2.regs, r1 _ (by decide), x22]) ?_ n_lt_l (by rw [mm3, t2.mem, m1, mem0]) (by simp [hl0])
          unfold encBody
          rw [if_neg (by rw [hf]; exact fun h => h rfl), if_neg hs, if_neg hc, if_pos hv]
        · exact leaf_done he A hf hs hc hv
  · have n9 : u0.readReg64 (.gpr 9#5) ≠ 0#64 := by
      rw [x9]; exact lt64 _ f_lt 0 hf (by decide)
    by_cases hc : (nd m a).kind = kindContainer
    · obtain ⟨u1, s1, c1, t1⟩ := to40_top (ret := ret e) h0.ctx pc0 n9 (by rw [x24, hc]; rfl)
      have h1 := h0.ext s1 c1 (good_pevs he.entry A [4944, 4948, 4952]) (fun j _ => t1.regs j)
      refine j40 (slotRef m a).p u1 _ h1 t1.pc (by rw [t1.regs, x22]) ?_ (by rw [t1.mem, mem0]) (by simp [hl0])
      unfold encBody
      rw [if_pos hf, if_pos hc]
    · obtain ⟨u1, s1, c1, pc1, m1, x23', x22', r1⟩ := to30_top (ret := ret e) h0.ctx pc0 rfl rfl n9
        (by rw [x24]; exact lt64 _ n_lt_k 9 hc (by decide))
      have h1 := h0.ext s1 c1 (good_pevs he.entry A [4944, 4948, 4952, 4956, 4960, 4964])
        (fun j hj => r1 j (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide))
      exact part_done he A j40 jb j60 h1 pc1 (by rw [x22', x22, ofNat_add]) (by rw [x23', x22])
        (by rw [r1 _ (by decide) (by decide), x24]) (Or.inl ⟨hf, hc, rfl, rfl⟩) (by rw [m1, mem0]) (by simp [hl0])

end

end Ssz.ARM64.ssz_encode_value
