import SszProofs.RISCV64.ssz_encode_value.Part

/-! The dispatch of `ssz_encode_value` (from 0x1046) to label 90: a container (label 40), a
part (label 30), a vector (label 20, then 60) or a fixed-size leaf (`COPY_OUT`). -/

namespace Ssz.RISCV64.ssz_encode_value

open Crypto.RISCV64
open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_child_level (regsOf regsOf_weaken)
open Ssz.Proofs.Reference.CallSite.EncodeChild
open Ssz.RISCV64.ssz_encode_value.G (V Mp upd)
open Ssz.RISCV64.ssz_encode_value.Listed

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

local macro "lk" : tactic => `(tactic| ((try simp (config := {decide := true}) [upd, Function.update_apply]) <;> (try rfl)))

theorem tk_eq {x n : Nat} (h : x = n) : Branch.taken .eq (ofN x) (ofN n) = true := by
  simp [Branch.taken, h]

theorem nt_eq {x n : Nat} (hx : x < 2 ^ 64) (hn : n < 2 ^ 64) (h : x ≠ n) :
    Branch.taken .eq (ofN x) (ofN n) = false := by
  simp only [Branch.taken, beq_eq_false_iff_ne]; intro e; apply h
  have := congrArg BitVec.toNat e; rwa [toNat_of hx, toNat_of hn] at this

theorem ssz_word {m : Bytes} {a : Args} (he : entry m a) :
    u64At m (a.node + 24) = (nodeRec (D m a) (nodeIndex m a)).sszSize := by
  rw [(node_eq he).1]; rfl

theorem len_word {m : Bytes} {a : Args} (he : entry m a) :
    u64At m (a.node + 8) = (nodeRec (D m a) (nodeIndex m a)).length := by
  rw [(node_eq he).1]; rfl

/-- The steps from the dispatch to label 90. -/
def stepsBody (C : Call) : Nat :=
  if (slotRef C.m C.a).form ≠ formPlace then
    (if (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind = kindContainer then 2 + steps40 C (slotRef C.m C.a).p
     else 5 + stepsPart C ((slotRef C.m C.a).p + 8) (slotRef C.m C.a).p)
  else if (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).sszSize = 0 then
    3 + stepsPart C (slotRef C.m C.a).p (slotRef C.m C.a).b
  else if (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind = kindContainer then 4 + steps40 C (slotRef C.m C.a).p
  else if (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind = kindVector then
    14 + steps60 C (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).length
      (slotRef C.m C.a).p
  else 9 + copySteps (writes C.m C.a) (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).sszSize

theorem copy54 : CopyAt 0x106a where
  l0 := at_5a
  l1 := at_5e
  l2 := at_62
  l3 := at_66
  l4 := at_6a
  l5 := at_6e
  l6 := at_70
  l7 := at_74
  l8 := at_78
  l9 := at_7a
  l10 := at_7c
  l11 := at_7e
  span := by have := span_ge; omega
  even := by decide
  small := by decide

section
variable {C : Call} (IH : IHyp C) (hBl : frameBytes * levels C.m C.a ≤ C.B) (hBb : C.B ≤ bound)
  (href : entry C.m C.a)
include IH hBl hBb href

theorem bodyG :
    RunO C (OkTop C) 0x1046 (view2 C) (fun e m' => Inv C e m' .empty (fun _ => False)) 0x1340 (viewEnd C)
      (fun e m' => Inv C e m' (Wfin C) (fun _ => False)) (stepsBody C) := by
  have sp := span_ge
  have hfit : out C.m C.a + encodedLength C.m C.a < 2 ^ 64 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := id href; exact h
  have hkind := kind_word href
  have kind64 : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind < 2 ^ 64 := by
    rw [← hkind]; exact ssz_child_level.u64_lt _ _
  have form64 : (slotRef C.m C.a).form < 2 ^ 64 := ssz_child_level.u64_lt _ _
  have hform : u64At C.m (C.a.slot + 16) = (slotRef C.m C.a).form := rfl
  have hpw : u64At C.m C.a.slot = (slotRef C.m C.a).p := rfl
  have hbw : u64At C.m (C.a.slot + 8) = (slotRef C.m C.a).b := rfl
  obtain ⟨n8, nf⟩ := node_al href
  have hpubN : ∀ k, k + 8 ≤ 72 → PubNc C.m C.a (C.a.node + k) 8 := fun k hk => by
    rw [(node_eq href).1]; exact node_nc href (node_eq href).2 hk
  by_cases hf : (slotRef C.m C.a).form ≠ formPlace
  · have L0 := G.brF at_36 (by omega) (by decide) (C := C) (R := view2 C) (N' := 0x104a)
      (M := fun e m' => Inv C e m' .empty (fun _ => False)) (vx := fun _ _ => ofN (u64At C.m (C.a.slot + 16)))
      (vy := fun _ _ => ofN 0) (fun _ _ _ => by lk) (fun _ _ _ => by lk)
      (fun _ _ _ => by rw [hform]; exact nt_eq form64 (by decide) hf)
    by_cases hk : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind = kindContainer
    · have hb : encBody (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) = .fields (slotRef C.m C.a).p := by
        unfold encBody; rw [if_pos hf, if_pos hk]
      have S := L0.trans (G.brT at_3a (by omega) (by decide) (T := 0x1178)
        (vx := fun _ _ => ofN (u64At C.m C.a.node)) (vy := fun _ _ => ofN 9) (fun _ _ _ => by lk) (fun _ _ _ => by lk)
        (fun _ _ _ => tk_eq (by rw [hkind]; exact hk)) (by decide))
      refine ((RunO.cons (RunG.mono S (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun e m' _ => by unfold view40 view2 coreL; wk)
        (fun _ _ _ _ h => h)) (body40 IH hBl hBb href hb)).iff (okTop_fields href hb)).le ?_
      unfold stepsBody; rw [if_pos hf, if_pos hk]
    · have S := (((L0.trans (G.brF at_3a (by omega) (by decide)
          (vx := fun _ _ => ofN (u64At C.m C.a.node)) (vy := fun _ _ => ofN 9) (fun _ _ _ => by lk) (fun _ _ _ => by lk)
          (fun _ _ _ => nt_eq (ssz_child_level.u64_lt _ _) (by decide) (by rw [hkind]; exact hk)))).trans
        (G.mv at_3e (by omega) (by decide) (by decide) (vy := fun _ _ => ofN (u64At C.m C.a.slot))
          (fun _ _ _ => by lk))).trans
        (G.addi at_40 (by omega) (by decide) (by decide) (v := fun _ _ => ofN (u64At C.m C.a.slot))
          (val := fun _ _ => ofN (u64At C.m C.a.slot + 8)) (fun _ _ _ => by lk)
          (fun _ _ _ => by rw [BitVec.ofNat_add]; rfl))).trans
        (G.jump at_42 (by omega) (by decide) (T := 0x10ac) (by decide))
      have hp : PartAt (slotRef C.m C.a) (nodeRec (D C.m C.a) (nodeIndex C.m C.a))
          ((slotRef C.m C.a).p + 8) (slotRef C.m C.a).p := Or.inl ⟨hf, hk, rfl, rfl⟩
      refine (RunO.cons (RunG.mono S (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun e m' _ => by unfold viewPart view2 coreL; wk) (fun _ _ _ _ h => h))
        (partG IH hBl hBb href hp)).le ?_
      unfold stepsBody; rw [if_pos hf, if_neg hk] <;> omega
  have hf0 : (slotRef C.m C.a).form = formPlace := not_not.mp hf
  have hssz := ssz_word href
  have ssz64 : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).sszSize < 2 ^ 64 := by
    rw [← hssz]; exact ssz_child_level.u64_lt _ _
  have L0 := (G.brT at_36 (by omega) (by decide) (C := C) (R := view2 C) (T := 0x1054)
      (M := fun e m' => Inv C e m' .empty (fun _ => False)) (vx := fun _ _ => ofN (u64At C.m (C.a.slot + 16)))
      (vy := fun _ _ => ofN 0) (fun _ _ _ => by lk) (fun _ _ _ => by lk)
      (fun _ _ _ => tk_eq (by rw [hform]; exact hf0)) (by decide)).trans
    (G.ldp at_44 (by omega) (by decide) (by decide) (vb := ofN C.a.node) (x := C.a.node + 24) (N' := 0x1058)
      (fun _ _ _ => by lk) (by addrEq) (by omega) (by omega) (hpubN 24 (by omega)) Inv.any)
  by_cases hs : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).sszSize = 0
  · have S := L0.trans (G.brT at_48 (by omega) (by decide) (T := 0x10ac)
      (vx := fun _ _ => ofN (u64At C.m (C.a.node + 24))) (vy := fun _ _ => ofN 0) (fun _ _ _ => by lk)
      (fun _ _ _ => by lk) (fun _ _ _ => tk_eq (by rw [hssz]; exact hs)) (by decide))
    have hp : PartAt (slotRef C.m C.a) (nodeRec (D C.m C.a) (nodeIndex C.m C.a))
        (slotRef C.m C.a).p (slotRef C.m C.a).b := Or.inr ⟨hf0, hs, rfl, rfl⟩
    refine (RunO.cons (RunG.mono S (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun e m' _ => by unfold viewPart view2 coreL; wk) (fun _ _ _ _ h => h)) (partG IH hBl hBb href hp)).le ?_
    unfold stepsBody; rw [if_neg hf, if_pos hs]
  have L1 := L0.trans (G.brF at_48 (by omega) (by decide) (N' := 0x105c)
      (vx := fun _ _ => ofN (u64At C.m (C.a.node + 24))) (vy := fun _ _ => ofN 0) (fun _ _ _ => by lk)
      (fun _ _ _ => by lk) (fun _ _ _ => nt_eq (ssz_child_level.u64_lt _ _) (by decide) (by rw [hssz]; exact hs)))
  by_cases hk : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind = kindContainer
  · have hb : encBody (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) = .fields (slotRef C.m C.a).p := by
      unfold encBody; rw [if_neg hf, if_neg hs, if_pos hk]
    have S := L1.trans (G.brT at_4c (by omega) (by decide) (T := 0x1178)
      (vx := fun _ _ => ofN (u64At C.m C.a.node)) (vy := fun _ _ => ofN 9) (fun _ _ _ => by lk) (fun _ _ _ => by lk)
      (fun _ _ _ => tk_eq (by rw [hkind]; exact hk)) (by decide))
    refine ((RunO.cons (RunG.mono S (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun e m' _ => by unfold view40 view2 coreL; wk)
      (fun _ _ _ _ h => h)) (body40 IH hBl hBb href hb)).iff (okTop_fields href hb)).le ?_
    unfold stepsBody; rw [if_neg hf, if_neg hs, if_pos hk]
  have L2 := (L1.trans (G.brF at_4c (by omega) (by decide)
      (vx := fun _ _ => ofN (u64At C.m C.a.node)) (vy := fun _ _ => ofN 9) (fun _ _ _ => by lk) (fun _ _ _ => by lk)
      (fun _ _ _ => nt_eq (ssz_child_level.u64_lt _ _) (by decide) (by rw [hkind]; exact hk)))).trans
    (G.li at_50 (by omega) (by decide) (by decide) (N' := 0x1062))
  by_cases hv : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind = kindVector
  · -- a vector: its `length` entries from `p` (label 60)
    have hb : encBody (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) =
        .elems (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).length
          (slotRef C.m C.a).p := by
      unfold encBody; rw [if_neg hf, if_neg hs, if_neg hk, if_pos hv]
    have hel := elem_lt href hb
    have hew := elem_word href
    have hlw := len_word href
    have hc64 : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).length < 2 ^ 64 := by
      rw [← hlw]; exact ssz_child_level.u64_lt _ _
    obtain ⟨hcn8, hcf, -⟩ := ctx_facts href
    have hctxn : u64At C.m (C.a.ctx + 0) = C.a.desc + (D C.m C.a).nodesOffset := (ctx_tables href).1
    have hNA : ofN ((nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element * 72) + ofN (u64At C.m (C.a.ctx + 0)) =
        ofN ((D C.m C.a).nodeAddr (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element) := by
      have e1 : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element * 72 + (C.a.desc + (D C.m C.a).nodesOffset) =
          (D C.m C.a).nodeAddr (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element := by
        have hb' : (D C.m C.a).base = C.a.desc := rfl
        unfold Descriptor.nodeAddr nodeStride; omega
      rw [hctxn, ← BitVec.ofNat_add, e1]
    have S1 := ((L2.trans (G.brT at_52 (by omega) (by decide) (T := 0x1092)
        (vx := fun _ _ => ofN (u64At C.m C.a.node)) (vy := fun _ _ => ofN 7) (fun _ _ _ => by lk)
        (fun _ _ _ => by lk) (fun _ _ _ => tk_eq (by rw [hkind]; exact hv)) (by decide))).trans
      (G.ldp at_82 (by omega) (by decide) (by decide) (vb := ofN C.a.node) (x := C.a.node + 16)
        (fun _ _ _ => by lk) (by addrEq) (by omega) (by omega) (hpubN 16 (by omega)) Inv.any)).trans
      (G.ldp at_86 (by omega) (by decide) (by decide) (vb := ofN C.a.ctx) (x := C.a.ctx + 0) (N' := 0x109a)
        (fun _ _ _ => by lk) (by rw [add0]; rfl) (by omega) (by omega) (ctx_pub href (k := 0) (by omega)) Inv.any)
    have S2 := (((S1.trans (G.li at_8a (by omega) (by decide) (by decide) (N' := 0x109e))).trans
      (G.mul at_8e (by omega) (by decide) (by decide) (vx := fun _ _ => ofN (u64At C.m (C.a.node + 16)))
        (vy := fun _ _ => 0x48) (val := fun _ _ => ofN ((nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element * 72))
        (fun _ _ _ => by lk) (fun _ _ _ => by lk)
        (fun _ _ _ => by rw [toNat_of (ssz_child_level.u64_lt _ _), hew]; rfl))).trans
      (G.add at_92 (by omega) (by decide) (by decide)
        (vx := fun _ _ => ofN ((nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element * 72))
        (vy := fun _ _ => ofN (u64At C.m (C.a.ctx + 0)))
        (val := fun _ _ => ofN ((D C.m C.a).nodeAddr (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element))
        (fun _ _ _ => by lk) (fun _ _ _ => by lk) (fun _ _ _ => hNA))).trans
      (G.ldp at_94 (by omega) (by decide) (by decide) (vb := ofN C.a.node) (x := C.a.node + 8) (N' := 0x10a8)
        (fun _ _ _ => by lk) (by addrEq) (by omega) (by omega) (hpubN 8 (by omega)) Inv.any)
    have S3 := (S2.trans (G.mv at_98 (by omega) (by decide) (by decide) (vy := fun _ _ => ofN (u64At C.m C.a.slot))
        (N' := 0x10aa) (fun _ _ _ => by lk))).trans
      (G.jump at_9a (by omega) (by decide) (T := 0x126e) (by decide))
    have e60 : view60 C ((D C.m C.a).nodeAddr (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element)
        (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).length (slotRef C.m C.a).p = fun e _ =>
          regsOf (coreL C e ++ [(23, ofN ((D C.m C.a).nodeAddr (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element)),
            (24, ofN (u64At C.m (C.a.node + 8))), (25, ofN (u64At C.m C.a.slot))]) := by
      rw [hlw, hpw]; rfl
    refine ((RunO.cons (RunG.mono S3 (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun e m' _ => by rw [e60]; unfold view2 coreL; wk) (fun _ _ _ _ h => h)) (body60 IH hBl hBb href hb hc64)).iff (okTop_elems href hb)).le ?_
    unfold stepsBody; rw [if_neg hf, if_neg hs, if_neg hk, if_pos hv] <;> omega
  · -- a fixed-size leaf: its `ssz_size` bytes at `p`
    obtain ⟨hW, hin⟩ := leaf_facts href hf0 hs hk hv
    have hsrc := inSpan_pub href hin
    have hlen : ByteArray.empty.size + (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).sszSize ≤ encodedLength C.m C.a := by
      rw [len_fin href, hW, ByteArray.size_append, bytesAt_size]
    have S1 := ((L2.trans (G.brF at_52 (by omega) (by decide)
        (vx := fun _ _ => ofN (u64At C.m C.a.node)) (vy := fun _ _ => ofN 7) (fun _ _ _ => by lk)
        (fun _ _ _ => by lk) (fun _ _ _ => nt_eq (ssz_child_level.u64_lt _ _) (by decide) (by rw [hkind]; exact hv)))).trans
      (G.mv at_56 (by omega) (by decide) (by decide) (vy := fun _ _ => ofN (slotRef C.m C.a).p)
        (fun _ _ _ => by lk))).trans
      (G.mv at_58 (by omega) (by decide) (by decide)
        (vy := fun _ _ => ofN (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).sszSize) (N' := 0x106a)
        (fun _ _ _ => by lk; try rw [hssz]))
    have S := (S1.trans (copy_out copy54 (R' := viewEnd C) href (fun _ _ _ => by lk) (fun _ _ _ => by lk)
        (fun _ _ _ => by lk) (fun _ _ _ => by lk) (fun _ _ _ => by lk) (fun _ _ _ => by lk)
        (keepEnd fun e m' _ x v hx => by
          obtain ⟨p, hp, rfl, rfl⟩ := regsOf_cases hx
          simp only [coreL, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> lk)
        hsrc hlen)).trans
      (G.jump at_80 (by omega) (by decide) (T := 0x1340) (by decide))
    refine RunO.ofOk (okTop_leaf href (by unfold encBody; rw [if_neg hf, if_neg hs, if_neg hk, if_neg hv])) ?_
    refine (RunG.mono S (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
      (fun e m' g mem I => by rw [hW]; exact I)).le ?_
    unfold stepsBody; rw [if_neg hf, if_neg hs, if_neg hk, if_neg hv] <;> omega

end

end Ssz.RISCV64.ssz_encode_value
