import SszProofs.RISCV64.ssz_encode_value.PartFacts

/-! Label 30 of `ssz_encode_value` (from 0x10ac): a part with its `PartRef` at `r`, its offset
from `b`: a container (label 40), a `ByteList` (`COPY_OUT`), a `BitList` (`COPY_OUT`, then
the delimiter) or the entries of a vector or list (label 60). -/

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

/-- At label 30: s4 = r, s5 = b, s6 = kind. -/
def viewPart (C : Call) (r b : Nat) : V := fun e _ =>
  regsOf (coreL C e ++ [(20, ofN r), (21, ofN b), (22, ofN (u64At C.m C.a.node))])

/-- The steps of label 30 to label 90. -/
def stepsPart (C : Call) (r b : Nat) : Nat :=
  if (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind = kindContainer then 7 + steps40 C (b + partOffset C.m r)
  else if (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind = kindByteList then
    10 + copySteps (writes C.m C.a) (partCount C.m r)
  else if (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind = kindBitList then
    12 + copySteps (writes C.m C.a) ((partCount C.m r + 7) / 8) + delimSteps (writes C.m C.a) (partCount C.m r)
  else 15 + steps60 C (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element (partCount C.m r) (b + partOffset C.m r)

theorem copyB6 : CopyAt 0x10cc where
  l0 := at_bc
  l1 := at_c0
  l2 := at_c4
  l3 := at_c8
  l4 := at_cc
  l5 := at_d0
  l6 := at_d2
  l7 := at_d6
  l8 := at_da
  l9 := at_dc
  l10 := at_de
  l11 := at_e0
  span := by have := span_ge; omega
  even := by decide
  small := by decide

theorem copyEC : CopyAt 0x1102 where
  l0 := at_f2
  l1 := at_f6
  l2 := at_fa
  l3 := at_fe
  l4 := at_102
  l5 := at_106
  l6 := at_108
  l7 := at_10c
  l8 := at_110
  l9 := at_112
  l10 := at_114
  l11 := at_116
  span := by have := span_ge; omega
  even := by decide
  small := by decide

theorem srl3 {x : Nat} (h : x < 2 ^ 64) : ofN x >>> (3 : BitVec 6).toNat = ofN (x / 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, toNat_of h, toNat_of (by omega)]
  show x >>> 3 = x / 8
  rw [Nat.shiftRight_eq_div_pow]

theorem kind_word {m : Bytes} {a : Args} (he : entry m a) :
    u64At m a.node = (nodeRec (D m a) (nodeIndex m a)).kind := by
  rw [(node_eq he).1]; rfl

theorem elem_word {m : Bytes} {a : Args} (he : entry m a) :
    u64At m (a.node + 16) = (nodeRec (D m a) (nodeIndex m a)).element := by
  rw [(node_eq he).1]; rfl

/-- The registers `COPY_OUT` keeps of `viewEnd`. -/
theorem keepEnd {C : Call} {R : V} (hR : ∀ e m', Good C e m' → ∀ x v, regsOf (coreL C e) x = some v → R e m' x = some v) :
    ∀ e m', Good C e m' → ∀ x v, viewEnd C e m' x = some v → R e m' x = some v ∧
      x ≠ 5 ∧ x ≠ 6 ∧ x ≠ 7 ∧ x ≠ 11 ∧ x ≠ 12 ∧ x ≠ 28 := by
  intro e m' g x v hx
  refine ⟨hR e m' g x v hx, ?_⟩
  obtain ⟨p, hp, rfl, rfl⟩ := regsOf_cases hx
  simp only [coreL, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp (config := {decide := true})

/-- The registers `COPY_OUT` keeps of `viewD`. -/
theorem keepD {C : Call} {R : V} {cnt : Nat}
    (hR : ∀ e m', Good C e m' → ∀ x v, regsOf (coreL C e ++ [(24, ofN cnt)]) x = some v → R e m' x = some v) :
    ∀ e m', Good C e m' → ∀ x v, viewD C cnt e m' x = some v → R e m' x = some v ∧
      x ≠ 5 ∧ x ≠ 6 ∧ x ≠ 7 ∧ x ≠ 11 ∧ x ≠ 12 ∧ x ≠ 28 := by
  intro e m' g x v hx
  refine ⟨hR e m' g x v hx, ?_⟩
  obtain ⟨p, hp, rfl, rfl⟩ := regsOf_cases hx
  simp only [coreL, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp (config := {decide := true})

section
variable {C : Call} (IH : IHyp C) (hBl : frameBytes * levels C.m C.a ≤ C.B) (hBb : C.B ≤ bound)
  (href : entry C.m C.a) {r b : Nat}
  (hp : PartAt (slotRef C.m C.a) (nodeRec (D C.m C.a) (nodeIndex C.m C.a)) r b)
include IH hBl hBb href hp

theorem partG :
    RunO C (OkTop C) 0x10ac (viewPart C r b) (fun e m' => Inv C e m' .empty (fun _ => False)) 0x1340 (viewEnd C)
      (fun e m' => Inv C e m' (Wfin C) (fun _ => False)) (stepsPart C r b) := by
  have sp := span_ge
  have hfit : out C.m C.a + encodedLength C.m C.a < 2 ^ 64 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := id href; exact h
  obtain ⟨hdv, hsv⟩ := entry_parts href
  have hN : Ssz.Proofs.Reference.MerkleSeq.AllValid (D C.m C.a) := hdv.2.2.2.2.2.2.2.2.1
  obtain ⟨hbody, hW⟩ := part_walk href hp
  have r8 := part_al href hp
  have hin : InSpan (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) r 16 := by
    rcases hp with ⟨hf, hk, rfl, rfl⟩ | ⟨hf, hs, rfl, rfl⟩
    · exact ref_top hN hsv hf hk
    · exact ref_place hsv hf hs
  have pub := inSpan_pub href hin
  have r16 := hin.1
  have pub0 : PubNc C.m C.a r 8 := fun i hi => pub i (by omega)
  have pub8 : PubNc C.m C.a (r + 8) 8 := fun i hi => by
    have := pub (8 + i) (by omega); rwa [← Nat.add_assoc] at this
  have hkind := kind_word href
  have kind64 : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind < 2 ^ 64 := by
    rw [← hkind]; exact ssz_child_level.u64_lt _ _
  have hc64 : partCount C.m r < 2 ^ 64 := ssz_child_level.u64_lt _ _
  have L1 := (((G.ldp at_9c (by omega) (by decide) (by decide) (C := C) (R := viewPart C r b)
      (M := fun e m' => Inv C e m' .empty (fun _ => False)) (vb := ofN r) (x := r)
      (fun _ _ _ => rfl) (by rw [add0]) r8 (by omega) pub0 Inv.any).trans
    (G.add at_a0 (by omega) (by decide) (by decide) (vx := fun _ _ => ofN b) (vy := fun _ _ => ofN (u64At C.m r))
      (val := fun _ _ => ofN (b + partOffset C.m r)) (fun _ _ _ => by lk) (fun _ _ _ => by lk)
      (fun _ _ _ => by rw [← BitVec.ofNat_add]; rfl))).trans
    (G.ldp at_a4 (by omega) (by decide) (by decide) (vb := ofN r) (x := r + 8)
      (fun _ _ _ => by lk) (by addrEq) (by omega) (by omega) pub8 Inv.any)).trans
    (G.li at_a8 (by omega) (by decide) (by decide) (N' := 0x10ba))
  by_cases h9 : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind = kindContainer
  · -- a container: label 40 at `b + offset`
    have hb : encBody (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) = .fields (b + partOffset C.m r) := by
      rw [hbody]; unfold partBody; rw [if_pos h9]
    have S := (((L1.trans (G.brF at_aa (by omega) (by decide) (vx := fun _ _ => ofN (u64At C.m C.a.node))
        (vy := fun _ _ => 0x9) (fun _ _ _ => by lk) (fun _ _ _ => by lk)
        (fun _ _ _ => by simp [Branch.taken, hkind, h9, kindContainer]))).trans
      (G.mv at_ae (by omega) (by decide) (by decide) (vy := fun _ _ => ofN (b + partOffset C.m r))
        (fun _ _ _ => by lk))).trans
      (G.jump at_b0 (by omega) (by decide) (T := 0x1178) (by decide)))
    refine ((RunO.cons (RunG.mono S (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun e m' _ => by unfold view40 viewPart coreL; wk)
      (fun _ _ _ _ h => h)) (body40 IH hBl hBb href hb)).iff (okTop_fields href hb)).le ?_
    unfold stepsPart; rw [if_pos h9] <;> omega
  have hne9 : u64At C.m C.a.node ≠ 9 := by rw [hkind]; exact h9
  have L2 := (L1.trans (G.brT at_aa (by omega) (by decide) (T := 0x10c2) (vx := fun _ _ => ofN (u64At C.m C.a.node))
      (vy := fun _ _ => 0x9) (fun _ _ _ => by lk) (fun _ _ _ => by lk)
      (fun _ _ _ => by
        simp only [Branch.taken, bne_iff_ne, ne_eq]; intro h
        have := congrArg BitVec.toNat h; rw [toNat_of (ssz_child_level.u64_lt _ _)] at this
        exact hne9 this) (by decide))).trans
    (G.li at_b2 (by omega) (by decide) (by decide) (N' := 0x10c4))
  by_cases h4 : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind = kindByteList
  · -- a `ByteList`: its bytes
    have hW' : Wfin C = .empty ++ bytesAt C.m (b + partOffset C.m r) (partCount C.m r) := by
      rw [hW]; unfold encPart; dsimp only; rw [if_neg h9, if_pos h4]
    have hlen : ByteArray.empty.size + partCount C.m r ≤ encodedLength C.m C.a := by
      rw [len_fin href, hW', ByteArray.size_append, bytesAt_size]
    have hsrc := inSpan_pub href (part_byteList hN hsv hp h4)
    have S := ((((L2.trans (G.brF at_b4 (by omega) (by decide) (vx := fun _ _ => ofN (u64At C.m C.a.node))
        (vy := fun _ _ => 0x4) (fun _ _ _ => by lk) (fun _ _ _ => by lk)
        (fun _ _ _ => by simp [Branch.taken, hkind, h4, kindByteList]))).trans
      (G.mv at_b8 (by omega) (by decide) (by decide) (vy := fun _ _ => ofN (b + partOffset C.m r))
        (fun _ _ _ => by lk))).trans
      (G.mv at_ba (by omega) (by decide) (by decide) (vy := fun _ _ => ofN (partCount C.m r)) (N' := 0x10cc)
        (fun _ _ _ => by lk))).trans
      (copy_out copyB6 (R' := viewEnd C) href (fun _ _ _ => by lk) (fun _ _ _ => by lk) (fun _ _ _ => by lk)
        (fun _ _ _ => by lk) (fun _ _ _ => by lk) (fun _ _ _ => by lk)
        (keepEnd fun e m' _ x v hx => by
          obtain ⟨p, hp, rfl, rfl⟩ := regsOf_cases hx
          simp only [coreL, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> lk)
        hsrc hlen)).trans
      (G.jump at_e2 (by omega) (by decide) (T := 0x1340) (by decide))
    refine RunO.ofOk (okTop_leaf href (by rw [hbody]; unfold partBody; rw [if_neg h9, if_pos h4])) ?_
    refine (RunG.mono S (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
      (fun e m' g mem I => by rw [hW']; exact I)).le ?_
    unfold stepsPart; rw [if_neg h9, if_pos h4]; omega
  have hne4 : u64At C.m C.a.node ≠ 4 := by rw [hkind]; exact h4
  have L3 := L2.trans (G.brT at_b4 (by omega) (by decide) (T := 0x10f4) (vx := fun _ _ => ofN (u64At C.m C.a.node))
      (vy := fun _ _ => 0x4) (fun _ _ _ => by lk) (fun _ _ _ => by lk)
      (fun _ _ _ => by
        simp only [Branch.taken, bne_iff_ne, ne_eq]; intro h
        have := congrArg BitVec.toNat h; rw [toNat_of (ssz_child_level.u64_lt _ _)] at this
        exact hne4 this) (by decide))
  by_cases h6 : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).kind = kindBitList
  · -- a `BitList`: its bytes, then the delimiter
    have hW' : Wfin C = markDelimiter (.empty ++ bytesAt C.m (b + partOffset C.m r) ((partCount C.m r + 7) / 8))
        (partCount C.m r) := by
      rw [hW]; unfold encPart; dsimp only; rw [if_neg h9, if_neg h4, if_pos h6]
    have hc7 := bit_count href hp h6
    have hsrc := inSpan_pub href (part_bitList hN hsv hp h6)
    have hWs : (ByteArray.empty ++ bytesAt C.m (b + partOffset C.m r) ((partCount C.m r + 7) / 8)).size =
        (partCount C.m r + 7) / 8 := by rw [ByteArray.size_append, bytesAt_size, ByteArray.size_empty, Nat.zero_add]
    have hmd : (markDelimiter (.empty ++ bytesAt C.m (b + partOffset C.m r) ((partCount C.m r + 7) / 8))
        (partCount C.m r)).size ≤ encodedLength C.m C.a := by rw [len_fin href, hW']
    have hlen : ByteArray.empty.size + (partCount C.m r + 7) / 8 ≤ encodedLength C.m C.a := by
      have := delim_size (.empty ++ bytesAt C.m (b + partOffset C.m r) ((partCount C.m r + 7) / 8)) (partCount C.m r)
      rw [hWs] at this; show 0 + _ ≤ _; omega
    have S1 := (((L3.trans (G.li at_e4 (by omega) (by decide) (by decide) (N' := 0x10f6))).trans
      (G.brF at_e6 (by omega) (by decide) (vx := fun _ _ => ofN (u64At C.m C.a.node))
        (vy := fun _ _ => 0x6) (fun _ _ _ => by lk) (fun _ _ _ => by lk)
        (fun _ _ _ => by simp [Branch.taken, hkind, h6, kindBitList]))).trans
      (G.addi at_ea (by omega) (by decide) (by decide) (v := fun _ _ => ofN (u64At C.m (r + 8)))
        (val := fun _ _ => ofN (partCount C.m r + 7)) (fun _ _ _ => by lk)
        (fun _ _ _ => by rw [BitVec.ofNat_add]; rfl))).trans
      (G.srli at_ee (by omega) (by decide) (by decide) (vx := fun _ _ => ofN (partCount C.m r + 7))
        (val := fun _ _ => ofN ((partCount C.m r + 7) / 8)) (N' := 0x1100) (fun _ _ _ => by lk) (fun _ _ _ => srl3 hc7))
    have S2 := ((S1.trans (G.mv at_f0 (by omega) (by decide) (by decide) (vy := fun _ _ => ofN (b + partOffset C.m r))
        (N' := 0x1102) (fun _ _ _ => by lk))).trans
      (copy_out copyEC (R' := viewD C (partCount C.m r)) href (fun _ _ _ => by lk) (fun _ _ _ => by lk)
        (fun _ _ _ => by lk) (fun _ _ _ => by lk) (fun _ _ _ => by lk) (fun _ _ _ => by lk)
        (keepD fun e m' _ x v hx => by
          obtain ⟨p, hp, rfl, rfl⟩ := regsOf_cases hx
          simp only [coreL, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> lk)
        hsrc hlen)).trans
      (delimG href (by omega) hWs hmd)
    refine RunO.ofOk (okTop_leaf href (by rw [hbody]; unfold partBody; rw [if_neg h9, if_neg h4, if_pos h6])) ?_
    refine (RunG.mono S2 (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
      (fun e m' g mem I => by rw [hW']; exact I)).le ?_
    unfold stepsPart; rw [if_neg h9, if_neg h4, if_pos h6] <;> omega
  -- a vector or list: label 60
  have hne6 : u64At C.m C.a.node ≠ 6 := by rw [hkind]; exact h6
  have hb : encBody (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) =
      .elems (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element (partCount C.m r) (b + partOffset C.m r) := by
    rw [hbody]; unfold partBody; rw [if_neg h9, if_neg h4, if_neg h6]
  have hel := elem_lt href hb
  obtain ⟨n8, nf⟩ := node_al href
  have hpubE : PubNc C.m C.a (C.a.node + 16) 8 := by
    rw [(node_eq href).1]; exact node_nc href (node_eq href).2 (k := 16) (by omega)
  have hew := elem_word href
  obtain ⟨hcn8, hcf, -⟩ := ctx_facts href
  have hctxn : u64At C.m (C.a.ctx + 0) = C.a.desc + (D C.m C.a).nodesOffset := (ctx_tables href).1
  have hNA : ofN ((nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element * 72) + ofN (u64At C.m (C.a.ctx + 0)) =
      ofN ((D C.m C.a).nodeAddr (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element) := by
    have e1 : (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element * 72 + (C.a.desc + (D C.m C.a).nodesOffset) =
        (D C.m C.a).nodeAddr (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element := by
      have hb' : (D C.m C.a).base = C.a.desc := rfl
      unfold Descriptor.nodeAddr nodeStride; omega
    rw [hctxn, ← BitVec.ofNat_add, e1]
  have S1 := (((L3.trans (G.li at_e4 (by omega) (by decide) (by decide) (N' := 0x10f6))).trans
    (G.brT at_e6 (by omega) (by decide) (T := 0x1164) (vx := fun _ _ => ofN (u64At C.m C.a.node))
      (vy := fun _ _ => 0x6) (fun _ _ _ => by lk) (fun _ _ _ => by lk)
      (fun _ _ _ => by
        simp only [Branch.taken, bne_iff_ne, ne_eq]; intro h
        have := congrArg BitVec.toNat h; rw [toNat_of (ssz_child_level.u64_lt _ _)] at this
        exact hne6 this) (by decide))).trans
    (G.ldp at_154 (by omega) (by decide) (by decide) (vb := ofN C.a.node) (x := C.a.node + 16)
      (fun _ _ _ => by lk) (by addrEq) (by omega) (by omega) hpubE Inv.any)).trans
    (G.ldp at_158 (by omega) (by decide) (by decide) (vb := ofN C.a.ctx) (x := C.a.ctx + 0)
      (N' := 0x116c) (fun _ _ _ => by lk) (by rw [add0]; rfl) (by omega) (by omega) (ctx_pub href (k := 0) (by omega)) Inv.any)
  have S2 := (((S1.trans (G.li at_15c (by omega) (by decide) (by decide) (N' := 0x1170))).trans
    (G.mul at_160 (by omega) (by decide) (by decide) (vx := fun _ _ => ofN (u64At C.m (C.a.node + 16)))
      (vy := fun _ _ => 0x48) (val := fun _ _ => ofN ((nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element * 72))
      (fun _ _ _ => by lk) (fun _ _ _ => by lk)
      (fun _ _ _ => by rw [toNat_of (ssz_child_level.u64_lt _ _), hew]; rfl))).trans
    (G.add at_164 (by omega) (by decide) (by decide)
      (vx := fun _ _ => ofN ((nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element * 72))
      (vy := fun _ _ => ofN (u64At C.m (C.a.ctx + 0)))
      (val := fun _ _ => ofN ((D C.m C.a).nodeAddr (nodeRec (D C.m C.a) (nodeIndex C.m C.a)).element))
      (N' := 0x1176) (fun _ _ _ => by lk) (fun _ _ _ => by lk) (fun _ _ _ => hNA))).trans
    (G.jump at_166 (by omega) (by decide) (T := 0x126e) (by decide))
  refine ((RunO.cons (RunG.mono S2 (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
    (fun e m' _ => by unfold view60 viewPart coreL; wk) (fun _ _ _ _ h => h))
    (body60 IH hBl hBb href hb hc64)).iff (okTop_elems href hb)).le ?_
  unfold stepsPart; rw [if_neg h9, if_neg h4, if_neg h6] <;> omega

end

end Ssz.RISCV64.ssz_encode_value
