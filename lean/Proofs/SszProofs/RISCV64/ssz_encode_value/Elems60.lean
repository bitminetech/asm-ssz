import SszProofs.RISCV64.ssz_encode_value.Elems70b

/-! Label 60 of `ssz_encode_value` (from 0xeae): `count` entries of node `e` from `a`, by
the entry type: packed basic entries (one `COPY_OUT`), fixed-size composite entries
(label 65) or variable-size entries (label 70). Every branch ends at label 90 with the
walk's whole result `Wfin`. -/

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

/-- The walk's whole result for the call. -/
abbrev Wfin (C : Call) : ByteArray :=
  encStep (D C.m C.a) C.m (encWalk (D C.m C.a) C.m (fuelC (D C.m C.a))) (nodeIndex C.m C.a) (slotRef C.m C.a) .empty

theorem fin_ok {C : Call} (href : entry C.m C.a) :
    encodeValue (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) = .ok (Wfin C) := by
  obtain ⟨hv, -, pb, hpb⟩ := entry_parts href
  have hw := Ssz.Proofs.Reference.EncodeComposes.encodeComposes C.m C.a.desc _ _ pb hv hpb
  have : encodeWalk (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) = Wfin C := rfl
  have hpb' : encodeValue (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) = .ok pb := hpb
  rw [hpb', ← this]; exact congrArg _ hw.symm

theorem len_fin {C : Call} (href : entry C.m C.a) : encodedLength C.m C.a = (Wfin C).size := by
  unfold encodedLength; rw [fin_ok href]

/-- The registers at label 90. -/
def viewEnd (C : Call) : V := fun e _ => regsOf (coreL C e)

/-- The `COPY_OUT` of label 60. -/
theorem copy60 : CopyAt 0xec6 where
  l0 := at_276
  l1 := at_27a
  l2 := at_27e
  l3 := at_282
  l4 := at_286
  l5 := at_28a
  l6 := at_28c
  l7 := at_290
  l8 := at_294
  l9 := at_296
  l10 := at_298
  l11 := at_29a
  span := by have := span_ge; omega
  even := by decide
  small := by decide

/-- The steps of label 60. -/
def steps60 (C : Call) (e0 c a : Nat) : Nat :=
  if (nodeRec (D C.m C.a) e0).sszSize = 0 then 2 + (5 + steps70 C e0 a 0 c (writes C.m C.a))
  else if (nodeRec (D C.m C.a) e0).kind ≤ kindBoolean then
    5 + (2 + copySteps (writes C.m C.a) (c * (nodeRec (D C.m C.a) e0).sszSize) + 1)
  else 5 + steps65 C e0 a 0 c

theorem regsOf_cases {l : List (Nat × Addr)} {x : Reg} {v : Addr} (h : regsOf l x = some v) :
    ∃ p ∈ l, x = BitVec.ofNat 5 p.1 ∧ v = p.2 := by
  unfold regsOf at h
  induction l with
  | nil => simp at h
  | cons p l ih =>
    obtain ⟨n, w⟩ := p
    simp only [List.lookup_cons] at h
    split at h
    · next e =>
      simp only [Option.some.injEq] at h
      refine ⟨(n, w), List.mem_cons_self, ?_, h.symm⟩
      simp only [beq_iff_eq] at e
      show x = BitVec.ofNat 5 n
      rw [← e, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · obtain ⟨q, hq, h1, h2⟩ := ih h
      exact ⟨q, List.mem_cons_of_mem _ hq, h1, h2⟩

theorem lt64_of_le {x n : Nat} (h : 4 * x ≤ n) (hn : n < 2 ^ 64) : x < 2 ^ 62 := by omega

section
variable {C : Call} (IH : IHyp C) (hBl : frameBytes * levels C.m C.a ≤ C.B) (hBb : C.B ≤ bound)
  (href : entry C.m C.a) {e0 c a : Nat}
  (hb : encBody (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) = .elems e0 c a) (hc64 : c < 2 ^ 64)
include IH hBl hBb href hb hc64

theorem body60 :
    RunG C 0xeae (view60 C ((D C.m C.a).nodeAddr e0) c a) (fun e m' => Inv C e m' .empty (fun _ => False))
      0xf80 (viewEnd C) (fun e m' => Inv C e m' (Wfin C) (fun _ => False)) (steps60 C e0 c a) := by
  have hel := elem_lt href hb
  obtain ⟨na8, naF⟩ := nodeAddr_al href hel
  have sp := span_ge
  have hfit : out C.m C.a + encodedLength C.m C.a < 2 ^ 64 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := id href; exact h
  have hstep := step_elems (child := encWalk (D C.m C.a) C.m (fuelC (D C.m C.a))) hb .empty
  have hssz : u64At C.m ((D C.m C.a).nodeAddr e0 + 24) = (nodeRec (D C.m C.a) e0).sszSize := rfl
  have hkind : u64At C.m ((D C.m C.a).nodeAddr e0 + 0) = (nodeRec (D C.m C.a) e0).kind := rfl
  have ssz64 : (nodeRec (D C.m C.a) e0).sszSize < 2 ^ 64 := by rw [← hssz]; exact ssz_child_level.u64_lt _ _
  have kind64 : (nodeRec (D C.m C.a) e0).kind < 2 ^ 64 := by rw [← hkind]; exact ssz_child_level.u64_lt _ _
  have L1 := G.ldp at_25e (by omega) (by decide) (by decide) (C := C) (R := view60 C ((D C.m C.a).nodeAddr e0) c a)
    (M := fun e m' => Inv C e m' .empty (fun _ => False)) (vb := ofN ((D C.m C.a).nodeAddr e0))
    (x := (D C.m C.a).nodeAddr e0 + 24) (N' := 0xeb2) (fun _ _ _ => rfl) (by addrEq) (by omega) (by omega)
    (node_nc href hel (k := 24) (by omega)) Inv.any
  rw [hssz] at L1
  by_cases hs : (nodeRec (D C.m C.a) e0).sszSize = 0
  · -- variable-size entries
    have h4c : 4 * c ≤ encodedLength C.m C.a := by
      by_cases hc0 : c = 0
      · omega
      · have hpc : ParentCall C.m C.a e0 (nestSlot C.m a 0)
            (nestPre C.m (encWalk (D C.m C.a) C.m (fuelC (D C.m C.a))) e0 c a 0 .empty) := .elemVar hb hs (by omega)
        obtain ⟨cb, -, -, -, hroom, -⟩ := child_walk href hpc
        rw [nestPre_eq, patch_size' (W70 C e0 c a 0) (4 * 0) _ (by rw [W70_zero]; omega), W70_zero] at hroom; omega
    have hc62 := lt64_of_le h4c (by omega)
    have S := (RunG.mono (L1.trans (G.brT at_262 (by omega) (by decide) (T := 0xf12)
        (vx := fun _ _ => ofN (nodeRec (D C.m C.a) e0).sszSize) (vy := fun _ _ => 0)
        (fun _ _ _ => by simp [upd]) (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
        (fun _ _ _ => by simp [hs, Branch.taken]) (by decide)))
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun e m' _ => by unfold view60 coreL; wk) (fun _ _ _ _ h => h)).trans
      (body70 IH hBl hBb href hb hs hc62)
    refine (RunG.mono S (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun e m' _ => by unfold viewEnd coreL; wk) ?_).le ?_
    · intro e m' g mem I
      have : W70 C e0 c a c = Wfin C := by
        rw [Wfin, hstep, elems_nest _ hs]; rfl
      rw [← this]; exact I
    · unfold steps60; rw [if_pos hs]
  have L2 := ((L1.trans (G.brF at_262 (by omega) (by decide)
      (vx := fun _ _ => ofN (nodeRec (D C.m C.a) e0).sszSize) (vy := fun _ _ => 0)
      (fun _ _ _ => by simp [upd]) (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
      (fun _ _ _ => by simp only [Branch.taken, beq_eq_false_iff_ne]; exact ofN_ne0 (by omega) ssz64))).trans
    (G.ldp at_266 (by omega) (by decide) (by decide) (vb := ofN ((D C.m C.a).nodeAddr e0))
      (x := (D C.m C.a).nodeAddr e0 + 0)
      (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl) (by rw [add0]; rfl)
      (by omega) (by omega) (node_nc href hel (k := 0) (by omega)) Inv.any)).trans
    (G.li at_26a (by omega) (by decide) (by decide) (N' := 0xebc))
  rw [hkind] at L2
  by_cases hk : (nodeRec (D C.m C.a) e0).kind ≤ kindBoolean
  · -- packed basic entries
    obtain ⟨hcs, hsp⟩ := elems_basic_in href.1.1 (entry_parts href).2.1 hb hs hk
    have hcs' : a + c * (nodeRec (D C.m C.a) e0).sszSize < 2 ^ 64 := hcs
    have hW : Wfin C = .empty ++ bytesAt C.m a (c * (nodeRec (D C.m C.a) e0).sszSize) := by
      rw [Wfin, hstep]; simp [encElems, hs, hk]
    have hlen : ByteArray.empty.size + c * (nodeRec (D C.m C.a) e0).sszSize ≤ encodedLength C.m C.a := by
      rw [len_fin href, hW, ByteArray.size_append, bytesAt_size]
    have L3 := ((L2.trans (G.brF at_26c (by omega) (by decide) (vx := fun _ _ => 2)
        (vy := fun _ _ => ofN (nodeRec (D C.m C.a) e0).kind)
        (fun _ _ _ => by simp [upd]) (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply])
        (fun _ _ _ => by
          simp only [Branch.taken, BitVec.ult, toNat_of kind64]
          simp only [decide_eq_false_iff_not]; unfold kindBoolean at hk; simp; omega))).trans
      (G.mul at_270 (by omega) (by decide) (by decide) (vx := fun _ _ => ofN c)
        (vy := fun _ _ => ofN (nodeRec (D C.m C.a) e0).sszSize)
        (val := fun _ _ => ofN (c * (nodeRec (D C.m C.a) e0).sszSize))
        (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
        (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply])
        (fun _ _ _ => by rw [toNat_of hc64, toNat_of ssz64]))).trans
      (G.mv at_274 (by omega) (by decide) (by decide) (vy := fun _ _ => ofN a) (N' := 0xec6)
        (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl))
    have L4 := L3.trans (copy_out copy60 (R' := viewEnd C) href
      (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
      (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
      (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
      (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; try rfl)
      (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; try rfl)
      (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; try rfl)
      (fun e m' _ x v hx => by
        obtain ⟨p, hp, rfl, rfl⟩ := regsOf_cases hx
        simp only [coreL, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          refine ⟨by simp (config := {decide := true}) [upd, Function.update_apply]; try rfl, by simp (config := {decide := true})⟩)
      (inSpan_pub href hsp) hlen)
    refine (L4.trans (G.jump at_29c (by omega) (by decide) (T := 0xf80) (by decide))).le ?_
      |> fun h => RunG.mono h (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
        (fun e m' g mem I => by rw [hW]; exact I)
    unfold steps60; rw [if_neg hs, if_pos hk]; unfold D; omega
  · -- fixed-size composite entries
    have e65 : view65 C ((D C.m C.a).nodeAddr e0) c a (nodeRec (D C.m C.a) e0).memSize 0 =
        view60 C ((D C.m C.a).nodeAddr e0) c a := by
      funext e m'; simp [view65, view60]
    have L65 := loop65 IH hBl hBb href hb hs hk hc64 (H := fun _ => False) c 0 (by omega) (by omega)
    rw [e65] at L65
    have S := (RunG.mono (L2.trans (G.brT at_26c (by omega) (by decide) (T := 0xeee) (vx := fun _ _ => 2)
        (vy := fun _ _ => ofN (nodeRec (D C.m C.a) e0).kind)
        (fun _ _ _ => by simp [upd]) (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply])
        (fun _ _ _ => by
          simp only [Branch.taken, BitVec.ult, toNat_of kind64]
          unfold kindBoolean at hk; simp; omega) (by decide)))
      (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun e m' _ => by unfold view60 coreL; wk)
      (fun _ _ _ _ h => h)).trans L65
    refine (RunG.mono S (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun e m' _ => by unfold viewEnd coreL view65; wk)
      (fun e m' g mem I => ?_)).le ?_
    · have : elemPre (D C.m C.a) (encWalk (D C.m C.a) C.m (fuelC (D C.m C.a))) e0 a c .empty = Wfin C := by
        rw [Wfin, hstep, elems_comp _ hs hk]; rfl
      rw [← this]; exact I
    · unfold steps60; rw [if_neg hs, if_neg hk]

end

end Ssz.RISCV64.ssz_encode_value
