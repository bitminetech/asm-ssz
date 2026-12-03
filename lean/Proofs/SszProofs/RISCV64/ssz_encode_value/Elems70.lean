import SszProofs.RISCV64.ssz_encode_value.Store32

/-! Label 70 of `ssz_encode_value` (offsets 0x2ac to 0x30e): `count` entries of a variable
size type. The offset table is first left as holes (`cursor.out` moves past `4 count`
bytes); entry `k` then writes its offset (write mode) and encodes the nested value at
`walkFrom k a`. The loop state before entry `k` is `nestBefore … k`. -/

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

theorem nestBefore_succ (m : Bytes) (child : EncChild) (e c a k : Nat) (out : ByteArray) :
    nestBefore m child e c a (k + 1) out = nestStep m child e a out.size (nestBefore m child e c a k out) k := by
  unfold nestBefore; rw [List.range_succ, List.foldl_append]; rfl

theorem nestPre_eq (m : Bytes) (child : EncChild) (e c a k : Nat) :
    nestPre m child e c a k .empty =
      patchOffset (nestBefore m child e c a k .empty) (4 * k) (nestBefore m child e c a k .empty).size := by
  unfold nestPre; simp

theorem nestBefore_ge (D : Descriptor) (m : Bytes) (e c a k : Nat) :
    4 * c ≤ (nestBefore m (encWalk D m (fuelC D)) e c a k .empty).size := by
  unfold nestBefore
  refine Nat.le_trans ?_ (fold_mono _ (fun o x => Nat.le_trans (patch_size _ _ _) (walk_size D m _ _ _ _)) _ _)
  simp [holeBytes, ByteArray.size]

/-- The `SER_CHILD` of label 72. -/
theorem call72 : CallAt 0x2f2 25 25 23 (ofN formNested) 0xfffffffffffffcfe where
  l0 := at_2f2
  l1 := at_2f4
  l2 := at_2f6
  l3 := at_2f8
  l4 := at_2fa
  l5 := at_2fc
  l6 := at_2fe
  l7 := at_300
  l8 := at_302
  target := by decide
  span := by have := span_ge; omega
  even := by decide
  small := by decide

/-- The `STORE32` of label 70. -/
theorem st72 : St32At 0x2d6 where
  l0 := at_2d6
  l1 := at_2da
  l2 := at_2de
  l3 := at_2e2
  l4 := at_2e6
  l5 := at_2ea
  l6 := at_2ee
  span := by have := span_ge; omega
  even := by decide
  small := by decide

/-- The loop view before entry `k`. -/
def view70 (C : Call) (ne c a k : Nat) : V := fun e _ =>
  regsOf (coreL C e ++ [(23, ofN ne), (24, ofN c), (25, ofN (walkFrom C.m k a)), (26, ofN (out C.m C.a)),
    (22, ofN k)])

/-- The holes before entry `k`: the offsets of entries `k` and on. -/
def holes70 (c k : Nat) : Nat → Prop := fun i => 4 * k ≤ i ∧ i < 4 * c

abbrev W70 (C : Call) (e0 c a k : Nat) : ByteArray :=
  nestBefore C.m (encWalk (D C.m C.a) C.m (fuelC (D C.m C.a))) e0 c a k .empty

/-- The steps of one entry. -/
def step70 (C : Call) (e0 a k : Nat) (w : Bool) : Nat :=
  (if w then 27 else 16) + stepsFor (cbLen C e0 (nestSlot C.m a k))
    (Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D C.m C.a) e0)

theorem ofN_sub_add (a b : Nat) : ofN (a + b) - ofN a = ofN b := by
  rw [BitVec.ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]

theorem ofN_shl2 {k : Nat} (hk : k < 2 ^ 62) : ofN k <<< (2 : BitVec 6).toNat = ofN (4 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have : (2 : BitVec 6).toNat = 2 := rfl
  rw [this, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]; omega

theorem geu_false {k c : Nat} (h : k < c) (hc : c < 2 ^ 64) : Branch.geu.taken (ofN k) (ofN c) = false := by
  simp only [Branch.taken, BitVec.ult, toNat_of hc, toNat_of (by omega : k < 2 ^ 64)]; simp [h]

theorem geu_true {k c : Nat} (h : c ≤ k) (hk : k < 2 ^ 64) : Branch.geu.taken (ofN k) (ofN c) = true := by
  simp only [Branch.taken, BitVec.ult, toNat_of hk, toNat_of (by omega : c < 2 ^ 64)]; simp; omega

section
variable {C : Call} (IH : IHyp C) (hBl : frameBytes * levels C.m C.a ≤ C.B) (hBb : C.B ≤ bound)
  (href : entry C.m C.a) {e0 c a : Nat}
  (hb : encBody (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) = .elems e0 c a)
  (hs : (nodeRec (D C.m C.a) e0).sszSize = 0) (hc64 : c < 2 ^ 62)
include IH hBl hBb href hb hs hc64

/-- One entry, write mode. -/
theorem iter70w (hw : writes C.m C.a = true) {k : Nat} (hk : k < c) :
    RunG C 0x2bc (view70 C ((D C.m C.a).nodeAddr e0) c a k) (fun e m' => Inv C e m' (W70 C e0 c a k) (holes70 c k))
      0x2bc (view70 C ((D C.m C.a).nodeAddr e0) c a (k + 1))
      (fun e m' => Inv C e m' (W70 C e0 c a (k + 1)) (holes70 c (k + 1))) (step70 C e0 a k true) := by
  have hel := elem_lt href hb
  obtain ⟨na8, naF⟩ := nodeAddr_al href hel
  have sp := span_ge
  have hfit : out C.m C.a + encodedLength C.m C.a < 2 ^ 64 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := id href; exact h
  obtain ⟨hv, hsv, pb, hpb⟩ := entry_parts href
  obtain ⟨h8, hspan, hwk, hwfit⟩ := elems_var_in hv hsv hpb hb hs hk
  have hpc : ParentCall C.m C.a e0 (nestSlot C.m a k) (nestPre C.m (encWalk (D C.m C.a) C.m (fuelC (D C.m C.a))) e0 c a k .empty) :=
    .elemVar hb hs hk
  obtain ⟨cb, -, -, -, hroom, -⟩ := child_walk href hpc
  have hal : walkFrom C.m k a % 8 = 0 := by
    have := (child_slot href hpc).1.2.2.1
    unfold Ssz.Contract.L0.SlotAligned at this
    simp only [nestSlot, formNested, formPlace] at this
    exact this.1
  have hge : 4 * c ≤ (W70 C e0 c a k).size := nestBefore_ge (D C.m C.a) C.m e0 c a k
  have hWs : (W70 C e0 c a k).size ≤ encodedLength C.m C.a := by
    rw [nestPre_eq, patch_size' (W70 C e0 c a k) (4 * k) _ (by omega)] at hroom; omega
  have hwv := wr_val href
  rw [hw] at hwv
  have hat : 4 * k + 4 ≤ (W70 C e0 c a k).size := by omega
  have hpre : nestPre C.m (encWalk (D C.m C.a) C.m (fuelC (D C.m C.a))) e0 c a k .empty =
      patchOffset (W70 C e0 c a k) (4 * k) (W70 C e0 c a k).size := nestPre_eq _ _ _ _ _ _
  have hpub8 : PubNc C.m C.a (walkFrom C.m k a) 8 := fun i hi =>
    inSpan_pub href ⟨by omega, fun q hq => hspan.2 q (by unfold Within at *; omega)⟩ i hi
  have S1 := (((G.brF at_2bc (by omega) (by decide) (C := C)
      (R := view70 C ((D C.m C.a).nodeAddr e0) c a k) (M := fun e m' => Inv C e m' (W70 C e0 c a k) (holes70 c k))
      (vx := fun _ _ => ofN k) (vy := fun _ _ => ofN c) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => geu_false hk (by omega))).trans
    (G.ldp at_2c0 (by omega) (by decide) (by decide) (vb := ofN C.a.ctx) (x := C.a.ctx + 16)
      (fun _ _ _ => rfl) (by addrEq) (by have := ctx_facts href; omega) (by have := ctx_facts href; omega)
      (ctx_pub href (k := 16) (by omega)) Inv.any)).trans
    (G.brF at_2c4 (by omega) (by decide) (vx := fun _ _ => ofN (ctxWrite C.m C.a.ctx)) (vy := fun _ _ => 0)
      (fun _ _ _ => by simp [upd]; rfl) (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
      (fun _ _ _ => by simp [hwv, Branch.taken]))).trans
    (G.ld at_2c8 (by omega) (by decide) (by decide) (vb := ofN C.a.cursor) (N' := 0x2cc)
      (val := fun _ _ => ofN (out C.m C.a + (W70 C e0 c a k).size))
      (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
      (fun _ _ _ => cur_al href) (fun e m' g => by rw [add0]; exact g.canRCur)
      (fun e m' g mem I => by rw [add0]; exact I.cur64 g) (fun e m' g => by rw [add0]; exact g.qCurR))
  have S2 := ((S1.trans (G.sub at_2cc (by omega) (by decide) (by decide)
      (vx := fun _ _ => ofN (out C.m C.a + (W70 C e0 c a k).size)) (vy := fun _ _ => ofN (out C.m C.a))
      (val := fun _ _ => ofN (W70 C e0 c a k).size)
      (fun _ _ _ => by simp [upd]) (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
      (fun _ _ _ => ofN_sub_add _ _))).trans
    (G.slli at_2d0 (by omega) (by decide) (by decide) (vx := fun _ _ => ofN k) (val := fun _ _ => ofN (4 * k))
      (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
      (fun _ _ _ => ofN_shl2 (by omega)))).trans
    (G.add at_2d4 (by omega) (by decide) (by decide) (vx := fun _ _ => ofN (4 * k)) (vy := fun _ _ => ofN (out C.m C.a))
      (val := fun _ _ => ofN (out C.m C.a + 4 * k)) (N' := 0x2d6) (fun _ _ _ => by simp [upd])
      (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
      (fun _ _ _ => by rw [Nat.add_comm, BitVec.ofNat_add]))
  have S3 := (RunG.mono S2 (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
      (M0 := fun e m' => Inv C e m' (patchOffset (W70 C e0 c a k) (4 * k) (W70 C e0 c a k).size) (holes70 c k))
      (fun e m' g mem I => I.patch hat fun i h1 h2 => ⟨h1, by omega⟩)).trans
    (store32 st72 href hw hat hWs (by omega) (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply])
      (fun _ _ _ => by simp [upd]))
  have hpc' : ParentCall C.m C.a e0 (nestSlot C.m a k) (patchOffset (W70 C e0 c a k) (4 * k) (W70 C e0 c a k).size) :=
    hpre ▸ hpc
  have S4 := S3.trans (serG IH hBl hBb call72 (t := nestSlot C.m a k) hpc'
    ⟨show walkFrom C.m k a < 2 ^ 64 by omega, show walkFrom C.m k a < 2 ^ 64 by omega, show 1 < 2 ^ 64 by decide⟩
    (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
    (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
    (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
    (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
    (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
    (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl) (by decide))
  have S5 := (((S4.trans (G.ldp at_306 (by omega) (by decide) (by decide) (vb := ofN (walkFrom C.m k a))
      (x := walkFrom C.m k a) (fun _ _ _ => by rw [keepV_of (by decide)]; simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
      (by rw [add0]) hal (by omega) hpub8 (fun _ _ _ I => ⟨_, _, I⟩))).trans
    (G.add at_30a (by omega) (by decide) (by decide) (vx := fun _ _ => ofN (walkFrom C.m k a))
      (vy := fun _ _ => ofN (u64At C.m (walkFrom C.m k a))) (val := fun _ _ => ofN (walkFrom C.m (k + 1) a))
      (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply, keepV_of]; rfl)
      (fun _ _ _ => by simp [upd]) (fun _ _ _ => by rw [hwk, BitVec.ofNat_add]))).trans
    (G.addi at_30c (by omega) (by decide) (by decide) (v := fun _ _ => ofN k) (val := fun _ _ => ofN (k + 1))
      (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply, keepV_of]; rfl)
      (fun _ _ _ => by addrEq))).trans
    (G.jump at_30e (by omega) (by decide) (T := 0x2bc) (by decide))
  refine (RunG.mono S5 (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) ?_ ?_).le ?_
  · intro e m' _
    unfold view70 coreL; wk
  · intro e m' g mem I
    have hW1 : W70 C e0 c a (k + 1) = encWalk (D C.m C.a) C.m (fuelC (D C.m C.a)) e0 (nestSlot C.m a k)
        (patchOffset (W70 C e0 c a k) (4 * k) (W70 C e0 c a k).size) := by
      show nestBefore _ _ _ _ _ (k + 1) _ = _
      rw [nestBefore_succ]; unfold nestStep; simp
    rw [hW1]
    exact I.holes fun i h => ⟨by have := h.2; have := h.1.1; omega, h.1.2⟩
  · unfold step70; simp only [if_true]; omega

/-- One entry, measure mode. -/
theorem iter70m (hw : writes C.m C.a = false) {k : Nat} (hk : k < c) :
    RunG C 0x2bc (view70 C ((D C.m C.a).nodeAddr e0) c a k) (fun e m' => Inv C e m' (W70 C e0 c a k) (holes70 c k))
      0x2bc (view70 C ((D C.m C.a).nodeAddr e0) c a (k + 1))
      (fun e m' => Inv C e m' (W70 C e0 c a (k + 1)) (holes70 c (k + 1))) (step70 C e0 a k false) := by
  have hel := elem_lt href hb
  obtain ⟨na8, naF⟩ := nodeAddr_al href hel
  have sp := span_ge
  obtain ⟨hv, hsv, pb, hpb⟩ := entry_parts href
  obtain ⟨h8, hspan, hwk, hwfit⟩ := elems_var_in hv hsv hpb hb hs hk
  have hpc : ParentCall C.m C.a e0 (nestSlot C.m a k) (nestPre C.m (encWalk (D C.m C.a) C.m (fuelC (D C.m C.a))) e0 c a k .empty) :=
    .elemVar hb hs hk
  have hal : walkFrom C.m k a % 8 = 0 := by
    have := (child_slot href hpc).1.2.2.1
    unfold Ssz.Contract.L0.SlotAligned at this
    simp only [nestSlot, formNested, formPlace] at this
    exact this.1
  have hge : 4 * c ≤ (W70 C e0 c a k).size := nestBefore_ge (D C.m C.a) C.m e0 c a k
  have hwv := wr_val href
  rw [hw] at hwv
  have hat : 4 * k + 4 ≤ (W70 C e0 c a k).size := by omega
  have hpre : nestPre C.m (encWalk (D C.m C.a) C.m (fuelC (D C.m C.a))) e0 c a k .empty =
      patchOffset (W70 C e0 c a k) (4 * k) (W70 C e0 c a k).size := nestPre_eq _ _ _ _ _ _
  have hpub8 : PubNc C.m C.a (walkFrom C.m k a) 8 := fun i hi =>
    inSpan_pub href ⟨by omega, fun q hq => hspan.2 q (by unfold Within at *; omega)⟩ i hi
  have hpc' : ParentCall C.m C.a e0 (nestSlot C.m a k) (patchOffset (W70 C e0 c a k) (4 * k) (W70 C e0 c a k).size) :=
    hpre ▸ hpc
  have S1 := ((G.brF at_2bc (by omega) (by decide) (C := C)
      (R := view70 C ((D C.m C.a).nodeAddr e0) c a k) (M := fun e m' => Inv C e m' (W70 C e0 c a k) (holes70 c k))
      (vx := fun _ _ => ofN k) (vy := fun _ _ => ofN c) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => geu_false hk (by omega))).trans
    (G.ldp at_2c0 (by omega) (by decide) (by decide) (vb := ofN C.a.ctx) (x := C.a.ctx + 16)
      (fun _ _ _ => rfl) (by addrEq) (by have := ctx_facts href; omega) (by have := ctx_facts href; omega)
      (ctx_pub href (k := 16) (by omega)) Inv.any)).trans
    (G.brT at_2c4 (by omega) (by decide) (vx := fun _ _ => ofN (ctxWrite C.m C.a.ctx)) (vy := fun _ _ => 0)
      (T := 0x2f2) (fun _ _ _ => by simp [upd]; rfl)
      (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
      (fun _ _ _ => by simp [hwv, Branch.taken]) (by decide))
  have S4 := (RunG.mono S1 (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
      (M0 := fun e m' => Inv C e m' (patchOffset (W70 C e0 c a k) (4 * k) (W70 C e0 c a k).size) (holes70 c k))
      (fun e m' g mem I => (I.measure hw (holes70 c k)).patch hat fun i h1 h2 => ⟨h1, by omega⟩)).trans
    (serG IH hBl hBb call72 (t := nestSlot C.m a k) hpc'
    ⟨show walkFrom C.m k a < 2 ^ 64 by omega, show walkFrom C.m k a < 2 ^ 64 by omega, show 1 < 2 ^ 64 by decide⟩
    (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
    (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
    (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
    (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
    (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
    (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl) (by decide))
  have S5 := (((S4.trans (G.ldp at_306 (by omega) (by decide) (by decide) (vb := ofN (walkFrom C.m k a))
      (x := walkFrom C.m k a) (fun _ _ _ => by rw [keepV_of (by decide)]; simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
      (by rw [add0]) hal (by omega) hpub8 (fun _ _ _ I => ⟨_, _, I⟩))).trans
    (G.add at_30a (by omega) (by decide) (by decide) (vx := fun _ _ => ofN (walkFrom C.m k a))
      (vy := fun _ _ => ofN (u64At C.m (walkFrom C.m k a))) (val := fun _ _ => ofN (walkFrom C.m (k + 1) a))
      (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply, keepV_of]; rfl)
      (fun _ _ _ => by simp [upd]) (fun _ _ _ => by rw [hwk, BitVec.ofNat_add]))).trans
    (G.addi at_30c (by omega) (by decide) (by decide) (v := fun _ _ => ofN k) (val := fun _ _ => ofN (k + 1))
      (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply, keepV_of]; rfl)
      (fun _ _ _ => by addrEq))).trans
    (G.jump at_30e (by omega) (by decide) (T := 0x2bc) (by decide))
  refine (RunG.mono S5 (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) ?_ ?_).le ?_
  · intro e m' _
    unfold view70 coreL; wk
  · intro e m' g mem I
    have hW1 : W70 C e0 c a (k + 1) = encWalk (D C.m C.a) C.m (fuelC (D C.m C.a)) e0 (nestSlot C.m a k)
        (patchOffset (W70 C e0 c a k) (4 * k) (W70 C e0 c a k).size) := by
      show nestBefore _ _ _ _ _ (k + 1) _ = _
      rw [nestBefore_succ]; unfold nestStep; simp
    rw [hW1]
    exact I.measure hw _
  · unfold step70; simp only [Bool.false_eq_true, if_false]; omega

end

end Ssz.RISCV64.ssz_encode_value
