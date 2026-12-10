import SszProofs.RISCV64.ssz_encode_value.Chk

/-! Label 70 of `ssz_encode_value` (offsets 0x12d2 to 0x133e): `count` entries of a variable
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
theorem call72 : CallAt 0x1320 25 25 23 (ofN formNested) 0xfffffffffffffce0 where
  l0 := at_310
  l1 := at_312
  l2 := at_314
  l3 := at_316
  l4 := at_318
  l5 := at_31a
  l6 := at_31c
  l7 := at_31e
  l8 := at_320
  target := by decide
  span := by have := span_ge; omega
  even := by decide
  small := by decide

/-- The `STORE32` of label 70. -/
theorem st72 : St32At 0x1304 where
  l0 := at_2f4
  l1 := at_2f8
  l2 := at_2fc
  l3 := at_300
  l4 := at_304
  l5 := at_308
  l6 := at_30c
  span := by have := span_ge; omega
  even := by decide
  small := by decide

/-- The loop view before entry `k`. -/
def view70 (C : Call) (ne c a k : Nat) : V := fun e _ =>
  regsOf (coreL C e ++ [(23, ofN ne), (24, ofN c), (25, ofN (walkFrom C.m k a)), (26, ofN (out C.m C.a)),
    (22, ofN k)])

/-- The holes before entry `k`: the offsets of entries `k` and on. -/
def holes70 (c k : Nat) : Nat → Prop := fun i => 4 * k ≤ i ∧ i < 4 * c

/-- The steps of one entry. -/
def step70 (C : Call) (e0 a k : Nat) (w : Bool) : Nat :=
  (if w then 35 else 26) + stepsFor (cbLen C e0 (nestSlot C.m a k))
    (Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D C.m C.a) e0)

theorem ofN_shl2 {k : Nat} (hk : k < 2 ^ 62) : ofN k <<< (2 : BitVec 6).toNat = ofN (4 * k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have : (2 : BitVec 6).toNat = 2 := rfl
  rw [this, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64)]; omega

theorem geu_false {k c : Nat} (h : k < c) (hc : c < 2 ^ 64) : Branch.geu.taken (ofN k) (ofN c) = false := by
  simp only [Branch.taken, BitVec.ult, toNat_of hc, toNat_of (by omega : k < 2 ^ 64)]; simp [h]

theorem geu_true {k c : Nat} (h : c ≤ k) (hk : k < 2 ^ 64) : Branch.geu.taken (ofN k) (ofN c) = true := by
  simp only [Branch.taken, BitVec.ult, toNat_of hk, toNat_of (by omega : c < 2 ^ 64)]; simp; omega

theorem tail_view70 (C : Call) (ne c a k : Nat) : Tail C (view70 C ne c a k) :=
  fun _ _ _ => ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem Tail.keepV {C : Call} {R : V} (T : Tail C R) : Tail C (keepV R) := by
  intro e m' g
  obtain ⟨a, b, c, d, f⟩ := T e m' g
  simp only [keepV_of (by decide : KeepReg 0), keepV_of (by decide : KeepReg 2), keepV_of (by decide : KeepReg 8),
    keepV_of (by decide : KeepReg 27), keepV_of (by decide : KeepReg 19)]
  exact ⟨a, b, c, d, f⟩

theorem afterM_any {C : Call} {W : ByteArray} {H : Nat → Prop} {j : Nat} {t : SlotRef} :
    ∀ e m', Good C e m' → ∀ mem, afterM C W H j t e m' mem → AnyInv C e m' mem := by
  intro e m' g mem I
  cases h : okOf C j t
  · exact ⟨_, _, I.2 h⟩
  · exact ⟨_, _, I.1 h⟩

section
variable {C : Call} (IH : IHyp C) (hBl : frameBytes * levels C.m C.a ≤ C.B) (hBb : C.B ≤ bound)
  (href : entry C.m C.a) {e0 c a : Nat}
  (hb : encBody (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) = .elems e0 c a)
  (hs : (nodeRec (D C.m C.a) e0).sszSize = 0) (hc64 : c < 2 ^ 62)
include IH hBl hBb href hb hs hc64

/-- The call of entry `k`, its status check and the pointer move (0x1320 to the loop head). -/
theorem call70 {k : Nat} (hk : k < c) {H' : Nat → Prop}
    (hpc' : ParentCall C.m C.a e0 (nestSlot C.m a k) (patchOffset (W70 C e0 c a k) (4 * k) (W70 C e0 c a k).size))
    (hal : walkFrom C.m k a % 8 = 0) (hpub8 : PubNc C.m C.a (walkFrom C.m k a) 8)
    (hwk : u64At C.m (walkFrom C.m k a) + walkFrom C.m k a = walkFrom C.m (k + 1) a)
    (hwb : walkFrom C.m k a < 2 ^ 64) :
    RunO C (okOf C e0 (nestSlot C.m a k) = true) 0x1320 (view70 C ((D C.m C.a).nodeAddr e0) c a k)
      (fun e m' => Inv C e m' (patchOffset (W70 C e0 c a k) (4 * k) (W70 C e0 c a k).size) H')
      0x12e2 (view70 C ((D C.m C.a).nodeAddr e0) c a (k + 1))
      (fun e m' => Inv C e m' (encWalk (D C.m C.a) C.m (fuelC (D C.m C.a)) e0 (nestSlot C.m a k)
        (patchOffset (W70 C e0 c a k) (4 * k) (W70 C e0 c a k).size)) H')
      (8 + (1 + stepsFor (cbLen C e0 (nestSlot C.m a k))
        (Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D C.m C.a) e0)) + 3 + 4) := by
  have sp := span_ge
  have S1 := serG IH hBl hBb call72 (t := nestSlot C.m a k) (R := view70 C ((D C.m C.a).nodeAddr e0) c a k) (H := H') hpc'
    ⟨show walkFrom C.m k a < 2 ^ 64 by omega, show walkFrom C.m k a < 2 ^ 64 by omega, show 1 < 2 ^ 64 by decide⟩
    (fun _ _ _ => by simp (config := {decide := true}) [view70, coreL, regsOf, List.lookup]; try rfl) (fun _ _ _ => by simp (config := {decide := true}) [view70, coreL, regsOf, List.lookup]; try rfl) (fun _ _ _ => by simp (config := {decide := true}) [view70, coreL, regsOf, List.lookup]; try rfl) (fun _ _ _ => by simp (config := {decide := true}) [view70, coreL, regsOf, List.lookup]; try rfl) (fun _ _ _ => by simp (config := {decide := true}) [view70, coreL, regsOf, List.lookup]; try rfl) (fun _ _ _ => by simp (config := {decide := true}) [view70, coreL, regsOf, List.lookup]; try rfl) (by decide)
  have T1 : Tail C (afterV C (keepV (view70 C ((D C.m C.a).nodeAddr e0) c a k)) e0 (nestSlot C.m a k)) :=
    ((tail_view70 C _ c a k).keepV).upd (by decide) (by decide) (by decide) (by decide) (by decide) _
  have S2 := brNe280 (C := C) at_324 (by omega) (by decide) (by decide) T1
    (M := afterM C (patchOffset (W70 C e0 c a k) (4 * k) (W70 C e0 c a k).size) H' e0 (nestSlot C.m a k))
    afterM_any (v := statusOf C e0 (nestSlot C.m a k)) (fun _ _ _ => by simp [afterV, upd])
    (by unfold statusOf; split <;> decide) (ok := okOf C e0 (nestSlot C.m a k) = true)
    (fun h => by unfold statusOf; rw [if_pos h]; rfl) (fun h => by unfold statusOf; rw [if_neg h]) (N' := 0x1010 + 0x326) (by omega)
  have Dg := (((G.ldp at_326 (by omega) (by decide) (by decide) (C := C)
      (R := afterV C (keepV (view70 C ((D C.m C.a).nodeAddr e0) c a k)) e0 (nestSlot C.m a k))
      (M := fun e m' => Inv C e m' (encWalk (D C.m C.a) C.m (fuelC (D C.m C.a)) e0 (nestSlot C.m a k)
        (patchOffset (W70 C e0 c a k) (4 * k) (W70 C e0 c a k).size)) H')
      (vb := ofN (walkFrom C.m k a))
      (x := walkFrom C.m k a) (fun _ _ _ => by simp (config := {decide := true}) [afterV, keepV_of, upd, Function.update_apply]; rfl)
      (by rw [add0]) hal (by omega) hpub8 (fun _ _ _ I => ⟨_, _, I⟩)).trans
    (G.add at_32a (by omega) (by decide) (by decide) (vx := fun _ _ => ofN (walkFrom C.m k a))
      (vy := fun _ _ => ofN (u64At C.m (walkFrom C.m k a))) (val := fun _ _ => ofN (walkFrom C.m (k + 1) a))
      (fun _ _ _ => by simp (config := {decide := true}) [afterV, upd, Function.update_apply, keepV_of]; rfl)
      (fun _ _ _ => by simp [upd]) (fun _ _ _ => by rw [← hwk, BitVec.ofNat_add, BitVec.add_comm]))).trans
    (G.addi at_32c (by omega) (by decide) (by decide) (v := fun _ _ => ofN k) (val := fun _ _ => ofN (k + 1))
      (fun _ _ _ => by simp (config := {decide := true}) [afterV, upd, Function.update_apply, keepV_of]; rfl)
      (fun _ _ _ => by addrEq))).trans
    (G.jump at_32e (by omega) (by decide) (T := 0x12e2) (by decide))
  have Dg' := RunG.mono Dg (R := afterV C (keepV (view70 C ((D C.m C.a).nodeAddr e0) c a k)) e0 (nestSlot C.m a k))
    (fun _ _ _ _ _ h => h) (fun e m' g mem I => I)
    (R0 := view70 C ((D C.m C.a).nodeAddr e0) c a (k + 1))
    (fun e m' _ => by unfold view70 coreL; wk) (fun _ _ _ _ h => h)
  refine (RunO.snoc (RunO.cons S1 S2) (fun hok => RunG.mono Dg' (fun _ _ _ _ _ h => h)
    (fun e m' g mem I => I.1 hok) (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h))).le (by omega)

/-- One entry of label 70: the check of its offset, the offset written (write mode), the call, the
status check and the move to the next entry. -/
theorem iter70 {k : Nat} (hk : k < c) :
    RunO C ((W70 C e0 c a k).size < 2 ^ 32 ∧ okOf C e0 (nestSlot C.m a k) = true) 0x12e2
      (view70 C ((D C.m C.a).nodeAddr e0) c a k) (fun e m' => Inv C e m' (W70 C e0 c a k) (holes70 c k))
      0x12e2 (view70 C ((D C.m C.a).nodeAddr e0) c a (k + 1))
      (fun e m' => Inv C e m' (W70 C e0 c a (k + 1)) (holes70 c (k + 1))) (step70 C e0 a k (writes C.m C.a)) := by
  have hel := elem_lt href hb
  obtain ⟨na8, naF⟩ := nodeAddr_al href hel
  have sp := span_ge
  have hfit : out C.m C.a + encodedLength C.m C.a < 2 ^ 64 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := id href; exact h
  obtain ⟨hv, hsv⟩ := entry_parts href
  obtain ⟨h8, hspan, hwk, hwfit⟩ := elems_var_in hv hsv hb hs hk
  have hpc : ParentCall C.m C.a e0 (nestSlot C.m a k) (nestPre C.m (encWalk (D C.m C.a) C.m (fuelC (D C.m C.a))) e0 c a k .empty) :=
    .elemVar hb hs hk
  obtain ⟨cb, ok, hok, -, hroom, -⟩ := child_walk href hpc
  have hal : walkFrom C.m k a % 8 = 0 := by
    have := (child_slot href hpc).1.2.2.1
    unfold Ssz.Contract.L0.SlotAligned at this
    simp only [nestSlot, formNested, formPlace] at this
    exact this.1
  have hge : 4 * c ≤ (W70 C e0 c a k).size := nestBefore_ge (D C.m C.a) C.m e0 c a k
  have hWs : (W70 C e0 c a k).size ≤ encodedLength C.m C.a := by
    rw [nestPre_eq, patch_size' (W70 C e0 c a k) (4 * k) _ (by omega)] at hroom; omega
  have hwv := wr_val href
  have hat : 4 * k + 4 ≤ (W70 C e0 c a k).size := by omega
  have hpre : nestPre C.m (encWalk (D C.m C.a) C.m (fuelC (D C.m C.a))) e0 c a k .empty =
      patchOffset (W70 C e0 c a k) (4 * k) (W70 C e0 c a k).size := nestPre_eq _ _ _ _ _ _
  have hpub8 : PubNc C.m C.a (walkFrom C.m k a) 8 := fun i hi =>
    inSpan_pub href ⟨by omega, fun q hq => hspan.2 q (by unfold Within at *; omega)⟩ i hi
  have hpc' : ParentCall C.m C.a e0 (nestSlot C.m a k) (patchOffset (W70 C e0 c a k) (4 * k) (W70 C e0 c a k).size) :=
    hpre ▸ hpc
  have hwk' : u64At C.m (walkFrom C.m k a) + walkFrom C.m k a = walkFrom C.m (k + 1) a := by rw [Nat.add_comm]; exact hwk.symm
  have hwb : walkFrom C.m k a < 2 ^ 64 := by omega
  -- the check of the offset
  have A := RunO.cons (G.brF at_2d2 (by omega) (by decide) (C := C)
      (R := view70 C ((D C.m C.a).nodeAddr e0) c a k) (M := fun e m' => Inv C e m' (W70 C e0 c a k) (holes70 c k))
      (vx := fun _ _ => ofN k) (vy := fun _ _ => ofN c) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
      (fun _ _ _ => geu_false hk (by omega)) (N' := 0x1010 + 0x2d6))
    (chkOffset (N := 0x1010 + 0x2d6) (rS := 26) (by decide) (by decide) at_2d6 at_2da at_2de at_2e2 (by decide)
      (by omega) (by decide) (tail_view70 C _ c a k) (fun _ _ _ => rfl) (by omega))
  -- the call and what follows, from the call's registers
  have CD := fun (H' : Nat → Prop) => call70 IH hBl hBb href hb hs hc64 hk (H' := H') hpc' hal hpub8 hwk' hwb
  by_cases hw : writes C.m C.a = true
  · -- write mode: the offset is stored
    have B := ((((G.ldp at_2e6 (by omega) (by decide) (by decide) (vb := ofN C.a.ctx) (x := C.a.ctx + 16) (C := C)
        (R := upd (upd (view70 C ((D C.m C.a).nodeAddr e0) c a k) 28 fun _ _ => ofN (W70 C e0 c a k).size) 7
          fun _ _ => ofN ((W70 C e0 c a k).size / 2 ^ 32))
        (M := fun e m' => Inv C e m' (W70 C e0 c a k) (holes70 c k))
        (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl) (by addrEq)
        (by have := ctx_facts href; omega) (by have := ctx_facts href; omega)
        (ctx_pub href (k := 16) (by omega)) Inv.any).trans
      (G.brF at_2ea (by omega) (by decide) (vx := fun _ _ => ofN (ctxWrite C.m C.a.ctx)) (vy := fun _ _ => 0)
        (fun _ _ _ => by simp [upd]; rfl) (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
        (fun _ _ _ => by rw [hwv, hw]; simp [Branch.taken]))).trans
      (G.slli at_2ee (by omega) (by decide) (by decide) (vx := fun _ _ => ofN k) (val := fun _ _ => ofN (4 * k))
        (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
        (fun _ _ _ => ofN_shl2 (by omega)))).trans
      (G.add at_2f2 (by omega) (by decide) (by decide) (vx := fun _ _ => ofN (4 * k)) (vy := fun _ _ => ofN (out C.m C.a))
        (val := fun _ _ => ofN (out C.m C.a + 4 * k)) (N' := 0x1304) (fun _ _ _ => by simp [upd])
        (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
        (fun _ _ _ => by rw [Nat.add_comm, BitVec.ofNat_add])))
    have B2 := (RunG.mono B (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ _ h => h)
        (M0 := fun e m' => Inv C e m' (patchOffset (W70 C e0 c a k) (4 * k) (W70 C e0 c a k).size) (holes70 c k))
        (fun e m' g mem I => I.patch hat fun i h1 h2 => ⟨h1, by omega⟩)).trans
      (store32 st72 href hw hat hWs (by omega) (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply])
        (fun _ _ _ => by simp [upd]))
    have B3 := RunG.mono B2 (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (R0 := view70 C ((D C.m C.a).nodeAddr e0) c a k) (fun e m' _ => by unfold view70 coreL; wk) (fun _ _ _ _ h => h)
    have CD' := (CD (fun i => holes70 c k i ∧ ¬(4 * k ≤ i ∧ i < 4 * k + 4)))
    refine ((RunO.snoc A (fun _ => B3)).trans (fun _ => RunO.mono CD' (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun _ _ _ _ _ h => h) (fun e m' g mem I => ?_))).le ?_
    · have hW1 : W70 C e0 c a (k + 1) = encWalk (D C.m C.a) C.m (fuelC (D C.m C.a)) e0 (nestSlot C.m a k)
          (patchOffset (W70 C e0 c a k) (4 * k) (W70 C e0 c a k).size) := by
        rw [W70_succ]; unfold nest70 nestStep; simp
      rw [hW1]
      exact I.holes fun i h => ⟨by have := h.2; have := h.1.1; omega, h.1.2⟩
    · unfold step70; simp only [hw, if_true]; omega
  · -- measure mode: the offset is not stored
    have hw' : writes C.m C.a = false := by simpa using hw
    have hwv' := hwv; rw [hw'] at hwv'
    have B := (G.ldp at_2e6 (by omega) (by decide) (by decide) (vb := ofN C.a.ctx) (x := C.a.ctx + 16) (C := C)
        (R := upd (upd (view70 C ((D C.m C.a).nodeAddr e0) c a k) 28 fun _ _ => ofN (W70 C e0 c a k).size) 7
          fun _ _ => ofN ((W70 C e0 c a k).size / 2 ^ 32))
        (M := fun e m' => Inv C e m' (W70 C e0 c a k) (holes70 c k))
        (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl) (by addrEq)
        (by have := ctx_facts href; omega) (by have := ctx_facts href; omega)
        (ctx_pub href (k := 16) (by omega)) Inv.any).trans
      (G.brT at_2ea (by omega) (by decide) (vx := fun _ _ => ofN (ctxWrite C.m C.a.ctx)) (vy := fun _ _ => 0)
        (T := 0x1320) (fun _ _ _ => by simp [upd]; rfl)
        (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
        (fun _ _ _ => by simp [hwv', Branch.taken]) (by decide))
    have B3 := RunG.mono B (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (R0 := view70 C ((D C.m C.a).nodeAddr e0) c a k) (fun e m' _ => by unfold view70 coreL; wk)
      (M0 := fun e m' => Inv C e m' (patchOffset (W70 C e0 c a k) (4 * k) (W70 C e0 c a k).size) (holes70 c k))
      (fun e m' g mem I => (I.measure hw' (holes70 c k)).patch hat fun i h1 h2 => ⟨h1, by omega⟩)
    have CD' := CD (holes70 c k)
    refine ((RunO.snoc A (fun _ => B3)).trans (fun _ => RunO.mono CD' (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h)
      (fun _ _ _ _ _ h => h) (fun e m' g mem I => ?_))).le ?_
    · have hW1 : W70 C e0 c a (k + 1) = encWalk (D C.m C.a) C.m (fuelC (D C.m C.a)) e0 (nestSlot C.m a k)
          (patchOffset (W70 C e0 c a k) (4 * k) (W70 C e0 c a k).size) := by
        rw [W70_succ]; unfold nest70 nestStep; simp
      rw [hW1]
      exact I.measure hw' _
    · unfold step70; simp only [hw', Bool.false_eq_true, if_false]; omega

end

end Ssz.RISCV64.ssz_encode_value
