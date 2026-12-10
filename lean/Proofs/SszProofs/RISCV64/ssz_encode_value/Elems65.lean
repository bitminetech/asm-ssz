import SszProofs.RISCV64.ssz_encode_value.Ser

/-! Label 65 of `ssz_encode_value` (offsets 0x12ae to 0x12d0): `count` entries of a fixed-size
composite type, each encoded in place by a recursive call. The loop state after `k`
entries is the reference's `elemPre … k`. -/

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

/-- The element node of a call that walks entries. -/
theorem elem_lt {m : Bytes} {a : Args} (he : entry m a) {e c v : Nat}
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems e c v) : e < (D m a).nodesCount := by
  obtain ⟨hv, hsv⟩ := entry_parts he
  obtain ⟨he', hk⟩ := elems_kind hsv hb
  obtain ⟨n, hn⟩ := Ssz.Proofs.Reference.MerkleLinks.node_some _ _ hsv.1
  have hrec := Ssz.Proofs.Reference.EncodeComposes.nodeRec_of hn
  rw [hrec] at he' hk
  obtain ⟨en, hen⟩ := elem_node hv.2.2.2.2.2.2.2.2.1 hn hk
  rw [he']; exact Ssz.Proofs.Reference.MerkleReaders.node_lt hen

theorem nodeAddr_al {m : Bytes} {a : Args} (he : entry m a) {j : Nat} (hj : j < (D m a).nodesCount) :
    (D m a).nodeAddr j % 8 = 0 ∧ (D m a).nodeAddr j + 72 ≤ 2 ^ 64 := by
  obtain ⟨h8, hf, ho, hoa, hnf, hfa, hff⟩ := desc_layout he
  have : 72 * j + 72 ≤ 72 * (D m a).nodesCount := by omega
  unfold Descriptor.nodeAddr nodeStride D at *; simp only [descriptorAt] at *
  constructor <;> omega

theorem elemPre_succ (D : Descriptor) (child : EncChild) (e a k : Nat) (out : ByteArray) :
    elemPre D child e a (k + 1) out = child e (elemSlot D e a k) (elemPre D child e a k out) := by
  unfold elemPre; rw [List.range_succ, List.foldl_append]; rfl

/-- The `SER_CHILD` of label 65. -/
theorem call65 : CallAt 0x12b2 25 25 23 (ofN formPlace) 0xfffffffffffffd4e where
  l0 := at_2a2
  l1 := at_2a4
  l2 := at_2a6
  l3 := at_2a8
  l4 := at_2aa
  l5 := at_2ac
  l6 := at_2ae
  l7 := at_2b0
  l8 := at_2b2
  target := by decide
  span := by have := span_ge; omega
  even := by decide
  small := by decide

/-- The loop view after `k` entries. -/
def view65 (C : Call) (ne c a ms k : Nat) : V := fun e _ =>
  regsOf (coreL C e ++ [(23, ofN ne), (24, ofN (c - k)), (25, ofN (a + k * ms))])

/-- The steps of entries `k` and on. -/
def steps65 (C : Call) (e0 a k c : Nat) : Nat :=
  ((List.range' k (c - k)).map fun j =>
    15 + stepsFor (cbLen C e0 (elemSlot (D C.m C.a) e0 a j))
      (Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D C.m C.a) e0)).sum + 1

section
variable {C : Call} (IH : IHyp C) (hBl : frameBytes * levels C.m C.a ≤ C.B) (hBb : C.B ≤ bound)
  (href : entry C.m C.a) {e0 c a : Nat}
  (hb : encBody (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) = .elems e0 c a)
  (hs : (nodeRec (D C.m C.a) e0).sszSize ≠ 0) (hbk : ¬(nodeRec (D C.m C.a) e0).kind ≤ kindBoolean)
  {H : Nat → Prop} (hc64 : c < 2 ^ 64)
include IH hBl hBb href hb hs hbk hc64

theorem loop65 : ∀ d k, c - k = d → k ≤ c →
    RunG C 0x12ae (view65 C ((D C.m C.a).nodeAddr e0) c a (nodeRec (D C.m C.a) e0).memSize k)
      (fun e m' => Inv C e m' (elemPre (D C.m C.a) (encWalk (D C.m C.a) C.m (fuelC (D C.m C.a))) e0 a k .empty) H)
      0x1340 (view65 C ((D C.m C.a).nodeAddr e0) c a (nodeRec (D C.m C.a) e0).memSize c)
      (fun e m' => Inv C e m' (elemPre (D C.m C.a) (encWalk (D C.m C.a) C.m (fuelC (D C.m C.a))) e0 a c .empty) H)
      (steps65 C e0 a k c) := by
  have hel := elem_lt href hb
  obtain ⟨na8, naF⟩ := nodeAddr_al href hel
  have sp := span_ge
  intro d
  induction d with
  | zero =>
    intro k hd hk
    have hk' : k = c := by omega
    rw [hk']
    refine (G.brT at_29e (by omega) (by decide) (T := 0x1340) (vx := fun _ _ => ofN (c - c)) (vy := fun _ _ => 0)
      (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => by simp [Branch.taken]) (by decide)).le ?_
    unfold steps65; simp
  | succ d ih =>
    intro k hd hk
    have hkc : k < c := by omega
    have hfit : a + k * (nodeRec (D C.m C.a) e0).memSize + (nodeRec (D C.m C.a) e0).memSize < 2 ^ 64 :=
      (elems_comp_reads href hb hs hbk hkc).1
    have hpc : ParentCall C.m C.a e0 (elemSlot (D C.m C.a) e0 a k)
        (elemPre (D C.m C.a) (encWalk (D C.m C.a) C.m (fuelC (D C.m C.a))) e0 a k .empty) :=
      .elemFixed hb hs hbk hkc
    have hokF : okOf C e0 (elemSlot (D C.m C.a) e0 a k) = true := okOf_fixed href hpc hs
    have S1 := (((G.brF at_29e (by omega) (by decide) (C := C)
        (R := view65 C ((D C.m C.a).nodeAddr e0) c a (nodeRec (D C.m C.a) e0).memSize k)
        (M := fun e m' => Inv C e m' (elemPre (D C.m C.a) (encWalk (D C.m C.a) C.m (fuelC (D C.m C.a))) e0 a k .empty) H)
        (vx := fun _ _ => ofN (c - k)) (vy := fun _ _ => 0) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ _ => by simp only [Branch.taken, beq_eq_false_iff_ne]; exact ofN_ne0 (by omega) (by omega))).trans
      (serGok IH hBl hBb call65 (t := elemSlot (D C.m C.a) e0 a k) hpc
        ⟨show a + k * (nodeRec (D C.m C.a) e0).memSize < 2 ^ 64 by omega,
          show a + k * (nodeRec (D C.m C.a) e0).memSize < 2 ^ 64 by omega, show 0 < 2 ^ 64 by decide⟩
        (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ _ => rfl)
        (fun _ _ _ => rfl) (by decide) hokF)).trans
      (G.brF at_2b6 (by omega) (by decide)
        (vx := fun _ _ => 0) (vy := fun _ _ => 0)
        (fun _ _ _ => by simp [okV, upd]) (fun _ _ _ => by rw [okV_of (by decide) (by decide)]; rfl)
        (fun _ _ _ => by simp [Branch.taken]))).trans
      (G.ldp at_2b8 (by omega) (by decide) (by decide) (vb := ofN ((D C.m C.a).nodeAddr e0)) (N' := 0x12cc)
        (x := (D C.m C.a).nodeAddr e0 + 32) (fun _ _ _ => by rw [okV_of (by decide) (by decide)]; rfl) (by addrEq)
        (by omega) (by omega) (node_nc href hel (k := 32) (by omega)) (fun _ _ _ I => ⟨_, _, I⟩))
    have S2 := ((S1.trans (G.add at_2bc (by omega) (by decide) (by decide)
        (vx := fun _ _ => ofN (a + k * (nodeRec (D C.m C.a) e0).memSize))
        (vy := fun _ _ => ofN (u64At C.m ((D C.m C.a).nodeAddr e0 + 32)))
        (val := fun _ _ => ofN (a + (k + 1) * (nodeRec (D C.m C.a) e0).memSize))
        (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply, okV, keepV_of]; rfl)
        (fun _ _ _ => by simp [upd])
        (fun _ _ _ => by
          rw [← BitVec.ofNat_add]; congr 1
          rw [show u64At C.m ((D C.m C.a).nodeAddr e0 + 32) = (nodeRec (D C.m C.a) e0).memSize from rfl]
          ring))).trans
      (G.addi at_2be (by omega) (by decide) (by decide) (v := fun _ _ => ofN (c - k))
        (val := fun _ _ => ofN (c - (k + 1)))
        (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply, okV, keepV_of]; rfl)
        (fun _ _ _ => back' (k := 1) rfl (by omega)))).trans
      (G.jump at_2c0 (by omega) (by decide) (T := 0x12ae) (by decide))
    refine ((RunG.mono S2 (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) ?_ ?_).trans
      (ih (k + 1) (by omega) (by omega))).le ?_
    · intro e m' _
      unfold view65 coreL; wk
    · intro e m' g mem I
      rw [elemPre_succ]; exact I
    · unfold steps65
      rw [show c - k = (c - (k + 1)) + 1 by omega, List.range'_succ]
      simp only [List.map_cons, List.sum_cons]
      unfold cbLen; omega

end

end Ssz.RISCV64.ssz_encode_value
