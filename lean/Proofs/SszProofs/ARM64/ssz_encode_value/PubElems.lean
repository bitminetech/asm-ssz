import SszProofs.ARM64.ssz_encode_value.PubBits

/-!
Label 60 (`c` elements of node `E` from `v`) with exact events (`elems_x`): variable-size
elements go on to label 70 (792), basic elements are copied as one block (684 to 732,
label 90), composite fixed-size elements go on to label 65 (736). The events depend on
the element node's address, `c`, `v`, the element's `ssz_size`, `cursor.out` and
`ctx.write` only.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At TypeNode kindBoolean)
open Ssz.Reference (nodeRec)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def el0Tr (base sp N : BitVec 64) : List Event := [aev base 4320 sp false (N + 24#64), pev base 4324 sp]

def el1Tr (base sp N : BitVec 64) : List Event :=
  [aev base 4320 sp false (N + 24#64), pev base 4324 sp, aev base 4328 sp false (N + 0#64), pev base 4332 sp,
    pev base 4336 sp]

def packTr (base sp N : BitVec 64) (a : Args) (v O : BitVec 64) (n : Nat) (wr : BitVec 64) : List Event :=
  el1Tr base sp N ++ ([pev base 4340 sp, pev base 4344 sp] ++ copyTr base 4348 sp (Kc a) (Xc a) v O n wr ++
    [pev base 4388 sp])

section
variable {e : Env} {m : Bytes} {a : Args}

theorem elems_x (he : entry m a) (A : Adm e m a) {E c v : Nat} {u : State} {evs : List Event} (h : AtW e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 4320)
    (x25 : u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((D m a).nodeAddr E))
    (x26 : u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 c) (x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 v)
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems E c v) (hc64 : c < 2 ^ 64)
    (hm : u.mem = M1 e m a) :
    ((nodeRec (D m a) E).sszSize = 0 → ∃ u', AtW e m a u' (evs ++ el0Tr e.base (T0 e).sp
        (BitVec.ofNat 64 ((D m a).nodeAddr E))) ∧ u'.pc = e.base + BitVec.ofNat 64 4452 ∧
      u'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((D m a).nodeAddr E) ∧
      u'.readReg64 (.gpr 26#5) = BitVec.ofNat 64 c ∧ u'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 v ∧
      u'.mem = (T0 e).mem) ∧
    ((nodeRec (D m a) E).sszSize ≠ 0 → (nodeRec (D m a) E).kind ≤ kindBoolean →
      ∃ u', DoneW e m a u' (evs ++ packTr e.base (T0 e).sp (BitVec.ofNat 64 ((D m a).nodeAddr E)) a
        (BitVec.ofNat 64 v) (Oc m a) (c * (nodeRec (D m a) E).sszSize) (wrc m a))) ∧
    ((nodeRec (D m a) E).sszSize ≠ 0 → ¬(nodeRec (D m a) E).kind ≤ kindBoolean →
      ∃ u', AtW e m a u' (evs ++ el1Tr e.base (T0 e).sp (BitVec.ofNat 64 ((D m a).nodeAddr E))) ∧
      u'.pc = e.base + BitVec.ofNat 64 4392 ∧
      u'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((D m a).nodeAddr E) ∧
      u'.readReg64 (.gpr 26#5) = BitVec.ofNat 64 c ∧ u'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 v ∧
      u'.mem = (T0 e).mem) := by
  have hE := elem_lt he hb
  obtain ⟨okS, vS, fS⟩ := efld he A hE 24 (by omega)
  obtain ⟨okK, vK, fK⟩ := efld he A hE 0 (by omega)
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl] at okK vK fK
  have sz_lt : (nodeRec (D m a) E).sszSize < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have kd_lt : (nodeRec (D m a) E).kind < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have vS' : (T0 e).mem.read64 (BitVec.ofNat 64 ((D m a).nodeAddr E) + 24#64) =
      BitVec.ofNat 64 (nodeRec (D m a) E).sszSize := by rw [vS]; rfl
  have vK' : (T0 e).mem.read64 (BitVec.ofNat 64 ((D m a).nodeAddr E) + 0#64) =
      BitVec.ofNat 64 (nodeRec (D m a) E).kind := by rw [vK]; rfl
  obtain ⟨z, nz⟩ := label60 (ret := ret e) h.ctx pc rfl rfl x25 okS okK
  refine ⟨fun hs => ?_, fun hs hk => ?_, fun hs hk => ?_⟩
  · obtain ⟨u1, s1, c1, pc1, m1, r1⟩ := z (by rw [vS', hs])
    have h1 := h.ext s1 c1 (fun j hj => r1 j (by rcases hj with rfl | rfl | rfl <;> decide))
    exact ⟨u1, h1, pc1, by rw [r1 _ (by decide), x25], by rw [r1 _ (by decide), x26],
      by rw [r1 _ (by decide), x27], by rw [m1, hm]⟩
  all_goals obtain ⟨u1, s1, c1, pc1, m1, x10, r1⟩ := nz (by rw [vS']; exact lt64 _ sz_lt 0 hs (by decide))
  all_goals rw [vK', toNat_ofNat_lt kd_lt] at pc1
  · rw [if_neg (by unfold kindBoolean at hk; omega)] at pc1
    obtain ⟨hlt, sp⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.elems_basic_in he.1.1 (slotValid he) hb hs hk
    obtain ⟨sf, sr⟩ := span_rdv sp
    have hlt' : v + c * (nodeRec (D m a) E).sszSize < 2 ^ 64 := hlt
    have hw := wb_packed hb hs hk
    have hkk : c * (nodeRec (D m a) E).sszSize ≤ encodedLength m a := by
      rw [len_eq he, hw, Ssz.Layout.bytesAt_size]
    have so := srcOk he A sf sr hkk
    have m1' : u1.mem = M1 e m a := by rw [m1, hm]
    have x27' : u1.readReg64 (.gpr 27#5) = BitVec.ofNat 64 v := by rw [r1 _ (by decide) (by decide), x27]
    have nmul : u1.readReg64 (.gpr 26#5) * u1.readReg64 (.gpr 10#5) =
        BitVec.ofNat 64 (c * (nodeRec (D m a) E).sszSize) := by
      rw [r1 _ (by decide) (by decide), x26, x10, vS', ← BitVec.ofNat_mul]
    have nt : (BitVec.ofNat 64 (c * (nodeRec (D m a) E).sszSize)).toNat = c * (nodeRec (D m a) E).sszSize :=
      toNat_ofNat_lt (by omega)
    obtain ⟨u2, s2, c2, pc2, _, _⟩ := packed_out (ret := ret e) (O := Oc m a) (wr := wrc m a) c1 pc1
      rfl rfl rfl rfl rfl rfl (by rw [r1 _ (by decide) (by decide), h.x21])
      (by rw [r1 _ (by decide) (by decide), h.x19]) (by rw [m1']; exact out_T0 he A)
      (by rw [m1']; exact wr_T0 he A) ((curS he A).cur c1) (by rw [x27', nmul, nt]; exact so)
    rw [x27', nmul, nt] at s2
    exact ⟨u2, h.seg.trans (s1.trans s2), c2, pc2⟩
  · rw [if_pos (by unfold kindBoolean at hk; omega)] at pc1
    have h1 := h.ext s1 c1 (fun j hj => r1 j (by rcases hj with rfl | rfl | rfl <;> decide)
      (by rcases hj with rfl | rfl | rfl <;> decide))
    exact ⟨u1, h1, pc1, by rw [r1 _ (by decide) (by decide), x25], by rw [r1 _ (by decide) (by decide), x26],
      by rw [r1 _ (by decide) (by decide), x27], by rw [m1, hm]⟩

end

end Ssz.ARM64.ssz_encode_value
