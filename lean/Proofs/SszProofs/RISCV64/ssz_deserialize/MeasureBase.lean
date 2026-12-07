import SszProofs.RISCV64.ssz_deserialize.Cases
import SszProofs.RISCV64.ssz_deserialize.Post
import SszProofs.RISCV64.ssz_deserialize.MachineSpec

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64
open Ssz.Contract.Deserialize
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (Event)
open Ssz.RISCV64.VL
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.FrameMacros (enterWrites)
open Ssz.RISCV64.ssz_deserialize.Listed
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt Away)
open Ssz.Proofs.Reference.CallSite.DecodeTop (deSlot deState deSlot_fixed deSlot_var Verdict)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
include g

theorem nrS : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).scratch = P.nScr :=
  (show _ = nScr m a from rfl).trans (pubv g).2.2.2.2.2.1

theorem nrZ : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize = P.nSsz :=
  (show _ = nSsz m a from rfl).trans (pubv g).2.2.2.2.2.2

theorem nrK : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).kind = P.nKind :=
  (show _ = nKind m a from rfl).trans (pubv2 g).1

theorem nrM : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).memSize = P.nMem :=
  (show _ = nMem m a from rfl).trans (pubv2 g).2.1

theorem scrSz : scratchSize m a.scratch = P.scr := (show _ = scr m a from rfl).trans (pubv g).2.2.2.2.1

theorem cntE : countOf m a = P.bCnt := (show _ = bCnt m a from rfl).trans (pubv2 g).2.2.2

theorem fixGo_iff : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).kind ≠ kindContainer ∧
      (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).kind ≠ kindVector ∧
      countOf m a ≠ (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize → ¬FixGo P := by
  rintro ⟨h1, h2, h3⟩ (h | h | h)
  · exact h1 (by rw [nrK g]; exact h)
  · exact h2 (by rw [nrK g]; exact h)
  · exact h3 (by rw [nrZ g, cntE g]; exact h)

theorem fixGo_neg (hg : FixGo P) : ¬((nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).kind ≠ kindContainer ∧
      (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).kind ≠ kindVector ∧
      countOf m a ≠ (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize) := by
  rintro ⟨h1, h2, h3⟩
  rcases hg with h | h | h
  · exact h1 (by rw [nrK g]; exact h)
  · exact h2 (by rw [nrK g]; exact h)
  · exact h3 (by rw [nrZ g, cntE g]; exact h)

theorem scrOk (hp : P.nScr ≤ P.scr) :
    ¬scratchSize m a.scratch < (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).scratch := by
  rw [nrS g, scrSz g]; omega

end

theorem inFrame_fixW (P : Pub) : InFrame P.sp (fixW P) := by
  intro w hw
  simp only [fixW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl
  · exact ⟨144, by omega, by omega, by bv_omega⟩
  · exact ⟨120, by omega, by omega, by bv_omega⟩

theorem inFrame_varW (P : Pub) : InFrame P.sp (varW P) := by
  intro w hw
  simp only [varW, List.mem_cons, List.not_mem_nil, or_false] at hw
  subst hw
  exact ⟨144, by omega, by omega, by bv_omega⟩

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}

theorem hcs_of (g : Good base e m a P) : stP a P + cntP P < 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, end56, -⟩ := g.ent
  have V := pubv2 g
  unfold stP cntP
  rw [← V.2.2.1, ← V.2.2.2]
  unfold byteListOffset byteListCount at end56
  have := u64_lt m (a.serialized + 8)
  have := u64_lt m (a.serialized + 16)
  show a.serialized + bOff m a + bCnt m a < _
  unfold bOff bCnt; omega

/-- The descriptor word at the node, after the stores of a path with frame stores `L`. -/
theorem node_away (g : Good base e m a P) (hp : P.nScr ≤ P.scr) {L : List (Addr × Addr)} (hL : InFrame P.sp L)
    {k : Nat} (hk : k ≤ 64) (hk8 : k % 8 = 0) :
    Away (enterWrites e.cpu ++ scrW base a P ++ ctxE a P ++ topW a P ++ L) (ofN (nd m a + k)) := by
  have V := pubv g
  have op : OnPath m a := ⟨by rw [V.2.2.2.2.2.1, V.2.2.2.2.1]; exact hp⟩
  have tF := desc_facts g.ent
  have hr := tF.2.2.2.2.1
  have hnc := tF.2.2.2.2.2.1
  have : 72 * rootI m a + 72 ≤ 72 * u64At m (a.type + 16) := by omega
  exact away_nd g op (rd_node g.ent hk hk8) (by unfold nd; omega) (by unfold nd; omega) hL


end

abbrev rawMeasure (m : Bytes) (a : Args) : Except Nat DState :=
  decWalk (descriptorAt m a.type) m (startOf m a + countOf m a)
    (valueFuel (descriptorAt m a.type)) (descriptorAt m a.type).root
    (deSlot (descriptorAt m a.type) 0) (countOf m a) (deState (descriptorAt m a.type) 0 (startOf m a))

abbrev measureWalk (m : Bytes) (a : Args) : Except Nat (DState × Nat) :=
  deTopWalk (descriptorAt m a.type) m 0 (startOf m a) (countOf m a)

theorem reg_ofN (x : Addr) : x = ofN x.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [toNat_of x.isLt]

theorem measure_fixed {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}
    (g : Good base e m a P) (h0 : P.nSsz ≠ 0) (hg : FixGo P) :
    measureWalk m a = (rawMeasure m a).bind fun st =>
      if st.pos ≠ startOf m a + countOf m a then .error Status.TRAILING_BYTES else .ok (st, P.nMem) := by
  have hss : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 := by
    rw [nrZ g]
    exact h0
  have H := deSlot_fixed (descriptorAt m a.type) 0 (startOf m a) hss
  unfold measureWalk deTopWalk rawMeasure
  rw [if_pos hss, if_neg (fixGo_neg g hg), H.1, H.2]
  cases h : decWalk _ _ _ _ _ _ _ _ <;> simp [h, nrM g, Except.bind]

theorem measure_variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}
    (g : Good base e m a P) (h0 : P.nSsz = 0) :
    measureWalk m a = (rawMeasure m a).bind fun st =>
      if P.nKind = 4 ∨ P.nKind = 6 then .ok (st, st.next)
      else if st.pos ≠ startOf m a + countOf m a then .error Status.TRAILING_BYTES else .ok (st, st.next) := by
  have hss : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize = 0 := by
    rw [nrZ g]
    exact h0
  have H := deSlot_var (descriptorAt m a.type) 0 (startOf m a) hss
  unfold measureWalk deTopWalk rawMeasure
  rw [if_neg (fun h => h hss), H.1, H.2]
  cases h : decWalk _ _ _ _ _ _ _ _ <;> simp [h, nrK g, kindByteList, kindBitList, Except.bind]

end Ssz.RISCV64.ssz_deserialize
