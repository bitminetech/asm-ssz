import SszProofs.ARM64.ssz_deserialize.WriteGate
import SszProofs.ARM64.ssz_deserialize.WriteReference
import SszProofs.ARM64.ssz_deserialize.Paths3

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.Deserialize Ssz.Contract.L2 Ssz.Layout Ssz.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

section
variable {e : Env} {m : Bytes} {a : Args} {u : State}

/-- Load a caller word which the measure pass leaves unchanged. -/
theorem measuredRead (A : Adm e m a) (g : At89C e m a u) {addr : Nat} (hf : addr + 8 ≤ 2 ^ 64)
    (hr : ∀ p, Ssz.Layout.Within addr 8 p → readable m a p)
    (hs : ∀ p, Ssz.Layout.Within addr 8 p → ¬scratchBytes m a.scratch p) :
    u.mem.canRead (BitVec.ofNat 64 addr) 8 = true ∧
      u.mem.read64 (BitVec.ofNat 64 addr) = BitVec.ofNat 64 (u64At m addr) := by
  constructor
  · apply caller_read_of_bytes
    intro j hj
    apply (g.ctx.keep _).1
    rw [m0_eq]
    exact enter_canRead _ _ _ _ _ (A.readPerm _ (hr _ (within_offset_nat hf hj)))
  · rw [← read64_u64At m e.state.mem A.memory]
    apply read64_congr
    intro j hj
    have hp := within_offset_nat hf hj
    rw [g.kept _ (hs _ hp) (notStack A (Or.inl (hr _ hp))), A.memory]

theorem measured_gate (he : entry m a) (A : Adm e m a) (g : At89C e m a u)
    {st : DState} {size : Nat}
    (h : deTopWalk (DD m a) m 0 (startN m a) (byteListCount m a.serialized) = .ok (st, size)) :
    if (rootNode m a.type).sszSize = 0 ∧ u64At m a.value < size then
      ∃ t, Pc e.base e.sha (ret e) (OK e m a) 7 u t ∧ Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t ∧
        GateAt e.base u t 9612
    else
      ∃ t, Pc e.base e.sha (ret e) (OK e m a) 8 u t ∧ Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t ∧
        GateAt e.base u t 9336 ∧ t.readReg64 (.gpr 11#5) =
          rZ e.state + (if (rootNode m a.type).sszSize = 0 then 8#64 else 0#64) := by
  have entryFacts := he
  obtain ⟨_, _, _, _, capMin, capFit, capApart, _, _, scrDesc, _, _, _⟩ := entryFacts
  have hv := g.verdict
  rw [h] at hv
  obtain ⟨xz, xsize, sizeFit⟩ := hv
  have hnode := node_in he
  have hdesc := (dfacts he).2.1
  have hpNode : ∀ p, Ssz.Layout.Within (nodeN m a + 24) 8 p → ¬scratchBytes m a.scratch p := by
    intro p hp hs
    unfold scratchBytes at hs
    unfold Ssz.Layout.Within at hs hp
    unfold Ssz.Layout.Apart Ssz.Contract.Deserialize.D at scrDesc
    omega
  have hpValue (var : (rootNode m a.type).sszSize = 0) :
      ∀ p, Ssz.Layout.Within a.value 8 p → ¬scratchBytes m a.scratch p := by
    have min := capMin var
    have extent : valueExtent m a = u64At m a.value := if_pos var
    intro p hp hs
    unfold scratchBytes at hs
    unfold Ssz.Layout.Within at hs hp
    unfold Ssz.Layout.Apart at capApart
    rw [extent] at capApart
    omega
  have nAddr : nodeA e.state + 24#64 = BitVec.ofNat 64 (nodeN m a + 24) := by
    rw [nodeA_val he A, ofNat_add64]
  have vAddr : rZ e.state + 0#64 = BitVec.ofNat 64 a.value := by rw [BitVec.add_zero, reg3 A]
  have vRd : ∀ p, Ssz.Layout.Within a.value 8 p → readable m a p :=
    fun _ hp => Or.inr (Or.inr (Or.inr (Or.inr hp)))
  have nData := measuredRead A g (by omega) (node_rd he (k := 24) (by omega)) hpNode
  have vData (var : (rootNode m a.type).sszSize = 0) :=
    measuredRead A g (by
      have hv := capMin var
      have ext : valueExtent m a = u64At m a.value := if_pos var
      rw [ext] at capFit
      omega) vRd (hpValue var)
  apply capacity_gate g.ctx g.pc xz g.x20 g.x22 xsize
  · rw [nAddr, nData.2, rootNode_eq he]
    rfl
  · exact (root_lt he).2.1
  · exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  · exact sizeFit
  · rw [nAddr]
    exact nData.1
  · intro var
    rw [vAddr]
    exact (vData var).1
  · intro var
    rw [vAddr]
    exact (vData var).2
  · exact fun _ => ok_pev A
  · exact ok_node he A (k := 24) (by omega)
  · intro var
    rw [vAddr]
    have hv := capMin var
    have ext : valueExtent m a = u64At m a.value := if_pos var
    rw [ext] at capFit
    exact ok_rd A (by omega) vRd

set_option linter.constructorNameAsVariable false in
/-- End the variable-size capacity-refusal path at the contract's BUFFER_TOO_SMALL status. -/
theorem finish_room (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) (g : At89C e m a u)
    {st : DState} {size : Nat}
    (h : deTopWalk (DD m a) m 0 (startN m a) (byteListCount m a.serialized) = .ok (st, size))
    (v : (rootNode m a.type).sszSize = 0) (lt : u64At m a.value < size) :
    ∃ f L, Rest e m a 48 u f L := by
  have go := measured_gate he A g h
  rw [if_pos ⟨v, lt⟩] at go
  obtain ⟨t, path, ct, atRoom⟩ := go
  obtain ⟨pre, sg, len, good⟩ := good_of_pc path
  have lo : LeaveOk e.state (Wall e m a) :=
    leave_ok A (Wc := writable m a) (B := 4384) (fun p hw hs => notStack A (Or.inr hw) hs)
  obtain ⟨f, walk, out⟩ := tail_small ct atRoom.next lo
  refine ⟨f, _, ⟨sg.walk walk, good.append ((good_pev A 9612).append (good_leave A)), ?_,
    ⟨out.pc, out.sp, fun k h1 h2 => out.regs k h1 (by omega), out.x18⟩, ?_, ?_⟩⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, leaveTrace]
    omega
  · rw [out.x0]; exact res_room he big h v lt rfl
  · intro p hw hs
    rw [out.mem, atRoom.mem]
    exact g.kept p (fun hp => hw (Or.inr hp)) hs

/-- The first output byte cleared by the wrapper, beyond the caller-owned header if variable. -/
def zeroFrom (m : Bytes) (a : Args) : Nat :=
  if (rootNode m a.type).sszSize = 0 then a.value + 8 else a.value

structure Zeroed (e : Env) (m : Bytes) (a : Args) (u t : State) (size : Nat) : Prop where
  pc : t.pc = e.base + BitVec.ofNat 64 9376
  x19 : t.readReg64 (.gpr 19#5) = cA e.state
  x20 : t.readReg64 (.gpr 20#5) = nodeA e.state
  x21 : t.readReg64 (.gpr 21#5) = rB e.state
  x22 : t.readReg64 (.gpr 22#5) = rZ e.state
  x26 : t.readReg64 (.gpr 26#5) = BitVec.ofNat 64 size
  cleared : ZF u.mem t.mem (zeroFrom m a) (a.value + size - zeroFrom m a)

set_option linter.constructorNameAsVariable false in
/-- Successful capacity check followed by the exact word and byte zero-fill loop. -/
theorem zero_after_measure (he : entry m a) (A : Adm e m a) (g : At89C e m a u)
    {st : DState} {size : Nat}
    (h : deTopWalk (DD m a) m 0 (startN m a) (byteListCount m a.serialized) = .ok (st, size))
    (fits : ¬ ((rootNode m a.type).sszSize = 0 ∧ u64At m a.value < size)) :
    ∃ t L, Seg e.base e.sha (ret e) u t L ∧ L.length ≤ size + 35 ∧ GoodH e m a L ∧
      Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t ∧ Zeroed e m a u t size := by
  have atom := measured_gate he A g h
  rw [if_neg fits] at atom
  obtain ⟨v, pre, cv, cap, zv⟩ := atom
  have hv := g.verdict
  rw [h] at hv
  have hx : v.readReg64 (.gpr 26#5) = BitVec.ofNat 64 size := cap.x26.trans hv.2.1
  have ⟨extent, fitsValue⟩ := measuredSize_fits he h (fun var => Nat.le_of_not_gt fun bad => fits ⟨var, bad⟩)
  have capFit := he.2.2.2.2.2.1
  have endFit : a.value + size < 2 ^ 64 := by omega
  have startLow : a.value ≤ zeroFrom m a := by unfold zeroFrom; split <;> omega
  have startHigh : zeroFrom m a ≤ a.value + size := by
    unfold zeroFrom
    split
    · have := measuredSize_min he ‹_› h
      omega
    · omega
  have atZero : v.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (zeroFrom m a) := by
    rw [zv, reg3 A]
    unfold zeroFrom
    split
    · rw [ofNat_add64]
    · rw [BitVec.add_zero]
  have isW (addr : Nat) (lo : a.value ≤ addr) (hi : addr < a.value + size) :
      writable m a (BitVec.ofNat 64 addr) := by
    left
    unfold Ssz.Layout.Within
    rw [extent, toNat_ofNat_lt (by omega)]
    exact ⟨lo, hi⟩
  have okW8 : ∀ addr, zeroFrom m a ≤ addr → addr + 8 ≤ a.value + size →
      OK e m a (aev e.base 9352 (S0 e.state) true (BitVec.ofNat 64 addr)) := by
    intro addr low high
    refine ok_wr A (by omega) (fun p hp => Or.inl ?_)
    unfold Ssz.Layout.Within at hp ⊢
    rw [extent]
    omega
  have okW1 : ∀ addr, zeroFrom m a ≤ addr → addr < a.value + size →
      OK e m a (bev e.base 9368 (S0 e.state) true (BitVec.ofNat 64 addr) 1) := by
    intro addr lo hi
    refine ⟨rfl, S0_dist A, ?_⟩
    intro access ha p hp
    simp only [bev, List.mem_singleton] at ha
    subst access
    simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
    obtain ⟨k, hk, rfl⟩ := hp
    have : k = 0 := by omega
    subst k
    simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
    exact Or.inr (Or.inr ⟨fun _ => isW addr (by omega) hi, fun bad => Bool.noConfusion bad⟩)
  obtain ⟨t, zeroPath, ct, pc, same, mem⟩ := zero_all (ret := ret e) (fun _ => ok_pev A)
    v (zeroFrom m a) a.value size endFit startHigh cv cap.next atZero (cap.x22.trans (g.x22.trans (reg3 A))) hx
    okW8 okW1 (fun q lo hi => Or.inl (isW q (by omega) hi))
    (fun q lo hi => by rw [(enter_keep e.state _).2]; exact (A.writePerm _ (isW q (by omega) hi)).2)
  obtain ⟨L, walk, len, good⟩ := good_of_pc (pre.trans zeroPath)
  refine ⟨t, L, walk, by omega, good, ct, ⟨pc, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · exact (same _ (by decide) (by decide) (by decide)).trans (cap.x19.trans g.x19)
  · exact (same _ (by decide) (by decide) (by decide)).trans (cap.x20.trans g.x20)
  · exact (same _ (by decide) (by decide) (by decide)).trans (cap.x21.trans g.x21)
  · exact (same _ (by decide) (by decide) (by decide)).trans (cap.x22.trans g.x22)
  · exact (same _ (by decide) (by decide) (by decide)).trans hx
  · rw [cap.mem] at mem
    exact mem

end
end Ssz.ARM64.ssz_deserialize
