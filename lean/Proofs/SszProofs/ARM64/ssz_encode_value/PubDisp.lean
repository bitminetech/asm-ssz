import SszProofs.ARM64.ssz_encode_value.PubElems

/-!
ENTER, the prologue and the dispatch (56 to the labels) with exact events (`disp_x`), by
the slot's form, the node's `ssz_size` and kind: a part in place or at the top goes to
label 30 (184), a container to label 40 (420), a vector to label 60 (664). The leaf case
is `leaf_x`. The events depend on the placement, SP and the arguments only.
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

def dPlace0 (base sp : BitVec 64) (a : Args) : List Event :=
  proTr base sp (BitVec.ofNat 64 a.node) (BitVec.ofNat 64 a.slot) (BitVec.ofNat 64 a.cursor) ++
    [pev base 3696 sp, aev base 3720 sp false (BitVec.ofNat 64 a.node + 24#64), pev base 3724 sp]

def dPlaceC (base sp : BitVec 64) (a : Args) : List Event :=
  proTr base sp (BitVec.ofNat 64 a.node) (BitVec.ofNat 64 a.slot) (BitVec.ofNat 64 a.cursor) ++
    [pev base 3696 sp, aev base 3720 sp false (BitVec.ofNat 64 a.node + 24#64), pev base 3724 sp, pev base 3728 sp,
      pev base 3732 sp]

def dVec (base sp : BitVec 64) (a : Args) : List Event :=
  dPlaceC base sp a ++ [pev base 3736 sp, pev base 3740 sp] ++
    [aev base 3796 sp false (BitVec.ofNat 64 a.node + 16#64), aev base 3800 sp false (Xc a + 0#64), pev base 3804 sp,
      pev base 3808 sp, aev base 3812 sp false (BitVec.ofNat 64 a.node + 8#64), pev base 3816 sp, pev base 3820 sp]

def dTopC (base sp : BitVec 64) (a : Args) : List Event :=
  proTr base sp (BitVec.ofNat 64 a.node) (BitVec.ofNat 64 a.slot) (BitVec.ofNat 64 a.cursor) ++ [pev base 3696 sp, pev base 3700 sp, pev base 3704 sp]

def dTopP (base sp : BitVec 64) (a : Args) : List Event :=
  proTr base sp (BitVec.ofNat 64 a.node) (BitVec.ofNat 64 a.slot) (BitVec.ofNat 64 a.cursor) ++
    [pev base 3696 sp, pev base 3700 sp, pev base 3704 sp, pev base 3708 sp, pev base 3712 sp, pev base 3716 sp]

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The dispatch with exact events. -/
theorem disp_x (he : entry m a) (A : Adm e m a) :
    ((slotRef m a).form = formPlace → (nd m a).sszSize = 0 →
      ∃ u, AtW e m a u (dPlace0 e.base (T0 e).sp a) ∧ u.pc = e.base + BitVec.ofNat 64 3824 ∧
        u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (slotRef m a).p ∧
        u.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (slotRef m a).b ∧
        u.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nd m a).kind ∧ u.mem = M1 e m a) ∧
    ((slotRef m a).form = formPlace → (nd m a).sszSize ≠ 0 → (nd m a).kind = kindContainer →
      ∃ u, AtW e m a u (dPlaceC e.base (T0 e).sp a) ∧ u.pc = e.base + BitVec.ofNat 64 4060 ∧
        u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (slotRef m a).p ∧ u.mem = M1 e m a) ∧
    ((slotRef m a).form = formPlace → (nd m a).sszSize ≠ 0 → (nd m a).kind ≠ kindContainer →
      (nd m a).kind = kindVector →
      ∃ u, AtW e m a u (dVec e.base (T0 e).sp a) ∧ u.pc = e.base + BitVec.ofNat 64 4320 ∧
        u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((D m a).nodeAddr (nd m a).element) ∧
        u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (nd m a).length ∧
        u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (slotRef m a).p ∧ u.mem = M1 e m a) ∧
    ((slotRef m a).form ≠ formPlace → (nd m a).kind = kindContainer →
      ∃ u, AtW e m a u (dTopC e.base (T0 e).sp a) ∧ u.pc = e.base + BitVec.ofNat 64 4060 ∧
        u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (slotRef m a).p ∧ u.mem = M1 e m a) ∧
    ((slotRef m a).form ≠ formPlace → (nd m a).kind ≠ kindContainer →
      ∃ u, AtW e m a u (dTopP e.base (T0 e).sp a) ∧ u.pc = e.base + BitVec.ofNat 64 3824 ∧
        u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 ((slotRef m a).p + 8) ∧
        u.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (slotRef m a).p ∧
        u.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nd m a).kind ∧ u.mem = M1 e m a) := by
  obtain ⟨u0, h0', pc0, mem0, x22, x23, x9, x24⟩ := pro_at he A
  have h0 := h0'.w
  obtain ⟨n_lt_k, n_lt_s, n_lt_l, n_lt_e⟩ := nd_lt he
  obtain ⟨f_lt, _⟩ := slot_lt (m := m) (a := a)
  obtain ⟨ok24, v24, f24⟩ := nfld he A 24 (by omega)
  have v24' : (T0 e).mem.read64 (BitVec.ofNat 64 a.node + 24#64) = BitVec.ofNat 64 (nd m a).sszSize := by
    rw [v24]; show _ = BitVec.ofNat 64 (nodeRec (D m a) (nodeIndex m a)).sszSize; rw [(node_of he).2.2]; rfl
  refine ⟨fun hf hs => ?_, fun hf hs hc => ?_, fun hf hs hc hv => ?_, fun hf hc => ?_, fun hf hc => ?_⟩
  · have z9 : u0.readReg64 (.gpr 9#5) = 0#64 := by rw [x9, hf]; rfl
    obtain ⟨u1, s1, c1, pc1, m1, r1⟩ := to30_place (ret := ret e) h0.ctx pc0 rfl z9 h0.x20 ok24 (by rw [v24', hs])
    have h1 := h0.ext s1 c1 (fun j hj => r1 j (by rcases hj with rfl | rfl | rfl <;> decide))
    exact ⟨u1, h1, pc1, by rw [r1 _ (by decide), x22], by rw [r1 _ (by decide), x23],
      by rw [r1 _ (by decide), x24], by rw [m1, mem0]⟩
  · have z9 : u0.readReg64 (.gpr 9#5) = 0#64 := by rw [x9, hf]; rfl
    obtain ⟨u1, s1, c1, m1, _, r1, pc1⟩ := place_sized (ret := ret e) h0.ctx pc0 rfl z9 h0.x20 ok24
      (by rw [v24']; exact lt64 _ n_lt_s 0 hs (by decide))
    have h1 := h0.ext s1 c1 (fun j hj => r1 j (by rcases hj with rfl | rfl | rfl <;> decide))
    rw [if_pos (by rw [x24, hc]; rfl)] at pc1
    exact ⟨u1, h1, pc1, by rw [r1 _ (by decide), x22], by rw [m1, mem0]⟩
  · have z9 : u0.readReg64 (.gpr 9#5) = 0#64 := by rw [x9, hf]; rfl
    obtain ⟨u1, s1, c1, m1, _, r1, pc1⟩ := place_sized (ret := ret e) h0.ctx pc0 rfl z9 h0.x20 ok24
      (by rw [v24']; exact lt64 _ n_lt_s 0 hs (by decide))
    have h1 := h0.ext s1 c1 (fun j hj => r1 j (by rcases hj with rfl | rfl | rfl <;> decide))
    rw [if_neg (by rw [x24]; exact lt64 _ n_lt_k 9 hc (by decide))] at pc1
    obtain ⟨u2, s2, c2, t2⟩ := at96 (ret := ret e) c1 pc1
    have pc2 : u2.pc = e.base + BitVec.ofNat 64 3796 := by
      have := t2.pc; rwa [if_pos (by rw [r1 _ (by decide), x24, hv]; rfl)] at this
    have h2 := h1.ext s2 c2 (fun j _ => t2.regs j)
    obtain ⟨okE, vE, fE⟩ := nfld he A 16 (by omega)
    obtain ⟨okL, vL, fL⟩ := nfld he A 8 (by omega)
    obtain ⟨okD, vD, fD⟩ := nodes_T0 he A
    obtain ⟨u3, s3, c3, pc3, mm3, x25, x26, x27, r3⟩ := label20 (ret := ret e) c2 pc2 rfl rfl rfl rfl rfl rfl
      (by rw [t2.regs, r1 _ (by decide), h0.x20]) (by rw [t2.regs, r1 _ (by decide), h0.x19]) okE okD okL
    have h3 := h2.ext s3 c3 (fun j hj => r3 j (by rcases hj with rfl | rfl | rfl <;> decide)
      (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
      (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
      (by rcases hj with rfl | rfl | rfl <;> decide))
    have nn : nd m a = Ssz.Layout.nodeAt m a.node := (node_of he).2.2
    have el : u64At m (a.node + 16) = (nd m a).element := by rw [nn]; rfl
    have ln : u64At m (a.node + 8) = (nd m a).length := by rw [nn]; rfl
    rw [vD, vE, el, naddr] at x25
    rw [vL, ln] at x26
    exact ⟨u3, h3, pc3, x25, x26, by rw [x27, t2.regs, r1 _ (by decide), x22],
      by rw [mm3, t2.mem, m1, mem0]⟩
  · have n9 : u0.readReg64 (.gpr 9#5) ≠ 0#64 := by
      rw [x9]; exact lt64 _ f_lt 0 hf (by decide)
    obtain ⟨u1, s1, c1, t1⟩ := to40_top (ret := ret e) h0.ctx pc0 n9 (by rw [x24, hc]; rfl)
    have h1 := h0.ext s1 c1 (fun j _ => t1.regs j)
    exact ⟨u1, h1, t1.pc, by rw [t1.regs, x22], by rw [t1.mem, mem0]⟩
  · have n9 : u0.readReg64 (.gpr 9#5) ≠ 0#64 := by
      rw [x9]; exact lt64 _ f_lt 0 hf (by decide)
    obtain ⟨u1, s1, c1, pc1, m1, x23', x22', r1⟩ := to30_top (ret := ret e) h0.ctx pc0 rfl rfl n9
      (by rw [x24]; exact lt64 _ n_lt_k 9 hc (by decide))
    have h1 := h0.ext s1 c1
      (fun j hj => r1 j (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide))
    exact ⟨u1, h1, pc1, by rw [x22', x22, ofNat_add], by rw [x23', x22],
      by rw [r1 _ (by decide) (by decide), x24], by rw [m1, mem0]⟩

end

end Ssz.ARM64.ssz_encode_value
