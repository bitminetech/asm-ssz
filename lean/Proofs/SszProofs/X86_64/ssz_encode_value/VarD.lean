import SszProofs.X86_64.ssz_encode_value.VarC

/-! Label 71, offsets 0x310 to 0x331: the loop test, and in write mode the offset of
element `k` stored into its hole of the table. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody nestBefore nestPre nestSlot nestStep)
open Crypto.ARM64.Imported (DataAccess)

theorem stIdx4_step' (s : Cpu) (live : s.ms = none) (b i r : GPR) (len : Nat) :
    X86.step ⟨.mov .d (.mem {base := some b, index := some i, scale := Scale.s4, disp := 0x0#64}) (.reg r), len⟩ s =
      {s with mem := s.mem.writeSize .d (s.regs.get b + s.regs.get i * 4) (s.regs.get r &&& Size.d.mask), rip := s.rip + BitVec.ofNat 64 len} :=
  stIdxD_step s live b i r .s4 len

theorem acc_stIdx4 (b i r : GPR) (len : Nat) (s : Cpu) :
    accessOf ⟨.mov .d (.mem {base := some b, index := some i, scale := Scale.s4, disp := 0x0#64}) (.reg r), len⟩ s =
      [⟨true, s.regs.get b + s.regs.get i * 4, 4⟩] :=
  Acc.stIdxD s len b i r .s4

/-- Label 71 between the offset store and the child slot (offset 0x332 = 818 when `J = 818`). -/
structure MidV (e : Env) (m : Bytes) (a : Args) (u : Cpu) (J ee c A k : Nat) : Prop where
  base : Base e m a u
  rip : u.rip = pcAt e.link J
  rbp : u.regs.get .rbp = nv ((D m a).nodeAddr ee)
  cnt : u64At u.mem.read (R e - 136 + 40) = c
  ptr : u64At u.mem.read (R e - 136 + 48) = walkFrom m k A % 2 ^ 64
  idx : u64At u.mem.read (R e - 136 + 56) = k
  start : u64At u.mem.read (R e - 136 + 64) = out m a
  out : OutH m a u.mem (nestPre m (cw m a) ee c A k .empty) (holesV (k + 1) c)
  hk : k < c

theorem l_801 : listed ev 801 [i801] = true := by decide +kernel
def pV2 : List (Nat × Instr) := [(796, i796)]
theorem l_pV2 : pathListed pV2 = true := by decide +kernel
def pV3 : List (Nat × Instr) := [(803, i803), (807, i807), (812, i812), (815, i815)]
theorem l_pV3 : pathListed pV3 = true := by decide +kernel

theorem sub_out (o s : Nat) (h : o + s < 2 ^ 64) : nv (o + s) - nv o = nv s := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, nv_toNat h, nv_toNat (by omega), nv_toNat (by omega)]
  omega

theorem holes_next (k c : Nat) (i : Nat) (hi : holesV k c i ∧ ¬(4 * k ≤ i ∧ i < 4 * k + 4)) :
    holesV (k + 1) c i := by
  unfold holesV at *; omega

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem nest_pre_size {ee c A k : Nat} (hk : k < c) :
    (nestPre m (cw m a) ee c A k .empty).size = (nestBefore m (cw m a) ee c A k .empty).size := by
  unfold nestPre
  have := h.nest_size_le (ee := ee) (c := c) (A := A) (k := k)
  exact Ssz.Proofs.Reference.CallSite.EncodeChild.patch_size_eq _ _ _ (by simp; omega)

end Setup

end Ssz.X86_64.ssz_encode_value
