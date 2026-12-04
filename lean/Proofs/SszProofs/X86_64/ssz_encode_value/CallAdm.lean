import SszProofs.X86_64.ssz_encode_value.CallSetup
import SszProofs.X86_64.ssz_hash_pair.Witness

/-! The callee of a recursive call: its stack region (inside the caller's, below the
frame), its levels, and its admissible environment under `machineL`. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

theorem calleeName_ev (link : Link) (valid : link.Valid) : calleeName link (pcAt link 0) = "ssz_encode_value" := by
  unfold calleeName
  have ne : pcAt link 0 ≠ link.sha := by
    intro c
    have ap := valid.apart
    have t := valid.text
    unfold pcAt at c
    rw [ev_offset] at c
    have h0 := congrArg BitVec.toNat c
    rw [BitVec.toNat_add, show (BitVec.ofNat 64 (0 + 0)).toNat = 0 from rfl] at h0
    have ts : textSize = 0x2918 := rfl
    have is : Crypto.X86_64.image.size = 1200 := ssz_hash_pair.Witness.image_size
    have := (link.base).isLt
    rw [Nat.add_zero, Nat.mod_eq_of_lt (by omega)] at h0
    omega
  rw [if_neg ne]
  have hf : (fun r : Routine => link.base + BitVec.ofNat 64 r.offset == pcAt link 0) =
      (fun r : Routine => BitVec.ofNat 64 r.offset == BitVec.ofNat 64 ev.offset) := by
    funext r
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, pcAt, Nat.add_zero]
    exact ⟨fun h => by have := congrArg (· - link.base) h; simpa using this, fun h => by rw [h]⟩
  rw [hf]
  decide +kernel

/-- The callee's environment, with stack bound one frame per level of the child node. -/
abbrev cenvL (e : Env) (m : Bytes) (a : Args) (u : Cpu) (J j : Nat) : Env :=
  cenv e u J (144 * Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D m a) j)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem desc_same (b2 : 288 ≤ e.bound) (u : Cpu) (J : Nat) (ok : MemOK e m a u.mem) :
    Ssz.Proofs.Reference.Frame.DescSame (descriptorAt m a.desc) (descriptorAt (mcall e u J).read a.desc) :=
  Ssz.Proofs.Reference.Frame.descSame_of_agree h.dv
    (fun p hp => h.readable_mcall b2 u J ok p (Or.inl (Or.inl hp)) (h.shared_frozen (Or.inl hp)))

theorem lv_child (b2 : 288 ≤ e.bound) (u : Cpu) (J j : Nat) (ok : MemOK e m a u.mem) :
    lv (mcall e u J).read (cargs e m a j) = Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D m a) j := by
  have hs := h.desc_same b2 u J ok
  unfold lv Ssz.Proofs.Reference.CallSite.Measure.levelsOf
  show ((Builder.info (descriptorAt (mcall e u J).read a.desc) (descriptorAt (mcall e u J).read a.desc).fuel
    ((descriptorAt (mcall e u J).read a.desc).nodeIndex ((descriptorAt m a.desc).nodeAddr j))).map (·.levels)).getD 0 = _
  rw [Ssz.Proofs.Reference.Frame.fuel_same hs, Ssz.Proofs.Reference.Frame.info_same hs,
    Ssz.Proofs.Reference.Frame.nodeIndex_same hs, Ssz.Proofs.Reference.MerkleLevels.nodeIndex_nodeAddr]
  rfl

theorem cstep {J : Nat} (hJ : CallSite J) {u : Cpu} (hb : Base e m a u) (pc : u.rip = pcAt e.link J)
    (b2 : 288 ≤ e.bound) :
    X86.step (callI J) u = {u with regs := u.regs.set .rsp (nv (R e - 144)), mem := mcall e u J, rip := pcAt e.link 0} :=
  h.call_step_eq hJ u hb.live pc hb.rsp b2

/-- The callee's stack region: `B` bytes ending at the caller's `SP`. -/
theorem cstack_iff {J : Nat} (hJ : CallSite J) {u : Cpu} (hb : Base e m a u) (pc : u.rip = pcAt e.link J)
    (B : Nat) (hB : B + 144 ≤ e.bound) (hB1 : 144 ≤ B) (p : Address) :
    stack (cenv e u J B) p ↔ R e - 136 - B ≤ p.toNat ∧ p.toNat < R e - 136 := by
  have r := h.rR
  have r2 := h.room
  have hR : R e = (e.cpu.regs.get .rsp).toNat := rfl
  have rB : B + 144 ≤ R e + 8 := by omega
  have rsp' : (cenv e u J B).cpu.regs.get .rsp = nv (R e - 144) := by
    show (X86.step (callI J) u).regs.get .rsp = _
    have r3 : R e ≥ 144 ∨ True := Or.inr trivial
    obtain ⟨_, tgt, _, _⟩ := call_facts hJ
    have tg := pc_jump e.link J 5 0 (callD J) tgt
    rw [callI, call_step u hb.live (callD J) 5 (by rw [pc, tg]; exact pc_canonical e.link h.adm.valid 0 (by decide))]
    simp only [Regs.get_set_same]
    rw [hb.rsp, SP]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, nv_toNat (by omega), nv_toNat (by omega)]
    rw [show (8 : Val).toNat = 8 from rfl]; omega
  have low : (stackLow (cenv e u J B)).toNat = R e - 136 - B := by
    unfold stackLow
    rw [rsp', show (cenv e u J B).bound = B from rfl, BitVec.toNat_sub, BitVec.toNat_add, nv_toNat (by omega),
      nv_toNat (by omega)]
    rw [show (8 : Val).toNat = 8 from rfl, Nat.mod_eq_of_lt (show R e - 144 + 8 < 2 ^ 64 by omega)]
    omega
  unfold Machine.stack
  rw [delta_toNat, low, show (cenv e u J B).bound = B from rfl]
  have := p.isLt
  omega

end Setup

end Ssz.X86_64.ssz_encode_value
