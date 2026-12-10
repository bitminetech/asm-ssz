import SszProofs.X86_64.ssz_progressive_root.SubCall

/-! The call memory of `ssz_subtree_root` at 0x8b and its `SubSetup`. -/
namespace Ssz.X86_64.ssz_progressive_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ProgressiveRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.ProgressiveCall
open Ssz.X86_64.ssz_level_root (u64_of_read calleeName_st calleeName_hp ld stR stI movR leaI cmpMI zeroD retI)
open Crypto.ARM64.Imported (DataAccess)

/-- The callee's contract memory at the `call` of `ssz_subtree_root`. -/
abbrev mcS (v : Cpu) : Bytes := fun p => (X86.step callSub v).mem.read p

theorem fs0 {e : Env} : fs e 0 = nv (rF e) := by unfold fs rF; simp

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem callS_step {v : Cpu} {lo d : Nat} {acc : ByteArray} (c : AtS e m a v lo d acc) :
    X86.step callSub v = {v with regs := v.regs.set .rsp (nv ((e.cpu.regs.get .rsp).toNat - 128)), mem := v.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 128)) (pcAt e.link (0x8b + 5)), rip := e.link.base + BitVec.ofNat 64 subtree_root.offset} :=
  h.call_eq 0x8b _ _ (target_of e.link 0x8b _ _ t_callS) (h.adm.valid.canonicalText _ (by decide +kernel)) v
    c.ls.core.live c.ls.rip c.ls.core.rsp

theorem mcS_eq {v : Cpu} {lo d : Nat} {acc : ByteArray} (c : AtS e m a v lo d acc) (p : Val)
    (hp : p.toNat < (e.cpu.regs.get .rsp).toNat - 128 ∨ (e.cpu.regs.get .rsp).toNat - 120 ≤ p.toNat) :
    mcS v p = v.mem.read p := by
  have r := h.room; have := h.big
  show (X86.step callSub v).mem.read p = _
  rw [h.callS_step c]
  exact store_nat_outside _ _ (by omega) _ _ (by omega)

theorem mcS_off {v : Cpu} {lo d : Nat} {acc : ByteArray} (c : AtS e m a v lo d acc) (p : Val) (ns : ¬stack e p) :
    mcS v p = v.mem.read p := by
  have r := h.room; have := h.big
  have hp := (h.stack_iff p).not.mp ns
  exact h.mcS_eq c p (by omega)

theorem within_lvl (i : Nat) (hi : i < 80) : Within a.level levelSize (addr (a.level + i)) := by
  have lf := h.levelFits
  unfold Within levelSize; rw [toNat_ofNat_lt (by omega)]; omega

theorem within_wk (i : Nat) (hi : i < 8) : Within a.work (workSize m a.work) (addr (a.work + i)) := by
  have wf := h.workFits; have wb := h.work_big
  unfold Within; rw [toNat_ofNat_lt (by omega)]; omega

theorem sub_setup {v : Cpu} {lo d : Nat} {acc : ByteArray} (c : AtS e m a v lo d acc) (hsp : SpineStart lo d)
    (hlo : lo < cnt m a) : SubSetup m (mcS v) a (rF e) (tF e) lo d := by
  have r := h.room; have := h.big
  have al := h.aligned
  have hc : cnt m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have hd64 : d ≤ 64 := by obtain ⟨k, hk, hd, _⟩ := hsp; omega
  have lf := h.levelFits
  have wf := h.workFits
  have wb := h.work_big
  have off : ∀ p : Val, ¬stack e p → mcS v p = v.mem.read p := fun p ns => h.mcS_off c p ns
  have lvl : levelAt (mcS v) a.level = levelAt v.mem.read a.level := by
    apply levelAt_same; intro i hi
    exact off _ (h.level_not_stack _ (h.within_lvl i hi))
  have rbytes : ∀ i < 8, ∀ k, k = 0 ∨ k = 8 → mcS v (addr (rF e + k + i)) = v.mem.read (addr (rF e + k + i)) := by
    intro i hi k hk
    refine h.mcS_eq c _ (Or.inr ?_)
    unfold rF; rw [toNat_ofNat_lt (by omega)]; omega
  have lo' : v.mem.readSize .q (nv (rF e)) = nv lo := by rw [← fs0]; exact c.ls.lo
  have d' : v.mem.readSize .q (nv (rF e + 8)) = nv d := c.ls.d
  have wr0 : Apart (rF e) 16 a.work (workSize m a.work) := by
    have := h.apart_fr 0 16 (by omega) (by omega) (by omega) wf h.work_not_stack
    rwa [Nat.add_zero] at this
  exact
    { agree := fun p hp => by
        have ns := h.readable_not_stack hp.1
        rw [off p ns]; exact c.ls.core.keep p ns hp.2
      walk := by rw [lvl]; exact c.ls.core.walk
      work := sameBytes_of_u64 (by
        have e1 : u64At (mcS v) a.work = u64At v.mem.read a.work :=
          u64At_same (fun i hi => off _ (h.work_not_stack _ (h.within_wk i hi)))
        rw [e1]; exact c.ls.core.wsz)
      spine := hsp
      r8 := by unfold rF; omega
      rFits := by unfold Fits rF; omega
      rLo := ⟨by omega, by
        have e1 : u64At (mcS v) (rF e) = u64At v.mem.read (rF e) :=
          u64At_same (fun i hi => by have := rbytes i hi 0 (Or.inl rfl); simpa using this)
        rw [e1]; exact u64_of_read _ _ _ (by omega) lo'⟩
      rDepth := ⟨by omega, by
        have e1 : u64At (mcS v) (rF e + 8) = u64At v.mem.read (rF e + 8) :=
          u64At_same (fun i hi => by have := rbytes i hi 8 (Or.inr rfl); simpa [Nat.add_assoc] using this)
        rw [e1]; exact u64_of_read _ _ _ (by omega) d'⟩
      tRoot := ⟨by unfold tF; omega, by unfold Fits tF; omega⟩
      wt := apart_symm (h.apart_fr 0x20 32 (by omega) (by omega) (by omega) wf h.work_not_stack)
      lt := h.apart_fr 0x20 32 (by omega) (by omega) (by unfold levelSize; omega) lf h.level_not_stack
      wr := apart_symm wr0
      tr := by unfold Apart tF rF; omega
      tShared := ⟨h.apart_fr 0x20 32 (by omega) (by omega) h.descPos h.descFits h.ns_desc,
        h.apart_fr 0x20 32 (by omega) (by omega) (by omega) h.ctxFits h.ns_ctx,
        h.apart_fr 0x20 32 (by omega) (by omega) (by omega) h.shaFits h.ns_sha,
        h.apart_fr 0x20 32 (by omega) (by omega) (by omega) h.zeroFits h.ns_zero⟩
      tValue := fun p hp hw => h.readable_not_stack (Or.inr (Or.inr (Or.inr hp))) (h.fr_in 0x20 32 (by omega) p hw) }

end Setup

end Ssz.X86_64.ssz_progressive_root
