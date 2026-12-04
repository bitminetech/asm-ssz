import SszProofs.X86_64.ssz_build_proof.CtxRun
import SszProofs.X86_64.ssz_hash_tree_root.CallV

/-! The call-site `Setup` of `ssz_build_proof` (`BuildProofCall.Setup`) at every memory that
keeps `Inv`: the readable bytes, the `Ctx` and `sha` words, and the code. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (ctxOf)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem code_same {M : Mem} (inv : Inv e m a M) (p : Val) (hc : code e.link p) : M.read p = e.cpu.mem.read p := by
  rw [inv.keep p (h.code_not_stack hc) (fun w => h.adm.dataApart p w hc), h.adm.memory]

theorem inv_text {M : Mem} (inv : Inv e m a M) : TextLoaded e.link M :=
  h.adm.loaded.text.frame (fun p hp => h.code_same inv p (Or.inl hp))

theorem zero_word (hb : Big m a) {M : Mem} (inv : Inv e m a M) :
    ctxZero (fun p => M.read p) (ctxOf a) = e.link.base.toNat + zeroHashesOffset := by
  have sf := h.scr_big hb
  have t := h.adm.valid.text
  have ze := ssz_hash_tree_root.zero_end
  unfold ctxZero ctxOf scrCtx
  exact ssz_hash_tree_root.u64_of_read _ _ _ (by omega) (by omega) inv.ctx.zero

theorem zero_code (i : Nat) (hi : i < 65 * 32) : code e.link (nv (e.link.base.toNat + zeroHashesOffset + i)) := by
  have t := h.adm.valid.text
  have ze := ssz_hash_tree_root.zero_end
  left
  have eq : nv (e.link.base.toNat + zeroHashesOffset + i) = e.link.base + BitVec.ofNat 64 (zeroHashesOffset + i) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_ofNat_lt (by omega), BitVec.toNat_add, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [eq]; show ((e.link.base + _) - e.link.base).toNat < textSize
  rw [BitVec.add_comm, BitVec.add_sub_cancel, toNat_ofNat_lt (by omega)]; omega

/-- The call-site `Setup` at a memory that keeps `Inv`. -/
theorem bp_setup (hb : Big m a) {M : Mem} (inv : Inv e m a M) :
    CallSite.BuildProofCall.Setup m (fun p => M.read p) a := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  have fl := h.fields_fit
  have t := h.adm.valid.text
  have ze := ssz_hash_tree_root.zero_end
  have dsame (k : Nat) (hk : k + 8 ≤ (descriptorAt m a.type).size) :
      u64At (fun p => M.read p) (a.type + k) = u64At m (a.type + k) :=
    Frame.u64At_same (fun i hi => inv.rd _ (h.desc_r _ (by omega) (by omega)))
  have rd (x v : Nat) (hx : x + 8 ≤ 2 ^ 64) (hv : v < 2 ^ 64) (hr : M.readSize .q (nv x) = nv v) :
      u64At (fun p => M.read p) x = v := ssz_hash_tree_root.u64_of_read M x v hx hv hr
  have zfit : e.link.base.toNat + zeroHashesOffset < 2 ^ 64 := by omega
  have zt : ZeroTable (fun p => M.read p) (e.link.base.toNat + zeroHashesOffset) :=
    ssz_hash_tree_root.zero_table e.link h.adm.valid e.cpu.mem h.adm.loaded.zero _ (fun j hj => by
      have eq : nv (e.link.base.toNat + zeroHashesOffset + j) = e.link.base + BitVec.ofNat 64 (zeroHashesOffset + j) := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_ofNat_lt (by omega), BitVec.toNat_add, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      show M.read _ = _
      rw [eq]
      apply h.code_same inv
      left; rw [BitVec.add_comm, BitVec.add_sub_cancel, toNat_ofNat_lt (by omega)]; omega)
  have hzero := h.zero_word hb inv
  have hsha : ctxSha (fun p => M.read p) (ctxOf a) = a.scratch + 8 := by
    unfold ctxSha ctxOf scrCtx; exact rd _ _ (by omega) (by omega) inv.ctx.sha
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  refine ⟨fun p hp => inv.rd p hp, ?_, hsha, ?_, ?_⟩
  · unfold CtxFor
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold ctxOf scrCtx; omega
    · unfold Fits ctxOf scrCtx; omega
    · unfold ctxNodes ctxOf scrCtx
      show _ = a.type + u64At (fun p => M.read p) (a.type + 8)
      rw [dsame 8 (by omega), rd _ _ (by omega) (by simp only [descriptorAt] at *; omega) inv.ctx.nodes]; rfl
    · unfold ctxFields ctxOf scrCtx
      show _ = a.type + u64At (fun p => M.read p) (a.type + 24)
      rw [dsame 24 (by simp only [descriptorAt] at *; omega),
        rd _ _ (by omega) fl inv.ctx.fields]; rfl
    · rw [hsha]
      refine ⟨by omega, by unfold Fits; omega, rd _ _ (by omega) (by decide) inv.ctx.s0,
        rd _ _ (by omega) (by decide) inv.ctx.s8, rd _ _ (by omega) (by decide) inv.ctx.s16⟩
    · rw [hzero]; exact zt
    · left; unfold ctxWrite ctxOf scrCtx; exact rd _ _ (by omega) (by decide) inv.ctx.write
  · rw [hzero]
    exact ssz_hash_tree_root.apart_of (e.link.base.toNat + zeroHashesOffset) (65 * 32) a.scratch
      (scratchSize m a.scratch) (by decide) (by omega) (by omega) (by omega) (code e.link) (writable m a)
      h.zero_code (fun i hi => h.scr_w _ (by omega) (by omega)) (fun p c w => h.adm.dataApart p w c)
  · rw [hzero]
    exact ssz_hash_tree_root.apart_of (e.link.base.toNat + zeroHashesOffset) (65 * 32) a.branch
      (branchSize m a.branch) (by decide) (by omega) (by omega) (by omega) (code e.link) (writable m a)
      h.zero_code (fun i hi => Or.inl (within_nv (by omega) hi)) (fun p c w => h.adm.dataApart p w c)

/-- The zero roots start at a multiple of 8 (`link.base % 8 = 0`). -/
theorem zero_aligned (hb : Big m a) {M : Mem} (inv : Inv e m a M) :
    ctxZero (fun p => M.read p) (ctxOf a) % 8 = 0 := by
  rw [h.zero_word hb inv]
  have := h.base8
  have : zeroHashesOffset % 8 = 0 := by decide
  omega

end Setup

end Ssz.X86_64.ssz_build_proof
