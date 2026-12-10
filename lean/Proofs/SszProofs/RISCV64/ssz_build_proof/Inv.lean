import SszProofs.RISCV64.ssz_build_proof.Log
import SszProofs.Reference.DescriptorEnd
import SszProofs.Reference.CallSiteBuildProof

/-! `ssz_build_proof`: the memory invariant kept through both passes (`Inv`): the saved
registers in the frame slots, the `Ctx` and `sha` words that SETUP_CTX wrote, and every
readable or image byte at its entry value. A change of `Safe` bytes only (the stack below
the slots, or writable bytes outside the `Ctx`, the `sha` header and the two size words)
keeps it (`Inv.mono`), and it gives the call-site `Setup` of every call (`Inv.setup`). -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (Setup ctxOf)

local notation "ofN" => BitVec.ofNat 64

/-- The words SETUP_CTX wrote: the `sha` header (24 bytes at `scratch + 8`) and the `Ctx`
(48 bytes at `scratch + 96`). The `sha` data between them is free for the callees. -/
def InCtx (a : Args) (p : Address) : Prop := Within (a.scratch + 8) 24 p ∨ Within (a.scratch + 96) 48 p

theorem InCtx.inScr {a : Args} {p : Address} (h : InCtx a p) : InScr a p := by
  unfold InCtx Within at h; unfold InScr Within; omega

/-- Bytes whose change keeps `Inv`: the stack below the 96 bytes of slots, or writable bytes
outside SETUP_CTX's words and the two size words. -/
def Safe (b : Nat) (e : Env) (m : Bytes) (a : Args) (p : Address) : Prop :=
  (96 < (e.cpu.reg 2 - p).toNat ∧ (e.cpu.reg 2 - p).toNat ≤ b) ∨
    (writable m a p ∧ ¬InCtx a p ∧ ¬Within a.scratch 8 p ∧ ¬Within a.branch 8 p)

/-- The words SETUP_CTX wrote. -/
structure CtxW (e : Env) (m : Bytes) (a : Args) (mm : Bytes) : Prop where
  nodes : u64At mm (a.scratch + 96) = (ofN (a.type + nOff m a)).toNat
  fields : u64At mm (a.scratch + 104) = (ofN (a.type + fOff m a)).toNat
  write : u64At mm (a.scratch + 112) = 0
  end0 : u64At mm (a.scratch + 120) = 0
  sha : u64At mm (a.scratch + 128) = a.scratch + 8
  zero : u64At mm (a.scratch + 136) = (zvB e.base).toNat
  sha0 : u64At mm (a.scratch + 8) = 88
  sha1 : u64At mm (a.scratch + 16) = 24
  sha2 : u64At mm (a.scratch + 24) = 64

/-- The memory invariant of both passes. -/
structure Inv (b : Nat) (e : Env) (m : Bytes) (a : Args) (M : Memory) : Prop where
  slots : ∀ k, k < 11 → M.read64 (slot (e.cpu.reg 2) k) = e.cpu.reg (savedReg k)
  ctx : CtxW e m a (fun p => M.read8 p)
  keep : ∀ p, readable m a p ∨ Machine.image e p → M.read8 p = m p

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- A byte both readable and writable is a size word. -/
theorem rw_inter (ent : entry m a) {p : Address} (hr : readable m a p) (hw : writable m a p) :
    Within a.scratch 8 p ∨ Within a.branch 8 p := by
  obtain ⟨-, -, -, -, -, ⟨bD, bV⟩, ⟨sD, sV⟩, bG, sG, -, -⟩ := ent
  rcases hr with hr | hr | hr | hr | hr
  · exfalso
    unfold descriptorBytes Within at hr
    rcases hw with hw | hw
    · unfold Within at hw; unfold Apart at bD; omega
    · unfold scratchBytes Within at hw; unfold Apart at sD; omega
  · exfalso
    rcases hw with hw | hw
    · exact bV p hr hw
    · exact sV p hr hw
  · exfalso
    unfold Within at hr
    rcases hw with hw | hw
    · unfold Within at hw; unfold Apart at bG; omega
    · unfold scratchBytes Within at hw; unfold Apart at sG; omega
  · left; exact hr
  · right; exact hr

theorem safe_stack {p : Address} (h : 96 < (e.cpu.reg 2 - p).toNat ∧ (e.cpu.reg 2 - p).toNat ≤ b) :
    Machine.stack b e p := ⟨by omega, h.2⟩

theorem notSafe_readable (ent : entry m a) (adm : Adm b e m a) {p : Address} (hp : readable m a p) :
    ¬Safe b e m a p := by
  rintro (h | ⟨hw, -, h1, h2⟩)
  · exact (adm.stackApart p (safe_stack h)).2.1 hp
  · rcases rw_inter ent hp hw with h | h
    · exact h1 h
    · exact h2 h

theorem notSafe_image (adm : Adm b e m a) {p : Address} (hp : Machine.image e p) : ¬Safe b e m a p := by
  rintro (h | ⟨hw, -⟩)
  · exact (adm.stackApart p (safe_stack h)).1 hp
  · exact adm.dataApart p hw hp

theorem notSafe_inCtx (adm : Adm b e m a) (hs : 144 ≤ scr m a) {p : Address} (hp : InCtx a p) : ¬Safe b e m a p := by
  rintro (h | ⟨-, h1, -⟩)
  · exact (adm.stackApart p (safe_stack h)).2.2 (inScr_w hs hp.inScr)
  · exact h1 hp

theorem notSafe_slot (hb : 96 ≤ b) (big : b ≤ (e.cpu.reg 2).toNat) (adm : Adm b e m a) {k i : Nat} (hk : k < 11)
    (hi : i < 8) : ¬Safe b e m a (slot (e.cpu.reg 2) k + ofN i) := by
  rw [ssz_hash_tree_root.slot_eq _ hk hi]
  have hd : (e.cpu.reg 2 - (e.cpu.reg 2 - ofN (96 - 8 * k - i))).toNat = 96 - 8 * k - i := by
    generalize e.cpu.reg 2 = S at big; bv_omega
  rintro (h | ⟨hw, -⟩)
  · rw [hd] at h; omega
  · exact (adm.stackApart _ (ssz_level_root.stack_below (96 - 8 * k - i) (by omega) (by omega) big rfl)).2.2 hw

/-- A byte that is not `Safe` keeps its value across a change of `Safe` bytes only. -/
theorem kept {M M' : Memory} (hch : ∀ p, M'.read8 p ≠ M.read8 p → Safe b e m a p) {p : Address}
    (hp : ¬Safe b e m a p) : M'.read8 p = M.read8 p := by
  by_contra hc; exact hp (hch p hc)

theorem u64_kept (adm : Adm b e m a) (hs : 144 ≤ scr m a) {M M' : Memory}
    (hch : ∀ p, M'.read8 p ≠ M.read8 p → Safe b e m a p) {x : Nat} (hx : ∀ i < 8, InCtx a (ofN (x + i))) :
    u64At (fun p => M'.read8 p) x = u64At (fun p => M.read8 p) x :=
  ssz_value_level.u64At_agree fun i hi => kept hch (notSafe_inCtx adm hs (hx i hi))

theorem inCtx_word (hF : a.scratch + 144 ≤ 2 ^ 64) {j : Nat} (hj : (8 ≤ j ∧ j + 8 ≤ 32) ∨ (96 ≤ j ∧ j + 8 ≤ 144)) :
    ∀ i < 8, InCtx a (ofN (a.scratch + j + i)) := by
  intro i hi
  unfold InCtx Within; rw [toNat_of (by omega)]; omega

/-- `Inv` is kept by a change of `Safe` bytes only. -/
theorem Inv.mono (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a) {M M' : Memory}
    (h : Inv b e m a M) (hch : ∀ p, M'.read8 p ≠ M.read8 p → Safe b e m a p) : Inv b e m a M' := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have sF := (facts ent adm).sF
  unfold scr at sF hs
  have hF : a.scratch + 144 ≤ 2 ^ 64 := by omega
  have U : ∀ j, (8 ≤ j ∧ j + 8 ≤ 32) ∨ (96 ≤ j ∧ j + 8 ≤ 144) →
      u64At (fun p => M'.read8 p) (a.scratch + j) = u64At (fun p => M.read8 p) (a.scratch + j) :=
    fun j h1 => u64_kept adm (by unfold scr; omega) hch (inCtx_word hF h1)
  have C := h.ctx
  refine ⟨fun k hk => ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun p hp => ?_⟩
  · rw [Ssz.RISCV64.Bytes.read64_eq M M' _ (fun i hi => kept hch (notSafe_slot (by omega) big adm hk hi))]
    exact h.slots k hk
  · rw [U 96 (Or.inr (by omega))]; exact C.nodes
  · rw [U 104 (Or.inr (by omega))]; exact C.fields
  · rw [U 112 (Or.inr (by omega))]; exact C.write
  · rw [U 120 (Or.inr (by omega))]; exact C.end0
  · rw [U 128 (Or.inr (by omega))]; exact C.sha
  · rw [U 136 (Or.inr (by omega))]; exact C.zero
  · rw [U 8 (Or.inl (by omega))]; exact C.sha0
  · rw [U 16 (Or.inl (by omega))]; exact C.sha1
  · rw [U 24 (Or.inl (by omega))]; exact C.sha2
  · rcases hp with hp | hp
    · rw [kept hch (notSafe_readable ent adm hp)]; exact h.keep p (Or.inl hp)
    · rw [kept hch (notSafe_image adm hp)]; exact h.keep p (Or.inr hp)

/-- `type + fields_offset` stays below 2^64 (the entry's last conjunct). -/
theorem fo_lt (ent : entry m a) : a.type + fOff m a < 2 ^ 64 :=
  Ssz.Proofs.Reference.DescriptorEnd.BuildProof.fields_nowrap ent

theorem no_lt (ent : entry m a) : a.type + nOff m a < 2 ^ 64 :=
  Ssz.Proofs.Reference.DescriptorEnd.BuildProof.nodes_nowrap ent

/-- `Inv` gives the call-site `Setup` of every call. -/
theorem Inv.setup (ent : entry m a) (adm : Adm b e m a) (hbig : ¬scr m a < nScr m a) {M : Memory}
    (h : Inv b e m a M) : Setup m (fun p => M.read8 p) a := by
  have F := facts ent adm
  have hv := ent.1.1
  have hs := big_scr hv hbig
  have sF := F.sF
  unfold scr at sF hs
  have W := h.ctx
  have dAg : AgreeOn (descriptorBytes m a.type) m (fun p => M.read8 p) :=
    fun p hp => h.keep p (Or.inl (Or.inl hp))
  have hS := Ssz.Proofs.Reference.Frame.descSame_of_agree hv dAg
  have nO := no_lt ent
  have fO := fo_lt ent
  have hzv : (zvB e.base).toNat = (ssz_hash_tree_root.zv e.base).toNat := by rw [zvB_eq]
  have hz : ctxZero (fun p => M.read8 p) (ctxOf a) = (ssz_hash_tree_root.zv e.base).toNat := by
    unfold ctxZero ctxOf scrCtx; rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega, W.zero, hzv]
  have hsha : ctxSha (fun p => M.read8 p) (ctxOf a) = a.scratch + scrSha := by
    unfold ctxSha ctxOf scrCtx scrSha; rw [show a.scratch + 96 + 32 = a.scratch + 128 by omega]; exact W.sha
  have sA := F.sA
  refine ⟨fun p hp => h.keep p (Or.inl hp), ⟨by unfold ctxOf scrCtx; omega, by unfold Fits ctxOf scrCtx; omega,
    ?_, ?_, ?_, ?_, ?_⟩, hsha, ?_, ?_⟩
  · show ctxNodes (fun p => M.read8 p) (ctxOf a) = a.type + (descriptorAt (fun p => M.read8 p) a.type).nodesOffset
    unfold ctxNodes ctxOf scrCtx; rw [W.nodes, toNat_of nO, hS.nodesOffset]; rfl
  · show ctxFields (fun p => M.read8 p) (ctxOf a) = a.type + (descriptorAt (fun p => M.read8 p) a.type).fieldsOffset
    unfold ctxFields ctxOf scrCtx
    rw [show a.scratch + 96 + 8 = a.scratch + 104 by omega, W.fields, toNat_of fO, hS.fieldsOffset]; rfl
  · rw [hsha]; unfold scrSha
    refine ⟨by omega, by unfold Fits; omega, W.sha0, ?_, ?_⟩
    · rw [show a.scratch + 8 + 8 = a.scratch + 16 by omega]; exact W.sha1
    · rw [show a.scratch + 8 + 16 = a.scratch + 24 by omega]; exact W.sha2
  · rw [hz]; exact ssz_hash_tree_root.zt_holds adm (fun p hp => h.keep p (Or.inr hp))
  · left; unfold ctxWrite ctxOf scrCtx; rw [show a.scratch + 96 + 16 = a.scratch + 112 by omega]; exact W.write
  · rw [hz]; exact ssz_hash_tree_root.zt_apart adm (x := a.scratch) (n := scratchSize m a.scratch)
      (by unfold scratchSize; omega) (by unfold scratchSize; omega) (fun p hp => Or.inr hp)
  · rw [hz]; exact ssz_hash_tree_root.zt_apart adm (x := a.branch) (n := branchSize m a.branch)
      (by have := F.b24; omega) F.bF (fun p hp => Or.inl hp)

end

end Ssz.RISCV64.ssz_build_proof
