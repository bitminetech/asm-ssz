import SszProofs.X86_64.ssz_build_proof.Final
import SszProofs.X86_64.ssz_build_proof.Blocks1
import SszProofs.Reference.CallSiteBuildProof4

/-! SETUP_CTX, `bsr` and the pass word of `ssz_build_proof`: from the head state at 88 to
label 30 (offset 184) of pass 0, 18 instructions.

`Inv`: what every state of the two passes keeps: the bytes off the stack and off the
footprint, the saved registers, the argument slots, the `Ctx` and `sha` words, and the
`size` word of `branch`. `At30 P`: a state at label 30 of pass `P`. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)

theorem nv_nv (x y : Nat) : nv x + nv y = nv (x + y) := (BitVec.ofNat_add x y).symm

/-- The words of the `Ctx` (at `scratch + 96`) and of the `sha` header (at `scratch + 8`). -/
structure CtxW (e : Env) (m : Bytes) (a : Args) (M : Mem) : Prop where
  nodes : M.readSize .q (nv (a.scratch + 96)) = nv (a.type + (descriptorAt m a.type).nodesOffset)
  fields : M.readSize .q (nv (a.scratch + 104)) = nv (a.type + (descriptorAt m a.type).fieldsOffset)
  write : M.readSize .q (nv (a.scratch + 112)) = nv 0
  sha : M.readSize .q (nv (a.scratch + 128)) = nv (a.scratch + 8)
  zero : M.readSize .q (nv (a.scratch + 136)) = nv (e.link.base.toNat + zeroHashesOffset)
  s0 : M.readSize .q (nv (a.scratch + 8)) = nv 88
  s8 : M.readSize .q (nv (a.scratch + 16)) = nv 24
  s16 : M.readSize .q (nv (a.scratch + 24)) = nv 64

/-- The bytes of the `sha` header and of the `Ctx`. -/
def CtxBytes (a : Args) (p : Address) : Prop := Within (a.scratch + 8) 24 p ∨ Within (a.scratch + 96) 48 p

theorem CtxW.transfer {e : Env} {m : Bytes} {a : Args} {M M' : Mem} (h : CtxW e m a M)
    (fit : a.scratch + 144 ≤ 2 ^ 64) (s : ∀ p, CtxBytes a p → M'.read p = M.read p) : CtxW e m a M' := by
  have w (x : Nat) (lo : a.scratch + 8 ≤ x ∧ x + 8 ≤ a.scratch + 32 ∨ a.scratch + 96 ≤ x ∧ x + 8 ≤ a.scratch + 144) :
      M'.readSize .q (nv x) = M.readSize .q (nv x) := by
    apply load_congr
    intro j hj
    rw [← BitVec.ofNat_add]
    exact s _ (by unfold CtxBytes Within; rw [toNat_ofNat_lt (by omega)]; omega)
  exact ⟨(w _ (by omega)).trans h.nodes, (w _ (by omega)).trans h.fields, (w _ (by omega)).trans h.write,
    (w _ (by omega)).trans h.sha, (w _ (by omega)).trans h.zero, (w _ (by omega)).trans h.s0,
    (w _ (by omega)).trans h.s8, (w _ (by omega)).trans h.s16⟩

/-- What every state of the two passes keeps. -/
structure Inv (e : Env) (m : Bytes) (a : Args) (M : Mem) : Prop where
  keep : ∀ p, ¬stack e p → ¬writable m a p → M.read p = m p
  saved : Saved e M
  slots : ArgSlots e m a M
  ctx : CtxW e m a M
  rd : ∀ p, readable m a p → M.read p = m p

/-- floor(log2 index): the branch length `D`. -/
abbrev dOf (m : Bytes) (a : Args) : Nat := Nat.log2 (index m a)

/-- A state at label 30 (offset 184) of pass `P`. -/
structure At30 (e : Env) (m : Bytes) (a : Args) (P : Nat) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rip : u.rip = pcAt e.link 184
  rsp : u.regs.get .rsp = SP e
  rbx : u.regs.get .rbx = nv (a.scratch + 96)
  rbp : u.regs.get .rbp = nv (dOf m a)
  r15 : u.regs.get .r15 = nv (index m a)
  inv : Inv e m a u.mem
  pass : u.mem.readSize .q (SP e + 0x38) = nv P
  head : P = 1 → u.mem.readSize .q (nv (a.branch + 8)) = nv 24 ∧
    u.mem.readSize .q (nv (a.branch + 16)) = nv (dOf m a)

/-- The memory after SETUP_CTX, over the memory `M` before it. -/
def ctxMem (e : Env) (m : Bytes) (a : Args) (M : Mem) : Mem :=
  ((((((((M.writeSize .q (nv (a.scratch + 96)) (nv (a.type + (descriptorAt m a.type).nodesOffset))).writeSize .q
    (nv (a.scratch + 104)) (nv (a.type + (descriptorAt m a.type).fieldsOffset))).writeSize .q (nv (a.scratch + 112)) 0).writeSize .q
    (nv (a.scratch + 120)) 0).writeSize .q (nv (a.scratch + 128)) (nv (a.scratch + 8))).writeSize .q
    (nv (a.scratch + 8)) 0x58).writeSize .q (nv (a.scratch + 16)) 0x18).writeSize .q
    (nv (a.scratch + 24)) 0x40).writeSize .q (nv (a.scratch + 136)) (nv (e.link.base.toNat + zeroHashesOffset))

theorem ctx_words {e : Env} {m : Bytes} {a : Args} (M : Mem) (fit : a.scratch + 144 ≤ 2 ^ 64) :
    CtxW e m a (ctxMem e m a M) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (disch := omega) only [ctxMem, Setup.rd_over', load_store] <;> rfl

theorem ctx_keep {e : Env} {m : Bytes} {a : Args} (M : Mem) (fit : a.scratch + 144 ≤ 2 ^ 64) (p : Val)
    (hp : ¬CtxBytes a p) : (ctxMem e m a M).read p = M.read p := by
  unfold CtxBytes Within at hp
  simp (disch := omega) only [ctxMem, store_nat_outside]

/-- The scratch size check passes. -/
abbrev Big (m : Bytes) (a : Args) : Prop := ¬scratchSize m a.scratch < (rootNode m a.type).scratch

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem scr_big (hb : Big m a) :
    a.scratch + 256 ≤ a.scratch + scratchSize m a.scratch ∧ a.scratch + scratchSize m a.scratch < 2 ^ 64 ∧
      a.scratch % 8 = 0 := by
  obtain ⟨s, _, _⟩ := Ssz.Proofs.Reference.CallSite.BuildProofCall.size_ge h.entry hb
  obtain ⟨_, _, ⟨s8, _⟩, _⟩ := h.entry
  exact ⟨s, h.scratch_fits, s8⟩

theorem scr_w (x : Nat) (lo : a.scratch ≤ x) (hi : x < a.scratch + scratchSize m a.scratch) : writable m a (nv x) := by
  have := h.scratch_fits
  right; show Within a.scratch (scratchSize m a.scratch) _
  unfold Within; rw [toNat_ofNat_lt (by omega)]; omega

theorem desc_r (x : Nat) (lo : a.type ≤ x) (hi : x < a.type + (descriptorAt m a.type).size) : readable m a (nv x) := by
  obtain ⟨_, fit, _⟩ := h.desc_facts
  left; show Within a.type (descriptorAt m a.type).size _
  unfold Within; rw [toNat_ofNat_lt (by omega)]; omega

theorem zero_nv : pcAt e.link 88 + BitVec.ofNat 64 72 + BitVec.ofNat 64 7 + 0x1709 =
    nv (e.link.base.toNat + zeroHashesOffset) := by
  rw [pcOf_next, zero_addr]
  have t := h.adm.valid.text
  have : zeroHashesOffset < textSize := by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_ofNat_lt (by decide), toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem ctxM_eq {u : Cpu} (hu : Hd e m a 88 u) (hb : Big m a) :
    ctxM u = (ctxMem e m a u.mem).writeSize .q (SP e + 0x38) 0 := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  obtain ⟨_, _, _, _, _, _, ⟨apS, _⟩, _⟩ := h.entry
  unfold Apart at apS
  have wN : u.mem.readSize .q (nv (a.type + 8)) = nv (descriptorAt m a.type).nodesOffset :=
    h.desc_u64 hu.keep 8 (by omega)
  have wF : u.mem.readSize .q (nv (a.type + 24)) = nv (descriptorAt m a.type).fieldsOffset :=
    h.desc_u64 hu.keep 24 (by omega)
  have zz := h.zero_nv
  simp only [ctxM, ctxM1, ctxF, ctxN, ctxMem, hu.rcx, hu.rdi, hu.rip, hu.rsp, zz]
  simp only [ofNat_add_lit]
  rw [wN, rd_over' _ _ _ _ (by omega) (by omega) (by omega), wF, nv_nv, nv_nv, Nat.add_comm (descriptorAt m a.type).nodesOffset,
    Nat.add_comm (descriptorAt m a.type).fieldsOffset]

end Setup

end Ssz.X86_64.ssz_build_proof
