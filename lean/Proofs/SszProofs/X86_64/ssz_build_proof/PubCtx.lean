import SszProofs.X86_64.ssz_build_proof.PubSeg0

/-! SETUP_CTX for two runs: `ctx_pt` (the exact piece of `ctx_part`) and `Pr.ctx` (`CtxPair`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)
open Ssz.X86_64.ssz_child_level (PT)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem r15_ne {u : Cpu} (hu : Hd e m a 88 u) (i2 : 2 ≤ index m a) : u.regs.get .r15 ≠ 0 := by
  have il := h.index_lt
  rw [hu.r15]; intro c
  have := congrArg BitVec.toNat c; rw [toNat_ofNat_lt il] at this; simp at this; omega

theorem ctx_pt {u : Cpu} (hu : Hd e m a 88 u) (hb : Big m a) (i2 : 2 ≤ index m a) :
    ∃ v tr, At30 e m a 0 v ∧ PT e u v tr 18 (accessList (observe u ctxB)) [] := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have r := h.room
  have text : TextLoaded e.link u.mem := h.keep0_text hu.keep
  have nz := h.r15_ne hu i2
  have a38 : u.regs.get .rsp + 0x38 = nv ((e.cpu.regs.get .rsp).toNat - 184 + 56) := by
    rw [hu.rsp]; exact h.sp_add 56 (by omega)
  have tw (k : Nat) (hk : k ∈ [8, 16, 24, 96, 104, 112, 120, 128, 136]) :
      TextApart e.link (u.regs.get .rcx + BitVec.ofNat 64 k) := by
    have k8 : 8 ≤ k ∧ k ≤ 136 := by simp at hk; omega
    rw [hu.rcx, nv_nv]
    exact h.textApart_writable _ (by omega) (fun j hj => h.scr_w _ (by omega) (by omega))
  have tp : TextApart e.link (u.regs.get .rsp + 0x38) := by
    rw [a38]; exact h.textApart_stack _ (by omega) (by omega)
  obtain ⟨tr, v, p, A⟩ := h.ctx_part hu hb i2
  obtain ⟨tr', X⟩ := pt_block e 88 ctxB l_ctxB u hu.rip (ctxB_straight u hu.live nz e.link text tw tp) ctxB_plain
  exact ⟨v, tr, A, p.pt (X.congr rfl (by decide) rfl rfl)⟩

end Setup

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

/-- **`CtxPair`**: SETUP_CTX in both runs. -/
theorem Pr.ctx : CtxPair e₁ e₂ m₁ m₂ a := by
  intro u₁ u₂ hu₁ hu₂ hb₁ hb₂ i2
  have i2' : 2 ≤ index m₂ a := by rw [pr.index_same]; exact i2
  obtain ⟨v₁, x₁, c₁, X₁⟩ := pr.h₁.ctx_pt hu₁ hb₁ i2
  obtain ⟨v₂, x₂, c₂, X₂⟩ := pr.h₂.ctx_pt hu₂ hb₂ i2'
  refine ⟨v₁, v₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl ?_ rfl), c₁, c₂⟩
  rw [ctxB_access u₁ hu₁.live (pr.h₁.r15_ne hu₁ i2), ctxB_access u₂ hu₂.live (pr.h₂.r15_ne hu₂ i2'), hu₁.rcx,
    hu₂.rcx, hu₁.rdi, hu₂.rdi, hu₁.rsp, hu₂.rsp, pr.sp_eq]

end

end Ssz.X86_64.ssz_build_proof
