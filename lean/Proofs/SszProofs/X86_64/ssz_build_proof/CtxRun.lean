import SszProofs.X86_64.ssz_build_proof.Ctx

/-! The SETUP_CTX block as a piece: from the head state at 88 (index at least 2, the
scratch size check passed) to label 30 of pass 0. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem ctx_writable (hb : Big m a) (p : Val) (cb : CtxBytes a p) : writable m a p := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  right; show Within a.scratch (scratchSize m a.scratch) p
  rcases cb with cb | cb <;> (unfold Within at cb ⊢; omega)

theorem branch_word {M : Mem} (hk : Keep0 e M) : M.readSize .q (nv a.branch) = nv (branchSize m a.branch) := by
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  apply h.u64_off hk
  intro j hj
  exact h.writable_not_stack (Or.inl (within_nv (by omega) (by omega)))

/-- A readable byte is not a `Ctx` or `sha` byte. -/
theorem not_ctx_of_readable (hb : Big m a) (p : Val) (hp : readable m a p) : ¬CtxBytes a p := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  intro cb
  have cw : Within a.scratch (scratchSize m a.scratch) p := by
    rcases cb with cb | cb <;> (unfold Within at cb ⊢; omega)
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, apBS, _, ⟨apD, apV⟩, _, apG, _⟩ := h.entry
  rcases hp with hp | hp | hp | hp | hp
  · unfold Apart at apD; unfold descriptorBytes Within at hp; unfold Within at cw; omega
  · exact apV p hp cw
  · unfold Apart at apG; unfold Within at hp cw; omega
  · unfold Within at hp; rcases cb with cb | cb <;> (unfold Within at cb; omega)
  · unfold Apart at apBS; unfold Fits at bF; unfold Within at hp cw; omega

theorem ctx_part {u : Cpu} (hu : Hd e m a 88 u) (hb : Big m a) (i2 : 2 ≤ index m a) :
    ∃ tr v, BPiece e m a u v tr 18 ∧ At30 e m a 0 v := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  have r := h.room
  have dsp := h.dsp
  have il := h.index_lt
  have text : TextLoaded e.link u.mem := h.keep0_text hu.keep
  have nz : u.regs.get .r15 ≠ 0 := by
    rw [hu.r15]; intro c
    have := congrArg BitVec.toNat c; rw [toNat_ofNat_lt il] at this; simp at this; omega
  have R0 := h.sp_toNat
  have a38 : u.regs.get .rsp + 0x38 = nv ((e.cpu.regs.get .rsp).toNat - 184 + 56) := by
    rw [hu.rsp]; exact h.sp_add 56 (by omega)
  have tw (k : Nat) (hk : k ∈ [8, 16, 24, 96, 104, 112, 120, 128, 136]) :
      TextApart e.link (u.regs.get .rcx + BitVec.ofNat 64 k) := by
    have k8 : 8 ≤ k ∧ k ≤ 136 := by simp at hk; omega
    rw [hu.rcx, nv_nv]
    exact h.textApart_writable _ (by omega) (fun j hj => h.scr_w _ (by omega) (by omega))
  have tp : TextApart e.link (u.regs.get .rsp + 0x38) := by
    rw [a38]; exact h.textApart_stack _ (by omega) (by omega)
  obtain ⟨tr, p⟩ := block_piece (N := 4240) (Al := Allowed e m a) (C := CallOk) bp member 88 ctxB l_ctxB u hu.rip
    (ctxB_straight u hu.live nz e.link text tw tp) ctxB_plain (by
      rw [ctxB_access u hu.live nz, hu.rcx, hu.rdi, a38]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Allowed, Bool.false_eq_true, if_false, if_true] at hj ⊢ <;>
        simp only [ofNat_add_lit, nv_nv]
      · exact Or.inr (Or.inr (Or.inl (h.desc_r _ (by omega) (by omega))))
      · exact Or.inr (Or.inr (h.scr_w _ (by omega) (by omega)))
      · exact Or.inr (Or.inr (Or.inl (h.desc_r _ (by omega) (by omega))))
      · exact Or.inr (Or.inr (h.scr_w _ (by omega) (by omega)))
      · exact Or.inr (Or.inr (h.scr_w _ (by omega) (by omega)))
      · exact Or.inr (Or.inr (h.scr_w _ (by omega) (by omega)))
      · exact Or.inr (Or.inr (h.scr_w _ (by omega) (by omega)))
      · exact Or.inr (Or.inr (h.scr_w _ (by omega) (by omega)))
      · exact Or.inr (Or.inr (h.scr_w _ (by omega) (by omega)))
      · exact Or.inr (Or.inr (h.scr_w _ (by omega) (by omega)))
      · exact Or.inr (Or.inr (h.scr_w _ (by omega) (by omega)))
      · left; exact h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega))
    (fun x hx => by rw [ctxB_rsp u hu.live nz x hx, hu.rsp]; exact dsp)
  obtain ⟨l, rip, mem, df, rbx, rbp, rsp, r15, _, _, _⟩ := ctxB_facts u hu.live nz
  have memE : (runBlock ctxB u).mem = (ctxMem e m a u.mem).writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 184 + 56)) 0 := by
    rw [mem, h.ctxM_eq hu hb, show (0x38 : Val) = BitVec.ofNat 64 56 from rfl, h.sp_add 56 (by omega)]
  have nsc : ∀ p, ¬stack e p → ((ctxMem e m a u.mem).writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 184 + 56)) 0).read p =
      (ctxMem e m a u.mem).read p := by
    intro p ns
    have := (h.stack_iff p).not.mp ns
    exact store_nat_outside _ _ (by omega) _ _ (by omega)
  refine ⟨tr, _, p, ⟨l, by rw [df, hu.df], by rw [rip, hu.rip, pcOf_next], by rw [rsp, hu.rsp],
    by rw [rbx, hu.rcx, ofNat_add_lit], ?_, by rw [r15, hu.r15], ?_, ?_, fun c => absurd c (by decide)⟩⟩
  · rw [rbp, hu.r15, bsr_index _ (by rw [← hu.r15]; exact nz), toNat_ofNat_lt il]
  · rw [memE]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro q ns nw
      rw [nsc q ns, ctx_keep _ (by omega) q (fun cb => nw (h.ctx_writable hb q cb)), hu.keep q ns, h.adm.memory]
    · have sv0 : Saved e (ctxMem e m a u.mem) := by
        intro q lo hi
        rw [ctx_keep _ (by omega) q (fun cb => h.writable_not_stack (h.ctx_writable hb q cb)
          (h.stack_frame q (by omega) hi))]
        exact hu.saved q lo hi
      exact saved_store' sv0 _ (by omega) (by omega) _
    · have stw (k : Nat) (hk : 96 ≤ k ∧ k ≤ 120) :
          ((ctxMem e m a u.mem).writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 184 + 56)) 0).readSize .q
            (nv ((e.cpu.regs.get .rsp).toNat - 184 + k)) = u.mem.readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 184 + k)) := by
        rw [rd_over' _ _ _ _ (by omega) (by omega) (by omega)]
        apply load_congr
        intro j hj
        rw [nv_add, toNat_ofNat_lt (by omega)]
        have hs : stack e (nv ((e.cpu.regs.get .rsp).toNat - 184 + k + j)) :=
          h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega)
        exact ctx_keep _ (by omega) _ (fun cb => h.writable_not_stack (h.ctx_writable hb _ cb) hs)
      obtain ⟨sv, sb, ss, sr⟩ := hu.slots
      refine ⟨?_, ?_, ?_, ?_⟩
      · rw [show (0x60 : Val) = BitVec.ofNat 64 96 from rfl, h.sp_add 96 (by omega), stw 96 (by omega),
          ← h.sp_add 96 (by omega)]; exact sv
      · rw [show (0x68 : Val) = BitVec.ofNat 64 104 from rfl, h.sp_add 104 (by omega), stw 104 (by omega),
          ← h.sp_add 104 (by omega)]; exact sb
      · rw [show (0x70 : Val) = BitVec.ofNat 64 112 from rfl, h.sp_add 112 (by omega), stw 112 (by omega),
          ← h.sp_add 112 (by omega)]; exact ss
      · rw [show (0x78 : Val) = BitVec.ofNat 64 120 from rfl, h.sp_add 120 (by omega), stw 120 (by omega),
          ← h.sp_add 120 (by omega)]; exact sr
    · exact (ctx_words (e := e) (m := m) (a := a) u.mem (by omega)).transfer (by omega) (fun q cb =>
        nsc q (h.writable_not_stack (h.ctx_writable hb q cb)))
    · intro q hq
      have ns := h.readable_not_stack hq
      rw [nsc q ns, ctx_keep _ (by omega) q (h.not_ctx_of_readable hb q hq), hu.keep q ns, h.adm.memory]
  · rw [memE, show (0x38 : Val) = BitVec.ofNat 64 56 from rfl, h.sp_add 56 (by omega), load_store]; rfl

end Setup

end Ssz.X86_64.ssz_build_proof
