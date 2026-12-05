import SszProofs.X86_64.ssz_deserialize_size.PreCall

/-! `fixB` and `varB` as pieces: from the size branch to the `call` of DE_TOP's callee. -/
namespace Ssz.X86_64.DeSer
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 Ssz.Contract.DeserializeSize MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI)
open Ssz.X86_64.ssz_hash_tree_root (rd_over u64_of_read read_same)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h
variable {r : Routine} {o wr v : Nat} {X : Address → Prop}

theorem varM_facts {w : Cpu} {j : Nat} (hb : Big m a) (hu : TOut r e m a wr X v j w) :
    Mm e m a wr X (varM w) ∧ TWords e m a v (varM w) ∧ (varM w).readSize .q (SP e + 0x10) = nv 2 := by
  have rm := h.room
  have spv : SP e = nv ((e.cpu.regs.get .rsp).toNat - 120) := rfl
  have eq : varM w = w.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 120 + 0x10)) (nv 2) := by
    unfold varM; rw [hu.rsp, spv]; simp only [ofNat_add_lit]; rfl
  obtain ⟨m1, t1⟩ := h.stack_store hb hu.mm hu.words 0x10 (Or.inl rfl) (nv 2)
  rw [eq]
  refine ⟨m1, t1, ?_⟩
  rw [spv]; simp only [ofNat_add_lit]
  simp (disch := omega) only [rd_over, load_store]

theorem fix_pre (S : PreSite r o) {w : Cpu} (hu : TOut r e m a wr X v (0xe9 + o) w) (hb : Big m a)
    (hs : (rootNode m a.type).sszSize ≠ 0) :
    ∃ tr f, SPiece e m a w f tr 8 ∧ AtCall r e m a wr X v (0x10d + o) 0 f := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  have rm := h.room
  have dsp := h.dsp
  have text := h.mm_text hu.mm
  have spv : SP e = nv ((e.cpu.regs.get .rsp).toNat - 120) := rfl
  obtain ⟨tr1, p1⟩ := block_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) r S.member (0xe9 + o) fixB S.l_fixB w hu.rip
    (fixB_straight w hu.live e.link text (fun k hk => by
        have k8 : k ≤ 0x28 := by simp at hk; omega
        rw [hu.rsp, spv, nv_nv]
        exact h.textApart_stack _ (by omega) (by omega)))
    fixB_plain (by
      rw [fixB_access w hu.live, hu.r12, hu.rsp, spv]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl | rfl <;> simp only at hj ⊢ <;> simp only [ofNat_add_lit, nv_nv]
      all_goals first
        | (left; exact h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega))
        | (right; right; simp only [Allowed, Bool.false_eq_true, if_false, if_true]
           exact Or.inl (h.desc_r _ (by omega) (by omega))))
    (fun x hx => by rw [fixB_rsp w hu.live x hx, hu.rsp]; exact dsp)
  obtain ⟨l1, rip1, mem1, df1, rdi1, rsi1, rdx1, rcx1, g1⟩ := fixB_facts w hu.live
  generalize hs1 : runBlock fixB w = f at p1 l1 rip1 mem1 df1 rdi1 rsi1 rdx1 rcx1 g1
  obtain ⟨mm', tw', fw, nw⟩ := h.fixM_facts hb hu
  refine ⟨_, f, p1, ⟨l1, by rw [df1, hu.df], by rw [rip1, hu.rip, pcOf_next, show 0xe9 + o + 36 = 0x10d + o by omega], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, fun _ => ?_⟩⟩
  · rw [g1 _ (by decide) (by decide) (by decide) (by decide) (by decide), hu.rsp]
  · rw [g1 _ (by decide) (by decide) (by decide) (by decide) (by decide), hu.rbx]
  · rw [g1 _ (by decide) (by decide) (by decide) (by decide) (by decide), hu.r12]
  · rw [g1 _ (by decide) (by decide) (by decide) (by decide) (by decide), hu.r13]
  · rw [g1 _ (by decide) (by decide) (by decide) (by decide) (by decide), hu.r14]
  · rw [g1 _ (by decide) (by decide) (by decide) (by decide) (by decide), hu.r15]
  · rw [g1 _ (by decide) (by decide) (by decide) (by decide) (by decide), hu.rbp]
  · rw [rdi1, hu.rbx]
  · rw [rsi1, hu.r12]
  · rw [rdx1, hu.rsp]
  · rw [rcx1, hu.rsp, spv, ofNat_add_lit, show (e.cpu.regs.get .rsp).toNat - 120 + 32 = (e.cpu.regs.get .rsp).toNat - 88 by omega]
  · rw [mem1]; exact mm'
  · rw [mem1]; exact tw'
  · rw [mem1]; exact fw
  · rw [mem1]; exact nw

theorem var_pre (S : PreSite r o) {w : Cpu} (hu : TOut r e m a wr X v (0x123 + o) w) (hb : Big m a)
    (hs : (rootNode m a.type).sszSize = 0) :
    ∃ tr f, SPiece e m a w f tr 5 ∧ AtCall r e m a wr X v (0x13a + o) 2 f := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have rm := h.room
  have dsp := h.dsp
  have text := h.mm_text hu.mm
  have spv : SP e = nv ((e.cpu.regs.get .rsp).toNat - 120) := rfl
  obtain ⟨tr1, p1⟩ := block_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) r S.member (0x123 + o) varB S.l_varB w hu.rip
    (varB_straight w hu.live e.link text (fun k hk => by
        have k8 : k ≤ 0x10 := by simp at hk; omega
        rw [hu.rsp, spv, nv_nv]
        exact h.textApart_stack _ (by omega) (by omega)))
    varB_plain (by
      rw [varB_access w hu.live, hu.rsp, spv]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl <;> simp only at hj ⊢ <;> simp only [ofNat_add_lit, nv_nv]
      left; exact h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega))
    (fun x hx => by rw [varB_rsp w hu.live x hx, hu.rsp]; exact dsp)
  obtain ⟨l1, rip1, mem1, df1, rdi1, rsi1, rdx1, rcx1, g1⟩ := varB_facts w hu.live
  generalize hs1 : runBlock varB w = f at p1 l1 rip1 mem1 df1 rdi1 rsi1 rdx1 rcx1 g1
  obtain ⟨mm', tw', fw⟩ := h.varM_facts hb hu
  refine ⟨_, f, p1, ⟨l1, by rw [df1, hu.df], by rw [rip1, hu.rip, pcOf_next, show 0x123 + o + 23 = 0x13a + o by omega], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, fun hne => absurd hs hne⟩⟩
  · rw [g1 _ (by decide) (by decide) (by decide) (by decide), hu.rsp]
  · rw [g1 _ (by decide) (by decide) (by decide) (by decide), hu.rbx]
  · rw [g1 _ (by decide) (by decide) (by decide) (by decide), hu.r12]
  · rw [g1 _ (by decide) (by decide) (by decide) (by decide), hu.r13]
  · rw [g1 _ (by decide) (by decide) (by decide) (by decide), hu.r14]
  · rw [g1 _ (by decide) (by decide) (by decide) (by decide), hu.r15]
  · rw [g1 _ (by decide) (by decide) (by decide) (by decide), hu.rbp]
  · rw [rdi1, hu.rbx]
  · rw [rsi1, hu.r12]
  · rw [rdx1, hu.rsp]
  · rw [rcx1, hu.rsp, spv, ofNat_add_lit, show (e.cpu.regs.get .rsp).toNat - 120 + 32 = (e.cpu.regs.get .rsp).toNat - 88 by omega]
  · rw [mem1]; exact mm'
  · rw [mem1]; exact tw'
  · rw [mem1]; exact fw

end Setup

end Ssz.X86_64.DeSer
