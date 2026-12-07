import SszProofs.X86_64.ssz_decode_value.DecodePubVariableChildSteps
import SszProofs.X86_64.ssz_decode_value.DecodePubVariableScan

/-! The accepted offset scan enters the child loop after initializing its locals. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_get_generalized_index (stImm_step)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt nestedStart)

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

theorem nest_init_observed {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {r b count k : Nat} {s : DState} (I : VariableScanAt e m a u r b s count k 1842)
    (F : NestF m a r b s count) (mode : ctxWrite m a.ctx = 0) :
    ∃ tr v, DPiece e m a u v tr 7 ∧ NestTrace e m a v r b s count 0 (nestedStart r b s count) ∧
      tr.map Prod.snd = [i1842, i1847, i1851, i1856, i1871, i1875, i1879] ∧
      accessList (observe u (tr.map Prod.snd)) =
        [⟨true, SP e + 0x58#64, 8⟩, ⟨false, nv a.cursor + 8#64, 8⟩, ⟨false, nv a.ctx + 0x10#64, 8⟩,
          ⟨true, nv a.cursor + 0#64, 8⟩, ⟨true, SP e + 0x60#64, 8⟩] := by
  have C := I.table.state
  have eq : s.pos = pos m a := pe_pos F.part
  have hs := (enc_fit h.entry).2
  have fit : pos m a + 4 * count < 2 ^ 64 := by have := F.fit; omega
  obtain ⟨t₁, v₁, P₁, C₁, U₁, ip₁, R₁, _, W₁, K₁, I₁, A₁⟩ :=
    h.stLocal_piece C.core C.cursor (d := 0x58) (by decide) i1842_l C.pc
  have word : v₁.mem.readSize .q (nv (a.cursor + 8)) = nv s.next := by
    rw [show nv (a.cursor + 8) = nv a.cursor + 8#64 by rw [← BitVec.ofNat_add]]
    simpa only [C₁.fr.r13] using h.cur8_word C₁ U₁
  obtain ⟨t₂, v₂, P₂, C₂, M₂, ip₂, R₂⟩ := h.pa_load (X := a.cursor) (k := 8) (V := s.next)
    C₁ i1847_l ip₁ (by decide) C₁.fr.r13
    (fun i hi => allowed_rd (Or.inl (h.cursor_readable _ (h.cur_within 8 i (Or.inr rfl) hi)))) word
  have I₂ := mapped_one P₂ C₁ ip₁ i1847_l
  have A₂ : accessList (observe v₁ (t₂.map Prod.snd)) = [⟨false, nv a.cursor + 8#64, 8⟩] := by
    simp [I₂, observe, accessList, accessOf_load, C₁.fr.r13]
  obtain ⟨t₃, v₃, P₃, C₃, ip₃, M₃, R₃, I₃, A₃⟩ := mode_jump h C₂ (CurAt.same U₁ M₂) ip₂ mode
    (d := 13) i1851_l i1856_l (T := 1871) (by decide) (by rw [offset_eq]; rfl)
  have keep₃ (g : GPR) (ne : g ≠ .rax) : v₃.regs.get g = u.regs.get g := by
    rw [R₃, R₂, Regs.get_set_ne _ _ _ _ ne.symm, R₁]
  have ax₄ : v₃.regs.get .rsi + v₃.regs.get .r8 * 4 = nv (pos m a + 4 * count) := by
    rw [keep₃ _ (by decide), keep₃ _ (by decide), I.table.tableReg, I.countReg, eq, en_reg4]
  obtain ⟨v₄, P₄, C₄, R₄, M₄, _⟩ := h.piece_adv
    (show TracePoint e m a v₃ 1871 s from ⟨C₃, CurAt.same U₁ (M₃.trans M₂), ip₃⟩) i1871_l rfl rfl
    (by rw [accessOf_lea]; exact safeAcc_nil _ _) (leaX4_step v₃ C₃.fr.live .rax .rsi .r8 4)
    (keepR .rax (by decide) _ _) rfl
  have A₄ : accessList (observe v₃ [i1871]) = [] := by simp [observe, accessList, accessOf_lea]
  obtain ⟨t₅, v₅, P₅, C₅, ip₅, R₅, M₅⟩ := h.pa_store_cur (d := 0) C₄.core (Or.inl rfl) i1875_l C₄.rip
  have I₅ := mapped_one P₅ C₄.core C₄.rip i1875_l
  have A₅ : accessList (observe v₄ (t₅.map Prod.snd)) = [⟨true, nv a.cursor + 0#64, 8⟩] := by
    simp [I₅, observe, accessList, accessOf_store, C₄.core.fr.r13]
  have posMem : v₅.mem = v₄.mem.writeSize .q (nv a.cursor) (nv (pos m a + 4 * count)) := by
    simpa only [Nat.add_zero, R₄, Regs.get_set_same, ax₄] using M₅
  have cu₅ := cursor_pos_after h C₄.cur posMem
  rw [toNat_ofNat_lt fit] at cu₅
  have noWrite : writes m a = false := by simp [writes, mode]
  have next : CurAt e m a v₅ (nestedStart r b s count) := by
    change CurAt e m a v₅ {(s.store (partRefWrite r s.next b count)) with pos := s.pos + 4 * count}
    rw [eq]
    refine ⟨cu₅.pos, cu₅.next, ?_, ?_, ?_⟩
    · simp [noWrite]
    · intro q ns nc _
      exact cu₅.keep q ns nc (by simp [noWrite])
    · intro hm
      rw [noWrite] at hm
      cases hm
  obtain ⟨v₆, P₆, C₆, R₆, _, W₆, K₆⟩ := h.piece_advS
    (show TracePoint e m a v₅ 1879 _ from ⟨C₅, next, ip₅⟩) h.regionOffStack i1879_l rfl rfl 0x60
    (Or.inr ⟨by decide, by decide⟩) (h.rsp_add C₅ 0x60)
    (by rw [accessOf_stImm v₅ 9 .rsp 0x60#64 0x0#64]; simp)
    (stImm_step v₅ C₅.fr.live .rsp 0x60#64 0x0#64 9) rfl
  have A₆ : accessList (observe v₅ [i1879]) = [⟨true, SP e + 0x60#64, 8⟩] := by
    simp [observe, accessList, accessOf_stImm, C₅.fr.rsp]
  have stack₅ := h.hstk_cur (Or.inl rfl) posMem
  have keptLocal (i : Nat) (hi : i + 8 ≤ 168) (h58 : i + 8 ≤ 0x58) : lw e v₆ i = lw e u i := by
    rw [K₆ i (by omega) (Or.inl (by omega))]
    unfold lw
    rw [h.loc_keep stack₅ i hi, M₄, M₃, M₂, K₁ i (by omega) (Or.inl h58)]
  have local58 : lw e v₆ 0x58 = nv (pos m a) := by
    rw [K₆ 0x58 (by decide) (Or.inl (by decide))]
    unfold lw
    rw [h.loc_keep stack₅ 0x58 (by decide), M₄, M₃, M₂]
    exact W₁.trans (I.table.tableReg.trans (congrArg nv eq))
  have l48 := (keptLocal 0x48 (by decide) (by decide)).trans C.localElement
  have l50 := (keptLocal 0x50 (by decide) (by decide)).trans I.table.countLocal
  have bp : v₆.regs.get .rbp = nv (scope m a) := by
    rw [R₆, R₅, R₄, Regs.get_set_ne _ _ _ _ (by decide), keep₃ _ (by decide)]
    exact C.scope
  have P₁₂ := P₁.append P₂
  have P₁₃ := P₁₂.append P₃
  have P₁₄ := P₁₃.append P₄
  have P₁₅ := P₁₄.append P₅
  have A₁₂ := piece_access_append P₁ P₂ A₁ A₂
  have A₁₃ := piece_access_append P₁₂ P₃ A₁₂ A₃
  have A₁₄ := piece_access_append P₁₃ P₄ A₁₃ A₄
  have A₁₅ := piece_access_append P₁₄ P₅ A₁₄ A₅
  refine ⟨_, v₆, P₁₅.append P₆, ⟨C₆, Nat.zero_le _, bp, l48, l50, local58, W₆, rfl⟩, ?_, ?_⟩
  · simp [I₁, I₂, I₃, I₅]
  · simpa only [List.append_nil, List.nil_append, List.cons_append] using piece_access_append P₁₅ P₆ A₁₅ A₆

end Ssz.X86_64.ssz_decode_value.DecodePub
