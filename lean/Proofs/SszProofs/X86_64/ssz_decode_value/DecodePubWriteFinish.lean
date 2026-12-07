import SszProofs.X86_64.ssz_decode_value.DecodePubFinish
import SszProofs.X86_64.ssz_decode_value.DecodePubWriteSteps
import SszProofs.X86_64.ssz_decode_value.DecodePubSeqPoint
import SszProofs.Reference.DecodeWalkAgree

/-! The nested decoder writer returns through its modeled size-header store. -/
namespace Ssz.X86_64.ssz_decode_value

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv Saved)
open Crypto.ARM64.Imported (DataAccess)

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem nested_size_piece {s : Cpu} (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (rsp : s.regs.get .rsp = SP e) (r13 : s.regs.get .r13 = nv a.cursor)
    (slotP : s.mem.readSize .q (SP e + 0x30) = nv (slotRef m a).p)
    (pc : s.rip = pcOf dv e.link 2009)
    (wr : ∀ j < 8, writableW m a (nv (slotRef m a).p + BitVec.ofNat 64 j)) :
    ∃ tr t, DPiece e m a s t tr 4 ∧ t.ms = none ∧ t.rip = pcOf dv e.link 2024 ∧
      t.regs.get .rsp = SP e ∧
      t.mem = s.mem.writeSize .q (nv (slotRef m a).p) (s.mem.readSize .q (nv a.cursor + 8#64) - nv (slotRef m a).p) ∧
      tr.map Prod.snd = [i2009, i2014, i2018, i2021] ∧ accessList (observe s (tr.map Prod.snd)) =
        [⟨false, SP e + 0x30#64, 8⟩, ⟨false, nv a.cursor + 8#64, 8⟩, ⟨true, nv (slotRef m a).p + 0#64, 8⟩] := by
  have ds := h.dsp
  have cf := h.cursor_fits
  generalize hP : (slotRef m a).p = p at slotP wr
  -- 1982: rax := [SP + 0x30]
  have st1 := movLoad_step s live .rax .rsp 0x30 5
  have p1 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 2009 i2009 i2009_l s pc
    live text rfl rfl (by
      rw [show accessOf i2009 s = _ from accessOf_load s 5 .rax .rsp 0x30]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left; rw [rsp]; exact h.stack_local 0x30 (by omega) j hj)
    (by rw [rsp]; exact ds)
  generalize hs1 : X86.step i2009 s = s1 at p1 st1
  have l1 : s1.ms = none := by rw [st1]; exact live
  have r1 : s1.rip = pcOf dv e.link 2014 := by rw [st1]; show s.rip + _ = _; rw [pc, pcOf_next]
  have m1 : s1.mem = s.mem := by rw [st1]
  have sp1 : s1.regs.get .rsp = SP e := by rw [st1]; simp [Regs.get_set_ne, rsp]
  have c1 : s1.regs.get .r13 = nv a.cursor := by rw [st1]; simp [Regs.get_set_ne, r13]
  have a1 : s1.regs.get .rax = nv p := by rw [st1]; simp only [Regs.get_set_same, rsp]; exact slotP
  -- 1987: rcx := [cursor + 8]
  have st2 := movLoad_step s1 l1 .rcx .r13 0x8 4
  have p2 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 2014 i2014 i2014_l s1 r1
    l1 (by rw [m1]; exact text) rfl rfl (by
      rw [show accessOf i2014 s1 = _ from accessOf_load s1 4 .rcx .r13 0x8]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      right; right
      show readableW m a _ ∨ writableW m a _
      left; left; rw [c1]; exact h.cursor_readable _ (h.cursor_byte 8 j (Or.inr rfl) hj))
    (by rw [sp1]; exact ds)
  generalize hs2 : X86.step i2014 s1 = s2 at p2 st2
  have l2 : s2.ms = none := by rw [st2]; exact l1
  have r2 : s2.rip = pcOf dv e.link 2018 := by rw [st2]; show s1.rip + _ = _; rw [r1, pcOf_next]
  have m2 : s2.mem = s.mem := by rw [st2]; exact m1
  have sp2 : s2.regs.get .rsp = SP e := by rw [st2]; simp [Regs.get_set_ne, sp1]
  have a2 : s2.regs.get .rax = nv p := by rw [st2]; simp [Regs.get_set_ne, a1]
  have x2 : s2.regs.get .rcx = s.mem.readSize .q (nv a.cursor + 8#64) := by
    rw [st2, Regs.get_set_same, c1, m1]
    rfl
  -- 1991: rcx := rcx - rax
  have st3 := subRR_step s2 l2 .rcx .rax 3
  have p3 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 2018 i2018 i2018_l s2 r2
    l2 (by rw [m2]; exact text) rfl rfl (by
      rw [show accessOf i2018 s2 = _ from accessOf_binRegReg s2 3 .sub .q .rcx .rax]; exact safeAcc_nil _ _)
    (by rw [sp2]; exact ds)
  generalize hs3 : X86.step i2018 s2 = s3 at p3 st3
  have l3 : s3.ms = none := by rw [st3]; exact l2
  have r3 : s3.rip = pcOf dv e.link 2021 := by rw [st3]; show s2.rip + _ = _; rw [r2, pcOf_next]
  have m3 : s3.mem = s.mem := by rw [st3]; exact m2
  have sp3 : s3.regs.get .rsp = SP e := by rw [st3]; simp [Regs.get_set_ne, sp2]
  have a3 : s3.regs.get .rax = nv p := by rw [st3]; simp [Regs.get_set_ne, a2]
  have x3 : s3.regs.get .rcx = s.mem.readSize .q (nv a.cursor + 8#64) - nv p := by
    rw [st3, Regs.get_set_same, x2, a2]
  -- 1994: [rax] := rcx
  have st4 := movStore_step s3 l3 .rcx .rax 0x0 3
  have p4 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 2021 i2021 i2021_l s3 r3
    l3 (by rw [m3]; exact text) rfl rfl (by
      rw [show accessOf i2021 s3 = _ from accessOf_store s3 3 .rax .rcx 0x0]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      right; right
      show writableW m a _
      have hA : ∀ y : Val, y.toNat = 0 → writableW m a (s3.regs.get .rax + y + BitVec.ofNat 64 j) := by
        intro y hy
        have e0 : s3.regs.get .rax + y = nv p := by rw [a3]; bv_omega
        rw [e0]; exact wr j hj
      exact hA _ rfl)
    (by rw [sp3]; exact ds)
  generalize hs4 : X86.step i2021 s3 = t at p4 st4
  have A₁ : accessList (observe s [i2009]) = [⟨false, SP e + 0x30#64, 8⟩] := by simp [observe, accessList, accessOf_load, rsp]
  have A₂ : accessList (observe s1 [i2014]) = [⟨false, nv a.cursor + 8#64, 8⟩] := by simp [observe, accessList, accessOf_load, c1]
  have A₃ : accessList (observe s2 [i2018]) = [] := by simp [observe, accessList, accessOf_binRegReg]
  have A₄ : accessList (observe s3 [i2021]) = [⟨true, nv p + 0#64, 8⟩] := by simp [observe, accessList, accessOf_store, a3]
  have P₂ := p1.append p2
  have P₃ := P₂.append p3
  have X := piece_access_append P₃ p4 (piece_access_append P₂ p3 (piece_access_append p1 p2 A₁ A₂) A₃) A₄
  refine ⟨_, t, P₃.append p4, by rw [st4]; exact l3,
    by rw [st4]; show s3.rip + _ = _; rw [r3, pcOf_next], by rw [st4]; exact sp3, ?_, rfl, ?_⟩
  · rw [st4]; simp [a3, x3, m3, hP]
  · simpa only [hP, List.append_nil, List.nil_append, List.cons_append] using X

end Setup

namespace DecodePub

private theorem header_writable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    (wr : writes m a = true) (nested : (slotRef m a).form = formNested) :
    (slotRef m a).p + 8 ≤ 2 ^ 64 ∧ ∀ k < 8, writableW m a (nv (slotRef m a).p + BitVec.ofNat 64 k) := by
  have notPlaced : (slotRef m a).form ≠ formPlace := by rw [nested]; decide
  obtain ⟨fin, accepted, _⟩ := Ssz.Proofs.Reference.DecodeEntry3.walk_of_write m a h.entry wr
  have acc : walk m a = .ok fin := by rw [walk_eq, accepted]
  rw [walk_step] at acc
  let body := Ssz.Proofs.Reference.DecodeAgree.stepInner (D m a) m (kid m a) (endAddr m a)
    (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a)
  change decFinish (slotRef m a) body = .ok fin at acc
  cases result : body with
  | error err => rw [result] at acc; cases acc
  | ok st =>
    have step : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
        decFinish (slotRef m a) (.ok st) := by
      change decFinish (slotRef m a) body = _
      rw [result]
    obtain ⟨_, _, hp, hn, _⟩ := Ssz.Proofs.Reference.DecodeRequests.size_store_288 m a h.entry notPlaced st step
    refine ⟨by omega, ?_⟩
    intro k hk
    refine Or.inr ⟨wr, st.store ((slotRef m a).p, u64Bytes (st.next - (slotRef m a).p)), ?_, ?_⟩
    · rw [walk_step, step, Ssz.Proofs.Reference.DecodeWalk.finish_ok, if_pos nested]
    · refine ⟨_, List.mem_append_right _ List.mem_cons_self, ?_⟩
      rw [Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size]
      unfold Within
      rw [← BitVec.ofNat_add, toNat_ofNat_lt (by omega)]
      omega

private def writerFinishCode (nested : Bool) : List Instr :=
  [i1994, i2000] ++ (if nested then [i2002, i2007, i2009, i2014, i2018, i2021] else []) ++ [i2024, i2026]

private def writerFinishAccess (e : Env) (a : Args) (p : Nat) (nested : Bool) : List DataAccess :=
  [⟨false, SP e + 0x38#64, 8⟩] ++ if nested then
    [⟨false, nv a.ctx + 0x10#64, 8⟩, ⟨false, SP e + 0x30#64, 8⟩,
      ⟨false, nv a.cursor + 8#64, 8⟩, ⟨true, nv p + 0#64, 8⟩] else []

private theorem writer_finish_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu} {s : DState}
    (C : Core e m a u) (pc : u.rip = pcOf dv e.link 1994) (cur : CurAt e m a u s) (wr : writes m a = true) :
    let nested := decide ((slotRef m a).form = formNested)
    ∃ t v, DPiece e m a u v t (if nested then 10 else 4) ∧ Exit e v ∧ t.map Prod.snd = writerFinishCode nested ∧
      accessList (observe u (t.map Prod.snd)) = writerFinishAccess e a (slotRef m a).p nested := by
  by_cases nested : (slotRef m a).form = formNested
  · have G : TracePoint e m a u 1994 s := ⟨C, cur, pc⟩
    obtain ⟨sf, _⟩ := h.rdS C 0x38 (by decide)
    obtain ⟨v₁, P₁, C₁, _, _, flags₁⟩ := h.piece_adv G i1994_l rfl rfl
      (by rw [accessOf_cmpMI .rsp 0x38#64 1#64 6 u]; exact sf)
      (ssz_get_generalized_index.cmpMI_step u C.fr.live .rsp 0x38#64 1#64 6) (keepR0 _) (df_sub _ _ _ _)
    have word : u.mem.readSize .q (SP e + 0x38#64) = nv (slotRef m a).form := C.slotForm
    have cond : Cc.ne.eval v₁.flags = false := by
      rw [flags₁, ssz_get_generalized_index.ne_sub, C.fr.rsp, word, nested]; rfl
    obtain ⟨P₂, C₂⟩ := h.piece_jf C₁ i2000_l cond
    let v₂ := {v₁ with rip := pcOf dv e.link 2002}
    have mode : ctxWrite m a.ctx ≠ 0 := by rw [(writes_iff _ _).mp wr]; decide
    obtain ⟨t₃, v₃, P₃, C₃, ip₃, _, _, I₃, A₃⟩ := mode_write_fall h C₂.core C₂.cur C₂.rip mode (d := 15) i2002_l i2007_l
    obtain ⟨kindFit, write⟩ := header_writable h wr nested
    obtain ⟨t₄, v₄, P₄, l₄, ip₄, sp₄, M₄, I₄, A₄⟩ := h.nested_size_piece C₃.fr.live C₃.fr.text C₃.fr.rsp
      C₃.fr.r13 C₃.slotP ip₃ write
    have text₄ : TextLoaded e.link v₄.mem := by
      rw [M₄]
      refine (textLoaded_store (textApart_nat _ _ (by omega) (fun q lo hi code => ?_))).mpr C₃.fr.text
      have w := write (q.toNat - (slotRef m a).p) (by omega)
      rw [← BitVec.ofNat_add, show (slotRef m a).p + (q.toNat - (slotRef m a).p) = q.toNat by omega] at w
      have wq : writableW m a q := by simpa using w
      exact h.adm.dataApart q wq code
    have saved₄ : Saved e v₄.mem := by
      intro q lo hi
      have disjoint : q.toNat < (slotRef m a).p ∨ (slotRef m a).p + 8 ≤ q.toNat := by
        by_contra overlap
        have w := write (q.toNat - (slotRef m a).p) (by omega)
        rw [← BitVec.ofNat_add, show (slotRef m a).p + (q.toNat - (slotRef m a).p) = q.toNat by omega] at w
        have wq : writableW m a q := by simpa using w
        exact h.writable_not_stack wq (h.stack_frame q (by omega) hi)
      rw [M₄, store_nat_outside _ _ kindFit _ _ disjoint]
      exact C₃.fr.saved q lo hi
    obtain ⟨t₅, v₅, P₅, out, I₅⟩ := zero_tail h l₄ text₄ (by rw [P₄.run.df]; exact C₃.fr.df) sp₄ saved₄ ip₄
    have A₁ : accessList (observe u [i1994]) = [⟨false, SP e + 0x38#64, 8⟩] := by
      simp [observe, accessList, accessOf_cmpMI, C.fr.rsp]
    have A₂ : accessList (observe v₁ [i2000]) = [] := by simp [observe, accessList, accessOf_jcc]
    have A₅ : accessList (observe v₄ (t₅.map Prod.snd)) = [] := by
      simp [I₅, observe, accessList, accessOf_binRegReg, accessOf_jmp]
    have p₂ := P₁.append P₂
    have p₃ := p₂.append P₃
    have p₄ := p₃.append P₄
    have a₂ := piece_access_append P₁ P₂ A₁ A₂
    have a₃ := piece_access_append p₂ P₃ a₂ A₃
    have a₄ := piece_access_append p₃ P₄ a₃ A₄
    refine ⟨_, v₅, by simpa only [nested, decide_true, ite_true] using p₄.append P₅, out, ?_, ?_⟩
    · simp [writerFinishCode, nested, I₃, I₄, I₅]
    · simpa only [writerFinishAccess, nested, decide_true, ite_true, List.append_nil, List.nil_append, List.cons_append]
        using piece_access_append p₄ P₅ a₄ A₅
  · obtain ⟨t, v, P, C', I, A⟩ := finish_run h C pc cur (fun yes => False.elim (nested yes))
    exact ⟨_, _, by simpa [nested] using P, C', by simpa [writerFinishCode, finishCode, nested] using I,
      by simpa [writerFinishAccess, finishAccess, nested] using A⟩

theorem finish_write_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (C₁ : Core e₁ m₁ a u₁) (C₂ : Core e₂ m₂ a u₂)
    (pc₁ : u₁.rip = pcOf dv e₁.link 1994) (pc₂ : u₂.rip = pcOf dv e₂.link 1994)
    (cur₁ : CurAt e₁ m₁ a u₁ s₁) (cur₂ : CurAt e₂ m₂ a u₂ s₂)
    (w₁ : writes m₁ a = true) (w₂ : writes m₂ a = true) :
    ∃ n t₁ v₁ t₂ v₂, DPiece e₁ m₁ a u₁ v₁ t₁ n ∧ DPiece e₂ m₂ a u₂ v₂ t₂ n ∧
      Exit e₁ v₁ ∧ Exit e₂ v₂ ∧ SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  obtain ⟨t₁, v₁, P₁, B₁, I₁, A₁⟩ := writer_finish_run h₁ C₁ pc₁ cur₁ w₁
  obtain ⟨t₂, v₂, P₂, B₂, I₂, A₂⟩ := writer_finish_run h₂ C₂ pc₂ cur₂ w₂
  rw [A.slot] at P₂ I₂ A₂
  refine ⟨_, _, _, _, _, P₁, P₂, B₁, B₂, ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂)
    E I₁ I₂ ?_ ?_⟩
  · intro i hi
    unfold writerFinishCode at hi
    split at hi <;> simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
    · rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rcases hi with rfl | rfl | rfl | rfl <;> rfl
  · have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
    rw [I₁] at A₁
    rw [I₂] at A₂
    rw [A₁, A₂]
    unfold writerFinishAccess
    rw [sp]

end DecodePub
end Ssz.X86_64.ssz_decode_value
