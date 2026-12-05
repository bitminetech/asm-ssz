import SszProofs.X86_64.ssz_encode_value.PubC1

/-! Public trace of the container, part 2: the head and the loop test of pass 1 in both runs.

Each piece has a one-run lemma `pc_*` (the `PathOk` of its paths and the facts about their end
states, copied from the one-run proof) and a two-run lemma `pc_two_*` (equal access lists with
`pc_path`, the one-run conclusion of the same piece for each run with `pc_lift`). -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.X86_64.MerkleRec (SameObs SameEnv SameRun)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody fixedPre fixedStep varBefore varPre varStep fieldSlot)
open Crypto.ARM64.Imported (DataAccess)
set_option maxHeartbeats 8000000

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The path of the field head is a `PathOk` path. -/
theorem pc_head {v : Nat} {u : Cpu} (F : AtFields e m a u v) : PathOk e m a pF0 u := by
  have hb := F.base
  have r := h.rR
  have dsp := h.depth_sub 136 (by decide)
  have E16 := h.node_load hb.mem 16 (by decide)
  rw [h.element_eq] at E16
  have L8 := h.node_load hb.mem 8 (by decide)
  rw [h.length_eq] at L8
  have C8 := h.ctx_load hb.mem 8 (by decide)
  have CR : u.mem.readSize .q (nv a.cursor) = nv (out m a) := by
    rw [h.cursor_read, F.out0.1, ByteArray.size_empty, Nat.add_zero]
  set M1 := u.mem.writeSize .q (nv (R e - 136 + 40)) (nv (nd m a).length) with hM1
  have ok1 : MemOK e m a M1 := h.memOK_store hb.mem 40 (by decide) _
  have CR1 : M1.readSize .q (nv a.cursor) = nv (out m a) := by
    have cf := h.cursorFits
    have cfr := h.cursor_frame
    rw [h.cursor_read, hM1, ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _,
      ← h.cursor_read, CR]
  set M2 := M1.writeSize .q (nv (R e - 136 + 64)) (nv (out m a)) with hM2
  have ok2 : MemOK e m a M2 := h.memOK_store ok1 64 (by decide) _
  simp only [pF0]
  ev_path [hb.live, F.rip, hb.rsp, hb.r12, hb.rbx, hb.r13, h.text_of hb.mem, dsp, SP, E16, L8, C8, ← hM1, CR1,
    ← hM2, h.text_of ok1, h.text_of ok2]
  exact ⟨h.node_safe 16 (by decide), h.ctx_safe 8 (by decide), h.node_safe 8 (by decide),
    h.safe_frame true 40 8 (by decide), h.cursor_safe_r, h.safe_frame true 64 8 (by decide),
    h.safe_frame true 56 8 (by decide)⟩

/-- The loop test of pass 1 (offsets 403 to 413): its path, the state before the jump. -/
theorem pc_cmp1 {v k : Nat} {u : Cpu} (L : LoopF1 e m a u v k) :
    PathOk e m a pF1 u ∧ Base e m a (runPath pF1 u) ∧ (runPath pF1 u).rip = pcAt e.link 421 ∧
      Cc.ae.eval (runPath pF1 u).flags = decide ((nv (FS m a).length).toNat ≤ (nv k).toNat) := by
  have hb := L.base
  have r0 := h.rR
  have dsp := h.depth_sub 136 (by decide)
  have I56 := h.local_read u.mem 56 (by decide)
  rw [L.idx] at I56
  have I40 := h.local_read u.mem 40 (by decide)
  rw [L.cnt] at I40
  have pA : PathOk e m a pF1 u := by
    simp only [pF1]
    ev_path [hb.live, L.rip, hb.rsp, SP, h.text_of hb.mem, dsp, I56, I40]
    exact ⟨h.safe_frame false 56 8 (by decide), h.safe_frame false 40 8 (by decide)⟩
  set ua := runPath pF1 u with hua
  have fa : ua.rip = pcAt e.link 421 ∧ Cc.ae.eval ua.flags = decide ((nv (FS m a).length).toNat ≤ (nv k).toNat) ∧
      ua.mem = u.mem ∧ ua.regs = u.regs.set .rax (nv k) ∧ ua.flags.df = false ∧ ua.ms = none := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pF1, hua, hb.live, L.rip, hb.rsp, SP, I56, I40, ssz_get_generalized_index.ae_sub, df_sub, hb.df]
  have ne : ∀ g, g ≠ .rax → ua.regs.get g = u.regs.get g := fun g hg => by
    rw [fa.2.2.2.1, Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have hba : Base e m a ua := ⟨fa.2.2.2.2.2, fa.2.2.2.2.1, by rw [ne _ (by decide)]; exact hb.rsp,
    by rw [ne _ (by decide)]; exact hb.rbx, by rw [ne _ (by decide)]; exact hb.r12,
    by rw [ne _ (by decide)]; exact hb.r13, by rw [fa.2.2.1]; exact hb.mem, by rw [fa.2.2.1]; exact hb.kind,
      by rw [fa.2.2.1]; exact hb.saved⟩
  exact ⟨pA, hba, fa.1, fa.2.1⟩

/-- The end of pass 1: after the jump at 421 to 517, the path `pG0`. -/
theorem pc_exit1 {v : Nat} {u : Cpu} (L : LoopF1 e m a u v (FS m a).length) :
    Cc.ae.eval (runPath pF1 u).flags = true ∧
      PathOk e m a pG0 {runPath pF1 u with rip := pcAt e.link 517} := by
  obtain ⟨-, hba, -, fl⟩ := h.pc_cmp1 L
  have dsp := h.depth_sub 136 (by decide)
  refine ⟨by rw [fl]; simp, ?_⟩
  simp only [pG0]
  ev_path [hba.live, hba.rsp, SP, dsp, h.text_of hba.mem]
  exact h.safe_frame true 56 8 (by decide)

/-- Offsets 423 to 440 (`pF2`, `pF3`): the paths, `rcx`, the state before the jump. -/
theorem pc_test1 {k : Nat} {u1 : Cpu} (hb1 : Base e m a u1) (rip1 : u1.rip = pcAt e.link 423)
    (hj : (nd m a).element + k < (D m a).fieldsCount) (rax1 : u1.regs.get .rax = nv k)
    (rbp1 : u1.regs.get .rbp = nv ((D m a).fieldAddr (nd m a).element)) :
    PathOk e m a pF2 u1 ∧ (runPath pF2 u1).regs.get .rcx = nv ((D m a).fieldAddr ((nd m a).element + k)) ∧
      PathOk e m a pF3 (runPath pF2 u1) ∧ Base e m a (runPath pF3 (runPath pF2 u1)) ∧
      (runPath pF3 (runPath pF2 u1)).rip = pcAt e.link 440 := by
  have r0 := h.rR
  have dsp := h.depth_sub 136 (by decide)
  have k5 : ((nv k <<< 5) * 1 : Val).toNat = 32 * k := shl5_toNat k (by
    have := h.fieldJ_bytes hj 0 (by decide); have := h.layout.1
    unfold Descriptor.fieldAddr fieldStride at *; omega)
  have pB : PathOk e m a pF2 u1 := by
    simp only [pF2]
    ev_path [hb1.live, rip1, hb1.rsp, SP, h.text_of hb1.mem, dsp, rax1]
  set ub := runPath pF2 u1 with hub
  have fb : ub.rip = pcAt e.link 432 ∧ ub.mem = u1.mem ∧ ub.ms = none ∧ ub.flags.df = false ∧
      ub.regs.get .rcx = nv ((D m a).fieldAddr ((nd m a).element + k)) ∧
      (∀ g, g ≠ .rax → g ≠ .rcx → ub.regs.get g = u1.regs.get g) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (ev_path [pF2, hub, hb1.live, rip1, rax1, rbp1, hb1.df, df_shift, k5, fieldAddr_add])
    intro g n1 n2
    ev_path [pF2, hub, hb1.live, Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2)]
  have hbb : Base e m a ub := ⟨fb.2.2.1, fb.2.2.2.1, by rw [fb.2.2.2.2.2 _ (by decide) (by decide)]; exact hb1.rsp,
    by rw [fb.2.2.2.2.2 _ (by decide) (by decide)]; exact hb1.rbx,
    by rw [fb.2.2.2.2.2 _ (by decide) (by decide)]; exact hb1.r12,
    by rw [fb.2.2.2.2.2 _ (by decide) (by decide)]; exact hb1.r13, by rw [fb.2.1]; exact hb1.mem,
    by rw [fb.2.1]; exact hb1.kind,
      by rw [fb.2.1]; exact hb1.saved⟩
  have FL := h.fieldJ_load hbb.mem hj 24 (by decide)
  have pC : PathOk e m a pF3 ub := by
    simp only [pF3]
    ev_path [hbb.live, fb.1, fb.2.2.2.2.1, FL, h.text_of hbb.mem, hbb.rsp, SP, dsp]
    exact h.fieldJ_safe hj 24 (by decide)
  set uc := runPath pF3 ub with huc
  have fc : uc.rip = pcAt e.link 440 ∧ uc.mem = ub.mem ∧ uc.regs = ub.regs ∧ uc.ms = none ∧ uc.flags.df = false := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pF3, huc, hbb.live, fb.1, fb.2.2.2.2.1, FL, fb.2.2.2.1, df_logic,
        ssz_get_generalized_index.e_logic]
    all_goals rfl
  have hbc : Base e m a uc := ⟨fc.2.2.2.1, fc.2.2.2.2, by rw [fc.2.2.1]; exact hbb.rsp,
    by rw [fc.2.2.1]; exact hbb.rbx, by rw [fc.2.2.1]; exact hbb.r12, by rw [fc.2.2.1]; exact hbb.r13,
    by rw [fc.2.1]; exact hbb.mem, by rw [fc.2.1]; exact hbb.kind,
      by rw [fc.2.1]; exact hbb.saved⟩
  exact ⟨pB, fb.2.2.2.2.1, pC, hbc, fc.1⟩

end Setup

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem pc_two_head (P : Pr e₁ e₂ m₁ m₂ a) {v : Nat} {u₁ u₂ : Cpu} (F₁ : AtFields e₁ m₁ a u₁ v)
    (F₂ : AtFields e₂ m₂ a u₂ v) :
    ∃ t₁ t₂, PcN e₁ e₂ u₁ t₁ u₂ t₂ 9 ∧ LoopF1 e₁ m₁ a t₁ v 0 ∧ LoopF1 e₂ m₂ a t₂ v 0 := by
  have pa : PathAcc pF0 u₁ u₂ := by
    ev_path [PathAcc, pF0, F₁.base.live, F₂.base.live, F₁.rip, F₂.rip, F₁.base.rsp, F₂.base.rsp, F₁.base.r12,
      F₂.base.r12, F₁.base.rbx, F₂.base.rbx, F₁.base.r13, F₂.base.r13, P.cR, P.cSP, SP]
  have T := pc_path P.E pF0 u₁ u₂ l_pF0 (P.h₁.pc_head F₁) (P.h₂.pc_head F₂) pa
  obtain ⟨T, c₁, c₂⟩ := pc_lift T (P.h₁.fields_head F₁) (P.h₂.fields_head F₂)
  exact ⟨_, _, T, c₁, c₂⟩

/-- The loop test of pass 1 up to and with the jump at 421. -/
theorem pc_two_cmp1 (P : Pr e₁ e₂ m₁ m₂ a) {v k : Nat} {u₁ u₂ : Cpu} (L₁ : LoopF1 e₁ m₁ a u₁ v k)
    (L₂ : LoopF1 e₂ m₂ a u₂ v k) :
    PcN e₁ e₂ u₁ {runPath pF1 u₁ with rip := pcAt e₁.link (if Cc.ae.eval (runPath pF1 u₁).flags then 517 else 421 + 2)}
      u₂ {runPath pF1 u₂ with rip := pcAt e₂.link (if Cc.ae.eval (runPath pF1 u₂).flags then 517 else 421 + 2)} 3 := by
  obtain ⟨pk₁, bs₁, rp₁, -⟩ := P.h₁.pc_cmp1 L₁
  obtain ⟨pk₂, bs₂, rp₂, -⟩ := P.h₂.pc_cmp1 L₂
  have pa : PathAcc pF1 u₁ u₂ := by
    ev_path [PathAcc, pF1, L₁.base.live, L₂.base.live, L₁.rip, L₂.rip, L₁.base.rsp, L₂.base.rsp, P.cR, P.cSP, SP]
  have T := (pc_path P.E pF1 u₁ u₂ l_pF1 pk₁ pk₂ pa).append
    (pc_jcc P.E 421 .ae 0x5e 2 l_421 517 (by decide) (by rw [ev_offset]; decide) rp₁ rp₂ bs₁.live bs₂.live
      (P.h₁.text_of bs₁.mem) (P.h₂.text_of bs₂.mem) P.h₁.adm.valid P.h₂.adm.valid)
  exact T.congr rfl rfl (by decide)

/-- Pass 1, field `k` below the count: the test of the loop. -/
theorem pc_two_f1cmp (P : Pr e₁ e₂ m₁ m₂ a) {v k : Nat} {u₁ u₂ : Cpu} (L₁ : LoopF1 e₁ m₁ a u₁ v k)
    (L₂ : LoopF1 e₂ m₂ a u₂ v k) (hk : k < (FS m₁ a).length) :
    ∃ t₁ t₂, PcN e₁ e₂ u₁ t₁ u₂ t₂ 3 ∧
      (Base e₁ m₁ a t₁ ∧ t₁.rip = pcAt e₁.link 423 ∧ t₁.mem = u₁.mem ∧ t₁.regs = u₁.regs.set .rax (nv k)) ∧
      (Base e₂ m₂ a t₂ ∧ t₂.rip = pcAt e₂.link 423 ∧ t₂.mem = u₂.mem ∧ t₂.regs = u₂.regs.set .rax (nv k)) := by
  have hk₂ : k < (FS m₂ a).length := by rw [P.fsLen]; exact hk
  obtain ⟨T, c₁, c₂⟩ := pc_lift (pc_two_cmp1 P L₁ L₂) (P.h₁.f1_cmp L₁ hk) (P.h₂.f1_cmp L₂ hk₂)
  exact ⟨_, _, T, c₁, c₂⟩

end

/-- The conclusion of `f1_test` (and `f2_test` with offsets 561 and 661). -/
def PcTestC (e : Env) (m : Bytes) (a : Args) (k : Nat) (hk : k < (FS m a).length) (r1 r2 : Nat) (u t : Cpu) : Prop :=
  Base e m a t ∧ t.rip = pcAt e.link (if fieldVariable (FS m a)[k] then r1 else r2) ∧ t.mem = u.mem ∧
    t.regs.get .rcx = nv ((D m a).fieldAddr ((nd m a).element + k)) ∧
    (∀ g, g ≠ .rax → g ≠ .rcx → t.regs.get g = u.regs.get g)

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem Pr.fieldEq (P : Pr e₁ e₂ m₁ m₂ a) {v k : Nat}
    (hbd : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .fields v)
    (hk₁ : k < (FS m₁ a).length) (hk₂ : k < (FS m₂ a).length) :
    (FS m₂ a)[k]'hk₂ = (FS m₁ a)[k]'hk₁ := List.getElem_of_eq (P.fsEq hbd) hk₂

theorem Pr.lt₂ (P : Pr e₁ e₂ m₁ m₂ a) {k : Nat} (hk : k < (FS m₁ a).length) : k < (FS m₂ a).length := by
  rw [P.fsLen]; exact hk

theorem Pr.bodyEq (P : Pr e₁ e₂ m₁ m₂ a) {v : Nat}
    (hbd : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .fields v) :
    encBody (D m₂ a) m₂ (nodeIndex m₂ a) (slotRef m₂ a) = .fields v := by rw [P.body]; exact hbd

/-- Pass 1, field `k`: the test of the variable flag (offsets 403 to 440). -/
theorem pc_two_f1test (P : Pr e₁ e₂ m₁ m₂ a) {v k : Nat}
    (hbd : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .fields v)
    {u₁ u₂ : Cpu} (L₁ : LoopF1 e₁ m₁ a u₁ v k) (L₂ : LoopF1 e₂ m₂ a u₂ v k) (hk₁ : k < (FS m₁ a).length)
    (hk₂ : k < (FS m₂ a).length) :
    ∃ t₁ t₂, PcN e₁ e₂ u₁ t₁ u₂ t₂ 7 ∧ PcTestC e₁ m₁ a k hk₁ 442 449 u₁ t₁ ∧ PcTestC e₂ m₂ a k hk₂ 442 449 u₂ t₂ := by
  have hbd₂ := P.bodyEq hbd
  obtain ⟨s₁, s₂, Tc, ⟨hb₁, rip₁, mem₁, regs₁⟩, ⟨hb₂, rip₂, mem₂, regs₂⟩⟩ := pc_two_f1cmp P L₁ L₂ hk₁
  have rax₁ : s₁.regs.get .rax = nv k := by rw [regs₁, Regs.get_set_same]
  have rax₂ : s₂.regs.get .rax = nv k := by rw [regs₂, Regs.get_set_same]
  have rbp₁ : s₁.regs.get .rbp = nv ((D m₁ a).fieldAddr (nd m₁ a).element) := by
    rw [regs₁, Regs.get_set_ne _ _ _ _ (by decide)]; exact L₁.rbp
  have rbp₂ : s₂.regs.get .rbp = nv ((D m₂ a).fieldAddr (nd m₂ a).element) := by
    rw [regs₂, Regs.get_set_ne _ _ _ _ (by decide)]; exact L₂.rbp
  obtain ⟨pB₁, rcx₁, pC₁, bc₁, rc₁⟩ := P.h₁.pc_test1 hb₁ rip₁ (P.h₁.fk_lt hbd hk₁) rax₁ rbp₁
  obtain ⟨pB₂, rcx₂, pC₂, bc₂, rc₂⟩ := P.h₂.pc_test1 hb₂ rip₂ (P.h₂.fk_lt hbd₂ hk₂) rax₂ rbp₂
  have pa2 : PathAcc pF2 s₁ s₂ := by
    ev_path [PathAcc, pF2, hb₁.live, hb₂.live, rip₁, rip₂]
  have pa3 : PathAcc pF3 (runPath pF2 s₁) (runPath pF2 s₂) := by
    ev_path [PathAcc, pF3, rcx₁, rcx₂, P.fieldAddrEq, P.ndEq]
  have T := ((Tc.append (pc_path P.E pF2 s₁ s₂ l_pF2 pB₁ pB₂ pa2)).append
    (pc_path P.E pF3 _ _ l_pF3 pC₁ pC₂ pa3)).append
    (pc_jcc P.E 440 .e 0x7 2 l_440 449 (by decide) (by rw [ev_offset]; decide) rc₁ rc₂ bc₁.live bc₂.live
      (P.h₁.text_of bc₁.mem) (P.h₂.text_of bc₂.mem) P.h₁.adm.valid P.h₂.adm.valid)
  obtain ⟨T, c₁, c₂⟩ := pc_lift (C₁ := PcTestC e₁ m₁ a k hk₁ 442 449 u₁) (C₂ := PcTestC e₂ m₂ a k hk₂ 442 449 u₂)
    (T.congr rfl rfl (by decide)) (P.h₁.f1_test hbd L₁ hk₁) (P.h₂.f1_test hbd₂ L₂ hk₂)
  exact ⟨_, _, T, c₁, c₂⟩

/-- The end of pass 1 in both runs. -/
theorem pc_two_f1exit (P : Pr e₁ e₂ m₁ m₂ a) {v : Nat}
    (hbd : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .fields v)
    {u₁ u₂ : Cpu} (L₁ : LoopF1 e₁ m₁ a u₁ v (FS m₁ a).length) (L₂ : LoopF1 e₂ m₂ a u₂ v (FS m₁ a).length) :
    ∃ t₁ t₂, PcN e₁ e₂ u₁ t₁ u₂ t₂ 4 ∧ LoopF2 e₁ m₁ a t₁ v 0 ∧ LoopF2 e₂ m₂ a t₂ v 0 := by
  have hbd₂ := P.bodyEq hbd
  have L₂' : LoopF1 e₂ m₂ a u₂ v (FS m₂ a).length := by rw [P.fsLen]; exact L₂
  obtain ⟨-, bs₁, -, -⟩ := P.h₁.pc_cmp1 L₁
  obtain ⟨-, bs₂, -, fl₂⟩ := P.h₂.pc_cmp1 L₂
  obtain ⟨fl₁', pg₁⟩ := P.h₁.pc_exit1 L₁
  obtain ⟨fl₂', pg₂⟩ := P.h₂.pc_exit1 L₂'
  have T0 := pc_two_cmp1 P L₁ L₂
  rw [fl₁', fl₂'] at T0
  have T1 : PcN e₁ e₂ u₁ {runPath pF1 u₁ with rip := pcAt e₁.link 517} u₂ {runPath pF1 u₂ with rip := pcAt e₂.link 517} 3 :=
    T0.congr (by simp) (by simp) rfl
  have pa : PathAcc pG0 {runPath pF1 u₁ with rip := pcAt e₁.link 517} {runPath pF1 u₂ with rip := pcAt e₂.link 517} := by
    ev_path [PathAcc, pG0, bs₁.live, bs₂.live, bs₁.rsp, bs₂.rsp, P.cR, P.cSP, SP]
  have T := T1.append (pc_path P.E pG0 _ _ l_pG0 pg₁ pg₂ pa)
  obtain ⟨T, c₁, c₂⟩ := pc_lift (T.congr rfl rfl (by decide)) (P.h₁.f1_exit hbd L₁) (P.h₂.f1_exit hbd₂ L₂')
  exact ⟨_, _, T, c₁, c₂⟩

end

end Ssz.X86_64.ssz_encode_value
