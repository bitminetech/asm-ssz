import SszProofs.X86_64.ssz_encode_value.PubTwoDef

/-! The tail of a call in both runs: label 90 (or the refusal at label 280), LEAVE, and the
state at the `ret`, with equal observations (`tail_done`, `tail_ref`). -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.X86_64.MerkleRec (SameObs SameEnv SameRun)
set_option maxHeartbeats 4000000

/-- The state at the `ret`. -/
def TailEnd (e : Env) (W : Cpu) : Prop :=
  W.ms = none ∧ W.rip = pcAt e.link 975 ∧ W.regs.get .rsp = e.cpu.regs.get .rsp ∧ TextLoaded e.link W.mem

/-- A listed straight block without call or return from two states, with the traces. -/
theorem two_block' {e₁ e₂ : Env} (E : SameEnv e₁ e₂) (j : Nat) (blk : List Instr) (ok : listed ev j blk = true)
    {s₁ s₂ : Cpu} (pc₁ : s₁.rip = pcAt e₁.link j) (pc₂ : s₂.rip = pcAt e₂.link j)
    (st₁ : Straight e₁.link blk s₁) (st₂ : Straight e₂.link blk s₂)
    (plain : ∀ i ∈ blk, Crypto.X86_64.isReturn i = false ∧ isCall i = false)
    (ha : accessList (observe s₁ blk) = accessList (observe s₂ blk)) :
    ∃ t₁ t₂, RP e₁ s₁ (runBlock blk s₁) t₁ blk.length ∧ RP e₂ s₂ (runBlock blk s₂) t₂ blk.length ∧
      SameObs e₁ e₂ (observe s₁ (t₁.map Prod.snd)) (observe s₂ (t₂.map Prod.snd)) := by
  have part : ∀ (e : Env) (s : Cpu), s.rip = pcAt e.link j → Straight e.link blk s →
      ∃ tr, RP e s (runBlock blk s) tr blk.length ∧ tr.map Prod.snd = blk := by
    intro e s pc str
    obtain ⟨tr, run, eq⟩ := run_block_instrs e.link ev member blk j s
      (blockOk_of_straight e.link ev located small blk j s ok pc str)
    have pl : ∀ x ∈ tr, Crypto.X86_64.isReturn x.2 = false ∧ isCall x.2 = false := by
      intro x hx; apply plain; rw [← eq]; exact List.mem_map_of_mem hx
    exact ⟨tr, ⟨run, by rw [← List.length_map (f := Prod.snd), eq], fun d rest => closes_plain d tr rest pl⟩, eq⟩
  have cb : ∀ (e : Env) (s : Cpu), Machine.calls e.link (observe s blk) = [] := by
    intro e s
    apply MerkleRec.calls_none
    intro x hx
    apply (plain x.2 _).2
    rw [← MerkleRec.observe_instr blk s]
    exact List.mem_map_of_mem hx
  obtain ⟨t₁, R₁, E₁⟩ := part e₁ s₁ pc₁ st₁
  obtain ⟨t₂, R₂, E₂⟩ := part e₂ s₂ pc₂ st₂
  refine ⟨t₁, t₂, R₁, R₂, SameObs.of_access E ?_ ?_⟩
  · rw [E₁, E₂]; exact ha
  · rw [E₁, E₂, cb, cb]

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- LEAVE (offsets 961 to 974) in both runs, up to the `ret`. -/
theorem two_leave (P : Pr e₁ e₂ m₁ m₂ a) {Z₁ Z₂ : Cpu}
    (lZ₁ : Z₁.ms = none) (pZ₁ : Z₁.rip = pcAt e₁.link 961) (rZ₁ : Z₁.regs.get .rsp = SP e₁)
    (ok₁ : MemOK e₁ m₁ a Z₁.mem)
    (lZ₂ : Z₂.ms = none) (pZ₂ : Z₂.rip = pcAt e₂.link 961) (rZ₂ : Z₂.regs.get .rsp = SP e₂)
    (ok₂ : MemOK e₂ m₂ a Z₂.mem) (dZ₁ : Z₁.flags.df = false) (dZ₂ : Z₂.flags.df = false) :
    ∃ W₁ W₂, Two e₁ e₂ Z₁ W₁ Z₂ W₂ ∧ TailEnd e₁ W₁ ∧ TailEnd e₂ W₂ := by
  have sp : SP e₂ = SP e₁ := by unfold SP R; rw [P.E.rsp]
  have T := two_block' P.E 961 (leaveCode 0x58 4) l_leave pZ₁ pZ₂ (leave_straight Z₁ lZ₁ _ _ _ (P.h₁.text_of ok₁))
    (leave_straight Z₂ lZ₂ _ _ _ (P.h₂.text_of ok₂)) (leave_plain _ _)
    (by rw [leave_access Z₁ lZ₁, leave_access Z₂ lZ₂, rZ₁, rZ₂, sp])
  obtain ⟨tr₁, W₁, P₁, lW₁, pW₁, rW₁, -, -, mW₁, -⟩ := P.h₁.leave_exit lZ₁ pZ₁ rZ₁ dZ₁ ok₁
  obtain ⟨tr₂, W₂, P₂, lW₂, pW₂, rW₂, -, -, mW₂, -⟩ := P.h₂.leave_exit lZ₂ pZ₂ rZ₂ dZ₂ ok₂
  obtain ⟨x₁, x₂, R₁, R₂, S⟩ := T
  obtain ⟨-, rfl⟩ := run_unique' P₁.run R₁.run (by rw [P₁.len, R₁.len]; rfl)
  obtain ⟨-, rfl⟩ := run_unique' P₂.run R₂.run (by rw [P₂.len, R₂.len]; rfl)
  exact ⟨_, _, ⟨_, _, _, R₁, R₂, S⟩, ⟨lW₁, pW₁, rW₁, by rw [mW₁]; exact P.h₁.text_of ok₁⟩,
    ⟨lW₂, pW₂, rW₂, by rw [mW₂]; exact P.h₂.text_of ok₂⟩⟩

end

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The state after `xor %eax, %eax` at label 90. -/
theorem post_z {f : Cpu} (hb : Base e m a f) (pc : f.rip = pcAt e.link 943) :
    (X86.step i943 f).ms = none ∧ (X86.step i943 f).rip = pcAt e.link 945 ∧
      (X86.step i943 f).regs.get .rsp = SP e ∧ (X86.step i943 f).mem = f.mem ∧
      (X86.step i943 f).flags.df = false := by
  have st := Ssz.X86_64.zeroD_step f hb.live .rax 2
  refine ⟨by rw [st]; exact hb.live, ?_, ?_, by rw [st], ?_⟩
  · rw [st]; show f.rip + _ = _; rw [pc, pc_next]
  · rw [st]; show (f.regs.set .rax 0).get .rsp = _; simp [hb.rsp]
  · rw [st]; simp [Ssz.X86_64.df_logic, hb.df]

end Setup

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- Label 90 to the `ret` in both runs. -/
theorem tail_done (P : Pr e₁ e₂ m₁ m₂ a) {f₁ f₂ : Cpu} (b₁ : Base e₁ m₁ a f₁) (b₂ : Base e₂ m₂ a f₂)
    (pc₁ : f₁.rip = pcAt e₁.link 943) (pc₂ : f₂.rip = pcAt e₂.link 943) :
    ∃ W₁ W₂, Two e₁ e₂ f₁ W₁ f₂ W₂ ∧ TailEnd e₁ W₁ ∧ TailEnd e₂ W₂ := by
  obtain ⟨l₁, p₁, r₁, m₁', d₁⟩ := P.h₁.post_z b₁ pc₁
  obtain ⟨l₂, p₂, r₂, m₂', d₂⟩ := P.h₂.post_z b₂ pc₂
  have X := two_one P.E 943 i943 i943_l pc₁ pc₂ b₁.live b₂.live (P.h₁.text_of b₁.mem) (P.h₂.text_of b₂.mem) rfl rfl
    (by simp [accessOf_binRegReg])
  have J := two_jmp P.E 945 0xe#64 2 i945_l 961 (by decide) (by rw [ev_offset]; decide) p₁ p₂ l₁ l₂
    (by rw [m₁']; exact P.h₁.text_of b₁.mem) (by rw [m₂']; exact P.h₂.text_of b₂.mem) P.h₁.adm.valid P.h₂.adm.valid
  obtain ⟨W₁, W₂, L, t₁, t₂⟩ := two_leave P (Z₁ := {X86.step i943 f₁ with rip := pcAt e₁.link 961})
    (Z₂ := {X86.step i943 f₂ with rip := pcAt e₂.link 961}) l₁ rfl r₁
    (by show MemOK e₁ m₁ a (X86.step i943 f₁).mem; rw [m₁']; exact b₁.mem) l₂ rfl r₂
    (by show MemOK e₂ m₂ a (X86.step i943 f₂).mem; rw [m₂']; exact b₂.mem) d₁ d₂
  exact ⟨W₁, W₂, (X.append J).append L, t₁, t₂⟩

/-- A refusal in both runs: label 280 to the `ret`. -/
theorem tail_ref (P : Pr e₁ e₂ m₁ m₂ a) {f₁ f₂ : Cpu} (b₁ : Base e₁ m₁ a f₁) (b₂ : Base e₂ m₂ a f₂)
    (pc₁ : f₁.rip = pcAt e₁.link 952) (pc₂ : f₂.rip = pcAt e₂.link 952) :
    ∃ W₁ W₂, Two e₁ e₂ f₁ W₁ f₂ W₂ ∧ TailEnd e₁ W₁ ∧ TailEnd e₂ W₂ := by
  have sp : SP e₂ = SP e₁ := by unfold SP R; rw [P.E.rsp]
  have one : ∀ {e : Env} {m : Bytes} {f : Cpu} (h : Setup e m a) (hb : Base e m a f) (pc : f.rip = pcAt e.link 952),
      PathOk e m a [(952, i952), (957, i957)] f ∧
      (runPath [(952, i952), (957, i957)] f).rip = pcAt e.link 961 ∧ (runPath [(952, i952), (957, i957)] f).ms = none ∧
      (runPath [(952, i952), (957, i957)] f).flags.df = false ∧
      (runPath [(952, i952), (957, i957)] f).mem = f.mem.writeSize .q (nv a.cursor) (nv (out m a)) ∧
      (runPath [(952, i952), (957, i957)] f).regs.get .rsp = SP e ∧
      f.mem.readSize .q (nv (R e - 136 + 72)) = nv (out m a) := by
    intro e m f h hb pc
    have dsp := h.depth_sub 136 (by decide)
    have r := h.rR
    have L72 := h.local_read f.mem 72 (by decide)
    rw [hb.saved] at L72
    have text := h.text_of hb.mem
    have pA : PathOk e m a [(952, i952), (957, i957)] f := by
      ev_path [hb.live, pc, hb.rsp, dsp, SP, text, L72, hb.r13]
      exact ⟨h.safe_frame false 72 8 (by decide), h.cursor_safe_w⟩
    refine ⟨pA, ?_, ?_, ?_, ?_, ?_, L72⟩ <;>
      ev_path [hb.live, pc, hb.rsp, SP, L72, hb.r13, hb.df]
  obtain ⟨A₁, q₁, l₁, d₁, m₁', r₁, L₁⟩ := one P.h₁ b₁ pc₁
  obtain ⟨A₂, q₂, l₂, d₂, m₂', r₂, L₂⟩ := one P.h₂ b₂ pc₂
  have hR : R e₂ = R e₁ := by unfold R; rw [P.E.rsp]
  have pa : PathAcc [(952, i952), (957, i957)] f₁ f₂ := by
    ev_path [PathAcc, b₁.live, b₂.live, pc₁, pc₂, b₁.rsp, b₂.rsp, hR, sp, SP, L₁, L₂, b₁.r13, b₂.r13]
  have X := path_two P.E _ f₁ f₂ (by decide +kernel) A₁ A₂ pa
  obtain ⟨W₁, W₂, L, t₁, t₂⟩ := two_leave P (Z₁ := runPath [(952, i952), (957, i957)] f₁)
    (Z₂ := runPath [(952, i952), (957, i957)] f₂) l₁ q₁ r₁
    (by rw [m₁']; exact P.h₁.memOK_cursor b₁.mem _) l₂ q₂ r₂ (by rw [m₂']; exact P.h₂.memOK_cursor b₂.mem _) d₁ d₂
  exact ⟨W₁, W₂, X.append L, t₁, t₂⟩

end

end Ssz.X86_64.ssz_encode_value
