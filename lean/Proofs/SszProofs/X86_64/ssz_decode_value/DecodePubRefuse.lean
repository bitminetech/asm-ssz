import SszProofs.X86_64.ssz_decode_value.DecodePubRead

/-! The refusal path restores the cursor using the same addresses, including when the saved
incoming cursor words differ. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.DeSer (piece_trace_eq)
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_subtree_root (sameObs_block)

private theorem refuse_observed {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu}
    (f : Fr e a u) (pc : u.rip = pcOf dv e.link 2131) (hk : KeepM e m a u.mem)
    {c : Nat} (hc : c < 2 ^ 64) (rax : u.regs.get .rax = nv c) (bad : walk m a = .error c) :
    ∃ t v, DPiece e m a u v t 4 ∧ Exit e v ∧ t.map Prod.snd = [i2131, i2136, i2140, i2145] := by
  obtain ⟨t, v, P, ex, _⟩ := h.refuse f pc hk hc rax bad
  let s₁ := X86.step i2131 u
  have step₁ : s₁ = _ := movLoad_step u f.live .rcx .rsp 0x20 5
  have live₁ : s₁.ms = none := by rw [step₁]; exact f.live
  have pc₁ : s₁.rip = pcOf dv e.link 2136 := by
    rw [step₁]
    show u.rip + BitVec.ofNat 64 5 = _
    rw [pc, pcOf_next]
  have text₁ : TextLoaded e.link s₁.mem := by rw [step₁]; exact f.text
  have r13₁ : s₁.regs.get .r13 = nv a.cursor := by rw [step₁]; simp [Regs.get_set_ne, f.r13]
  let s₂ := X86.step i2136 s₁
  have step₂ : s₂ = _ := movStore_step s₁ live₁ .rcx .r13 0 4
  have live₂ : s₂.ms = none := by rw [step₂]; exact live₁
  have pc₂ : s₂.rip = pcOf dv e.link 2140 := by
    rw [step₂]
    show s₁.rip + BitVec.ofNat 64 4 = _
    rw [pc₁, pcOf_next]
  have text₂ : TextLoaded e.link s₂.mem := by
    rw [step₂]
    change TextLoaded e.link (s₁.mem.writeSize .q (s₁.regs.get .r13 + 0) (s₁.regs.get .rcx))
    have z : s₁.regs.get .r13 + (0 : Val) = s₁.regs.get .r13 := BitVec.add_zero _
    have disjoint := h.cur_textApart 0 (by omega)
    rw [Nat.add_zero] at disjoint
    rw [z, r13₁]
    exact (textLoaded_store disjoint).mpr text₁
  let s₃ := X86.step i2140 s₂
  have step₃ : s₃ = _ := movLoad_step s₂ live₂ .rcx .rsp 0x28 5
  have live₃ : s₃.ms = none := by rw [step₃]; exact live₂
  have pc₃ : s₃.rip = pcOf dv e.link 2145 := by
    rw [step₃]
    show s₂.rip + BitVec.ofNat 64 5 = _
    rw [pc₂, pcOf_next]
  have text₃ : TextLoaded e.link s₃.mem := by rw [step₃]; exact text₂
  have R₀ := one_run dv member e.link 2131 i2131 i2131_l u pc f.live f.text
  have R₁ := one_run dv member e.link 2136 i2136 i2136_l s₁ pc₁ live₁ text₁
  have R₂ := one_run dv member e.link 2140 i2140 i2140_l s₂ pc₂ live₂ text₂
  have R₃ := one_run dv member e.link 2145 i2145 i2145_l s₃ pc₃ live₃ text₃
  obtain rfl := piece_trace_eq P (((R₀.append R₁).append R₂).append R₃) rfl
  exact ⟨_, _, P, ex, rfl⟩

private theorem refuse_access {e : Env} {a : Args} {u : Cpu} (f : Fr e a u) :
    accessList (observe u [i2131, i2136, i2140, i2145]) =
      [⟨false, SP e + 0x20, 8⟩, ⟨true, nv a.cursor + 0, 8⟩,
        ⟨false, SP e + 0x28, 8⟩, ⟨true, nv a.cursor + 8, 8⟩] := by
  let s₁ := X86.step i2131 u
  have step₁ : s₁ = _ := movLoad_step u f.live .rcx .rsp 0x20 5
  have live₁ : s₁.ms = none := by rw [step₁]; exact f.live
  have r13₁ : s₁.regs.get .r13 = nv a.cursor := by rw [step₁]; simp [Regs.get_set_ne, f.r13]
  let s₂ := X86.step i2136 s₁
  have step₂ : s₂ = _ := movStore_step s₁ live₁ .rcx .r13 0 4
  have live₂ : s₂.ms = none := by rw [step₂]; exact live₁
  have sp₂ : s₂.regs.get .rsp = SP e := by rw [step₂, step₁]; simp [Regs.get_set_ne, f.rsp]
  let s₃ := X86.step i2140 s₂
  have step₃ : s₃ = _ := movLoad_step s₂ live₂ .rcx .rsp 0x28 5
  have r13₃ : s₃.regs.get .r13 = nv a.cursor := by
    rw [step₃, step₂]
    simp [Regs.get_set_ne, r13₁]
  change accessOf i2131 u ++ accessOf i2136 s₁ ++ accessOf i2140 s₂ ++ accessOf i2145 s₃ = _
  rw [show accessOf i2131 u = _ from accessOf_load u 5 .rcx .rsp 0x20,
    show accessOf i2136 s₁ = _ from accessOf_store s₁ 4 .r13 .rcx 0,
    show accessOf i2140 s₂ = _ from accessOf_load s₂ 5 .rcx .rsp 0x28,
    show accessOf i2145 s₃ = _ from accessOf_store s₃ 4 .r13 .rcx 8, f.rsp, r13₁, sp₂, r13₃]
  rfl

theorem refuse_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    (f₁ : Fr e₁ a u₁) (f₂ : Fr e₂ a u₂)
    (pc₁ : u₁.rip = pcOf dv e₁.link 2131) (pc₂ : u₂.rip = pcOf dv e₂.link 2131)
    (k₁ : KeepM e₁ m₁ a u₁.mem) (k₂ : KeepM e₂ m₂ a u₂.mem)
    {c : Nat} (hc : c < 2 ^ 64) (rax₁ : u₁.regs.get .rax = nv c) (rax₂ : u₂.regs.get .rax = nv c)
    (bad₁ : walk m₁ a = .error c) (bad₂ : walk m₂ a = .error c) :
    ∃ t₁ v₁ t₂ v₂, DPiece e₁ m₁ a u₁ v₁ t₁ 4 ∧ DPiece e₂ m₂ a u₂ v₂ t₂ 4 ∧
      Exit e₁ v₁ ∧ Exit e₂ v₂ ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  obtain ⟨t₁, v₁, p₁, ex₁, obs₁⟩ := refuse_observed h₁ f₁ pc₁ k₁ hc rax₁ bad₁
  obtain ⟨t₂, v₂, p₂, ex₂, obs₂⟩ := refuse_observed h₂ f₂ pc₂ k₂ hc rax₂ bad₂
  refine ⟨_, _, _, _, p₁, p₂, ex₁, ex₂, sameObs_block (s₁ := u₁) (s₂ := u₂) E obs₁ obs₂ ?_ ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  · have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
    rw [refuse_access f₁, refuse_access f₂, sp]

set_option maxRecDepth 4000 in
/-- The common refusal stub loads a public status and jumps to rollback. -/
theorem refusal_code_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu}
    (F : Fr e a u) {j c : Nat} {v d : Val}
    (mov : listed dv j [⟨.mov .d (.reg .rax) (.imm v), 5⟩] = true)
    (jmp : listed dv (j + 5) [⟨.jmp (.rel d), 2⟩] = true)
    (value : v &&& Size.d.mask &&& Size.d.mask = nv c)
    (target : BitVec.ofNat 64 (dv.offset + (j + 5)) + BitVec.ofNat 64 2 + d = BitVec.ofNat 64 (dv.offset + 2131))
    (pc : u.rip = pcOf dv e.link j) :
    ∃ t s, DPiece e m a u s t 2 ∧ Fr e a s ∧ s.rip = pcOf dv e.link 2131 ∧
      s.mem = u.mem ∧ s.regs.get .rax = nv c ∧ t.map Prod.snd = [⟨.mov .d (.reg .rax) (.imm v), 5⟩, ⟨.jmp (.rel d), 2⟩] := by
  let s₁ := X86.step ⟨.mov .d (.reg .rax) (.imm v), 5⟩ u
  have step₁ : s₁ = _ := ssz_get_generalized_index.movImmD_step u F.live .rax v 5
  have pc₁ : s₁.rip = pcOf dv e.link (j + 5) := by
    rw [step₁]
    show u.rip + BitVec.ofNat 64 5 = _
    rw [pc, pcOf_next]
  have mem₁ : s₁.mem = u.mem := by rw [step₁]
  have rsp₁ : s₁.regs.get .rsp = SP e := by rw [step₁]; simp [Regs.get_set_ne, F.rsp]
  have f₁ : Fr e a s₁ :=
    ⟨by rw [step₁]; exact F.live, by rw [mem₁]; exact F.text, by rw [step₁]; exact F.df, rsp₁,
      by rw [step₁]; simp [Regs.get_set_ne, F.r13], by rw [mem₁]; exact F.saved,
      by rw [mem₁]; exact F.pos0, by rw [mem₁]; exact F.next0⟩
  have p₁ := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member j _ mov u pc
    F.live F.text rfl rfl (by
      rw [show accessOf ⟨.mov .d (.reg .rax) (.imm v), 5⟩ u = _ from accessOf_movImmD u 5 v]
      exact safeAcc_nil _ _) (by rw [F.rsp]; exact h.dsp)
  have p₂ := jmp_piece (m := m) (a := a) (j + 5) d 2 jmp 2131 (by decide) target
    s₁ pc₁ f₁.live f₁.text (by rw [f₁.rsp]; exact h.dsp) h.adm.valid
  have last : Fr e a {s₁ with rip := pcOf dv e.link 2131} :=
    ⟨f₁.live, f₁.text, f₁.df, f₁.rsp, f₁.r13, f₁.saved, f₁.pos0, f₁.next0⟩
  refine ⟨_, _, p₁.append p₂, last, rfl, mem₁, ?_, rfl⟩
  show s₁.regs.get .rax = _
  rw [step₁, Regs.get_set_same]
  exact value

theorem refusal_code_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    (F₁ : Fr e₁ a u₁) (F₂ : Fr e₂ a u₂) {j c : Nat} {v d : Val}
    (mov : listed dv j [⟨.mov .d (.reg .rax) (.imm v), 5⟩] = true)
    (jmp : listed dv (j + 5) [⟨.jmp (.rel d), 2⟩] = true)
    (value : v &&& Size.d.mask &&& Size.d.mask = nv c)
    (target : BitVec.ofNat 64 (dv.offset + (j + 5)) + BitVec.ofNat 64 2 + d = BitVec.ofNat 64 (dv.offset + 2131))
    (pc₁ : u₁.rip = pcOf dv e₁.link j) (pc₂ : u₂.rip = pcOf dv e₂.link j) :
    ∃ t₁ s₁ t₂ s₂, DPiece e₁ m₁ a u₁ s₁ t₁ 2 ∧ DPiece e₂ m₂ a u₂ s₂ t₂ 2 ∧
      Fr e₁ a s₁ ∧ Fr e₂ a s₂ ∧ s₁.rip = pcOf dv e₁.link 2131 ∧ s₂.rip = pcOf dv e₂.link 2131 ∧
      s₁.mem = u₁.mem ∧ s₂.mem = u₂.mem ∧ s₁.regs.get .rax = nv c ∧ s₂.regs.get .rax = nv c ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  obtain ⟨t₁, s₁, p₁, a₁, r₁, m₁', x₁, i₁⟩ := refusal_code_run h₁ F₁ mov jmp value target pc₁
  obtain ⟨t₂, s₂, p₂, a₂, r₂, m₂', x₂, i₂⟩ := refusal_code_run h₂ F₂ mov jmp value target pc₂
  refine ⟨_, _, _, _, p₁, p₂, a₁, a₂, r₁, r₂, m₁', m₂', x₁, x₂,
    sameObs_block (s₁ := u₁) (s₂ := u₂) E i₁ i₂ ?_ ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl <;> rfl
  · simp [observe, accessList, accessOf_movImmD, accessOf_jmp]

end Ssz.X86_64.ssz_decode_value.DecodePub
