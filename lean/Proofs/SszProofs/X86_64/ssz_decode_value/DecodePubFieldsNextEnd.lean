import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsNextFacts

/-! The two NEXT_END scans advance over the same records and return the same offset. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_decode_value.PF

private theorem NextEndPair.prepend {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ v₁ v₂ : Cpu}
    {V₁ V₂ : Nat → Val} {p₁ p₂ s₁ s₂ : DState} {i N n : Nat} {t₁ t₂ : List (Val × Instr)}
    (P₁ : DPiece e₁ m₁ a u₁ v₁ t₁ n) (P₂ : DPiece e₂ m₂ a u₂ v₂ t₂ n)
    (O : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)))
    (r₁ : ∀ g, g ≠ .r8 → g ≠ .r9 → v₁.regs.get g = u₁.regs.get g)
    (r₂ : ∀ g, g ≠ .r8 → g ≠ .r9 → v₂.regs.get g = u₂.regs.get g)
    (tail : NextEndPair e₁ e₂ m₁ m₂ a v₁ v₂ V₁ V₂ p₁ p₂ s₁ s₂ i N) :
    NextEndPair e₁ e₂ m₁ m₂ a u₁ u₂ V₁ V₂ p₁ p₂ s₁ s₂ i N := by
  obtain ⟨_, _, _, _, _, Q₁, Q₂, C₁, C₂, a₈, a₉, T⟩ := tail
  exact ⟨_, _, _, _, _, P₁.append Q₁, P₂.append Q₂,
    ⟨C₁.fs, C₁.pc, C₁.out, fun g h8 h9 => (C₁.regs g h8 h9).trans (r₁ g h8 h9)⟩,
    ⟨C₂.fs, C₂.pc, C₂.out, fun g h8 h9 => (C₂.regs g h8 h9).trans (r₂ g h8 h9)⟩,
    a₈, a₉, SameObs.run_app P₁.run P₂.run O T⟩

set_option maxHeartbeats 6500000 in
private theorem next_end_loop {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {V₁ V₂ : Nat → Val} {i N : Nat}
    {p₁ p₂ s₁ s₂ : DState} (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    (A : InputsAgree m₁ m₂ a) (ne : NE N) (facts₁ : NextEndFacts e₁ m₁ a V₁ p₁) (facts₂ : NextEndFacts e₂ m₂ a V₂ p₂)
    (start : p₂.pos = p₁.pos) (d : Nat) :
    ∀ {u₁ u₂ : Cpu} {c : Nat}, c + 1 + d = (nd m₁ a).length → i ≤ c →
      (∀ l (h : l < (fsl m₁ a).length), i < l → l ≤ c → fieldVariable (fsl m₁ a)[l] = false) →
      (∀ l (h : l < (fsl m₂ a).length), i < l → l ≤ c → fieldVariable (fsl m₂ a)[l] = false) →
      FSt e₁ m₁ a u₁ V₁ s₁ → FSt e₂ m₂ a u₂ V₂ s₂ → u₁.rip = pcOf dv e₁.link (N + 5) →
      u₂.rip = pcOf dv e₂.link (N + 5) →
      u₁.regs.get .r8 = nv (fa m₁ a c) → u₂.regs.get .r8 = nv (fa m₂ a c) →
      u₁.regs.get .rbp = nv (scope m₁ a) → u₂.regs.get .rbp = nv (scope m₂ a) →
      NextEndPair e₁ e₂ m₁ m₂ a u₁ u₂ V₁ V₂ p₁ p₂ s₁ s₂ i N := by
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have len1 : (fsl m₁ a).length = (nd m₁ a).length := PF.fsl_len
  have len2 : (fsl m₂ a).length = (nd m₁ a).length := (PF.fsl_len (m := m₂) (a := a)).trans (congrArg TypeNode.length node)
  have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
  induction d with
  | zero =>
    intro u₁ u₂ c done le fixed₁ fixed₂ C₁ C₂ ip₁ ip₂ a₁ a₂ b₁ b₂
    have end₁ : c + 1 = (nd m₁ a).length := by omega
    have end₂ : c + 1 = (nd m₂ a).length := by rw [node]; exact end₁
    obtain ⟨t₁, v₁, P₁, F₁, r₁, _, regs₁, I₁, A₁⟩ :=
      next_advance_run h₁ ne facts₁.kind C₁ ip₁ a₁ (by omega) facts₁.endLocal
    obtain ⟨t₂, v₂, P₂, F₂, r₂, _, regs₂, I₂, A₂⟩ :=
      next_advance_run h₂ ne facts₂.kind C₂ ip₂ a₂ (by omega) facts₂.endLocal
    have O : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
      apply ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂
      · intro i hi
        simp only [neAdvanceCode, neAdvCode, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> rfl
      · rw [I₁] at A₁
        rw [I₂] at A₂
        rw [A₁, A₂, sp]
    have pc₁ : v₁.rip = pcOf dv e₁.link (N + 40) := by simpa only [if_pos end₁] using r₁
    have pc₂ : v₂.rip = pcOf dv e₂.link (N + 40) := by simpa only [if_pos end₂] using r₂
    obtain ⟨q₁, w₁, Q₁, D₁, j₁, z₁, y₁, rest₁, J₁, B₁⟩ :=
      h₁.pf_ne_none_observed ne F₁ pc₁ ((regs₁ _ (by decide)).trans b₁)
    obtain ⟨q₂, w₂, Q₂, D₂, j₂, z₂, y₂, rest₂, J₂, B₂⟩ :=
      h₂.pf_ne_none_observed ne F₂ pc₂ ((regs₂ _ (by decide)).trans b₂)
    have T : SameObs e₁ e₂ (observe v₁ (q₁.map Prod.snd)) (observe v₂ (q₂.map Prod.snd)) := by
      apply ssz_subtree_root.sameObs_block (s₁ := v₁) (s₂ := v₂) E J₁ J₂
      · intro i hi
        simp only [neNoneCode, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> rfl
      · rw [J₁] at B₁
        rw [J₂] at B₂
        rw [B₁, B₂]
    exact NextEndPair.prepend P₁ P₂ O (fun g h8 _ => regs₁ g h8) (fun g h8 _ => regs₂ g h8)
      ⟨_, _, _, _, _, Q₁, Q₂, ⟨D₁, j₁, Or.inr ⟨fun _ hl hil => fixed₁ _ hl hil (by omega), z₁, y₁⟩, rest₁⟩,
        ⟨D₂, j₂, Or.inr ⟨fun _ hl hil => fixed₂ _ hl hil (by omega), z₂, y₂⟩, rest₂⟩,
        z₂.trans z₁.symm, by rw [y₂, y₁, A.scope], T⟩
  | succ d ih =>
    intro u₁ u₂ c done le fixed₁ fixed₂ C₁ C₂ ip₁ ip₂ a₁ a₂ b₁ b₂
    have end₁ : c + 1 ≠ (nd m₁ a).length := by omega
    have end₂ : c + 1 ≠ (nd m₂ a).length := by rw [node]; exact end₁
    have j₁ : c + 1 < (fsl m₁ a).length := by omega
    have j₂ : c + 1 < (fsl m₂ a).length := by omega
    have before₂ : c < (nd m₂ a).length := by rw [node]; omega
    obtain ⟨t₁, v₁, P₁, F₁, r₁, ca₁, regs₁, I₁, A₁⟩ :=
      next_advance_run h₁ ne facts₁.kind C₁ ip₁ a₁ (by omega) facts₁.endLocal
    obtain ⟨t₂, v₂, P₂, F₂, r₂, ca₂, regs₂, I₂, A₂⟩ :=
      next_advance_run h₂ ne facts₂.kind C₂ ip₂ a₂ before₂ facts₂.endLocal
    have O : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
      apply ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂
      · intro i hi
        simp only [neAdvanceCode, neAdvCode, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl | rfl <;> rfl
      · rw [I₁] at A₁
        rw [I₂] at A₂
        rw [A₁, A₂, sp]
    apply NextEndPair.prepend P₁ P₂ O (fun g h8 _ => regs₁ g h8) (fun g h8 _ => regs₂ g h8)
    have pc₁ : v₁.rip = pcOf dv e₁.link (N + 16) := by simpa only [if_neg end₁] using r₁
    have pc₂ : v₂.rip = pcOf dv e₂.link (N + 16) := by simpa only [if_neg end₂] using r₂
    obtain ⟨q₁, w₁, Q₁, D₁, ip₁', R₁, J₁, B₁⟩ := next_record_run h₁ ne facts₁.kind F₁ pc₁ ca₁ j₁
    obtain ⟨q₂, w₂, Q₂, D₂, ip₂', R₂, J₂, B₂⟩ := next_record_run h₂ ne facts₂.kind F₂ pc₂ ca₂ j₂
    have T : SameObs e₁ e₂ (observe v₁ (q₁.map Prod.snd)) (observe v₂ (q₂.map Prod.snd)) := by
      apply ssz_subtree_root.sameObs_block (s₁ := v₁) (s₂ := v₂) E J₁ J₂
      · intro i hi
        simp only [neRecordCode, List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl <;> rfl
      · rw [J₁] at B₁
        rw [J₂] at B₂
        rw [B₁, B₂, A.fieldAddr h₁.entry]
    apply NextEndPair.prepend Q₁ Q₂ T (fun g _ _ => by rw [R₁]) (fun g _ _ => by rw [R₂])
    have recEq := @InputsAgree.fieldRecord m₁ m₂ a A h₁.entry facts₁.kind (c + 1) j₁ j₂
    simp only [List.get_eq_getElem] at recEq
    by_cases var : fieldVariable (fsl m₁ a)[c + 1] = true
    · have var₂ := (congrArg fieldVariable recEq).trans var
      obtain ⟨x₁, z₁, U₁, K₁, pc₁', nr₁, off₁, keep₁, Code₁, Data₁⟩ :=
        h₁.pf_ne_read_observed ne facts₁.kind D₁ (by simpa only [var, if_true] using ip₁') j₁
          (by rwa [R₁]) facts₁.pLocal (facts₁.offsets _ j₁ var)
      obtain ⟨x₂, z₂, U₂, K₂, pc₂', nr₂, off₂, keep₂, Code₂, Data₂⟩ :=
        h₂.pf_ne_read_observed ne facts₂.kind D₂ (by simpa only [var₂, if_true] using ip₂') j₂
          (by rwa [R₂]) facts₂.pLocal (facts₂.offsets _ j₂ var₂)
      have offAddr : p₂.pos + (fsl m₂ a)[c + 1].sszOffset = p₁.pos + (fsl m₁ a)[c + 1].sszOffset := by
        rw [start, recEq]
      have Same : SameObs e₁ e₂ (observe w₁ (x₁.map Prod.snd)) (observe w₂ (x₂.map Prod.snd)) := by
        apply ssz_subtree_root.sameObs_block (s₁ := w₁) (s₂ := w₂) E Code₁ Code₂
        · intro i hi
          simp only [neReadCode, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl | rfl | rfl <;> rfl
        · rw [Code₁] at Data₁
          rw [Code₂] at Data₂
          rw [Data₁, Data₂, sp, offAddr, A.fieldAddr h₁.entry]
      exact ⟨_, _, _, _, _, U₁, U₂,
        ⟨K₁, pc₁', Or.inl ⟨c + 1, j₁, by omega, var, fun l hl hil hlt => fixed₁ l hl hil (by omega), nr₁, off₁⟩,
          fun g _ h9 => keep₁ g h9⟩,
        ⟨K₂, pc₂', Or.inl ⟨c + 1, j₂, by omega, var₂, fun l hl hil hlt => fixed₂ l hl hil (by omega), nr₂, off₂⟩,
          fun g _ h9 => keep₂ g h9⟩,
        by rw [nr₂, nr₁, A.fieldAddr h₁.entry],
        by rw [off₂, off₁, offAddr, A.offset32 (facts₁.offsets _ j₁ var)], Same⟩
    · have fixed := Bool.eq_false_iff.mpr var
      have fixed' := (congrArg fieldVariable recEq).trans fixed
      have advance₁ (l : Nat) (hl : l < (fsl m₁ a).length) (hil : i < l) (le : l ≤ c + 1) :
          fieldVariable (fsl m₁ a)[l] = false := by
        by_cases le' : l ≤ c
        · exact fixed₁ l hl hil le'
        · have : l = c + 1 := by omega
          subst l; exact fixed
      have advance₂ (l : Nat) (hl : l < (fsl m₂ a).length) (hil : i < l) (le : l ≤ c + 1) :
          fieldVariable (fsl m₂ a)[l] = false := by
        by_cases le' : l ≤ c
        · exact fixed₂ l hl hil le'
        · have : l = c + 1 := by omega
          subst l; exact fixed'
      have ipA₁ : w₁.rip = pcOf dv e₁.link (N + 5) := by simpa only [if_neg var] using ip₁'
      have ipA₂ : w₂.rip = pcOf dv e₂.link (N + 5) := by simpa only [if_neg (Bool.eq_false_iff.mp fixed')] using ip₂'
      have next₁ : w₁.regs.get .r8 = nv (fa m₁ a (c + 1)) := (congrArg (fun R => R.get .r8) R₁).trans ca₁
      have next₂ : w₂.regs.get .r8 = nv (fa m₂ a (c + 1)) := (congrArg (fun R => R.get .r8) R₂).trans ca₂
      have scope₁ : w₁.regs.get .rbp = nv (scope m₁ a) := by rw [R₁, regs₁ _ (by decide), b₁]
      have scope₂ : w₂.regs.get .rbp = nv (scope m₂ a) := by rw [R₂, regs₂ _ (by decide), b₂]
      exact @ih w₁ w₂ (c + 1) (by omega) (by omega) advance₁ advance₂ D₁ D₂ ipA₁ ipA₂ next₁ next₂ scope₁ scope₂

set_option maxHeartbeats 4000000 in
theorem next_end_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {V₁ V₂ : Nat → Val}
    {s₁ s₂ p₁ p₂ : DState} {i N : Nat} (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a)
    (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a) (ne : NE N)
    (F₁ : FSt e₁ m₁ a u₁ V₁ s₁) (F₂ : FSt e₂ m₂ a u₂ V₂ s₂)
    (facts₁ : NextEndFacts e₁ m₁ a V₁ p₁) (facts₂ : NextEndFacts e₂ m₂ a V₂ p₂)
    (pc₁ : u₁.rip = pcOf dv e₁.link N) (pc₂ : u₂.rip = pcOf dv e₂.link N) (lt : i < (nd m₁ a).length)
    (l48₁ : V₁ 0x48 = nv (fa m₁ a i)) (l48₂ : V₂ 0x48 = nv (fa m₂ a i))
    (rbp₁ : u₁.regs.get .rbp = nv (scope m₁ a)) (rbp₂ : u₂.regs.get .rbp = nv (scope m₂ a))
    (start : p₂.pos = p₁.pos) : NextEndPair e₁ e₂ m₁ m₂ a u₁ u₂ V₁ V₂ p₁ p₂ s₁ s₂ i N := by
  obtain ⟨t₁, v₁, P₁, C₁, I₁, r₁, keep₁, _, _⟩ := h₁.pf_ldL F₁ (j := N) (len := 5) (d := 0x48) (by decide)
    (dst := .r8) (by decide) ne.i0 pc₁
  obtain ⟨t₂, v₂, P₂, C₂, I₂, r₂, keep₂, _, _⟩ := h₂.pf_ldL F₂ (j := N) (len := 5) (d := 0x48) (by decide)
    (dst := .r8) (by decide) ne.i0 pc₂
  have code₁ := PF.mapped_piece P₁ F₁.core pc₁ ne.i0
  have code₂ := PF.mapped_piece P₂ F₂.core pc₂ ne.i0
  have O : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    apply ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E code₁ code₂
    · intro op hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      subst op
      rfl
    · have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
      simp [observe, accessList, accessOf_load, F₁.core.fr.rsp, F₂.core.fr.rsp, sp]
  exact NextEndPair.prepend P₁ P₂ O (fun g h8 _ => keep₁ g h8) (fun g h8 _ => keep₂ g h8)
    (next_end_loop h₁ h₂ E A ne facts₁ facts₂ start ((nd m₁ a).length - (i + 1)) (by omega) (le_refl _)
      (fun _ _ _ _ => by omega) (fun _ _ _ _ => by omega) C₁ C₂ I₁ I₂ (by rw [r₁, l48₁]) (by rw [r₂, l48₂])
      ((keep₁ _ (by decide)).trans rbp₁) ((keep₂ _ (by decide)).trans rbp₂))

end Ssz.X86_64.ssz_decode_value.DecodePub
