import SszProofs.X86_64.ssz_encode_value.PubTwoTail
import SszProofs.X86_64.ssz_encode_value.FL

/-! Public trace of the container (`TwoFields`), part 1: pieces of known length (`PcN`), with the
one-run conclusion of the same piece attached (`pc_lift`). A piece of known length from a path
(`pc_path`), a jump (`pc_jcc`, `pc_jmp`), and the uniqueness of a run of a given length. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.X86_64.MerkleRec (SameObs SameEnv SameRun)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody)
set_option maxHeartbeats 4000000

/-- A piece of each run of length `n`, with the same observations. -/
def PcN (e₁ e₂ : Env) (s₁ t₁ s₂ t₂ : Cpu) (n : Nat) : Prop :=
  ∃ tr₁ tr₂, RP e₁ s₁ t₁ tr₁ n ∧ RP e₂ s₂ t₂ tr₂ n ∧
    SameObs e₁ e₂ (observe s₁ (tr₁.map Prod.snd)) (observe s₂ (tr₂.map Prod.snd))

section
variable {e₁ e₂ : Env}

theorem PcN.two {s₁ t₁ s₂ t₂ : Cpu} {n : Nat} (T : PcN e₁ e₂ s₁ t₁ s₂ t₂ n) : Two e₁ e₂ s₁ t₁ s₂ t₂ := by
  obtain ⟨x, y, P, Q, S⟩ := T
  exact ⟨x, y, n, P, Q, S⟩

theorem PcN.nil (s₁ s₂ : Cpu) : PcN e₁ e₂ s₁ s₁ s₂ s₂ 0 :=
  ⟨[], [], RP.nil e₁ s₁, RP.nil e₂ s₂, by simpa [observe] using SameObs.nil e₁ e₂⟩

theorem PcN.append {s₁ t₁ u₁ s₂ t₂ u₂ : Cpu} {n k : Nat} (p : PcN e₁ e₂ s₁ t₁ s₂ t₂ n)
    (q : PcN e₁ e₂ t₁ u₁ t₂ u₂ k) : PcN e₁ e₂ s₁ u₁ s₂ u₂ (n + k) := by
  obtain ⟨x₁, x₂, P₁, P₂, S⟩ := p
  obtain ⟨y₁, y₂, Q₁, Q₂, T⟩ := q
  exact ⟨_, _, P₁.append Q₁, P₂.append Q₂, SameObs.run_app' P₁.run P₂.run S T⟩

theorem PcN.congr {s₁ t₁ t₁' s₂ t₂ t₂' : Cpu} {n n' : Nat} (p : PcN e₁ e₂ s₁ t₁ s₂ t₂ n) (h₁ : t₁ = t₁')
    (h₂ : t₂ = t₂') (hn : n = n') : PcN e₁ e₂ s₁ t₁' s₂ t₂' n' := h₁ ▸ h₂ ▸ hn ▸ p

/-- One listed instruction with no call and no return, with one access list in both runs. -/
theorem pc_one (E : SameEnv e₁ e₂) (j : Nat) (i : Instr) (ok : listed ev j [i] = true) {s₁ s₂ : Cpu}
    (pc₁ : s₁.rip = pcAt e₁.link j) (pc₂ : s₂.rip = pcAt e₂.link j) (l₁ : s₁.ms = none) (l₂ : s₂.ms = none)
    (x₁ : TextLoaded e₁.link s₁.mem) (x₂ : TextLoaded e₂.link s₂.mem)
    (r : Crypto.X86_64.isReturn i = false) (c : isCall i = false) (ha : accessOf i s₁ = accessOf i s₂) :
    PcN e₁ e₂ s₁ (X86.step i s₁) s₂ (X86.step i s₂) 1 := by
  have R₁ := one_run e₁.link j i ok s₁ pc₁ l₁ x₁
  have R₂ := one_run e₂.link j i ok s₂ pc₂ l₂ x₂
  refine ⟨_, _, ⟨R₁, rfl, fun d rest => closes_cons_plain d _ i rest r c⟩,
    ⟨R₂, rfl, fun d rest => closes_cons_plain d _ i rest r c⟩, SameObs.of_access E ?_ ?_⟩
  · simp [observe, accessList, ha]
  · rw [MerkleRec.calls_none _ _ (fun x hx => ?_), MerkleRec.calls_none _ _ (fun x hx => ?_)]
    all_goals
      simp only [List.map_cons, List.map_nil, observe, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx; exact c

/-- A path of both runs with equal access lists, with its length. -/
theorem pc_path (E : SameEnv e₁ e₂) {m₁ m₂ : Bytes} {a : Args} (p : List (Nat × Instr)) :
    ∀ (s₁ s₂ : Cpu), pathListed p = true → PathOk e₁ m₁ a p s₁ → PathOk e₂ m₂ a p s₂ →
      PathAcc p s₁ s₂ → PcN e₁ e₂ s₁ (runPath p s₁) s₂ (runPath p s₂) p.length := by
  induction p with
  | nil => intro s₁ s₂ _ _ _ _; exact PcN.nil s₁ s₂
  | cons x rest ih =>
    obtain ⟨j, i⟩ := x
    intro s₁ s₂ ok h₁ h₂ hA
    obtain ⟨l₁, x₁, pc₁, -, -, r₁, c₁, k₁⟩ := h₁
    obtain ⟨l₂, x₂, pc₂, -, -, r₂, c₂, k₂⟩ := h₂
    simp only [pathListed, List.all_cons, Bool.and_eq_true] at ok
    have := (pc_one E j i ok.1 pc₁ pc₂ l₁ l₂ x₁ x₂ r₁ c₁ hA.1).append (ih _ _ ok.2 k₁ k₂ hA.2)
    exact this.congr rfl rfl (by simp only [List.length_cons]; omega)

/-- A conditional jump in both runs, of length 1. -/
theorem pc_jcc (E : SameEnv e₁ e₂) (j : Nat) (c : Cc) (d : Val) (len : Nat)
    (ok : listed ev j [⟨.jcc c d, len⟩] = true) (T : Nat) (hT : T < 976)
    (target : BitVec.ofNat 64 (ev.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (ev.offset + T))
    {s₁ s₂ : Cpu} (pc₁ : s₁.rip = pcAt e₁.link j) (pc₂ : s₂.rip = pcAt e₂.link j) (l₁ : s₁.ms = none)
    (l₂ : s₂.ms = none) (x₁ : TextLoaded e₁.link s₁.mem) (x₂ : TextLoaded e₂.link s₂.mem)
    (v₁ : e₁.link.Valid) (v₂ : e₂.link.Valid) :
    PcN e₁ e₂ s₁ {s₁ with rip := pcAt e₁.link (if c.eval s₁.flags then T else j + len)}
      s₂ {s₂ with rip := pcAt e₂.link (if c.eval s₂.flags then T else j + len)} 1 := by
  have h := pc_one E j ⟨.jcc c d, len⟩ ok pc₁ pc₂ l₁ l₂ x₁ x₂ rfl rfl (by simp [accessOf_jcc])
  rwa [step_jcc e₁.link j c d len T hT target v₁ s₁ pc₁ l₁, step_jcc e₂.link j c d len T hT target v₂ s₂ pc₂ l₂] at h

/-- A jump in both runs, of length 1. -/
theorem pc_jmp (E : SameEnv e₁ e₂) (j : Nat) (d : Val) (len : Nat)
    (ok : listed ev j [⟨.jmp (.rel d), len⟩] = true) (T : Nat) (hT : T < 976)
    (target : BitVec.ofNat 64 (ev.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (ev.offset + T))
    {s₁ s₂ : Cpu} (pc₁ : s₁.rip = pcAt e₁.link j) (pc₂ : s₂.rip = pcAt e₂.link j) (l₁ : s₁.ms = none)
    (l₂ : s₂.ms = none) (x₁ : TextLoaded e₁.link s₁.mem) (x₂ : TextLoaded e₂.link s₂.mem)
    (v₁ : e₁.link.Valid) (v₂ : e₂.link.Valid) :
    PcN e₁ e₂ s₁ {s₁ with rip := pcAt e₁.link T} s₂ {s₂ with rip := pcAt e₂.link T} 1 := by
  have h := pc_one E j ⟨.jmp (.rel d), len⟩ ok pc₁ pc₂ l₁ l₂ x₁ x₂ rfl rfl (by simp [accessOf_jmp])
  rwa [step_jmp e₁.link j d len T hT target v₁ s₁ pc₁ l₁, step_jmp e₂.link j d len T hT target v₂ s₂ pc₂ l₂] at h

end

/-- The state at the end of a piece of a given length is the one-run end state. -/
theorem pc_rpu {e : Env} {m : Bytes} {a : Args} {s t t' : Cpu} {tr tr' : List (Val × Instr)} {n : Nat}
    (T : RP e s t tr n) (P : Piece e m a s t' tr' n) : t = t' :=
  (run_unique' T.run P.run (by rw [T.len, P.len])).2

/-- A `PcN` of known length and the one-run pieces of the same length: the end states agree. -/
theorem pc_lift {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {s₁ s₂ T₁ T₂ : Cpu} {n : Nat}
    (T : PcN e₁ e₂ s₁ T₁ s₂ T₂ n) {C₁ C₂ : Cpu → Prop}
    (o₁ : ∃ tr t, Piece e₁ m₁ a s₁ t tr n ∧ C₁ t) (o₂ : ∃ tr t, Piece e₂ m₂ a s₂ t tr n ∧ C₂ t) :
    PcN e₁ e₂ s₁ T₁ s₂ T₂ n ∧ C₁ T₁ ∧ C₂ T₂ := by
  obtain ⟨x₁, x₂, R₁, R₂, S⟩ := T
  obtain ⟨tr₁, t₁, P₁, c₁⟩ := o₁
  obtain ⟨tr₂, t₂, P₂, c₂⟩ := o₂
  have h₁ := pc_rpu R₁ P₁
  have h₂ := pc_rpu R₂ P₂
  subst h₁ h₂
  exact ⟨⟨_, _, R₁, R₂, S⟩, c₁, c₂⟩

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem Pr.cR (P : Pr e₁ e₂ m₁ m₂ a) : R e₂ = R e₁ := by unfold R; rw [P.E.rsp]

theorem Pr.cSP (P : Pr e₁ e₂ m₁ m₂ a) : SP e₂ = SP e₁ := by unfold SP; rw [P.cR]

theorem Pr.fsLen (P : Pr e₁ e₂ m₁ m₂ a) : (FS m₂ a).length = (FS m₁ a).length := by
  simp only [FS, fieldRecs, List.length_map, List.length_range, P.ndEq]

theorem Pr.fsEq (P : Pr e₁ e₂ m₁ m₂ a) {v : Nat}
    (body : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .fields v) : FS m₂ a = FS m₁ a := by
  have fit := P.h₁.fields_le body
  simp only [FS, fieldRecs, List.length_map, List.length_range] at fit
  unfold FS fieldRecs
  rw [P.ndEq]
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  have k₁ : (nd m₁ a).element + k < (D m₁ a).fieldsCount := by omega
  have known := P.desc.field ((nd m₁ a).element + k)
  exact Option.some.inj (by simpa only [Descriptor.field?, P.desc.fieldsCount, if_pos k₁, fieldRec] using known)

theorem Pr.fieldAddrEq (P : Pr e₁ e₂ m₁ m₂ a) (j : Nat) : (D m₂ a).fieldAddr j = (D m₁ a).fieldAddr j :=
  Ssz.Proofs.Reference.Frame.fieldAddr_same P.desc j

end

end Ssz.X86_64.ssz_encode_value
