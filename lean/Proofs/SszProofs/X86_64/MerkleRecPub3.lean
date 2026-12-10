import SszProofs.X86_64.MerkleRecPub2

/-! The two-run form of one local call site, shared by the six call sites of the three
recursive Merkle helpers.

- `samePublic_call`: the callee entries of one `call rel` from two caller states with the same
  RIP, RSP, direction flag and argument registers have the same public state.
- `call_same`: two callee runs (from `call_piece`) under a callee `PubAt` (the induction
  hypothesis), or any `SameRun`, give `SameObs` of the caller's two call parts and equal
  lengths. -/
namespace Ssz.X86_64.MerkleRec

open X86 Ssz.X86_64 Machine

/-- The callee entries of one `call rel` have the same public state. -/
theorem samePublic_call {s₁ s₂ : Cpu} (l₁ : s₁.ms = none) (l₂ : s₂.ms = none) (disp : Val) (len : Nat)
    (c₁ : canonical (s₁.rip + BitVec.ofNat 64 len + disp) = true)
    (c₂ : canonical (s₂.rip + BitVec.ofNat 64 len + disp) = true)
    (hrip : s₁.rip = s₂.rip) (hrsp : s₁.regs.get .rsp = s₂.regs.get .rsp) (hdf : s₁.flags.df = s₂.flags.df)
    (hargs : ∀ g ∈ argRegs, s₁.regs.get g = s₂.regs.get g)
    (link : Link) (A₁ A₂ : Crypto.Baseline.Authority) (b : Nat) :
    SamePublic ⟨link, X86.step ⟨.call (.rel disp), len⟩ s₁, A₁, b⟩ ⟨link, X86.step ⟨.call (.rel disp), len⟩ s₂, A₂, b⟩ := by
  rw [call_step (s := s₁) l₁ disp len c₁, call_step (s := s₂) l₂ disp len c₂]
  refine ⟨rfl, rfl, by simp [hrip], by simp [hrsp], by simp [hdf], fun g hg => ?_⟩
  have : g ≠ .rsp := by intro c; subst c; simp [argRegs] at hg
  simp only [Regs.get_set_ne _ _ _ _ (Ne.symm this)]
  exact hargs g hg

/-- One call site in the two runs. -/
theorem call_same {Args : Type} {r : Routine} {argsOf : Args → List Nat} {b : Bytes → Args → Nat}
    {R W : Bytes → Args → Address → Prop} {entry : Bytes → Args → Prop} {Rd : Bytes → Args → Address → Prop}
    {mc₁ mc₂ : Bytes} {a : Args} (P : PubAt r argsOf b R W entry Rd mc₁ a) (ent₂ : entry mc₂ a)
    {ce₁ ce₂ : Env} (adm₁ : (Machine.machine r argsOf b R W).admissible ce₁ mc₁ a)
    (adm₂ : (Machine.machine r argsOf b R W).admissible ce₂ mc₂ a) (sp : SameEnv ce₁ ce₂)
    (ag : ∀ p, Rd mc₁ a p → mc₁ p = mc₂ p)
    {f₁ f₂ : Cpu} {t₁ t₂ : List (Val × Instr)}
    (ex₁ : Exec ce₁ f₁ (project ce₁ f₁ t₁)) (ex₂ : Exec ce₂ f₂ (project ce₂ f₂ t₂))
    {e₁ e₂ : Env} (E : SameEnv e₁ e₂) (hl₁ : ce₁.link = e₁.link) (hl₂ : ce₂.link = e₂.link)
    (cs₁ : ∀ p, stack ce₁ p → stack e₁ p) (cs₂ : ∀ p, stack ce₂ p → stack e₂ p)
    {s₁ s₂ : Cpu} {i₁ i₂ : Instr} (ha : accessOf i₁ s₁ = accessOf i₂ s₂)
    (hn : callName e₁.link s₁ i₁ = callName e₂.link s₂ i₂) :
    SameObs e₁ e₂ ((s₁, i₁) :: observe ce₁.cpu (t₁.map Prod.snd)) ((s₂, i₂) :: observe ce₂.cpu (t₂.map Prod.snd)) ∧
      t₁.length = t₂.length := by
  have S := P ce₁ ce₂ mc₂ f₁ f₂ _ _ ent₂ adm₁ adm₂ sp ag ex₁ ex₂
  exact ⟨SameObs.call E sp hl₁ hl₂ cs₁ cs₂ ha hn S, S.2.2.2⟩

/-- The same with `SameRun` of the callee runs given directly (`ssz_hash_pair`, `ssz_child_level`). -/
theorem call_same_run {ce₁ ce₂ : Env} {f₁ f₂ : Cpu} {t₁ t₂ : List (Val × Instr)}
    (S : SameRun (project ce₁ f₁ t₁) (project ce₂ f₂ t₂)) (sp : SameEnv ce₁ ce₂)
    {e₁ e₂ : Env} (E : SameEnv e₁ e₂) (hl₁ : ce₁.link = e₁.link) (hl₂ : ce₂.link = e₂.link)
    (cs₁ : ∀ p, stack ce₁ p → stack e₁ p) (cs₂ : ∀ p, stack ce₂ p → stack e₂ p)
    {s₁ s₂ : Cpu} {i₁ i₂ : Instr} (ha : accessOf i₁ s₁ = accessOf i₂ s₂)
    (hn : callName e₁.link s₁ i₁ = callName e₂.link s₂ i₂) :
    SameObs e₁ e₂ ((s₁, i₁) :: observe ce₁.cpu (t₁.map Prod.snd)) ((s₂, i₂) :: observe ce₂.cpu (t₂.map Prod.snd)) ∧
      t₁.length = t₂.length :=
  ⟨SameObs.call E sp hl₁ hl₂ cs₁ cs₂ ha hn S, S.2.2.2⟩

/-- Two whole runs with `SameObs` and one length have the same projection fields. -/
theorem sameRun_of_obs {e₁ e₂ : Env} {f₁ f₂ : Cpu} {T₁ T₂ : List (Val × Instr)}
    (h : SameObs e₁ e₂ (observe e₁.cpu (T₁.map Prod.snd)) (observe e₂.cpu (T₂.map Prod.snd)))
    (hl : T₁.length = T₂.length) : SameRun (project e₁ f₁ T₁) (project e₂ f₂ T₂) :=
  ⟨h.1 false, h.1 true, h.2, hl⟩

open Ssz.Layout Ssz.Contract.L0 Ssz.Proofs.Reference

theorem read_of_load {M₁ M₂ : Mem} {x : Val} (h : M₁.readSize .q x = M₂.readSize .q x) (k : Nat) (hk : k < 8) :
    M₁.read (x + BitVec.ofNat 64 k) = M₂.read (x + BitVec.ofNat 64 k) := by
  rw [← store_load_byte M₁ M₁ x x k hk, ← store_load_byte M₁ M₂ x x k hk, h]

/-- The shared bytes of two memories that agree on them (the agreement is on the narrow `Ctx` bytes). -/
theorem pubShared_frame {m m' : Bytes} {c d : Nat} (hv : DescriptorValid m d) (hc : c + 64 ≤ 2 ^ 64)
    (ha : Frame.AgreeOn (pubShared m c d) m m') : pubShared m' c d = pubShared m c d := by
  have hb := Frame.descriptorBytes_frame hv (ha.mono fun p hp => Or.inl hp)
  have hs : SameBytes m m' (c + 40) 8 :=
    Frame.sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inl
      ⟨by unfold Within at *; omega, fun q => by unfold Within at *; omega⟩)) (by omega)
  have e6 : ctxZero m' c = ctxZero m c := by
    unfold ctxZero
    exact Frame.u64At_same (fun i hi => hs i hi)
  funext p
  unfold pubShared; rw [hb, e6]

end Ssz.X86_64.MerkleRec
