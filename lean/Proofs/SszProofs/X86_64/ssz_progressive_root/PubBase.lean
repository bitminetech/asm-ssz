import SszProofs.X86_64.ssz_progressive_root.Main
import SszProofs.X86_64.MerkleRec
import SszProofs.X86_64.MerkleRecPub3

/-! The frame of the two-run proof of `ssz_progressive_root` (`ProgPubStep`).

- `Seg e₁ e₂ s₁ s₂`: the rest of the two runs from the states `s₁`, `s₂` up to and with the `ret`: finished
  runs with the same observations (`SameObs`) and one length. `Seg.cons` puts a piece in front of it,
  `Seg.consA` a piece with an exact access list (`AP`).
- `seg_exit`: from two states at label 90 (`Exit`): the post part and `ret`.
- `P2`: two admissible entries with the same placement whose memories agree on `RdP`; the public numbers
  (`count`, `lo`, `depth`, `level` fields) and the frame of the two runs are equal. -/
namespace Ssz.X86_64.ssz_progressive_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ProgressiveRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.ProgressiveCall Ssz.Proofs.Reference.CallSite.MeasureP
open Ssz.X86_64.ssz_level_root (u64_of_read calleeName_st calleeName_hp ld stR stI movR leaI cmpMI zeroD retI)
open Crypto.ARM64.Imported (DataAccess)

theorem obs_app {e₁ e₂ : Env} {s₁ s₂ t₁ t₂ : Cpu} {x₁ x₂ y₁ y₂ : List (Val × Instr)}
    (r₁ : Ssz.X86_64.Run e₁.link s₁ x₁ t₁) (r₂ : Ssz.X86_64.Run e₂.link s₂ x₂ t₂)
    (h : SameObs e₁ e₂ (observe s₁ (x₁.map Prod.snd)) (observe s₂ (x₂.map Prod.snd)))
    (k : SameObs e₁ e₂ (observe t₁ (y₁.map Prod.snd)) (observe t₂ (y₂.map Prod.snd))) :
    SameObs e₁ e₂ (observe s₁ ((x₁ ++ y₁).map Prod.snd)) (observe s₂ ((x₂ ++ y₂).map Prod.snd)) := by
  rw [List.map_append, observe_append, Run.final r₁, List.map_append, observe_append, Run.final r₂]
  exact h.append k

/-- The first 80 bytes of `level` are equal in two memories. -/
def LvE (a : Args) (M₁ M₂ : Mem) : Prop := ∀ i, i < 80 → M₁.read (addr (a.level + i)) = M₂.read (addr (a.level + i))

/-- The rest of two runs from `s₁`, `s₂` up to and with `ret`; the 80 `level` bytes of the two final states
agree (the pieces are built under the fact that the `level` bytes of the start states agree). -/
def Seg (a : Args) (e₁ e₂ : Env) (s₁ s₂ : Cpu) : Prop :=
  ∃ y₁ F₁ y₂ F₂, Ssz.X86_64.Run e₁.link s₁ y₁ F₁ ∧ closes 0 y₁ = true ∧
    Ssz.X86_64.Run e₂.link s₂ y₂ F₂ ∧ closes 0 y₂ = true ∧
    SameObs e₁ e₂ (observe s₁ (y₁.map Prod.snd)) (observe s₂ (y₂.map Prod.snd)) ∧ y₁.length = y₂.length ∧
    LvE a F₁.mem F₂.mem

theorem Seg.cons {a : Args} {e₁ e₂ : Env} {N₁ N₂ : Nat} {Al₁ Al₂ : Bool → Address → Prop} {C₁ C₂ : String → Prop}
    {s₁ s₂ t₁ t₂ : Cpu} {tr₁ tr₂ : List (Val × Instr)} {n₁ n₂ : Nat}
    (P₁ : Piece e₁ N₁ Al₁ C₁ s₁ t₁ tr₁ n₁) (P₂ : Piece e₂ N₂ Al₂ C₂ s₂ t₂ tr₂ n₂)
    (S : SameObs e₁ e₂ (observe s₁ (tr₁.map Prod.snd)) (observe s₂ (tr₂.map Prod.snd)))
    (hl : tr₁.length = tr₂.length) (K : Seg a e₁ e₂ t₁ t₂) : Seg a e₁ e₂ s₁ s₂ := by
  obtain ⟨y₁, F₁, y₂, F₂, R₁, C₁', R₂, C₂', Sy, Ly, Fv⟩ := K
  exact ⟨tr₁ ++ y₁, F₁, tr₂ ++ y₂, F₂, P₁.run.append R₁, by rw [P₁.closes 0 y₁]; exact C₁',
    P₂.run.append R₂, by rw [P₂.closes 0 y₂]; exact C₂', obs_app P₁.run P₂.run S Sy,
    by simp only [List.length_append, hl, Ly], Fv⟩

theorem Seg.consA {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {N₁ N₂ : Nat} {s₁ s₂ t₁ t₂ : Cpu}
    {tr₁ tr₂ : List (Val × Instr)} {n : Nat} {A₁ A₂ : List DataAccess}
    (P₁ : AP e₁ m₁ a N₁ s₁ t₁ tr₁ n A₁) (P₂ : AP e₂ m₂ a N₂ s₂ t₂ tr₂ n A₂) (hA : A₁ = A₂)
    (E : SameEnv e₁ e₂) (K : Seg a e₁ e₂ t₁ t₂) : Seg a e₁ e₂ s₁ s₂ :=
  Seg.cons P₁.1 P₂.1 (SameObs.of_access E (by rw [P₁.2.1, P₂.2.1, hA]) (by rw [P₁.2.2, P₂.2.2]))
    (by rw [P₁.1.len, P₂.1.len]) K

/-- `call_same` for a callee with `PubAtLv`: also the `lv a` bytes of the two final states. -/
theorem call_sameLv {Args : Type} {r : Routine} {argsOf : Args → List Nat} {b : Bytes → Args → Nat}
    {R W : Bytes → Args → Address → Prop} {entry : Bytes → Args → Prop} {Rd : Bytes → Args → Address → Prop}
    {lv : Args → Nat} {mc₁ mc₂ : Bytes} {a : Args}
    (P : PubAtLv r argsOf b R W entry Rd lv mc₁ a) (ent₂ : entry mc₂ a)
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
      t₁.length = t₂.length ∧ ∀ p, Within (lv a) 80 p → f₁.mem.read p = f₂.mem.read p := by
  have S := P ce₁ ce₂ mc₂ f₁ f₂ _ _ ent₂ adm₁ adm₂ sp ag ex₁ ex₂
  exact ⟨SameObs.call E sp hl₁ hl₂ cs₁ cs₂ ha hn S.1, S.1.2.2.2, S.2⟩

theorem within80 {c : Nat} (hf : c + 80 ≤ 2 ^ 64) (i : Nat) (hi : i < 80) : Within c 80 (addr (c + i)) :=
  within_addr c 80 i hi hf

/-! ## The post part and `ret` -/

theorem Setup.text_of_exit {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N) {W : Cpu}
    (kW : ∀ p, ¬stack e p → ¬writable m a p → W.mem.read p = m p) : TextLoaded e.link W.mem :=
  h.adm.loaded.text.frame (fun p hp => by
    have c : code e.link p := Or.inl hp
    have ns : ¬stack e p := fun st => (h.adm.stackApart p st).1 c
    exact (kW p ns (fun w => h.adm.dataApart p w c)).trans (h.adm.memory p).symm)

/-- The `ret` in both runs. -/
theorem seg_ret {a : Args} {e₁ e₂ : Env} {W₁ W₂ : Cpu} (E : SameEnv e₁ e₂)
    (k₁ : (X86.step retI W₁).mem = W₁.mem) (k₂ : (X86.step retI W₂).mem = W₂.mem) (lv : LvE a W₁.mem W₂.mem) (l₁ : W₁.ms = none) (l₂ : W₂.ms = none)
    (p₁ : W₁.rip = pcAt e₁.link 0xd6) (p₂ : W₂.rip = pcAt e₂.link 0xd6)
    (t₁ : TextLoaded e₁.link W₁.mem) (t₂ : TextLoaded e₂.link W₂.mem)
    (r₁ : W₁.regs.get .rsp = e₁.cpu.regs.get .rsp) (r₂ : W₂.regs.get .rsp = e₂.cpu.regs.get .rsp) :
    Seg a e₁ e₂ W₁ W₂ := by
  refine ⟨[(W₁.rip, retI)], _, [(W₂.rip, retI)], _, one_run pr member e₁.link 0xd6 retI l_ret W₁ p₁ l₁ t₁, rfl,
    one_run pr member e₂.link 0xd6 retI l_ret W₂ p₂ l₂ t₂, rfl, ?_, rfl, by rw [k₁, k₂]; exact lv⟩
  refine SameObs.of_access E ?_ ?_
  · simp only [List.map_cons, List.map_nil, observe, accessList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, retI, accessOf_ret]
    rw [r₁, r₂, E.rsp]
  · simp [Machine.calls, observe, callName, retI]

theorem Setup.ret_mem {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N) {W : Cpu}
    (l : W.ms = none) (rs : W.regs.get .rsp = e.cpu.regs.get .rsp)
    (sv : Saved e W.mem) : (X86.step retI W).mem = W.mem := by
  have ra : W.mem.readSize .q (W.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
    rw [rs, h.return_read sv]
  have := ret_step W l 1 (by rw [ra]; exact h.adm.returnCanonical)
  rw [show X86.step retI W = X86.step ⟨.ret, 1⟩ W from rfl, this]

/-- From two states at label 90: the post part and the `ret`. -/
theorem seg_exit {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {N₁ N₂ : Nat} (h₁ : Setup e₁ m₁ a N₁)
    (h₂ : Setup e₂ m₂ a N₂) (E : SameEnv e₁ e₂) {f₁ f₂ : Cpu} (x₁ : Exit e₁ f₁) (x₂ : Exit e₂ f₂)
    (lv : LvE a f₁.mem f₂.mem) : Seg a e₁ e₂ f₁ f₂ := by
  obtain ⟨tr₁, W₁, p₁, l₁, rip₁, d₁, rs₁, sv₁, ax₁, mm₁⟩ := h₁.post x₁
  obtain ⟨tr₂, W₂, p₂, l₂, rip₂, d₂, rs₂, sv₂, ax₂, mm₂⟩ := h₂.post x₂
  have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
  refine Seg.consA p₁ p₂ (by unfold postAcc; rw [sp]) E ?_
  exact seg_ret E (h₁.ret_mem l₁ rs₁ (by rw [mm₁]; exact x₁.saved)) (h₂.ret_mem l₂ rs₂ (by rw [mm₂]; exact x₂.saved)) (by rw [mm₁, mm₂]; exact lv) l₁ l₂ rip₁ rip₂ (by rw [mm₁]; exact x₁.text) (by rw [mm₂]; exact x₂.text) rs₁ rs₂

end Ssz.X86_64.ssz_progressive_root
