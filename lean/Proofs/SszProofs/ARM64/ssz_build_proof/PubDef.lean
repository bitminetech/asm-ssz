import SszProofs.ARM64.ssz_build_proof.Equal
import SszProofs.ARM64.MerkleRecPub
import SszProofs.ARM64.ssz_hash_tree_root.PubVals

/-!
Shared definitions of the two-run proof of `ssz_build_proof.publicTrace` (ARM64).

- `Pr e₁ e₂ m₁ m₂ a`: two admissible entries with the same placement, `sha` and SP whose
  memories agree on the readable bytes.
- `Vals`: the registers and words the local events depend on are the same in both runs.
- `Two e₁ e₂ t₁ u₁ t₂ u₂`: a segment of each run with `SameEv` events.
- `RestTwo e₁ e₂ u₁ u₂`: the rest of each run (a whole call) with `SameEv` events;
  `Two.rest` prepends a segment pair, `RestTwo.pair` closes the proof.
- The statement of each piece as a definition (`EarlyPair`, `StartPair`, `TopPair`,
  `LevelsPair`, `End70Pair`).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.Measure

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Two entries of the pair. -/
structure Pr (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) : Prop where
  he₁ : entry m₁ a
  he₂ : entry m₂ a
  A₁ : Adm e₁ m₁ a
  A₂ : Adm e₂ m₂ a
  b8₁ : e₁.base.toNat % 8 = 0
  b8₂ : e₂.base.toNat % 8 = 0
  base : e₁.base = e₂.base
  sha : e₁.sha = e₂.sha
  sp : e₁.state.sp = e₂.state.sp
  ag : ∀ p, readable m₁ a p → m₁ p = m₂ p

/-- A segment of each run with the same own events. -/
def Two (e₁ e₂ : Env) (t₁ u₁ t₂ u₂ : State) : Prop :=
  ∃ L₁ L₂, Seg e₁.base e₁.sha (ret e₁) t₁ u₁ L₁ ∧ Seg e₂.base e₂.sha (ret e₂) t₂ u₂ L₂ ∧
    SameEv e₁.sha L₁ L₂

/-- The rest of each run, a whole call, with the same own events. -/
def RestTwo (e₁ e₂ : Env) (u₁ u₂ : State) : Prop :=
  ∃ f₁ f₂ L₁ L₂, Walk e₁.base e₁.sha (ret e₁) u₁ f₁ L₁ ∧ Walk e₂.base e₂.sha (ret e₂) u₂ f₂ L₂ ∧
    SameEv e₁.sha L₁ L₂

section
variable {e₁ e₂ : Env}

theorem Two.nil (t₁ t₂ : State) : Two e₁ e₂ t₁ t₁ t₂ t₂ :=
  ⟨[], [], Seg.nil t₁, Seg.nil t₂, SameEv.refl _ []⟩

theorem Two.trans {t₁ u₁ v₁ t₂ u₂ v₂ : State} (h : Two e₁ e₂ t₁ u₁ t₂ u₂) (k : Two e₁ e₂ u₁ v₁ u₂ v₂) :
    Two e₁ e₂ t₁ v₁ t₂ v₂ := by
  obtain ⟨a₁, a₂, s₁, s₂, h1⟩ := h
  obtain ⟨b₁, b₂, r₁, r₂, h2⟩ := k
  exact ⟨a₁ ++ b₁, a₂ ++ b₂, s₁.trans r₁, s₂.trans r₂, SameEv.append h1 h2⟩

theorem Two.rest {t₁ u₁ t₂ u₂ : State} (h : Two e₁ e₂ t₁ u₁ t₂ u₂) (k : RestTwo e₁ e₂ u₁ u₂) :
    RestTwo e₁ e₂ t₁ t₂ := by
  obtain ⟨a₁, a₂, s₁, s₂, h1⟩ := h
  obtain ⟨f₁, f₂, b₁, b₂, w₁, w₂, h2⟩ := k
  exact ⟨f₁, f₂, a₁ ++ b₁, a₂ ++ b₂, s₁.walk w₁, s₂.walk w₂, SameEv.append h1 h2⟩

/-- Two segments with equal event lists. -/
theorem Two.of_eq {t₁ u₁ t₂ u₂ : State} {L : List Event} (s₁ : Seg e₁.base e₁.sha (ret e₁) t₁ u₁ L)
    (s₂ : Seg e₂.base e₂.sha (ret e₂) t₂ u₂ L) : Two e₁ e₂ t₁ u₁ t₂ u₂ :=
  ⟨L, L, s₁, s₂, SameEv.refl _ L⟩

theorem RestTwo.of_eq {t₁ t₂ f₁ f₂ : State} {L : List Event}
    (w₁ : Walk e₁.base e₁.sha (ret e₁) t₁ f₁ L) (w₂ : Walk e₂.base e₂.sha (ret e₂) t₂ f₂ L) :
    RestTwo e₁ e₂ t₁ t₂ :=
  ⟨f₁, f₂, L, L, w₁, w₂, SameEv.refl _ L⟩

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem descSame_two (he : entry m₁ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    Ssz.Proofs.Reference.Frame.DescSame (descriptorAt m₁ a.type) (descriptorAt m₂ a.type) :=
  Ssz.Proofs.Reference.Frame.descSame_of_agree he.1.1 (fun p hp => (ag p (Or.inl hp)).symm)

theorem nodeN_same (he : entry m₁ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) : nodeN m₂ a = nodeN m₁ a := by
  have hD := descSame_two he ag
  unfold nodeN; rw [Ssz.Proofs.Reference.Frame.nodeAddr_same hD, hD.root]

theorem rootNode_same (he : entry m₁ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    rootNode m₂ a.type = rootNode m₁ a.type := by
  have hD := descSame_two he ag
  unfold rootNode; rw [hD.root, hD.node]

theorem scratchSize_same (he : entry m₁ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    scratchSize m₂ a.scratch = scratchSize m₁ a.scratch := by
  have sf := scr_fit he
  unfold scratchSize
  exact Ssz.Proofs.Reference.Frame.u64At_same (Ssz.Proofs.Reference.Frame.sameBytes_of_agree
    (fun p hp => (ag p (Or.inr (Or.inr (Or.inr (Or.inl hp))))).symm) (by omega))

theorem branchSize_same (he : entry m₁ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    branchSize m₂ a.branch = branchSize m₁ a.branch := by
  have sf := br_fit he
  unfold branchSize
  exact Ssz.Proofs.Reference.Frame.u64At_same (Ssz.Proofs.Reference.Frame.sameBytes_of_agree
    (fun p hp => (ag p (Or.inr (Or.inr (Or.inr (Or.inr hp))))).symm) (by omega))

theorem index_same (he : entry m₁ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) : index m₂ a = index m₁ a := by
  have sf := gix_fit he
  unfold index gindexAt
  exact Ssz.Proofs.Reference.Frame.u64At_same (Ssz.Proofs.Reference.Frame.sameBytes_of_agree
    (fun p hp => (ag p (Or.inr (Or.inr (Or.inl hp)))).symm) (by omega))

theorem big_same (he : entry m₁ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    (scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) =
      (scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch) := by
  rw [scratchSize_same he ag, rootNode_same he ag]

end

/-- The registers and words the local events depend on are the same in both runs. -/
structure Vals (e₁ e₂ : Env) : Prop where
  rT : rT e₂.state = rT e₁.state
  rV : rV e₂.state = rV e₁.state
  rG : rG e₂.state = rG e₁.state
  rS : rS e₂.state = rS e₁.state
  rB : rB e₂.state = rB e₁.state
  S0 : S0 e₂.state = S0 e₁.state
  nOff : nOff e₂.state = nOff e₁.state
  fOff : fOff e₂.state = fOff e₁.state
  rootI : rootI e₂.state = rootI e₁.state
  nodeA : nodeA e₂.state = nodeA e₁.state
  szz : szz e₂.state = szz e₁.state
  needW : needW e₂.state = needW e₁.state
  szW : szW e₂.state = szW e₁.state
  gW : gW e₂.state = gW e₁.state
  base : e₂.base = e₁.base

theorem Pr.vals {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a) : Vals e₁ e₂ := by
  have hD := descSame_two pr.he₁ pr.ag
  refine ⟨by rw [reg0 pr.A₁, reg0 pr.A₂], by rw [reg1 pr.A₁, reg1 pr.A₂], by rw [reg2 pr.A₁, reg2 pr.A₂],
    by rw [reg3 pr.A₁, reg3 pr.A₂], by rw [reg4 pr.A₁, reg4 pr.A₂],
    by rw [S0_eq, S0_eq, pr.sp], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, pr.base.symm⟩
  · rw [nOff_val pr.he₁ pr.A₁, nOff_val pr.he₂ pr.A₂, hD.nodesOffset]
  · rw [fOff_val pr.he₁ pr.A₁, fOff_val pr.he₂ pr.A₂, hD.fieldsOffset]
  · rw [rootI_val pr.he₁ pr.A₁, rootI_val pr.he₂ pr.A₂, hD.root]
  · rw [nodeA_val pr.he₁ pr.A₁, nodeA_val pr.he₂ pr.A₂, nodeN_same pr.he₁ pr.ag]
  · rw [szz_val pr.he₁ pr.A₁, szz_val pr.he₂ pr.A₂, rootNode_same pr.he₁ pr.ag]
  · rw [needW_val pr.he₁ pr.A₁, needW_val pr.he₂ pr.A₂, rootNode_same pr.he₁ pr.ag]
  · rw [szW_val pr.he₁ pr.A₁, szW_val pr.he₂ pr.A₂, scratchSize_same pr.he₁ pr.ag]
  · rw [gW_val pr.he₁ pr.A₁, gW_val pr.he₂ pr.A₂, index_same pr.he₁ pr.ag]

theorem Vals.headTr_eq {e₁ e₂ : Env} (V : Vals e₁ e₂) : headTr e₂.base e₂.state = headTr e₁.base e₁.state := by
  unfold headTr; rw [V.base, V.S0, V.rT, V.rG]

theorem Vals.setTr_eq {e₁ e₂ : Env} (V : Vals e₁ e₂) : setTr e₂.base e₂.state = setTr e₁.base e₁.state := by
  unfold setTr cA hA; rw [V.base, V.S0, V.rT, V.rS]

theorem Vals.slotTr_eq {e₁ e₂ : Env} (V : Vals e₁ e₂) : slotTr e₂.base e₂.state = slotTr e₁.base e₁.state := by
  unfold slotTr; rw [V.base, V.S0, V.nodeA]

theorem Vals.workTr_eq {e₁ e₂ : Env} (V : Vals e₁ e₂) : workTr e₂.base e₂.state = workTr e₁.base e₁.state := by
  unfold workTr wA; rw [V.base, V.S0, V.rS]

/-- The same refusal label in both runs. -/
def RefAt2 (e₁ e₂ : Env) (c : Nat) (g₁ g₂ : State) : Prop :=
  (c = Status.PATH_INTO_MIXIN ∧ g₁.pc = e₁.base + BitVec.ofNat 64 4448 ∧ g₂.pc = e₂.base + BitVec.ofNat 64 4448) ∨
    (c = Status.PATH_INTO_PACKED ∧ g₁.pc = e₁.base + BitVec.ofNat 64 4456 ∧ g₂.pc = e₂.base + BitVec.ofNat 64 4456) ∨
    (c = Status.PATH_INTO_GAP ∧ g₁.pc = e₁.base + BitVec.ofNat 64 4464 ∧ g₂.pc = e₂.base + BitVec.ofNat 64 4464) ∨
    (c = Status.PATH_PAST_SPINE ∧ g₁.pc = e₁.base + BitVec.ofNat 64 4472 ∧ g₂.pc = e₂.base + BitVec.ofNat 64 4472) ∨
    (c = Status.PATH_INTO_GAP ∧ g₁.pc = e₁.base + BitVec.ofNat 64 4476 ∧ g₂.pc = e₂.base + BitVec.ofNat 64 4476 ∧
      g₁.readReg64 (.gpr 0#5) = BitVec.ofNat 64 c ∧ g₂.readReg64 (.gpr 0#5) = BitVec.ofNat 64 c)

/-- The end of a pass of both runs, in the case `r` of the reference (the reference of run 1):
all `D` turns taken and the nodes `acc ++ nodes`, at label 70 (4364); or a refusal label of
status `c`. -/
def OutPair (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) (P : Nat) (acc₁ acc₂ : List ByteArray) (g₁ g₂ : State) :
    Except Nat (List ByteArray) → Prop
  | .ok nodes =>
    (∃ lv w i s, Cr e₁ m₁ a P lv w i s (dN m₁ a) (acc₁ ++ nodes) g₁ ∧ g₁.pc = e₁.base + BitVec.ofNat 64 4364) ∧
    (∃ lv w i s, Cr e₂ m₂ a P lv w i s (dN m₂ a) (acc₂ ++ nodes) g₂ ∧ g₂.pc = e₂.base + BitVec.ofNat 64 4364)
  | .error c =>
    Ctx e₁.base e₁.sha (s0 e₁.state) F18 (Wall e₁ m₁ a) g₁ ∧ Ctx e₂.base e₂.sha (s0 e₂.state) F18 (Wall e₂ m₂ a) g₂ ∧
      RefAt2 e₁ e₂ c g₁ g₂

section defs
variable (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args)

/-- ENTER, the head, the checks: both runs end at one status label, or at SETUP_CTX. -/
def EarlyPair : Prop :=
  RestTwo e₁ e₂ e₁.state e₂.state ∨
  ∃ u₁ v₁ u₂ v₂, Two e₁ e₂ e₁.state v₁ e₂.state v₂ ∧ AtSetup e₁ m₁ a u₁ v₁ ∧ AtSetup e₂ m₂ a u₂ v₂

/-- The 80 bytes of the `Level` at `lv` are equal in both states. Every call that reads the
`Level` (`ssz_subtree_root`, `ssz_child_level`) needs it: the walk fields move at each call. -/
def LvAll (lv : Nat) (t₁ t₂ : State) : Prop :=
  ∀ k, k < 80 → t₁.mem.read8 (addr (lv + k)) = t₂.mem.read8 (addr (lv + k))

/-- The level loop of pass `P` from every level of at most `f` nesting levels (OPEN: the
two-run version of `levels`): both runs end in the same case of the reference. The `Level` bytes
are equal in both runs at the start (`LvAll`). -/
def LevelsPair (P f : Nat) : Prop :=
  ∀ {lv w i : Nat} {s : SlotRef} {used : Nat} {acc₁ acc₂ : List ByteArray} {t₁ t₂ : State},
    ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch →
    ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch → index m₁ a ≠ 0 →
    levelsOf (descriptorAt m₁ a.type) i ≤ f → Ssz.Proofs.Reference.Frame.SlotAgree m₁ m₂ a.type i s →
    At31 e₁ m₁ a P lv w i s used acc₁ t₁ → At31 e₂ m₂ a P lv w i s used acc₂ t₂ → LvAll lv t₁ t₂ →
    ∃ g₁ g₂, Two e₁ e₂ t₁ g₁ t₂ g₂ ∧
      OutPair e₁ e₂ m₁ m₂ a P acc₁ acc₂ g₁ g₂
        (Ssz.Reference.proofLevels (descriptorAt m₁ a.type) m₁ f (refL m₁ a i s) (index m₁ a) (dN m₁ a - used))

end defs

end Ssz.ARM64.ssz_build_proof
