import SszProofs.X86_64.ssz_get_generalized_index.Bounds

/-! `Ssz.X86_64.ssz_get_generalized_index.equal`: the x86-64 `ssz_get_generalized_index`
meets its contract `Ssz.Contract.GetGeneralizedIndex.spec` (ARCHITECTURE.md section 8).
The result is proved against the node walk `Ssz.Reference.gindexWalk` through
`GindexWalk.result_iff_walk` and `asmWalk_eq`. -/
namespace Ssz.X86_64.ssz_get_generalized_index
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.GetGeneralizedIndex
open Crypto.ARM64.Imported (DataAccess)

/-! ## Instruction bound -/

theorem posLen_le (D : Descriptor) (i s : Nat) : posLen D i s ≤ 40 := by
  unfold posLen depN kdN
  dsimp only
  split_ifs <;> omega

theorem tailLen0_le (kind depth : Nat) : tailLen0 kind depth ≤ 27 := by
  unfold tailLen0 lsN
  split_ifs <;> omega

theorem tailLen_le (n : TypeNode) (st : GState) (leaf : Nat) : tailLen n st leaf ≤ 330 := by
  have h1 := spineLen_le st.index st.over leaf
  have h2 := tailLen0_le n.kind (treeDepth n.chunks)
  unfold tailLen
  split_ifs <;> omega

theorem actLen_le (kind chunks stp : Nat) : actLen kind chunks stp ≤ 7 := by
  unfold actLen
  split_ifs <;> omega

theorem turnLen_le (D : Descriptor) (st : GState) (s : Nat) (l : Bool) : turnLen D st s l ≤ 400 := by
  have hp := posLen_le D st.node s
  have ha := actLen_le (nodeRec D st.node).kind (nodeRec D st.node).chunks s
  unfold turnLen lkN
  split_ifs <;> first | omega | (split <;> first | omega | (rename_i leaf _ _ _; have := tailLen_le (nodeRec D st.node) st leaf; omega))

theorem walkLen_le (D : Descriptor) : ∀ (st : GState) (rest : List Nat), walkLen D st rest ≤ 2 + 400 * rest.length
  | _, [] => by simp [walkLen]
  | st, s :: rest => by
    simp only [walkLen, List.length_cons]
    have ht := turnLen_le D st s rest.isEmpty
    generalize asmStep D st s rest.isEmpty = o
    cases o with
    | next st' => have := walkLen_le D st' rest; simp only; rw [Nat.mul_succ]; omega
    | stop _ => show turnLen D st s rest.isEmpty + 0 ≤ _; generalize turnLen D st s rest.isEmpty = t at ht ⊢; exact Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.add_zero t)) ht) (by rw [Nat.mul_succ]; exact Nat.le_add_left_of_le (Nat.le_add_left _ _))
    | fail _ => show turnLen D st s rest.isEmpty + 0 ≤ _; generalize turnLen D st s rest.isEmpty = t at ht ⊢; exact Nat.le_trans (Nat.le_trans (Nat.le_of_eq (Nat.add_zero t)) ht) (by rw [Nat.mul_succ]; exact Nat.le_add_left_of_le (Nat.le_add_left _ _))

theorem exitLen_le (r : Except Nat GState) : exitLen r ≤ 6 := by
  unfold exitLen; split <;> (try split_ifs) <;> omega

/-- The instruction bound: 38 instructions outside the loop, at most 400 per step. -/
def stepBound (m : Bytes) (a : Args) : Nat := 40 + 400 * pathCount m a.path

theorem allLen_le (m : Bytes) (a : Args) : allLen m a ≤ stepBound m a := by
  have hw := walkLen_le (dOf m a) (st0 (dOf m a)) (stepsOf m a)
  have he := exitLen_le (runOf m a)
  have hl : (stepsOf m a).length = pathCount m a.path := by simp [stepsOf, cnt]
  rw [hl] at hw
  unfold allLen stepBound
  omega

/-! ## Accesses in the footprint -/

/-- Every byte of every access is a stack byte or by direction a writable or a
readable byte. -/
def Safe (e : Env) (m : Bytes) (a : Args) (A : List DataAccess) : Prop :=
  ∀ acc ∈ A, ∀ j < acc.bytes, stack e (acc.address + BitVec.ofNat 64 j) ∨
    (if acc.write then writable m a (acc.address + BitVec.ofNat 64 j) else readable m a (acc.address + BitVec.ofNat 64 j))

theorem Safe.append {e : Env} {m : Bytes} {a : Args} {A A' : List DataAccess} (h : Safe e m a A) (h' : Safe e m a A') :
    Safe e m a (A ++ A') := by
  intro acc hacc
  rcases List.mem_append.mp hacc with x | x
  · exact h acc x
  · exact h' acc x

theorem Safe.nil (e : Env) (m : Bytes) (a : Args) : Safe e m a [] := by intro acc h; simp at h

theorem Safe.cons {e : Env} {m : Bytes} {a : Args} {x : DataAccess} {A : List DataAccess} (h : Safe e m a [x])
    (h' : Safe e m a A) : Safe e m a (x :: A) := h.append h'

theorem nv_add (x j : Nat) : nv x + BitVec.ofNat 64 j = nv (x + j) := (BitVec.ofNat_add x j).symm

theorem safe_rd {e : Env} {m : Bytes} {a : Args} (x : Nat)
    (hx : ∀ j < 8, stack e (nv (x + j)) ∨ readable m a (nv (x + j))) : Safe e m a [rd x] := by
  intro acc hacc j hj
  simp only [List.mem_singleton] at hacc
  subst hacc
  simp only [rd, Bool.false_eq_true, if_false] at hj ⊢
  rw [nv_add]; exact hx j hj

theorem safe_wr {e : Env} {m : Bytes} {a : Args} (x : Nat)
    (hx : ∀ j < 8, stack e (nv (x + j)) ∨ writable m a (nv (x + j))) : Safe e m a [wr x] := by
  intro acc hacc j hj
  simp only [List.mem_singleton] at hacc
  subst hacc
  simp only [wr, if_true] at hj ⊢
  rw [nv_add]; exact hx j hj

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem stack_byte (x j : Nat) (lo : (e.cpu.regs.get .rsp).toNat - 88 ≤ x) (hi : x + j < (e.cpu.regs.get .rsp).toNat + 8) :
    stack e (nv (x + j)) := by
  have := h.room
  rw [h.stack_iff, nv_toNat (by omega)]; omega

theorem safe_stackx (w : Bool) (x : Nat) (lo : (e.cpu.regs.get .rsp).toNat - 88 ≤ x) (hi : x ≤ (e.cpu.regs.get .rsp).toNat) :
    Safe e m a [⟨w, nv x, 8⟩] := by
  intro acc hacc j hj
  simp only [List.mem_singleton] at hacc
  subst hacc
  simp only at hj ⊢
  left; rw [nv_add]; exact h.stack_byte x j lo (by omega)

theorem safe_stack (w : Bool) (off : Nat) (ho : off ≤ 88) : Safe e m a [⟨w, nv (sp e + off), 8⟩] := by
  have := h.room
  exact h.safe_stackx w _ (by show _ ≤ (e.cpu.regs.get .rsp).toNat - 88 + off; omega)
    (by show (e.cpu.regs.get .rsp).toNat - 88 + off ≤ _; omega)

theorem safe_desc (x : Nat) (lo : a.type ≤ x) (hi : x + 8 ≤ a.type + (dOf m a).size) : Safe e m a [rd x] :=
  safe_rd x (fun j hj => Or.inr (h.desc_readable _ (by omega) (by omega)))

theorem safe_path (x : Nat) (lo : a.path ≤ x) (hi : x + 8 ≤ a.path + 24) : Safe e m a [rd x] :=
  safe_rd x (fun j hj => Or.inr (h.path_readable _ (by omega) (by omega)))

theorem safe_step (k : Nat) (hk : k < cnt m a) : Safe e m a [rd (stepsBase m a + 8 * k)] :=
  safe_rd _ (fun j hj => Or.inr (h.step_readable k hk j hj))

theorem safe_node (i : Nat) (hi : i < (dOf m a).nodesCount) (off : Nat) (ho : off + 8 ≤ 72) :
    Safe e m a [rd ((dOf m a).nodeAddr i + off)] := by
  rw [nodeAddr_eq]
  exact h.safe_desc _ (h.node_in i hi off ho).1 (h.node_in i hi off ho).2

theorem safe_node0 (i : Nat) (hi : i < (dOf m a).nodesCount) : Safe e m a [rd ((dOf m a).nodeAddr i)] := by
  have := h.safe_node i hi 0 (by omega)
  rwa [Nat.add_zero] at this

theorem safe_field (k : Nat) (hk : k < (dOf m a).fieldsCount) : Safe e m a [rd ((dOf m a).fieldAddr k)] := by
  rw [fieldAddr_eq]
  exact h.safe_desc _ (h.field_in k hk).1 (h.field_in k hk).2

theorem safe_gindex : Safe e m a [wr a.gindex] := by
  have g := h.gbuf.2
  unfold Fits at g
  refine safe_wr _ (fun j hj => Or.inr ?_)
  show Within a.gindex 8 _
  unfold Within
  rw [nv_toNat (by omega)]; omega

theorem safe_field24 (k : Nat) (hk : k < (dOf m a).fieldsCount) : Safe e m a [rd ((dOf m a).fieldAddr k + 24)] := by
  rw [fieldAddr_eq]
  exact h.safe_desc _ (h.fieldOff_in k hk 24 (by omega)).1 (h.fieldOff_in k hk 24 (by omega)).2

theorem safe_tail0 (kind depth : Nat) : Safe e m a (tailAcc0 (sp e) kind depth) := by
  unfold tailAcc0
  refine Safe.append (Safe.append ?_ (h.safe_stack false 8 (by omega))) ?_ <;> split_ifs
  · exact Safe.cons (h.safe_stack false 16 (by omega)) (h.safe_stack true 16 (by omega))
  · exact Safe.nil _ _ _
  · exact Safe.nil _ _ _
  · exact Safe.cons (h.safe_stack false 16 (by omega)) (h.safe_stack true 16 (by omega))

theorem safe_spine (idx : Nat) (o : Bool) (leaf : Nat) : Safe e m a (spineAcc (sp e) idx o leaf) := by
  unfold spineAcc
  refine Safe.append (h.safe_stack false 16 (by omega)) ?_
  by_cases ho : o = true
  · rw [if_pos ho]; exact Safe.nil _ _ _
  · rw [if_neg ho]
    by_cases hb : Nat.log2 idx + 1 + spineAdded leaf ≤ 64
    · rw [if_pos hb]
      exact Safe.cons (h.safe_stack true 24 (by omega)) (h.safe_stack false 24 (by omega))
    · rw [if_neg hb]
      exact h.safe_stack true 16 (by omega)

theorem safe_tail (i : Nat) (hi : i < (dOf m a).nodesCount) (st : GState) (leaf : Nat) :
    Safe e m a (tailAcc (sp e) ((dOf m a).nodeAddr i) (nodeRec (dOf m a) i) st leaf) := by
  unfold tailAcc
  refine Safe.append (h.safe_node i hi 56 (by omega)) ?_
  by_cases hsp : (nodeRec (dOf m a) i).chunks = chunksSpine
  · rw [if_pos hsp]; exact h.safe_spine _ _ _
  · rw [if_neg hsp]; exact h.safe_tail0 _ _

theorem safe_pos (i step : Nat) (hi : i < (dOf m a).nodesCount) (hb : ¬(nodeRec (dOf m a) i).kind ≤ kindBoolean) :
    Safe e m a (posAcc (sp e) (dOf m a) i step) := by
  obtain ⟨k1, k9, hvl, hct⟩ := node_facts (dOf m a) (allValid h.dvalid) i hi
  unfold posAcc
  dsimp only
  refine Safe.append (Safe.cons (h.safe_node i hi 56 (by omega)) (Safe.cons (h.safe_stack true 8 (by omega))
    (h.safe_node i hi 8 (by omega)))) ?_
  by_cases hc : (nodeRec (dOf m a) i).kind = kindContainer
  · rw [if_pos hc]
    by_cases hl : (nodeRec (dOf m a) i).length ≤ step
    · rw [if_pos hl]; exact Safe.nil _ _ _
    · rw [if_neg hl]
      have := (hct hc).1
      refine Safe.append (Safe.cons (h.safe_node i hi 16 (by omega)) (Safe.cons (h.safe_field _ (by omega))
        (h.safe_node i hi 56 (by omega)))) ?_
      by_cases hsp : (nodeRec (dOf m a) i).chunks = chunksSpine
      · rw [if_pos hsp]; exact h.safe_field24 _ (by omega)
      · rw [if_neg hsp]; exact Safe.nil _ _ _
  · rw [if_neg hc]
    refine Safe.append (h.safe_node i hi 56 (by omega)) ?_
    by_cases hl : (nodeRec (dOf m a) i).chunks ≠ chunksSpine ∧ (nodeRec (dOf m a) i).length ≤ step
    · rw [if_pos hl]; exact Safe.nil _ _ _
    · rw [if_neg hl]
      by_cases hpk : isPacked (nodeRec (dOf m a) i).kind
      · rw [if_pos hpk]; exact Safe.nil _ _ _
      · rw [if_neg hpk]
        have he : (nodeRec (dOf m a) i).element < (dOf m a).nodesCount := by
          apply hvl
          simp only [isPacked, kindBoolean, kindContainer, kindVector, kindList] at *
          omega
        refine Safe.append (Safe.cons (h.safe_node i hi 16 (by omega)) (h.safe_node0 _ he)) ?_
        by_cases hek : (nodeRec (dOf m a) (nodeRec (dOf m a) i).element).kind ≤ kindBoolean
        · rw [if_pos hek]; exact h.safe_node _ he 24 (by omega)
        · rw [if_neg hek]; exact Safe.nil _ _ _

theorem safe_act (i : Nat) (hi : i < (dOf m a).nodesCount) (kind step : Nat) :
    Safe e m a (actAcc ((dOf m a).nodeAddr i) kind step) := by
  unfold actAcc
  by_cases hc : step = stepActiveFields ∧ kind = kindContainer
  · rw [if_pos hc]; exact h.safe_node i hi 56 (by omega)
  · rw [if_neg hc]; exact Safe.nil _ _ _

theorem safe_turn {k : Nat} {st : GState} (hw : WalkOk (dOf m a) st) (hk : k < cnt m a) (s : Nat) (l : Bool) :
    Safe e m a (turnAcc (sp e) (stepsBase m a + 8 * k) (dOf m a) st s l) := by
  have sS := h.safe_step k hk
  have sN := h.safe_node0 st.node hw.1
  unfold turnAcc
  by_cases hp : st.packed = true
  · rw [if_pos hp]; exact sS
  rw [if_neg hp]
  by_cases hb : (nodeRec (dOf m a) st.node).kind ≤ kindBoolean
  · rw [if_pos hb]; exact Safe.cons sS sN
  rw [if_neg hb]
  by_cases hs : s = stepLength
  · rw [if_pos hs]
    refine Safe.append (Safe.cons sS sN) ?_
    by_cases hli : isListKind (nodeRec (dOf m a) st.node).kind ∧ l = true
    · rw [if_pos hli]
      exact Safe.cons (h.safe_stack false 16 (by omega)) (h.safe_stack true 16 (by omega))
    · rw [if_neg hli]; exact Safe.nil _ _ _
  rw [if_neg hs]
  by_cases ha : s = stepActiveFields
  · rw [if_pos ha]
    refine Safe.append (Safe.append (Safe.cons sS sN) (h.safe_act st.node hw.1 _ _)) ?_
    by_cases hli : ((nodeRec (dOf m a) st.node).kind = kindContainer ∧ (nodeRec (dOf m a) st.node).chunks = chunksSpine) ∧
        l = true
    · rw [if_pos hli]
      exact Safe.cons (h.safe_stack false 16 (by omega)) (h.safe_stack true 16 (by omega))
    · rw [if_neg hli]; exact Safe.nil _ _ _
  rw [if_neg ha]
  refine Safe.append (Safe.cons sS sN) (Safe.append (h.safe_pos st.node s hw.1 hb) ?_)
  split
  · exact Safe.nil _ _ _
  · exact h.safe_tail st.node hw.1 _ _

theorem safe_walk : ∀ (rest : List Nat) (k : Nat) (st : GState), WalkOk (dOf m a) st →
    k + rest.length ≤ cnt m a → (∀ s ∈ rest, s < 2 ^ 64) →
    Safe e m a (walkAcc (sp e) (stepsBase m a) (dOf m a) k st rest)
  | [], _, _, _, _, _ => by simp only [walkAcc]; exact Safe.nil _ _ _
  | s :: rest, k, st, hw, hk, hs => by
    simp only [walkAcc]
    simp only [List.length_cons] at hk
    refine Safe.append (h.safe_turn hw (by omega) s rest.isEmpty) ?_
    generalize ho : asmStep (dOf m a) st s rest.isEmpty = o
    cases o with
    | next st' =>
      exact safe_walk rest (k + 1) st'
        (step_ok _ (allValid h.dvalid) st st' s (hs s (by simp)) _ hw ho) (by omega)
        (fun x hx => hs x (by simp [hx]))
    | stop _ => exact Safe.nil _ _ _
    | fail _ => exact Safe.nil _ _ _

theorem safe_ret : Safe e m a [⟨false, e.cpu.regs.get .rsp, 8⟩] := by
  have := h.room
  have hr : e.cpu.regs.get .rsp = nv (e.cpu.regs.get .rsp).toNat := by
    apply BitVec.eq_of_toNat_eq; rw [nv_toNat (e.cpu.regs.get .rsp).isLt]
  rw [hr]
  exact h.safe_stackx false _ (by omega) (by omega)

theorem safe_all : Safe e m a (allAcc e m a) := by
  have room := h.room
  have lay := h.layout
  have hh := h.header
  unfold descFixed nodeStride fieldStride at lay
  unfold PathHeader at hh
  have hw : WalkOk (dOf m a) (st0 (dOf m a)) := ⟨h.dvalid.2.2.2.2.2.2.2.1, show (1 : Nat) < 2 ^ 64 by decide, fun _ => le_refl 1⟩
  unfold allAcc
  refine Safe.append (Safe.append (Safe.append (Safe.append (Safe.append ?_ ?_) ?_) ?_) ?_) h.safe_ret
  · unfold enterAcc
    refine Safe.cons (h.safe_stackx true _ (by omega) (by omega)) (Safe.cons (h.safe_stackx true _ (by omega) (by omega))
      (Safe.cons (h.safe_stackx true _ (by omega) (by omega)) (Safe.cons (h.safe_stackx true _ (by omega) (by omega))
      (Safe.cons (h.safe_stackx true _ (by omega) (by omega)) (h.safe_stackx true _ (by omega) (by omega))))))
  · unfold initAcc
    exact Safe.cons (h.safe_stack true 0 (by omega)) (Safe.cons (h.safe_desc _ (by omega) (by omega))
      (Safe.cons (h.safe_desc _ (by omega) (by omega)) (Safe.cons (h.safe_desc _ (by omega) (by omega))
      (Safe.cons (h.safe_path _ (by omega) (by omega)) (Safe.cons (h.safe_path _ (by omega) (by omega))
      (h.safe_stack true 16 (by omega)))))))
  · exact h.safe_walk _ 0 _ hw (by simp [stepsOf, cnt]) (fun s hs => by
      simp only [stepsOf, List.mem_map] at hs
      obtain ⟨i, -, rfl⟩ := hs
      exact u64_lt _ _)
  · unfold exitAcc
    split
    · exact Safe.nil _ _ _
    · refine Safe.append (h.safe_stack false 16 (by omega)) ?_
      split_ifs
      · exact Safe.nil _ _ _
      · exact Safe.cons (h.safe_stack false 0 (by omega)) h.safe_gindex
  · unfold leaveAcc
    exact Safe.cons (h.safe_stack false 40 (by omega)) (Safe.cons (h.safe_stack false 48 (by omega))
      (Safe.cons (h.safe_stack false 56 (by omega)) (Safe.cons (h.safe_stack false 64 (by omega))
      (Safe.cons (h.safe_stack false 72 (by omega)) (h.safe_stack false 80 (by omega))))))

attribute [local irreducible] asmRun in
theorem result_of {f : Cpu} (ax : (f.regs.get .rax).toNat = status (runOf m a))
    (res : ∀ st, runOf m a = .ok st → st.over = false → u64At f.mem.read a.gindex = st.index) :
    spec.result m a (f.regs.get .rax).toNat f.mem.read := by
  rw [Ssz.Proofs.Reference.GindexWalk.result_iff_walk m a h.dvalid, pathSteps_eq,
    ← asmWalk_eq (dOf m a) (fun i => u64_lt _ _)]
  have hw : asmWalk (dOf m a) (stepsOf m a) = (match runOf m a with
      | .error c => .error c
      | .ok st => if st.over then .error Status.GINDEX_TOO_LARGE else .ok st.index) := rfl
  rw [hw, ax]
  cases hr : runOf m a with
  | error c => rfl
  | ok st =>
    cases ho : st.over
    · simp only [ho, status, Bool.false_eq_true, if_false]
      exact ⟨rfl, res st hr ho⟩
    · simp only [ho, status, if_true]; rfl

end Setup

/-- A run without `call` instructions names no callee. -/
theorem calls_nil (link : Link) (cpu : Cpu) {trace : List (Val × Instr)} (nc : ∀ x ∈ trace, isCall x.2 = false) :
    Machine.calls link (observe cpu (trace.map Prod.snd)) = [] := by
  apply calls_none
  intro x hx
  have hm : x.2 ∈ trace.map Prod.snd := by
    rw [← observe_instr (trace.map Prod.snd) cpu]; exact List.mem_map_of_mem hx
  obtain ⟨y, hy, hxy⟩ := List.mem_map.mp hm
  rw [← hxy]; exact nc y hy

theorem setup_of {e : Env} {m : Bytes} {a : Args} (entry : spec.entry m a) (adm : machine.admissible e m a) :
    Setup e m a := ⟨entry, adm.1, adm.2⟩

/-- `ssz_get_generalized_index` on x86-64 meets its contract: from every admissible
entry that meets the entry conditions, the call finishes, every finished run meets
the guarantees of section 8, and the call returns under the System V ABI. -/
theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a entry adm
  have h := setup_of entry adm
  obtain ⟨trace, f, run, cl, acc, len, dep, nc, ax, un, res, ret⟩ := whole h
  refine ⟨⟨f, _, trace, run, cl, rfl⟩, fun f' r ex => ?_⟩
  obtain ⟨tr', run', cl', rfl⟩ := ex
  obtain ⟨rfl, rfl⟩ := finished_unique run cl run' cl'
  have sf := h.safe_all
  refine ⟨⟨h.result_of ax res, ?_, ?_, fun p nw ns => un p ns nw, fun _ p hp => absurd hp id, ?_, ?_, ?_⟩, ret⟩
  · intro p hp
    obtain ⟨⟨x, hx, hw, j, hj, rfl⟩, ns, -⟩ := mem_dataBytes hp
    rw [acc] at hx
    rcases sf x hx j hj with s | ok
    · exact absurd s ns
    · rw [hw] at ok; exact ok
  · intro p hp
    obtain ⟨⟨x, hx, hw, j, hj, rfl⟩, ns, -⟩ := mem_dataBytes hp
    rw [acc] at hx
    rcases sf x hx j hj with s | ok
    · exact absurd s ns
    · rw [hw] at ok; exact Or.inl ok
  · intro c hc
    have hn := calls_nil e.link e.cpu nc
    have hc' : c ∈ Machine.calls e.link (observe e.cpu (trace.map Prod.snd)) := hc
    rw [hn] at hc'; cases hc'
  · exact stackUse_le e _ 96 dep
  · show trace.length ≤ _
    rw [len]; exact allLen_le m a

end Ssz.X86_64.ssz_get_generalized_index
