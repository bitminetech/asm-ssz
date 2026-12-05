import SszProofs.RISCV64.ssz_hash_tree_root.PubNDef
import SszProofs.RISCV64.ssz_subtree_root.PubMain

/-! Copy of ssz_subtree_root/PubLeafF.lean, PubTwo.lean, PubLeafT.lean. Generated copy of the named file with the narrow sets: same proofs, suffixed names. -/

namespace Ssz.RISCV64.MerkleRec
open Ssz.Layout Ssz.Reference Ssz.Contract.L0 Ssz.Proofs.Reference.Frame
open Ssz.Contract.LevelLeaf

theorem leaf_slotAgreeNNw {m m' : Ssz.RISCV64.Machine.Bytes} {a : Args} (he : entry m a) (ha : AgreeOn (RdLn m a) m m') :
    SlotAgree m m' a.desc a.node a.slot :=
  ⟨he.1.1, he.2.1.1, ha.mono fun p hp => Or.inl hp, ha.mono fun p hp => Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))⟩

theorem leaf_args_frameNNw {m m' : Ssz.RISCV64.Machine.Bytes} {a : Args} (he : entry m a) (ha : AgreeOn (RdLn m a) m m') :
    DescSame (D m a) (D m' a) ∧ L m' a = L m a ∧ idx m' a = idx m a := by
  have hS := (leaf_slotAgreeNNw he ha).same
  obtain ⟨_, _, _, hlf, _, hif, _⟩ := he
  refine ⟨hS, levelAt_same ?_, u64At_same ?_⟩
  · exact sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inr (Or.inr (Or.inl hp)))) (by have := hlf; unfold Fits levelSize at this; omega)
  · exact sameBytes_of_agree (ha.mono fun p hp => Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hp))))) hif

/-- A leaf result stated at `m'` gives the references computed at `m`. -/
theorem leaf_result_frameNNw {m m' m'' : Ssz.RISCV64.Machine.Bytes} {a : Args} {st : Nat} (he : entry m a) (ha : AgreeOn (RdLn m a) m m')
    (hr : result m' a st m'') :
    let L₀ := L m a
    let walk := if L₀.mode = modePacked then (L₀.walkI, L₀.walkV) else (childLevel (D m a) m L₀ (idx m a)).2
    st = Status.OK ∧ rootAt m'' a.out = leafRoot (D m a) m (valueFuel (D m a)) L₀ (idx m a) ∧
      HoldsU64 m'' (a.level + 64) walk.1 ∧ HoldsU64 m'' (a.level + 72) walk.2 ∧
      (L₀.mode ≠ modePacked → workSize m'' a.work = workSize m' a.work) := by
  have hA := leaf_slotAgreeNNw he ha
  obtain ⟨hS, hl, hi⟩ := leaf_args_frameNNw he ha
  have hL := he.2.1
  have hk := he.2.2.2.2.2.2.1
  have e1 : leafRoot (D m' a) m' (valueFuel (D m a)) (L m a) (idx m a) =
      leafRoot (D m a) m (valueFuel (D m a)) (L m a) (idx m a) :=
    leafRoot_frame hA hL _ (Nat.le_of_succ_le (valueFuel_ge _)) _ hk
  have e2 : (L m a).mode ≠ modePacked →
      (childLevel (D m' a) m' (L m a) (idx m a)).2 = (childLevel (D m a) m (L m a) (idx m a)).2 := fun hm =>
    congrArg Prod.snd (childLevel_frame hA hL hm hk)
  unfold result at hr
  simp only at hr ⊢
  rw [hl, hi, valueFuel_same hS, e1] at hr
  obtain ⟨r1, r2, r3, r4, r5⟩ := hr
  refine ⟨r1, r2, ?_⟩
  by_cases hm : (L m a).mode = modePacked
  · simp only [hm, if_true] at r3 r4 ⊢; exact ⟨r3, r4, fun h => absurd rfl h⟩
  · simp only [hm, if_false] at r3 r4 ⊢; rw [e2 hm] at r3 r4; exact ⟨r3, r4, fun _ => r5 hm⟩


end Ssz.RISCV64.MerkleRec



namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.RISCV64 (routineBase Event runCall)
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.Mem (writes)
open Ssz.Proofs.Reference.Frame (AgreeOn sameBytes_of_agree levelAt_same u64At_same ctx_fields_frame48)
open Ssz.Proofs.Reference.CallSite.SubtreeCall (leafArgs hashArgs)

local notation "ofN" => BitVec.ofNat 64

/-- A segment of each run with the same accesses, steps and calls. -/
def TwoNw (e₁ e₂ : Env) (u₁ v₁ u₂ v₂ : CPU) : Prop :=
  ∃ A n cs, Seg e₁.base e₁.cpu.mem u₁ 0 v₁ 0 A n cs ∧ Seg e₂.base e₂.cpu.mem u₂ 0 v₂ 0 A n cs

section
variable {e₁ e₂ : Env}

theorem TwoNw.trans {u₁ v₁ w₁ u₂ v₂ w₂ : CPU} (h : TwoNw e₁ e₂ u₁ v₁ u₂ v₂) (h' : TwoNw e₁ e₂ v₁ w₁ v₂ w₂) :
    TwoNw e₁ e₂ u₁ w₁ u₂ w₂ := by
  obtain ⟨A, n, cs, g₁, g₂⟩ := h
  obtain ⟨A', n', cs', g₁', g₂'⟩ := h'
  exact ⟨_, _, _, g₁.trans g₁', g₂.trans g₂'⟩

theorem TwoNw.of {u₁ v₁ u₂ v₂ : CPU} {A A' : List Access} {n : Nat} {cs cs' : List String}
    (g₁ : Seg e₁.base e₁.cpu.mem u₁ 0 v₁ 0 A n cs) (g₂ : Seg e₂.base e₂.cpu.mem u₂ 0 v₂ 0 A' n cs')
    (hA : A' = A) (hc : cs' = cs) : TwoNw e₁ e₂ u₁ v₁ u₂ v₂ :=
  ⟨A, n, cs, g₁, by rw [← hA, ← hc]; exact g₂⟩

theorem TwoNw.refl {u₁ u₂ : CPU} (h₁ : Ssz.RISCV64.Bytes.Auth e₁.cpu.mem u₁.mem)
    (h₂ : Ssz.RISCV64.Bytes.Auth e₂.cpu.mem u₂.mem) : TwoNw e₁ e₂ u₁ u₁ u₂ u₂ :=
  ⟨[], 0, [], Seg.refl 0 h₁, Seg.refl 0 h₂⟩

/-- TwoNw call segments whose callee traces have the same accesses, calls and length. -/
theorem TwoNw.call {s₁ out₁ s₂ out₂ : CPU} {tr₁ tr₂ : List Event} {r : Ssz.RISCV64.Routine}
    (hB : e₁.base = e₂.base) (hpc : s₁.pc = s₂.pc)
    (g₁ : Seg e₁.base e₁.cpu.mem s₁ 0 out₁ 0 ([.fetch s₁.pc 4] ++ Machine.accesses tr₁) (1 + tr₁.length)
      (Machine.calleeName e₁.base (routineBase e₁.base r) :: Machine.calls e₁.base tr₁))
    (g₂ : Seg e₂.base e₂.cpu.mem s₂ 0 out₂ 0 ([.fetch s₂.pc 4] ++ Machine.accesses tr₂) (1 + tr₂.length)
      (Machine.calleeName e₂.base (routineBase e₂.base r) :: Machine.calls e₂.base tr₂))
    (T : SameT e₁.base tr₁ tr₂) : TwoNw e₁ e₂ s₁ out₁ s₂ out₂ := by
  obtain ⟨Ta, Tc, Tl⟩ := T
  refine ⟨_, _, _, g₁, g₂.cast ?_ ?_ ?_⟩
  · show [Access.fetch s₂.pc 4] ++ Machine.accesses tr₂ = [Access.fetch s₁.pc 4] ++ Machine.accesses tr₁
    rw [hpc, Ta]
  · rw [Tl]
  · rw [← hB, Tc]

end

/-- The two entries. -/
structure PCNw (b : Nat) (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) : Prop where
  ent₁ : entry m₁ a
  ent₂ : entry m₂ a
  adm₁ : Adm b e₁ m₁ a
  adm₂ : Adm b e₂ m₂ a
  hb : 128 + 576 ≤ b
  hB : e₁.base = e₂.base
  hSP : e₁.cpu.reg 2 = e₂.cpu.reg 2
  ag : ∀ p, RdSn m₁ a p → m₁ p = m₂ p

namespace PCNw
variable {b : Nat} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (P : PCNw b e₁ e₂ m₁ m₂ a)
include P

theorem sp1_eqNw : sp1 e₂ = sp1 e₁ := by unfold sp1; rw [P.hSP]

theorem L_eqNw : L m₂ a = L m₁ a := by
  have lF := (facts P.ent₁ P.adm₁).lF
  exact levelAt_same (sameBytes_of_agree (fun p hp => (P.ag p (Or.inr (Or.inr (Or.inr (Or.inl hp))))).symm)
    (by omega))

theorem range_eqNw (o : Nat) (ho : o + 8 ≤ 16) : u64At m₂ (a.range + o) = u64At m₁ (a.range + o) := by
  have rF := (facts P.ent₁ P.adm₁).rF
  apply u64At_same
  intro i hi
  exact (P.ag _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by simp [addr]; rw [Nat.mod_eq_of_lt (by omega)]; omega,
    by simp [addr]; rw [Nat.mod_eq_of_lt (by omega)]; omega⟩)))))).symm

theorem lo_eqNw : lo m₂ a = lo m₁ a := by
  have := P.range_eqNw 0 (by omega)
  simpa [Ssz.Contract.SubtreeRoot.lo, rangeLo] using this

theorem depth_eqNw : depth m₂ a = depth m₁ a := by
  have := P.range_eqNw 8 (by omega)
  simpa [Ssz.Contract.SubtreeRoot.depth, rangeDepth] using this

theorem dp_eqNw : dp m₂ a = dp m₁ a := P.depth_eqNw

theorem cnt_eqNw : cnt m₂ a = cnt m₁ a := by unfold cnt; rw [P.L_eqNw]

theorem mm_eqNw : mm m₂ a = mm m₁ a := by unfold mm; rw [P.cnt_eqNw, P.lo_eqNw, P.dp_eqNw]

theorem hN_eqNw : hN m₂ a = hN m₁ a := by unfold hN; rw [P.dp_eqNw]

theorem lw_eqNw : lw m₂ a = lw m₁ a := by unfold lw; rw [P.dp_eqNw]

theorem ctx_sameNw : SameBytes m₂ m₁ a.ctx 48 :=
  sameBytes_of_agree (fun p hp => P.ag p (Or.inr (Or.inl hp))) (by have := (facts P.ent₁ P.adm₁).cF; omega)

theorem zero_eqNw : ctxZero m₂ a.ctx = ctxZero m₁ a.ctx := (ctx_fields_frame48 P.ctx_sameNw).2.2.2.2.2.symm

theorem sha_eqNw : ctxSha m₂ a.ctx = ctxSha m₁ a.ctx := (ctx_fields_frame48 P.ctx_sameNw).2.2.2.2.1.symm

theorem args_eqNw (x : Nat) : leafArgs m₂ a x = leafArgs m₁ a x := by
  unfold leafArgs; rw [P.depth_eqNw]

theorem hargs_eqNw (l r : Nat) : hashArgs m₂ a l r = hashArgs m₁ a l r := by
  unfold hashArgs; rw [P.depth_eqNw]

/-- The descriptor, zero roots and value span are the same sets in the two runs. -/
theorem sharedNw :
    descriptorBytes m₂ a.desc = descriptorBytes m₁ a.desc ∧ ctxZero m₂ a.ctx = ctxZero m₁ a.ctx ∧
      slotSpan (descriptorAt m₂ a.desc) m₂ a.node a.slot = slotSpan (descriptorAt m₁ a.desc) m₁ a.node a.slot :=
  shared_sameNw (ctx := a.ctx) P.ent₁.1.1 P.ent₁.2.1.1 (by have := (facts P.ent₁ P.adm₁).cF; omega) (fun p hp => P.ag p (Or.inl hp))
    (fun p hp => P.ag p (Or.inr (Or.inl hp))) (fun p hp => P.ag p (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hp))))))

end PCNw

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- A descriptor, `Ctx`, zero-root or value byte keeps its entry value. -/
theorem keptSNw (ent : entry m a) (adm : Adm b e m a) {M : Memory} (chg : Chg b e (writable m a) m M) {p : Address}
    (hp : descriptorBytes m a.desc p ∨ Within a.ctx 48 p ∨ Within (ctxZero m a.ctx) (65 * 32) p ∨
      slotSpan (D m a) m a.node a.slot p) : M.read8 p = m p := by
  rcases hp with hp | hp | hp | hp
  · exact keepR adm chg (Or.inl (Or.inl hp)) (notW ent (Or.inl hp))
  · exact keepR adm chg (Or.inl (Or.inr (Or.inl (within48 hp)))) (notW ent (Or.inr (Or.inl (within48 hp))))
  · exact keepR adm chg (Or.inl (Or.inr (Or.inr (Or.inr hp)))) (notW ent (Or.inr (Or.inr (Or.inr (Or.inl hp)))))
  · exact keepR adm chg (Or.inr (Or.inr (Or.inr hp))) (notW_span ent hp)

/-- The sharedNw sets of a run memory are those of the entry memory. -/
theorem sharedMNw (ent : entry m a) (adm : Adm b e m a) {M : Memory} (chg : Chg b e (writable m a) m M) :
    descriptorBytes (fun p => M.read8 p) a.desc = descriptorBytes m a.desc ∧
      ctxZero (fun p => M.read8 p) a.ctx = ctxZero m a.ctx ∧
      slotSpan (descriptorAt (fun p => M.read8 p) a.desc) (fun p => M.read8 p) a.node a.slot =
        slotSpan (descriptorAt m a.desc) m a.node a.slot :=
  shared_sameNw (ctx := a.ctx) ent.1.1 ent.2.1.1 (facts ent adm).cF
    (fun p hp => (keptSNw ent adm chg (Or.inl hp)).symm) (fun p hp => (keptSNw ent adm chg (Or.inr (Or.inl hp))).symm)
    (fun p hp => (keptSNw ent adm chg (Or.inr (Or.inr (Or.inr hp)))).symm)

end

/-- The first 80 bytes of `level` are equal in two states. -/
def LvEqNw (a : Args) (u₁ u₂ : CPU) : Prop :=
  ∀ i < 80, u₁.mem.read8 (addr (a.level + i)) = u₂.mem.read8 (addr (a.level + i))

theorem within_eqNw' {x n : Nat} {p : Address} (h : Within x n p) : ∃ i, i < n ∧ p = addr (x + i) := by
  unfold Within at h
  refine ⟨p.toNat - x, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [show x + (p.toNat - x) = p.toNat by omega]
  simp [addr]

/-- A byte inside one 64-bit store depends only on the stored word. -/
theorem read8_oneNw (M M' : Memory) (x v p : Addr) (h : (p - x).toNat < 8) :
    (writes M [(x, v)]).read8 p = (writes M' [(x, v)]).read8 p := by
  have e1 : ([(x, v)] : List (Addr × Addr)) = [] ++ [(x, v)] := rfl
  rw [e1, Ssz.RISCV64.Mem.writes_snoc, Ssz.RISCV64.Mem.writes_snoc, Ssz.RISCV64.Bytes.read8_write64,
    Ssz.RISCV64.Bytes.read8_write64]
  split
  · rfl
  · exfalso
    rename_i h1
    bv_omega

end Ssz.RISCV64.ssz_subtree_root



namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Mem (writes)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.SubtreeCall (leafArgs)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The two leaf call memories agree on the leaf's `RdLn`. -/
theorem rdL_twoNw (P : PCNw b e₁ e₂ m₁ m₂ a) {u₁ u₂ s₁ s₂ : CPU} {k : Nat}
    (M₁ : MemOk b e₁ m₁ a s₁.mem) (M₂ : MemOk b e₂ m₂ a s₂.mem)
    (w₁ : s₁.mem = writes u₁.mem [(sp1 e₁ + 0x0, ofN (lo m₁ a) + ofN k)])
    (w₂ : s₂.mem = writes u₂.mem [(sp1 e₂ + 0x0, ofN (lo m₂ a) + ofN k)])
    (l₁ : ∀ i < 80, s₁.mem.read8 (addr (a.level + i)) = u₁.mem.read8 (addr (a.level + i)))
    (l₂ : ∀ i < 80, s₂.mem.read8 (addr (a.level + i)) = u₂.mem.read8 (addr (a.level + i)))
    (lv : LvEqNw a u₁ u₂) :
    ∀ p, RdLn (fun q => s₁.mem.read8 q) (leafArgs m₁ a (sp1 e₁).toNat) p → s₁.mem.read8 p = s₂.mem.read8 p := by
  obtain ⟨d1, z1, sp1'⟩ := sharedMNw P.ent₁ P.adm₁ M₁.chg
  obtain ⟨d, z, sp⟩ := P.sharedNw
  have mv : ∀ p, (descriptorBytes m₁ a.desc p ∨ Within a.ctx 48 p ∨ Within (ctxZero m₁ a.ctx) (65 * 32) p ∨
      slotSpan (D m₁ a) m₁ a.node a.slot p) → s₁.mem.read8 p = s₂.mem.read8 p := by
    intro p hq
    have h2 : descriptorBytes m₂ a.desc p ∨ Within a.ctx 48 p ∨ Within (ctxZero m₂ a.ctx) (65 * 32) p ∨
        slotSpan (D m₂ a) m₂ a.node a.slot p := by
      rcases hq with hq | hq | hq | hq
      · exact Or.inl (by rw [d]; exact hq)
      · exact Or.inr (Or.inl hq)
      · exact Or.inr (Or.inr (Or.inl (by rw [z]; exact hq)))
      · exact Or.inr (Or.inr (Or.inr (by show slotSpan (descriptorAt m₂ a.desc) m₂ a.node a.slot p; rw [sp]; exact hq)))
    have hr : RdSn m₁ a p := by
      rcases hq with hq | hq | hq | hq
      · exact Or.inl hq
      · exact Or.inr (Or.inl hq)
      · exact Or.inr (Or.inr (Or.inl hq))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq))))
    rw [keptSNw P.ent₁ P.adm₁ M₁.chg hq, keptSNw P.ent₂ P.adm₂ M₂.chg h2]
    exact P.ag p hr
  intro p hp
  rcases hp with hp | hp | hp | hp | hp | hp
  · have hp' : descriptorBytes (fun q => s₁.mem.read8 q) a.desc p := hp
    exact mv p (Or.inl (by rw [← d1]; exact hp'))
  · exact mv p (Or.inr (Or.inl hp))
  · have hp' : Within (ctxZero (fun q => s₁.mem.read8 q) a.ctx) (65 * 32) p := hp
    exact mv p (Or.inr (Or.inr (Or.inl (by rw [← z1]; exact hp'))))
  · have hp' : Within a.level 80 p := hp
    obtain ⟨i, hi, rfl⟩ := within_eqNw' hp'
    rw [l₁ i hi, l₂ i hi]
    exact lv i hi
  · have hp' : Within (sp1 e₁).toNat 8 p := hp
    rw [w₁, w₂, P.lo_eqNw, P.sp1_eqNw]
    apply read8_oneNw
    unfold Within at hp'
    generalize sp1 e₁ = S at hp' ⊢
    bv_omega
  · have hp' : slotSpan (descriptorAt (fun q => s₁.mem.read8 q) a.desc) (fun q => s₁.mem.read8 q) a.node a.slot p := hp
    exact mv p (Or.inr (Or.inr (Or.inr (by show slotSpan (descriptorAt m₁ a.desc) m₁ a.node a.slot p; rw [← sp1']; exact hp'))))

/-- After the leaf call the first 80 bytes of `level` are equal in the two runs. -/
theorem lv_afterNw {s₁ s₂ out₁ out₂ : CPU} {ac : Ssz.Contract.LevelLeaf.Args} {st₁ st₂ : Nat} (hl : ac.level = a.level)
    (he : Ssz.Contract.LevelLeaf.entry (fun q => s₁.mem.read8 q) ac)
    (ag : ∀ p, RdLn (fun q => s₁.mem.read8 q) ac p → s₁.mem.read8 p = s₂.mem.read8 p)
    (r₁ : Ssz.Contract.LevelLeaf.result (fun q => s₁.mem.read8 q) ac st₁ (fun q => out₁.mem.read8 q))
    (r₂ : Ssz.Contract.LevelLeaf.result (fun q => s₂.mem.read8 q) ac st₂ (fun q => out₂.mem.read8 q))
    (k₁ : ∀ i < 64, out₁.mem.read8 (addr (a.level + i)) = s₁.mem.read8 (addr (a.level + i)))
    (k₂ : ∀ i < 64, out₂.mem.read8 (addr (a.level + i)) = s₂.mem.read8 (addr (a.level + i)))
    (ls : LvEqNw a s₁ s₂) : LvEqNw a out₁ out₂ := by
  have r₂' := leaf_result_frameNNw he (fun p hp => (ag p hp).symm) r₂
  unfold Ssz.Contract.LevelLeaf.result at r₁
  simp only at r₁ r₂'
  obtain ⟨-, -, a1, a2, -⟩ := r₁
  obtain ⟨-, -, b1, b2, -⟩ := r₂'
  rw [hl] at a1 a2 b1 b2
  intro i hi
  by_cases h64 : i < 64
  · rw [k₁ i h64, k₂ i h64]; exact ls i hi
  · by_cases h72 : i < 72
    · have := byte_of_u64eq (a1.2.trans b1.2.symm) (i - 64) (by omega)
      rw [show a.level + 64 + (i - 64) = a.level + i by omega] at this
      exact this
    · have := byte_of_u64eq (a2.2.trans b2.2.symm) (i - 72) (by omega)
      rw [show a.level + 72 + (i - 72) = a.level + i by omega] at this
      exact this

end

end Ssz.RISCV64.ssz_subtree_root
