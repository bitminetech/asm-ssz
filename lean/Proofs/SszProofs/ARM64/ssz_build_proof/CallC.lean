import SszProofs.ARM64.ssz_build_proof.Tree4

/-!
`ssz_build_proof`: the BL to `ssz_child_level` (4088) and the whole callee, from its `equal`
and `BuildProofCall.childLevel_call` (`call_child`): the child `Level` of leaf `q` at
`work + 8`; only the child and the walk fields of the level change.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
  Ssz.Proofs.Reference.CallSite
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState clArgs)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem argList_len (x : ChildLevel.Args) : (ssz_child_level.argList x).length = 4 := rfl

theorem cl_args4 {t : State} {a : ChildLevel.Args} (h0 : t.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (h1 : t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.level) (h2 : t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 a.index)
    (h3 : t.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.child) :
    ∀ i (h : i < (ssz_child_level.argList a).length), t.readReg64 (x i) = BitVec.ofNat 64 (ssz_child_level.argList a)[i] := by
  intro i hi
  simp only [ssz_child_level.argList, List.length_cons, List.length_nil] at hi
  interval_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem cl_fit4 {a : ChildLevel.Args} (f1 : a.ctx < 2 ^ 64) (f2 : a.level < 2 ^ 64) (f3 : a.index < 2 ^ 64)
    (f4 : a.child < 2 ^ 64) : ∀ v ∈ ssz_child_level.argList a, v < 2 ^ 64 := by
  intro v hv
  simp only [ssz_child_level.argList, List.mem_cons, List.mem_nil_iff, or_false] at hv
  rcases hv with h | h | h | h <;> rw [h]
  · exact f1
  · exact f2
  · exact f3
  · exact f4

/-- The step bound of one child call. -/
abbrev clB : Nat := 120 + 14 * 2 ^ 64

/-- The index word address SP + 144. -/
abbrev ixN (e : Env) : Nat := (S0 e.state + BitVec.ofNat 64 144).toNat

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The BL to `ssz_child_level` and the whole callee. -/
theorem call_child (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {q : Nat} {t0 u : State}
    (h : AtC e m a P lv w i s used acc q t0 u) :
    ∃ g, Piece e m a (1 + clB) u g ∧ Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) g ∧
      g.pc = e.base + BitVec.ofNat 64 4092 ∧
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → g.readReg64 (.gpr j) = u.readReg64 (.gpr j)) ∧
      (Ssz.Reference.childGap (descriptorAt m a.type) (levelAt (fun p => u.mem.read8 p) lv) q = true →
        g.readReg64 (.gpr 0#5) = BitVec.ofNat 64 Status.PATH_INTO_GAP) ∧
      (Ssz.Reference.childGap (descriptorAt m a.type) (levelAt (fun p => u.mem.read8 p) lv) q = false →
        g.readReg64 (.gpr 0#5) = 0#64 ∧ HoldsLevel (fun p => g.mem.read8 p) (w + 8)
          (Ssz.Reference.childLevel (descriptorAt m a.type) m (levelAt (fun p => u.mem.read8 p) lv) q).1) ∧
      (∀ p, ¬(Ssz.Layout.Within (w + 8) 96 p ∨ Ssz.Layout.Within (lv + 64) 16 p) →
        (¬stack e p ∨ (S0 e.state).toNat ≤ p.toNat) → g.mem.read8 p = u.mem.read8 p) := by
  have r := room A
  have al := A.spAligned
  have hf := (scr_fit he).1
  have b := big328 he big
  have hsp := e.state.sp.isLt
  have S0N := S0_toNat r.1
  have c0 := h.cr
  obtain ⟨l1, l2, l3⟩ := st_fit c0.st
  have keepU : AgreeOn (SetKeep m a (e.base.toNat + 9648)) (mC e) (fun p => u.mem.read8 p) := fun p hp => by
    show u.mem.read8 p = mC e p
    rw [h.mem]; exact c0.keep p hp
  obtain ⟨hs, hz⟩ := setup_at he A big keepU
  have hmb : (fun p => u.mem.read8 p) = (fun p => t0.mem.read8 p) := by rw [h.mem]
  have stU : LevelState m (fun p => u.mem.read8 p) a lv w i s := by rw [hmb]; exact c0.st
  have lf := lv_fields stU
  have hmode : (levelAt (fun p => u.mem.read8 p) lv).mode ≠ modePacked := by
    show u64At _ lv ≠ _; rw [lf.1]; exact h.hmode
  have hq : q < (levelAt (fun p => u.mem.read8 p) lv).count := by
    show q < u64At _ (lv + 8); rw [lf.2.1]; exact h.hq
  have xN : ixN e = e.state.sp.toNat - 208 + 144 := S0_add A (by omega)
  have ofX : BitVec.ofNat 64 (ixN e) = S0 e.state + BitVec.ofNat 64 144 := by
    unfold ixN; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have ss := scr_stack he A
  have qlt : q < 2 ^ 64 := Nat.lt_trans hq (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt (fun p => u.mem.read8 p) (lv + 8))
  have hroom104 : 104 ≤ workSize (fun p => u.mem.read8 p) w := by
    have h1 := Ssz.Proofs.Reference.ChildShape.leaf_room m a.type i s (levelAt (fun p => u.mem.read8 p) lv) q he.1.1
      stU.level hmode hq
    have h2 := stU.need
    unfold Ssz.Contract.L0.leafWorkNeed at h1
    unfold levelSize at h1
    omega
  obtain ⟨entC, resC, rdC, wrC⟩ := BuildProofCall.childLevel_call (x := ixN e) he hs big stU (by rw [xN]; omega)
    (by unfold Fits; rw [xN]; omega) (by unfold Ssz.Layout.Apart; rw [xN]; omega)
    ⟨qlt, by rw [u64At_read64 _ u.mem (fun _ => rfl), ofX, h.idxW, toNat_ofNat_lt qlt]⟩ hmode hq hroom104
  have usp : u.sp = S0 e.state := h.ctx.sp
  have spu : u.sp = e.state.sp - BitVec.ofNat 64 208 := by rw [usp, S0_eq]
  have pcT : u.pc + 0xfffffffffffff278#64 = e.base + BitVec.ofNat 64 624 := by rw [h.pc]; bv_omega
  have keepT : Ssz.ARM64.ssz_verify_merkle_proof.Keep e.state.mem u.mem := (enter_keep _).trans h.ctx.keep
  have zeroW : ∀ p, Ssz.Layout.Within (ctxZero (fun p => u.mem.read8 p) (BuildProofCall.ctxOf a)) (65 * 32) p →
      Ssz.Layout.Within e.base.toNat textBytes p := by
    intro p hp
    rw [hz] at hp
    unfold Ssz.Layout.Within at hp ⊢
    have tb : textBytes = 11728 := rfl
    have := A.placed.1
    omega
  have x0 : u.readReg64 (.gpr 0#5) = BitVec.ofNat 64 (clArgs a lv w (ixN e) i s).ctx := by
    rw [h.x0, cA, reg3 A, show ((0x060#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 96 from rfl, ofNat_add64]; rfl
  have x2 : u.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (clArgs a lv w (ixN e) i s).index := by
    rw [h.x2, ← ofX]; rfl
  have admC : ssz_child_level.machine.admissible (calleeEnv e.base e.sha (.bl 0xfffffffffffff278#64) u 128)
      (fun p => u.mem.read8 p) (clArgs a lv w (ixN e) i s) := by
    refine callee_admI (k := 208) (L := fun p => Ssz.Layout.Within (ixN e) 8 p) A keepT h.ctx.linked h.ctx.running
      (by omega) spu rfl (by omega) (by rw [usp]; exact S0_aligned al r.1) pcT (cl_args4 x0 h.x1 x2 h.x3)
      (by rw [argList_len]; omega)
      (cl_fit4 (by show a.scratch + 96 < 2 ^ 64; omega) (by show lv < 2 ^ 64; omega)
        (by show ixN e < 2 ^ 64; omega) (by show w + 8 < 2 ^ 64; have := work_ge he c0.st; omega)) ?_ ?_ ?_
    · intro p hp; unfold Ssz.Layout.Within at hp; omega
    · intro p hp
      rcases rdC p hp with q' | q' | q' | q'
      · exact Or.inl q'
      · exact Or.inr (Or.inl q')
      · exact Or.inr (Or.inr (Or.inl q'))
      · exact Or.inr (Or.inr (Or.inr (zeroW p q')))
    · intro p hp; exact wrC p hp
  have callee := equal_at ssz_child_level.equal entC admC
  have cstack : ∀ p, stack (calleeEnv e.base e.sha (.bl 0xfffffffffffff278#64) u 128) p →
      e.state.sp.toNat - 6624 ≤ p.toNat ∧ p.toNat < (S0 e.state).toNat := by
    intro p hp
    unfold stack at hp
    rw [callee_sp, usp] at hp
    simp only [calleeEnv] at hp
    omega
  have inner : Inner (calleeEnv e.base e.sha (.bl 0xfffffffffffff278#64) u 128) e :=
    ⟨rfl, rfl, fun p hp => by have := cstack p hp; rw [stack_iff A]; omega⟩
  obtain ⟨g, evs, sg, cg, gpc, gsp, gregs, G, unch⟩ := hstep_lcall (ret := ret e) h.ctx h.pc (by decide) i4088
    (fun j hj => by
      simp only [F18, beq_iff_eq] at hj
      exact Or.inl hj) admC callee
    (fun p hp => by
      rcases hp with q' | q'
      · exact Or.inl (wrC p q')
      · exact Or.inr (Or.inl (cstack p q')))
  have AC : Admissible 624 (ssz_child_level.argList (clArgs a lv w (ixN e) i s)) 128
      (ChildLevel.readable (fun p => u.mem.read8 p) (clArgs a lv w (ixN e) i s))
      (ChildLevel.writable (fun p => u.mem.read8 p) (clArgs a lv w (ixN e) i s))
      (calleeEnv e.base e.sha (.bl 0xfffffffffffff278#64) u 128) (fun p => u.mem.read8 p) := admC
  have hroom := AC.stackRoom
  rw [callee_sp] at hroom
  have gS : stackUse (calleeEnv e.base e.sha (.bl 0xfffffffffffff278#64) u 128) evs ≤ 128 := G.stack
  have gC : ∀ c ∈ calls (calleeEnv e.base e.sha (.bl 0xfffffffffffff278#64) u 128) evs, c ∈ spec.callees := by
    intro c hc
    have q' := G.calls c hc
    have hl : ChildLevel.spec.callees = ["ssz_value_level"] := rfl
    rw [hl] at q'
    simp only [List.mem_singleton] at q'
    rw [q']; simp [spec]
  have good : GoodB e m a (mkEvent e.sha (.bl 0xfffffffffffff278#64) u :: evs) := by
    have gb : GoodB e m a [mkEvent e.sha (.bl 0xfffffffffffff278#64) u] := by
      apply good_bl (by rw [pcT]; exact local_ne_sha (by decide) A.placed) rfl
      · rw [spu]
        have h208 : (e.state.sp - (e.state.sp - BitVec.ofNat 64 208)).toNat = 208 := by bv_omega
        rw [h208]; omega
      · rw [pcT, name_at 624 _ name624 (local_ne_sha (by decide) A.placed)]; simp [spec]
    have gc : GoodB e m a evs := by
      refine Good.of_calleeI (k := 208) (Bc := 128) inner (fun p hp => G.reads p hp) (fun p hp => G.writes p hp)
        gC gS ?_ ?_ (fun c hc => hc) r.1 (by rw [callee_sp, spu]) hroom (by omega)
      · intro p hp hns hni
        rcases hp with q' | q'
        · rcases rdC p q' with q'' | q'' | q'' | q''
          · exact Or.inl q''
          · exact Or.inr q''
          · exfalso; apply hns; rw [stack_iff A]; unfold Ssz.Layout.Within at q''; rw [xN] at q''; omega
          · exact absurd (Or.inl (zeroW p q'')) hni
        · exact Or.inr (wrC p q')
      · intro p hp _; exact wrC p hp
    have := gb.append gc
    simpa only [List.singleton_append] using this
  have gT : evs.length ≤ clB := by
    have q' : evs.length ≤ ssz_child_level.stepBound (fun p => u.mem.read8 p) (clArgs a lv w (ixN e) i s) := G.steps
    have hi : ChildLevel.idx (fun p => u.mem.read8 p) (clArgs a lv w (ixN e) i s) < 2 ^ 64 :=
      Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
    have hf2 : u64At (fun p => u.mem.read8 p) (((Ssz.Contract.ChildLevel.D (fun p => u.mem.read8 p)
        (clArgs a lv w (ixN e) i s)).nodeAddr (clArgs a lv w (ixN e) i s).node) + 8) < 2 ^ 64 :=
      Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
    have hs' : ssz_child_level.stepBound (fun p => u.mem.read8 p) (clArgs a lv w (ixN e) i s) =
      120 + 6 * ChildLevel.idx (fun p => u.mem.read8 p) (clArgs a lv w (ixN e) i s) +
        8 * u64At (fun p => u.mem.read8 p) (((Ssz.Contract.ChildLevel.D (fun p => u.mem.read8 p)
          (clArgs a lv w (ixN e) i s)).nodeAddr (clArgs a lv w (ixN e) i s).node) + 8) := rfl
    rw [hs'] at q'
    unfold clB
    omega
  obtain ⟨hgT, hgF⟩ := resC _ _ G.result
  refine ⟨g, ⟨_, sg, good, by simp only [List.length_cons]; omega⟩, cg, by rw [gpc],
    fun j h1 h2 => gregs j (Or.inr ⟨h1, h2⟩), fun hg => ?_, fun hg => ?_, ?_⟩
  · have h1 := (hgT hg).1
    apply BitVec.eq_of_toNat_eq
    rw [toNat_ofNat_lt (by decide)]
    exact h1
  · obtain ⟨h1, hch, _, _⟩ := hgF hg
    refine ⟨?_, hch⟩
    apply BitVec.eq_of_toNat_eq
    exact h1
  intro p hw hs'
  apply unch p (fun q' => hw (by
    rcases q' with q' | q'
    · left; unfold Ssz.Layout.Within at q' ⊢; unfold levelSize at q'
      have hc8 : (clArgs a lv w (ixN e) i s).child = w + 8 := rfl
      omega
    · right; exact q'))
  intro hst
  have := cstack p hst
  rcases hs' with q' | q'
  · exact q' (by rw [stack_iff A]; omega)
  · omega

end

end Ssz.ARM64.ssz_build_proof
