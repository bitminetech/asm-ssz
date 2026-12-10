import SszProofs.ARM64.ssz_decode_value.PubRChild
import SszProofs.ARM64.ssz_decode_value.SelfCall3
import SszProofs.ARM64.ssz_decode_value.IntFacts
import SszProofs.ARM64.MerkleRecPubCall
import SszProofs.ARM64.MerkleRecPubHash

/-!
Public trace, group D, base layer: the self call for one run with the callee's walk exposed, and
the walk of the children for two agreeing memories.

- `kid_agree_d`: for a call `TopCall m₁ a j t sc st'` and a memory `m₂` that agrees with `m₁` on the
  readable bytes, the walk of the children is the same (`kid m₂ a j t sc st' = kid m₁ a j t sc st'`).
- `dec_lcall_d`: `dec_lcall` that also gives the callee's `DWalk` (a copy with one more conclusion).
- `self_call_of_d`: `self_call_of` that also gives the callee's `DWalk` from the state after the BL.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At HoldsU64 SlotRef slotAt slotScope HoldsWritten)
open Ssz.Reference (DState DecChild decWalk decStep nodeRec decodeValue)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores)
open Ssz.Proofs.Reference.CallSite.DecodeChild (childArgs ChildSetup childFuel TopCall childRoom)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The walk of the children is the same for a memory that agrees on the readable bytes. -/
theorem kid_agree_d {m₁ m₂ : Bytes} {a : Args} (he : entry m₁ a) (ag : ∀ p, DecRdN m₁ a p → m₁ p = m₂ p)
    {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState} (h : TopCall m₁ a j t sc st') :
    kid m₂ a j t sc st' = kid m₁ a j t sc st' := by
  have haC : Ssz.Proofs.Reference.Frame.AgreeOn (DecRdN m₁ a) m₁ m₂ := fun q hq => (ag q hq).symm
  obtain ⟨hS, hi, hr, hsc, hp, hn, hend, hw⟩ :=
    nums_frame_narrow he haC
  obtain ⟨hco, -⟩ := Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk he h
  have key := Ssz.Proofs.Reference.DecodeAgree.walk_agree_of_valid (m := m₁) (m' := m₂) (d := a.desc)
    (e := endAddr m₁ a) (pos0 := pos m₁ a) he.1.1
    (fun q hq => haC q (Or.inl hq)) (fun q hq => haC q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq)))))) hco
  have hf : childFuel (D m₂ a) = childFuel (D m₁ a) := by
    unfold childFuel; rw [hS.nodesCount]
  unfold kid
  rw [hend, hf]
  exact key

section
variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

/-- `dec_lcall` that also gives the callee's walk from its entry state. -/
theorem dec_lcall_d {Args : Type} {spec : Ssz.Contract.Spec Args} {stB : Bytes → Args → Nat} {d : Nat}
    {args : Args → List Nat} {t : State} {o : Nat} {off : BitVec 64} {bytes : Nat} {mc : Bytes} {ac : Args}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.bl off))
    (hF : ∀ j : BitVec 5, F j.toNat = true → Ssz.ARM64.MerkleRec.Kept j)
    (adm : (Ssz.ARM64.Contract.machine spec d args).admissible (calleeEnv base sha (.bl off) t bytes) mc ac)
    (callee : EqualAt spec stB (Ssz.ARM64.Contract.machine spec d args) (calleeEnv base sha (.bl off) t bytes) mc ac)
    (hW : ∀ p, spec.writable mc ac p ∨ stack (calleeEnv base sha (.bl off) t bytes) p → W p) :
    ∃ f evs, Seg base sha ret t f (mkEvent sha (.bl off) t :: evs) ∧ Ctx base sha s F W f ∧
      f.pc = base + BitVec.ofNat 64 (o + 4) ∧ f.sp = t.sp ∧
      (∀ j : BitVec 5, Ssz.ARM64.MerkleRec.Kept j → f.readReg64 (.gpr j) = t.readReg64 (.gpr j)) ∧
      spec.Guarantees .arm64 stB (stack (calleeEnv base sha (.bl off) t bytes)) mc ac
        (project (calleeEnv base sha (.bl off) t bytes) f evs) ∧
      (∀ p, ¬spec.writable mc ac p → ¬stack (calleeEnv base sha (.bl off) t bytes) p → f.mem.read8 p = t.mem.read8 p) ∧
      DWalk base sha 0 ((program base sha).evalInst (.bl off) t) f evs := by
  have A : Admissible d (args ac) (spec.stackBound .arm64 mc ac) (spec.readable mc ac) (spec.writable mc ac)
      (calleeEnv base sha (.bl off) t bytes) mc := adm
  obtain ⟨f, evs, sg, walk, g, r⟩ :=
    Ssz.ARM64.Contract.local_call_walk (ret := ret) c.running (fetch_at c pc ho code) rfl callee
  have pinv : PermInv t.mem f.mem := by
    have h := Contract.DWalk.permInv walk
    rwa [Ssz.ARM64.MerkleRec.callee_mem] at h
  have unch : ∀ p, ¬spec.writable mc ac p → ¬stack (calleeEnv base sha (.bl off) t bytes) p →
      f.mem.read8 p = t.mem.read8 p := by
    intro p hw hs
    have h := g.unchanged p hw hs
    simp only [project_after] at h
    rw [h, ← A.memory p, Ssz.ARM64.MerkleRec.callee_mem]
  have regs : ∀ j : BitVec 5, Ssz.ARM64.MerkleRec.Kept j → f.readReg64 (.gpr j) = t.readReg64 (.gpr j) := by
    intro j hj
    have hne : j ≠ 30#5 := by intro h; subst h; simp [Ssz.ARM64.MerkleRec.Kept] at hj
    rw [← Ssz.ARM64.MerkleRec.callee_reg base sha off t bytes j hne]
    rcases hj with h18 | ⟨h1, h2⟩
    · have e : j = BitVec.ofNat 5 18 := by apply BitVec.eq_of_toNat_eq; simp [h18]
      rw [e]; exact r.2.2.2
    · have e : j = BitVec.ofNat 5 j.toNat := by apply BitVec.eq_of_toNat_eq; simp
      rw [e]; exact r.2.2.1 j.toNat h1 h2
  have fsp : f.sp = t.sp := by rw [r.2.1, Ssz.ARM64.MerkleRec.callee_sp]
  have fpc : f.pc = base + BitVec.ofNat 64 (o + 4) := by
    rw [r.1, local_call_ret, pc, Ssz.ARM64.ssz_verify_merkle_proof.pc_next]
  refine ⟨f, evs, sg, ?_, fpc, fsp, regs, g, unch, walk⟩
  refine ⟨?_, walk.alive, by rw [fsp]; exact c.sp, fun j hj => by rw [regs j (hF j hj)]; exact c.regs j hj,
    c.keep.trans (Ssz.ARM64.MerkleRec.keep_of_permInv pinv), fun p hp => ?_⟩
  · apply Ssz.ARM64.MerkleRec.linked_keep c.linked pinv A.placed.1 A.placed.2.1
    intro p hp
    apply unch p
    · intro hw; exact A.dataApart p hw hp
    · intro hs; exact (A.stackApart p hs).1 hp
  · rw [unch p (fun hw => hp (hW p (Or.inl hw))) (fun hs => hp (hW p (Or.inr hs)))]
    exact c.same p hp

end

section
variable {e : Env} {m : Bytes} {a : Args}

/-- `self_call_of` that also gives the callee's walk from the state after the BL. -/
theorem self_call_of_d (en : ErrNZ) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a)
    {u : State} {evs : List Event} {o : Nat} {off : BitVec 64} {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (core : Core e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.bl off)) (tgt : u.pc + off = e.base + BitVec.ofNat 64 6448)
    (x0 : u.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (x1 : u.readReg64 (.gpr 1#5) = BitVec.ofNat 64 ((D m a).nodeAddr j))
    (x2 : u.readReg64 (.gpr 2#5) = S0 e.state + 96#64)
    (x3 : u.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.cursor)
    (cur : CurAt m a u st')
    (pkg : ∃ room, entry (fun p => u.mem.read8 p) (childArgs m a j (S0 e.state + 96#64).toNat room) ∧
      (∀ status m'', result (fun p => u.mem.read8 p) (childArgs m a j (S0 e.state + 96#64).toNat room) status m'' →
        match kid m a j t sc st' with
        | .error c => status = c
        | .ok st'' => status = 0 ∧ HoldsU64 m'' a.cursor st''.pos ∧ u64At m'' (a.cursor + 8) = st''.next % 2 ^ 64 ∧
          (writes m a = true → ∀ m1 : Bytes, HoldsStores m1 st'.writes →
            (∀ p, valueRegion m a p →
              ¬valueRegion (fun p => u.mem.read8 p) (childArgs m a j (S0 e.state + 96#64).toNat room) p →
              m'' p = m1 p) → HoldsStores m'' st''.writes)) ∧
      (∀ p, readable (fun p => u.mem.read8 p) (childArgs m a j (S0 e.state + 96#64).toNat room) p →
        readable m a p ∨ Ssz.Layout.Within (S0 e.state + 96#64).toNat 32 p) ∧
      (∀ p, writable (fun p => u.mem.read8 p) (childArgs m a j (S0 e.state + 96#64).toNat room) p → writable m a p) ∧
      rank (fun p => u.mem.read8 p) (childArgs m a j (S0 e.state + 96#64).toNat room) + 1 ≤ rank m a)
    (h : TopCall m a j t sc st') :
    ∃ f evs', CallOut e m a o u f (mkEvent e.sha (.bl off) u :: evs') (kid m a j t sc st') ∧
      DWalk e.base e.sha 0 ((program e.base e.sha).evalInst (.bl off) u) f evs' := by
  obtain ⟨room, ent, res, Crd, Cwr, hlt⟩ := pkg
  have hj : j < (D m a).nodesCount :=
    (Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk he h).1.1.1.1
  generalize hsl : (S0 e.state + 96#64).toNat = sl at ent res Crd Cwr hlt
  generalize hac : childArgs m a j sl room = ac at ent res Crd Cwr hlt
  have hBc : 192 + levelStack (fun p => u.mem.read8 p) ac ≤ levelStack m a := by
    rw [levelStack_eq, levelStack_eq]
    have := Nat.mul_le_mul_right 192 hlt
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  obtain ⟨s1, s2, s3⟩ := s0_nat A
  have slN := sl_nat A
  rw [hsl] at slN
  have room0 := A.stackRoom
  have ls := (stack192 : 192 ≤ levelStack m a)
  have usp : u.sp = S0 e.state := by rw [core.ctx.sp, sp_T0]
  have spl := e.state.sp.isLt
  have stC : ∀ p, Contract.stack (calleeEnv e.base e.sha (.bl off) u (levelStack (fun p => u.mem.read8 p) ac)) p →
      Contract.stack e p ∧ p.toNat < (S0 e.state).toNat := by
    intro p hp
    unfold Contract.stack at hp ⊢
    rw [Ssz.ARM64.MerkleRec.callee_sp] at hp
    simp only [calleeEnv] at hp
    rw [A.stackBytes]
    rw [usp] at hp
    omega
  have hcf : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  have adm := call_adm he A core tgt x0 x1 (by rw [x2, ← hsl, BitVec.ofNat_toNat, BitVec.setWidth_eq]) x3 hsl hj
    (hBc := by rw [← hac] at hBc; exact hBc) (fun p hp => by rw [← hac] at Crd; exact Crd p hp)
    (fun p hp => by rw [← hac] at Cwr; exact Cwr p hp)
  rw [hac] at adm
  have callee := ih _ _ _ (by omega) ent adm
  obtain ⟨f, evs', sg, cf, fpc, fsp, kept, g, unch, cwalk⟩ :=
    dec_lcall_d (ret := ret e) core.ctx pc ho code
      (fun j hj => Or.inl (by simpa [F18] using hj)) adm callee
      (fun p hp => by
        rcases hp with hp | hp
        · exact Or.inl (Cwr p hp)
        · obtain ⟨h1, h2⟩ := stC p hp
          refine Or.inr ⟨h1, fun hw => ?_⟩
          unfold Within at hw
          bv_omega)
  have hne : u.pc + off ≠ e.sha := by
    rw [tgt]; exact Ssz.ARM64.MerkleRec.local_ne_sha (by have ts : textBytes = 11728 := rfl; omega) A.placed
  have gbl : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
      [mkEvent e.sha (.bl off) u] :=
    Ssz.ARM64.MerkleRec.good_bl hne rfl (by rw [usp]; exact low0 A)
      (by rw [tgt, Ssz.ARM64.MerkleRec.name_at 6448 _ name5200 (by rw [← tgt]; exact hne)]; simp)
  have hcsp : (calleeEnv e.base e.sha (.bl off) u (levelStack (fun p => u.mem.read8 p) ac)).state.sp = u.sp :=
    Ssz.ARM64.MerkleRec.callee_sp _ _ _ _ _
  have gev : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a) evs' :=
    Good.of_callee (k := 192) (Bc := levelStack (fun p => u.mem.read8 p) ac)
      (ec := calleeEnv e.base e.sha (.bl off) u (levelStack (fun p => u.mem.read8 p) ac))
      ⟨rfl, rfl, fun p hp => (stC p hp).1⟩ (fun p hp => g.reads p hp)
      (fun p hp => g.writes p hp) (fun c hc => g.calls c hc) g.stack
      (fun p h hs' => by
        rcases h with h | h
        · rcases Crd p h with h1 | h1
          · exact Or.inl h1
          · rw [← hsl] at h1; exact absurd (slot_stack' A h1).1 hs'
        · exact Or.inr (Cwr p h))
      (fun p h _ => Cwr p h) (fun c h => h) (by omega) (by rw [hcsp, usp]; unfold S0; bv_omega)
      (by rw [hcsp, usp]; omega) hBc
  have hnw : ∀ p, Within (S0 e.state) 192 p → ¬writable m a p := by
    intro p hp hw
    exact (A.stackApart p (in_frame A (by unfold Within at hp; exact hp))).2.2 hw
  refine ⟨f, evs', ⟨sg, cf, fpc, by rw [fsp], kept, gbl.append gev, ?_, ?_, ?_⟩, cwalk⟩
  · have st := g.steps
    have hle : stB (fun p => u.mem.read8 p) ac ≤ 2 ^ (72 * rank m a) := stB_child (by omega)
    have : evs'.length ≤ stB (fun p => u.mem.read8 p) ac := st
    simp only [List.length_cons]
    omega
  · intro p hp
    apply unch p
    · intro hw; exact hnw p hp (Cwr p hw)
    · intro hs'
      have := (stC p hs').2
      unfold Within at hp
      bv_omega
  · have r : result (fun p => u.mem.read8 p) ac (f.readReg64 (x 0)).toNat (fun p => f.mem.read8 p) := g.result
    have hb := res _ _ r
    revert hb
    cases hk : kid m a j t sc st' with
    | error c =>
      intro hb
      exact ⟨hb, en _ _ _ _ _ _ _ _ _ hk⟩
    | ok st'' =>
      intro hb
      obtain ⟨h1, h2, h3, h4⟩ := hb
      refine ⟨BitVec.eq_of_toNat_eq (by rw [h1]; rfl), ⟨h2.2, h3, fun hw => ?_⟩⟩
      refine h4 hw _ (cur.stores hw) (fun p hp hnr => ?_)
      have wr := Ssz.Proofs.Reference.DecodeEntry3.writeRegion_of_entry m a he
      obtain ⟨_, hv, _⟩ := (writeRegion_iff m a).mp wr hw
      obtain ⟨n1, _, _, _⟩ := hv p hp
      apply unch p
      · rintro (hc | ⟨_, hvr⟩)
        · rw [← hac] at hc; exact n1 hc
        · exact hnr hvr
      · intro hs'
        exact (A.stackApart p (stC p hs').1).2.2 (Or.inr ⟨hw, hp⟩)

end

end Ssz.ARM64.ssz_decode_value.Pub
