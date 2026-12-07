import SszProofs.ARM64.ssz_decode_value.PubRChild
import SszProofs.ARM64.ssz_decode_value.PubGB2
import SszProofs.ARM64.ssz_decode_value.IntFacts
import SszProofs.ARM64.ssz_decode_value.SelfCall3
import SszProofs.ARM64.ssz_decode_value.Equal
import SszProofs.ARM64.MerkleRecPubCall

/-!
Public trace, group E, part 0: the child call for two runs.

- `dec_lcall_e`, `self_call_of_e`, `self_call_e`, `self_call_w_x`: copies of `dec_lcall`,
  `self_call_of`, `self_call`, `self_call_w` (SelfCall2) that also give the callee's walk (`DWalk`), the
  room, the child's `ChildSetup` and `entry` (`CallX`).
- `child_pr_x`: `child_pr` (PubRChild) with the hypothesis `TopCall` replaced by its use (the cursor
  `st'.pos` lies in the encoding), so that the wrapped call of measure mode (`self_call_w`) is covered.
- `ihB`: the single run induction hypothesis from `equalB`.
- `pge_pair`: both runs at a BL: the callee pair is a `Pr` (`child_pr_x`), the induction hypothesis
  `IHypP` gives the two callee walks with `SameEv`; the walks are the callees' walks of the single run
  calls (`DWalk.unique`). The result: for each run the single run `CallOut`, and `SameEv` of the BL
  event and the callee events.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At HoldsU64 SlotRef slotAt slotScope readLE byteAt SameBytes addr HoldsWritten)
open Ssz.Reference (DState DecChild decWalk decStep nodeRec decodeValue)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores)
open Ssz.ARM64.ssz_decode_value
open Ssz.ARM64.MerkleRec (mkEvent_bl_congr)
open Ssz.Proofs.Reference.CallSite.DecodeChild (childArgs ChildSetup TopCall childFuel childRoom)
open Ssz.Proofs.Reference.DecodeMeasureWrap (wrapSlot wrapState)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The single run induction hypothesis (from `equalB`). -/
theorem ihB (m : Bytes) (a : Args) : IHyp stB m a :=
  fun _ _ _ _ ent adm => Ssz.ARM64.Contract.equal_at equalB ent adm

theorem rank_room (m : Bytes) (a : Args) (r : Nat) : rank m { a with room := r } = rank m a := rfl



/-! ## The callee's walk of one run -/

section
variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

/-- A BL at a word of `ssz_decode_value` and the whole callee, as one segment (a copy of
`MerkleRec.step_lcall` for the `Ctx` of `ssz_value_level`). -/
theorem dec_lcall_e {Args : Type} {spec : Ssz.Contract.Spec Args} {stB : Bytes → Args → Nat} {d : Nat}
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
      DWalk base sha 0 (calleeEnv base sha (.bl off) t bytes).state f evs := by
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

theorem self_call_of_e (en : ErrNZ) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a) (room : Nat)
    {u : State} {evs : List Event} {o : Nat} {off : BitVec 64} {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (core : Core e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.bl off)) (tgt : u.pc + off = e.base + BitVec.ofNat 64 5200)
    (x0 : u.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (x1 : u.readReg64 (.gpr 1#5) = BitVec.ofNat 64 ((D m a).nodeAddr j))
    (x2 : u.readReg64 (.gpr 2#5) = S0 e.state + 96#64)
    (x3 : u.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.cursor)
    (cur : CurAt m a u st')
    (pkg : entry (fun p => u.mem.read8 p) (childArgs m a j (S0 e.state + 96#64).toNat room) ∧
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
      DWalk e.base e.sha 0 (calleeEnv e.base e.sha (.bl off) u
        (levelStack (fun p => u.mem.read8 p) (childArgs m a j (S0 e.state + 96#64).toNat room))).state f evs' := by
  obtain ⟨ent, res, Crd, Cwr, hlt⟩ := pkg
  have hj : j < (D m a).nodesCount :=
    (Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk he h).1.1.1.1
  generalize hsl : (S0 e.state + 96#64).toNat = sl at ent res Crd Cwr hlt ⊢
  generalize hac : childArgs m a j sl room = ac at ent res Crd Cwr hlt ⊢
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
    dec_lcall_e (ret := ret e) core.ctx pc ho code
      (fun j hj => Or.inl (by simpa [F18] using hj)) adm callee
      (fun p hp => by
        rcases hp with hp | hp
        · exact Or.inl (Cwr p hp)
        · obtain ⟨h1, h2⟩ := stC p hp
          refine Or.inr ⟨h1, fun hw => ?_⟩
          unfold Within at hw
          bv_omega)
  have hne : u.pc + off ≠ e.sha := by
    rw [tgt]; exact Ssz.ARM64.MerkleRec.local_ne_sha (by have ts : textBytes = 10480 := rfl; omega) A.placed
  have gbl : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
      [mkEvent e.sha (.bl off) u] :=
    Ssz.ARM64.MerkleRec.good_bl hne rfl (by rw [usp]; exact low0 A)
      (by rw [tgt, Ssz.ARM64.MerkleRec.name_at 5200 _ name5200 (by rw [← tgt]; exact hne)]; simp)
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

/-- The pieces of one self call that the pair proof needs: the child's entry, its readable and writable
sets, its rank, its `ChildSetup`, the single run `CallOut` and the callee's walk. -/
structure CallX (e : Env) (m : Bytes) (a : Args) (o : Nat) (off : BitVec 64) (u : State) (j : Nat)
    (t : SlotRef) (sc : Nat) (st : DState) (R : Except Nat DState) (f : State) (evs' : List Event)
    (room : Nat) : Prop where
  ent : entry (fun p => u.mem.read8 p) (childArgs m a j (S0 e.state + 96#64).toNat room)
  crd : ∀ p, readable (fun p => u.mem.read8 p) (childArgs m a j (S0 e.state + 96#64).toNat room) p →
    readable m a p ∨ Ssz.Layout.Within (S0 e.state + 96#64).toNat 32 p
  cwr : ∀ p, writable (fun p => u.mem.read8 p) (childArgs m a j (S0 e.state + 96#64).toNat room) p →
    writable m a p
  hlt : rank (fun p => u.mem.read8 p) (childArgs m a j (S0 e.state + 96#64).toNat room) + 1 ≤ rank m a
  cs : ChildSetup m (fun p => u.mem.read8 p) a (S0 e.state + 96#64).toNat t sc st
  co : CallOut e m a o u f (mkEvent e.sha (.bl off) u :: evs') R
  walk : DWalk e.base e.sha 0 (calleeEnv e.base e.sha (.bl off) u
    (levelStack (fun p => u.mem.read8 p) (childArgs m a j (S0 e.state + 96#64).toNat room))).state f evs'

/-- One self call at a BL, the call as the routine makes it with the walk's slot and cursor. -/
theorem self_call_e (en : ErrNZ) (cs : CallStores) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a)
    {u : State} {evs : List Event} {o : Nat} {off : BitVec 64} {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (core : Core e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.bl off)) (tgt : u.pc + off = e.base + BitVec.ofNat 64 5200)
    (x0 : u.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (x1 : u.readReg64 (.gpr 1#5) = BitVec.ofNat 64 ((D m a).nodeAddr j))
    (x2 : u.readReg64 (.gpr 2#5) = S0 e.state + 96#64)
    (x3 : u.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.cursor)
    (wp : u.mem.read64 (S0 e.state + 96#64) = BitVec.ofNat 64 t.p)
    (wb : u.mem.read64 (S0 e.state + 96#64 + 8#64) = BitVec.ofNat 64 t.b)
    (wf : u.mem.read64 (S0 e.state + 96#64 + 16#64) = BitVec.ofNat 64 t.form)
    (ws : u.mem.read64 (S0 e.state + 96#64 + 24#64) = BitVec.ofNat 64 sc)
    (tp : t.p < 2 ^ 64) (tb : t.b < 2 ^ 64) (tf : t.form < 2 ^ 64) (tsc : sc < 2 ^ 64)
    (cur : CurAt m a u st') (hpos : st'.pos < 2 ^ 64) (hnext : st'.next < 2 ^ 64)
    (h : TopCall m a j t sc st') :
    ∃ f evs' room, CallX e m a o off u j t sc st' (kid m a j t sc st') f evs' room := by
  have hs := child_setup he A core wp wb wf ws tp tb tf tsc cur hpos hnext
  obtain ⟨room, ent, res, Crd, Cwr⟩ := child_pkg cs he hs h
  have hlt := child_rank (t := t) (room := room) he hs rfl h
  suffices H : ∃ f evs', CallOut e m a o u f (mkEvent e.sha (.bl off) u :: evs') (kid m a j t sc st') ∧
      DWalk e.base e.sha 0 (calleeEnv e.base e.sha (.bl off) u
        (levelStack (fun p => u.mem.read8 p) (childArgs m a j (S0 e.state + 96#64).toNat room))).state f evs' by
    obtain ⟨f, evs', co, wk⟩ := H
    exact ⟨f, evs', room, ⟨ent, Crd, Cwr, hlt, hs, co, wk⟩⟩
  refine self_call_of_e en he A ih room core pc ho code tgt x0 x1 x2 x3 cur
    ⟨ent, fun status m'' hr => ?_, Crd, Cwr, hlt⟩ h
  have hb := res status m'' hr
  revert hb
  cases kid m a j t sc st' with
  | error c => exact id
  | ok st'' =>
    intro hb
    obtain ⟨h1, h2, h3, h4⟩ := hb
    exact ⟨h1, h2, by rw [h3.2, Nat.mod_eq_of_lt h3.1], h4⟩

/-- One self call at a BL in measure mode, a child of fixed size type (the wrapped call). -/
theorem self_call_w_x (he : entry m a) (hw0 : writes m a = false) (en : ErrNZ) (A : Adm e m a)
    (ih : IHyp stB m a)
    {u : State} {evs : List Event} {o : Nat} {off : BitVec 64} {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (core : Core e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.bl off)) (tgt : u.pc + off = e.base + BitVec.ofNat 64 5200)
    (x0 : u.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (x1 : u.readReg64 (.gpr 1#5) = BitVec.ofNat 64 ((D m a).nodeAddr j))
    (x2 : u.readReg64 (.gpr 2#5) = S0 e.state + 96#64)
    (x3 : u.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.cursor)
    (wp : u.mem.read64 (S0 e.state + 96#64) = BitVec.ofNat 64 t.p)
    (wb : u.mem.read64 (S0 e.state + 96#64 + 8#64) = BitVec.ofNat 64 t.b)
    (wf : u.mem.read64 (S0 e.state + 96#64 + 16#64) = BitVec.ofNat 64 t.form)
    (ws : u.mem.read64 (S0 e.state + 96#64 + 24#64) = BitVec.ofNat 64 sc)
    (cur : CurAt m a u st') (h : TopCall m a j t sc st') (hfix : (nodeRec (D m a) j).sszSize ≠ 0) :
    ∃ f evs' room, CallX e m a o off u j (wrapSlot t) sc (wrapState st') (kid m a j t sc st') f evs' room := by
  obtain ⟨⟨tb, tf, tsc⟩, hpos, _⟩ := Ssz.Proofs.Reference.DecodeRequests2.top_fit m a he h
  have curw : CurAt m a u (Ssz.Proofs.Reference.DecodeMeasureWrap.wrapState st') :=
    ⟨cur.pos, by rw [cur.next]; exact (Nat.mod_mod _ _).symm, fun hw => absurd hw (by rw [hw0]; decide)⟩
  have hs := child_setup (t := Ssz.Proofs.Reference.DecodeMeasureWrap.wrapSlot t)
    (st' := Ssz.Proofs.Reference.DecodeMeasureWrap.wrapState st') he A core
    (by rw [wp]; exact (Ssz.Proofs.Reference.DecodeMeasureWrap.ofNat_mod64 _).symm) wb wf ws (Nat.mod_lt _ (by decide)) tb tf tsc
    curw hpos (Nat.mod_lt _ (by decide))
  obtain ⟨room, ent, res, Crd, Cwr⟩ := child_pkg_w he hw0 hs h hfix
  have hlt := child_rank (t := t) (room := room) he hs rfl h
  suffices H : ∃ f evs', CallOut e m a o u f (mkEvent e.sha (.bl off) u :: evs') (kid m a j t sc st') ∧
      DWalk e.base e.sha 0 (calleeEnv e.base e.sha (.bl off) u
        (levelStack (fun p => u.mem.read8 p) (childArgs m a j (S0 e.state + 96#64).toNat room))).state f evs' by
    obtain ⟨f, evs', co, wk⟩ := H
    exact ⟨f, evs', room, ⟨ent, Crd, Cwr, hlt, hs, co, wk⟩⟩
  refine self_call_of_e en he A ih room core pc ho code tgt x0 x1 x2 x3 cur
    ⟨ent, fun status m'' hr => ?_, Crd, Cwr, hlt⟩ h
  have hb := res status m'' hr
  revert hb
  cases kid m a j t sc st' with
  | error c => exact id
  | ok st'' =>
    intro hb
    exact ⟨hb.1, hb.2.1, hb.2.2, fun hw => absurd hw (by rw [hw0]; decide)⟩

end

section child
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- **The callee entry of two runs is a `Pr`.** The callers are a `Pr`; at the BL of each run the state
`u_i` calls the callee with the call memory `u_i.mem` and the arguments `childArgs m₁ a j sl room` (the
same in both runs: the node address, `sl`, the cursor and `room`). Both runs have the same slot `(t, sc)`
at `sl` and the same cursor `st'` (`ChildSetup`); `hpos`: the cursor `st'.pos` lies in the encoding.
The hypotheses `tgt` to `Cwr` are those of `call_adm` for run 1; run 2 has its own `tgt`, argument
registers and `core`. The callee environments are `calleeEnv` with the stack grant `levelStack` of each
run's call memory (equal). -/
theorem child_pr_x (p : Pr e₁ e₂ m₁ m₂ a)
    {u₁ u₂ : State} {evs₁ evs₂ : List Event}
    (core₁ : Core e₁ m₁ a u₁ evs₁) (core₂ : Core e₂ m₂ a u₂ evs₂)
    {off : BitVec 64} {j sl room : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (tgt₁ : u₁.pc + off = e₁.base + BitVec.ofNat 64 5200)
    (x0₁ : u₁.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (x1₁ : u₁.readReg64 (.gpr 1#5) = BitVec.ofNat 64 ((D m₁ a).nodeAddr j))
    (x2₁ : u₁.readReg64 (.gpr 2#5) = BitVec.ofNat 64 sl)
    (x3₁ : u₁.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.cursor)
    (tgt₂ : u₂.pc + off = e₂.base + BitVec.ofNat 64 5200)
    (x0₂ : u₂.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (x1₂ : u₂.readReg64 (.gpr 1#5) = BitVec.ofNat 64 ((D m₂ a).nodeAddr j))
    (x2₂ : u₂.readReg64 (.gpr 2#5) = BitVec.ofNat 64 sl)
    (x3₂ : u₂.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.cursor)
    (hsl₁ : (S0 e₁.state + 96#64).toNat = sl) (hj : j < (D m₁ a).nodesCount)
    (hBc : 192 + levelStack (fun q => u₁.mem.read8 q) (childArgs m₁ a j sl room) ≤ levelStack m₁ a)
    (Crd : ∀ q, readable (fun q => u₁.mem.read8 q) (childArgs m₁ a j sl room) q →
      readable m₁ a q ∨ Ssz.Layout.Within sl 32 q)
    (Cwr : ∀ q, writable (fun q => u₁.mem.read8 q) (childArgs m₁ a j sl room) q → writable m₁ a q)
    (cs₁ : ChildSetup m₁ (fun q => u₁.mem.read8 q) a sl t sc st')
    (cs₂ : ChildSetup m₂ (fun q => u₂.mem.read8 q) a sl t sc st')
    (hpos : pos m₁ a ≤ st'.pos ∧ st'.pos ≤ endAddr m₁ a)
    (hent : entry (fun q => u₁.mem.read8 q) (childArgs m₁ a j sl room)) :
    Pr (calleeEnv e₁.base e₁.sha (.bl off) u₁ (levelStack (fun q => u₁.mem.read8 q) (childArgs m₁ a j sl room)))
      (calleeEnv e₂.base e₂.sha (.bl off) u₂ (levelStack (fun q => u₂.mem.read8 q) (childArgs m₁ a j sl room)))
      (fun q => u₁.mem.read8 q) (fun q => u₂.mem.read8 q) (childArgs m₁ a j sl room) :=
  child_pr_of_pos p core₁ core₂ tgt₁ x0₁ x1₁ x2₁ x3₁ tgt₂ x0₂ x1₂ x2₂ x3₂ hsl₁ hj hBc Crd Cwr cs₁ cs₂
    hpos hent

end child

/-! ## Both runs at a BL -/

section pair
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem pge_S0 (pr : Pr e₁ e₂ m₁ m₂ a) : S0 e₂.state = S0 e₁.state := by
  unfold S0; rw [pr.sp]

/-- Both runs at a BL to `ssz_decode_value`: for each run the single run `CallOut`, and the events of the
BL and of the callee (the callee's events of the two runs are the `SameEv` walks of the induction
hypothesis). `r₁` and `r₂` are the single run calls (`self_call_e` or `self_call_w_x`) with the same
child slot `(t, sc)` and cursor `st`. -/
theorem pge_pair (pr : Pr e₁ e₂ m₁ m₂ a) (ihp : IHypP m₁ a)
    {u₁ u₂ : State} {evs₁ evs₂ : List Event}
    (core₁ : Core e₁ m₁ a u₁ evs₁) (core₂ : Core e₂ m₂ a u₂ evs₂)
    {o : Nat} {off : BitVec 64}
    (pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 o) (pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 o)
    {j : Nat} {t : SlotRef} {sc : Nat} {st : DState} {R₁ R₂ : Except Nat DState}
    (tgt₁ : u₁.pc + off = e₁.base + BitVec.ofNat 64 5200) (tgt₂ : u₂.pc + off = e₂.base + BitVec.ofNat 64 5200)
    (x0₁ : u₁.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (x1₁ : u₁.readReg64 (.gpr 1#5) = BitVec.ofNat 64 ((D m₁ a).nodeAddr j))
    (x2₁ : u₁.readReg64 (.gpr 2#5) = S0 e₁.state + 96#64)
    (x3₁ : u₁.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.cursor)
    (x0₂ : u₂.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (x1₂ : u₂.readReg64 (.gpr 1#5) = BitVec.ofNat 64 ((D m₂ a).nodeAddr j))
    (x2₂ : u₂.readReg64 (.gpr 2#5) = S0 e₂.state + 96#64)
    (x3₂ : u₂.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.cursor)
    (hj : j < (D m₁ a).nodesCount) (hpos : pos m₁ a ≤ st.pos ∧ st.pos ≤ endAddr m₁ a)
    (r₁ : ∃ f evs' room, CallX e₁ m₁ a o off u₁ j t sc st R₁ f evs' room)
    (r₂ : ∃ f evs' room, CallX e₂ m₂ a o off u₂ j t sc st R₂ f evs' room) :
    ∃ f₁ f₂ L₁ L₂, CallOut e₁ m₁ a o u₁ f₁ (mkEvent e₁.sha (.bl off) u₁ :: L₁) R₁ ∧
      CallOut e₂ m₂ a o u₂ f₂ (mkEvent e₂.sha (.bl off) u₂ :: L₂) R₂ ∧
      (mkEvent e₁.sha (.bl off) u₁ :: L₁) = (mkEvent e₂.sha (.bl off) u₂ :: L₂) := by
  obtain ⟨f₁, L₁, room₁, X₁⟩ := r₁
  obtain ⟨f₂, L₂, room₂, X₂⟩ := r₂
  have hS0 := pge_S0 pr
  have haC : Ssz.Proofs.Reference.Frame.AgreeOn (DecRdN m₁ a) m₁ m₂ := fun q hq => (pr.ag q hq).symm
  obtain ⟨hS, -⟩ := nums_frame_narrow pr.he₁ haC
  have hca : childArgs m₂ a j (S0 e₂.state + 96#64).toNat room₂ =
      { childArgs m₁ a j (S0 e₁.state + 96#64).toNat room₁ with room := room₂ } := by
    unfold childArgs; rw [Ssz.Proofs.Reference.Frame.nodeAddr_same hS, hS0]
  have hB : levelStack (fun p => u₂.mem.read8 p) (childArgs m₂ a j (S0 e₂.state + 96#64).toNat room₂) =
      levelStack (fun p => u₂.mem.read8 p) (childArgs m₁ a j (S0 e₁.state + 96#64).toNat room₁) := by
    rw [levelStack_eq, levelStack_eq, hca, rank_room]
  have x2₁' : u₁.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (S0 e₁.state + 96#64).toNat := by
    rw [x2₁, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have x2₂' : u₂.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (S0 e₁.state + 96#64).toNat := by
    rw [x2₂, hS0, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hBc : 192 + levelStack (fun p => u₁.mem.read8 p) (childArgs m₁ a j (S0 e₁.state + 96#64).toNat room₁) ≤
      levelStack m₁ a := by
    rw [levelStack_eq, levelStack_eq]
    have := Nat.mul_le_mul_right 192 X₁.hlt
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have cs₂ : ChildSetup m₂ (fun q => u₂.mem.read8 q) a (S0 e₁.state + 96#64).toNat t sc st := by
    have := X₂.cs; rwa [hS0] at this
  have prc := child_pr_x pr core₁ core₂ tgt₁ x0₁ x1₁ x2₁' x3₁ tgt₂ x0₂ x1₂ x2₂' x3₂ rfl hj hBc X₁.crd X₁.cwr
    X₁.cs cs₂ hpos X₁.ent
  obtain ⟨g₁, g₂, M₁, M₂, W₁, W₂, hsame⟩ := ihp _ _ _ _ _ X₁.hlt prc
  obtain ⟨hf₁, hL₁⟩ := X₁.walk.unique W₁.1
  have w₂ := X₂.walk
  rw [hB] at w₂
  obtain ⟨hf₂, hL₂⟩ := w₂.unique W₂.1
  have hpc : u₁.pc = u₂.pc := by rw [pc₁, pc₂, pr.base]
  have usp₁ : u₁.sp = S0 e₁.state := by rw [core₁.ctx.sp, sp_T0]
  have usp₂ : u₂.sp = S0 e₂.state := by rw [core₂.ctx.sp, sp_T0]
  have hsp : u₁.sp = u₂.sp := by rw [usp₁, usp₂, hS0]
  have hne : u₁.pc + off ≠ e₁.sha := by
    rw [tgt₁]; exact Ssz.ARM64.MerkleRec.local_ne_sha (by have ts : textBytes = 10480 := rfl; omega) pr.A₁.placed
  have hev : mkEvent e₁.sha (.bl off) u₁ = mkEvent e₂.sha (.bl off) u₂ := by
    rw [← pr.sha]; exact mkEvent_bl_congr hpc hsp hne
  refine ⟨f₁, f₂, L₁, L₂, X₁.co, X₂.co, congrArg₂ List.cons hev ?_⟩
  rw [hL₁, hL₂]; exact hsame

end pair


/-! ## DE_CHILD with its events named -/

/-- The nine events of `DE_CHILD` before its BL (`o` to `o + 32`). -/
def deEvE (b S Z : BitVec 64) (o : Nat) : List Event :=
  [aev b o S true (Z + BitVec.ofNat 64 96), aev b (o + 4) S true (Z + BitVec.ofNat 64 104),
    pev b (o + 4 + 4) S, aev b (o + 4 + 4 + 4) S true (Z + BitVec.ofNat 64 112),
    aev b (o + 4 + 4 + 4 + 4) S true (Z + BitVec.ofNat 64 120), pev b (o + 4 + 4 + 4 + 4 + 4) S,
    pev b (o + 4 + 4 + 4 + 4 + 4 + 4) S, pev b (o + 4 + 4 + 4 + 4 + 4 + 4 + 4) S,
    pev b (o + 4 + 4 + 4 + 4 + 4 + 4 + 4 + 4) S]

section
variable {e : Env} {m : Bytes} {a : Args}

/-- `str r, [sp, #c]` to the child slot from `Core`. -/
theorem de_str_e (A : Adm e m a) {u : State} {evs : List Event} (core : Core e m a u evs) {o c : Nat} {r : BitVec 5}
    (hc : 96 ≤ c ∧ c + 8 ≤ 128) (pc : u.pc = e.base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.str .X64 (.gpr r) (.Offset .sp (BitVec.ofNat 64 c)))) :
    ∃ v, Seg e.base e.sha (ret e) u v [aev e.base o (T0 e).sp true (S0 e.state + BitVec.ofNat 64 c)] ∧
      Core e m a v (evs ++ [aev e.base o (T0 e).sp true (S0 e.state + BitVec.ofNat 64 c)]) ∧
      v.pc = e.base + BitVec.ofNat 64 (o + 4) ∧
      v.mem = u.mem.write64 (S0 e.state + BitVec.ofNat 64 c) (u.readReg64 (.gpr r)) ∧
      (∀ j, v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) := by
  have usp : u.sp = S0 e.state := by rw [core.ctx.sp, sp_T0]
  obtain ⟨s1N, s2N, s3N⟩ := s0_nat A
  have al : u.sp.toNat % 16 = 0 := by rw [usp]; exact s3N
  obtain ⟨v, q, cv, pv, mv, rv, _⟩ := step_str_sp (ret := ret e) core.ctx pc ho code al
    (by rw [usp]; exact canWrite_range _ _ 192 c 8 (by omega) (fun k hk => fr_cw A core.ctx hk))
    (fun p hp => by
      rw [usp] at hp
      refine Or.inr ⟨within_frame A (by omega) hp, fun hw => ?_⟩
      unfold Within at hp hw
      unfold S0 at hp hw
      bv_omega)
  rw [usp] at q mv
  refine ⟨v, q, core.ext q cv (fr_good A (by omega) o true) (fun j _ => rv j) (fun p hp => ?_), pv, mv, rv⟩
  rw [mv]
  apply read8_write64_out
  unfold Within at hp ⊢
  bv_omega


theorem de_setup_e (A : Adm e m a) {u : State} {evs : List Event} (core : Core e m a u evs) {o : Nat}
    {rp rb rs rn : BitVec 5} {f : BitVec 16} (dc : DeCode o rp rb f rs rn)
    (pc : u.pc = e.base + BitVec.ofNat 64 o) (ho : Plain o) (ho' : Plain (o + 36))
    (hs17 : rs ≠ 17#5) (hn0 : rn ≠ 0#5) (hn17 : rn ≠ 17#5) :
    ∃ v, Seg e.base e.sha (ret e) u v (deEvE e.base (T0 e).sp (S0 e.state) o) ∧
      Core e m a v (evs ++ deEvE e.base (T0 e).sp (S0 e.state) o) ∧ v.pc = e.base + BitVec.ofNat 64 (o + 36) ∧
      v.readReg64 (.gpr 0#5) = u.readReg64 (.gpr 19#5) ∧
      v.readReg64 (.gpr 1#5) = u.readReg64 (.gpr rn) ∧
      v.readReg64 (.gpr 2#5) = S0 e.state + 96#64 ∧
      v.readReg64 (.gpr 3#5) = u.readReg64 (.gpr 21#5) ∧
      v.mem.read64 (S0 e.state + 96#64) = u.readReg64 (.gpr rp) ∧
      v.mem.read64 (S0 e.state + 96#64 + 8#64) = u.readReg64 (.gpr rb) ∧
      v.mem.read64 (S0 e.state + 96#64 + 16#64) = f.zeroExtend 64 ∧
      v.mem.read64 (S0 e.state + 96#64 + 24#64) = u.readReg64 (.gpr rs) ∧
      (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 17#5 →
        v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) ∧
      (∀ p, ¬Within (S0 e.state + 96#64) 32 p → v.mem.read8 p = u.mem.read8 p) := by
  have P := fun k (hk : k ≤ 9) => de_plain ho ho' hk
  have usp : u.sp = S0 e.state := by rw [core.ctx.sp, sp_T0]
  obtain ⟨v1, s1, cr1, p1, m1, r1⟩ := de_str_e A core (c := 96) (by omega) pc ho dc.c0
  obtain ⟨v2, s2, cr2, p2, m2, r2⟩ := de_str_e A cr1 (c := 104) (by omega) p1 (P 1 (by omega)) dc.c1
  obtain ⟨v3, q3, c3, o3⟩ := step_movz (ret := ret e) cr2.ctx p2 (P 2 (by omega)) dc.c2 (by decide) (by decide)
  have cr3 := cr2.ext q3 c3 (good_pev1 A _) (fun j hj => o3.other j (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [o3.mem])
  obtain ⟨v4, s4, cr4, p4, m4, r4⟩ := de_str_e A cr3 (c := 112) (by omega) o3.pc (P 3 (by omega)) dc.c3
  obtain ⟨v5, s5, cr5, p5, m5, r5⟩ := de_str_e A cr4 (c := 120) (by omega) p4 (P 4 (by omega)) dc.c4
  obtain ⟨v6, q6, c6, o6⟩ := step_mov (ret := ret e) cr5.ctx p5 (P 5 (by omega)) dc.c5 (by decide) (by decide)
  have cr6 := cr5.ext q6 c6 (good_pev1 A _) (fun j hj => o6.other j (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [o6.mem])
  obtain ⟨v7, q7, c7, o7⟩ := step_mov (ret := ret e) cr6.ctx o6.pc (P 6 (by omega)) dc.c6 (by decide) (by decide)
  have cr7 := cr6.ext q7 c7 (good_pev1 A _) (fun j hj => o7.other j (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [o7.mem])
  obtain ⟨v8, q8, c8, o8⟩ := step_addi (ret := ret e) cr7.ctx o7.pc (P 7 (by omega)) dc.c7 (by decide) (by decide)
  have cr8 := cr7.ext q8 c8 (good_pev1 A _) (fun j hj => o8.other j (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [o8.mem])
  obtain ⟨v9, q9, c9, o9⟩ := step_mov (ret := ret e) cr8.ctx o8.pc (P 8 (by omega)) dc.c8 (by decide) (by decide)
  have cr9 := cr8.ext q9 c9 (good_pev1 A _) (fun j hj => o9.other j (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [o9.mem])
  -- registers
  have rk : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 17#5 →
      v9.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
    intro j h0 h1 h2 h3 h17
    rw [o9.other _ h3, o8.other _ h2, o7.other _ h1, o6.other _ h0, r5, r4, o3.other _ h17, r2, r1]
  have mem9 : v9.mem = (((u.mem.write64 (S0 e.state + BitVec.ofNat 64 96) (u.readReg64 (.gpr rp))).write64
      (S0 e.state + BitVec.ofNat 64 104) (u.readReg64 (.gpr rb))).write64 (S0 e.state + BitVec.ofNat 64 112)
      (f.zeroExtend 64)).write64 (S0 e.state + BitVec.ofNat 64 120) (u.readReg64 (.gpr rs)) := by
    rw [o9.mem, o8.mem, o7.mem, o6.mem, m5, m4, o3.mem, m2, m1, r4, o3.val, r1, o3.other _ hs17, r2, r1]
  refine ⟨v9, (((((((s1.trans s2).trans q3).trans s4).trans s5).trans q6).trans q7).trans q8).trans q9,
    by simpa [deEvE, List.append_assoc] using cr9, by rw [o9.pc], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    rk, ?_⟩
  · rw [o9.other _ (by decide), o8.other _ (by decide), o7.other _ (by decide), o6.val, r5, r4, o3.other _ (by decide),
      r2, r1]
  · rw [o9.other _ (by decide), o8.other _ (by decide), o7.val, o6.other _ hn0, r5, r4, o3.other _ hn17, r2, r1]
  · rw [o9.other _ (by decide), o8.val]
    show v7.sp + (0x060#12 : BitVec 12).zeroExtend 64 = S0 e.state + 96#64
    rw [c7.sp, sp_T0]; rfl
  · rw [o9.val, o8.other _ (by decide), o7.other _ (by decide), o6.other _ (by decide), r5, r4,
      o3.other _ (by decide), r2, r1]
  · rw [mem9, read64_write64_sep _ _ _ _ (by unfold Sep8; bv_omega), read64_write64_sep _ _ _ _ (by unfold Sep8; bv_omega),
      read64_write64_sep _ _ _ _ (by unfold Sep8; bv_omega), read64_write64_same]
  · rw [show S0 e.state + 96#64 + 8#64 = S0 e.state + BitVec.ofNat 64 104 by bv_omega, mem9,
      read64_write64_sep _ _ _ _ (by unfold Sep8; bv_omega), read64_write64_sep _ _ _ _ (by unfold Sep8; bv_omega),
      read64_write64_same]
  · rw [show S0 e.state + 96#64 + 16#64 = S0 e.state + BitVec.ofNat 64 112 by bv_omega, mem9,
      read64_write64_sep _ _ _ _ (by unfold Sep8; bv_omega), read64_write64_same]
  · rw [show S0 e.state + 96#64 + 24#64 = S0 e.state + BitVec.ofNat 64 120 by bv_omega, mem9, read64_write64_same]
  · intro p hp
    unfold Within at hp
    rw [mem9, read8_write64_out _ _ _ _ (by unfold Within; bv_omega), read8_write64_out _ _ _ _ (by unfold Within; bv_omega),
      read8_write64_out _ _ _ _ (by unfold Within; bv_omega), read8_write64_out _ _ _ _ (by unfold Within; bv_omega)]

/-- After the BL of `DE_CHILD` and the callee: `Core` at `o + 40`, the registers X19 to X29 and the frame
kept, the walk's verdict of the call. (The end of `de_call_any`.) -/
theorem de_finish (he : entry m a) (A : Adm e m a) {u v f : State} {evs evs1 evs' : List Event}
    {o : Nat} {off : BitVec 64} {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (cv : Core e m a v (evs ++ evs1))
    (kv : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 17#5 →
      v.readReg64 (.gpr j) = u.readReg64 (.gpr j))
    (mv : ∀ p, ¬Within (S0 e.state + 96#64) 32 p → v.mem.read8 p = u.mem.read8 p)
    (co : CallOut e m a (o + 36) v f (mkEvent e.sha (.bl off) v :: evs') (kid m a j t sc st'))
    (si : StoresIn m a st') (h : TopCall m a j t sc st') :
    Core e m a f (evs ++ (evs1 ++ (mkEvent e.sha (.bl off) v :: evs'))) ∧
      f.pc = e.base + BitVec.ofNat 64 (o + 40) ∧
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → f.readReg64 (.gpr j) = u.readReg64 (.gpr j)) ∧
      (∀ p, Within (S0 e.state + 128#64) 64 p → f.mem.read8 p = u.mem.read8 p) ∧
      (match kid m a j t sc st' with
        | .error c => (f.readReg64 (x 0)).toNat = c ∧ c ≠ 0
        | .ok st'' => f.readReg64 (x 0) = 0#64 ∧ CurAt m a f st'' ∧ StoresIn m a st'') := by
  have kept : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → f.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
    intro j h1 h2
    rw [co.kept j (Or.inr ⟨h1, h2⟩)]
    apply kv j <;> intro hj <;> subst hj <;> simp at h1
  have fr : ∀ p, Within (S0 e.state + 128#64) 64 p → f.mem.read8 p = u.mem.read8 p := by
    intro p hp
    rw [co.frame p (by unfold Within at hp ⊢; unfold S0 at hp ⊢; bv_omega)]
    exact mv p (by unfold Within at hp ⊢; bv_omega)
  refine ⟨?_, ?_, kept, fr, ?_⟩
  · have c2 := cv.ext co.seg co.ctx co.good
      (fun j hj => by rcases hj with rfl | rfl | rfl <;> exact co.kept _ (Or.inr ⟨by decide, by decide⟩))
      (fun p hp => by rw [co.frame p (by unfold Within at hp ⊢; unfold S0 at hp ⊢; bv_omega)])
    simpa only [List.append_assoc] using c2
  · rw [co.pc, show o + 36 + 4 = o + 40 by omega]
  · have r := co.res
    revert r
    cases hk : kid m a j t sc st' with
    | error c => exact id
    | ok st'' =>
      intro r
      exact ⟨r.1, r.2, call_storesIn he h hk si⟩

end

/-! ## `DE_CHILD` and its BL for two runs -/

section pairs
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- **`de_call_any` for two runs.** `DE_CHILD`, the BL and the callee of each run; the two segments have
the same own events (`Two`). Each run gets the facts of `de_call_any`. -/
theorem pge_de_call (en : ErrNZ) (cs : CallStores) (pr : Pr e₁ e₂ m₁ m₂ a) (ihp : IHypP m₁ a)
    {u₁ u₂ : State} {evs₁ evs₂ : List Event} (core₁ : Core e₁ m₁ a u₁ evs₁) (core₂ : Core e₂ m₂ a u₂ evs₂)
    {o : Nat} {rp rb rs rn : BitVec 5} {f : BitVec 16} (dc : DeCode o rp rb f rs rn)
    (pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 o) (pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 o)
    (ho : Plain o) (ho' : Plain (o + 36)) {off : BitVec 64} (cbl : instrAt (o + 36) = some (.bl off))
    (hd : BitVec.ofNat 64 (o + 36) + off = BitVec.ofNat 64 5200)
    (hs17 : rs ≠ 17#5) (hn0 : rn ≠ 0#5) (hn17 : rn ≠ 17#5)
    {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (vp₁ : u₁.readReg64 (.gpr rp) = BitVec.ofNat 64 t.p) (vb₁ : u₁.readReg64 (.gpr rb) = BitVec.ofNat 64 t.b)
    (vf : f.zeroExtend 64 = BitVec.ofNat 64 t.form) (vs₁ : u₁.readReg64 (.gpr rs) = BitVec.ofNat 64 sc)
    (vn₁ : u₁.readReg64 (.gpr rn) = BitVec.ofNat 64 ((D m₁ a).nodeAddr j))
    (vp₂ : u₂.readReg64 (.gpr rp) = BitVec.ofNat 64 t.p) (vb₂ : u₂.readReg64 (.gpr rb) = BitVec.ofNat 64 t.b)
    (vs₂ : u₂.readReg64 (.gpr rs) = BitVec.ofNat 64 sc)
    (vn₂ : u₂.readReg64 (.gpr rn) = BitVec.ofNat 64 ((D m₂ a).nodeAddr j))
    (cur₁ : CurAt m₁ a u₁ st') (si₁ : StoresIn m₁ a st') (h₁ : TopCall m₁ a j t sc st')
    (cur₂ : CurAt m₂ a u₂ st') (si₂ : StoresIn m₂ a st') (h₂ : TopCall m₂ a j t sc st') :
    ∃ g₁ g₂ L₁ L₂, Two e₁ e₂ u₁ g₁ u₂ g₂ ∧ Core e₁ m₁ a g₁ (evs₁ ++ L₁) ∧ Core e₂ m₂ a g₂ (evs₂ ++ L₂) ∧
      g₁.pc = e₁.base + BitVec.ofNat 64 (o + 40) ∧ g₂.pc = e₂.base + BitVec.ofNat 64 (o + 40) ∧
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → g₁.readReg64 (.gpr j) = u₁.readReg64 (.gpr j)) ∧
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → g₂.readReg64 (.gpr j) = u₂.readReg64 (.gpr j)) ∧
      (∀ p, Within (S0 e₁.state + 128#64) 64 p → g₁.mem.read8 p = u₁.mem.read8 p) ∧
      (∀ p, Within (S0 e₂.state + 128#64) 64 p → g₂.mem.read8 p = u₂.mem.read8 p) ∧
      (match kid m₁ a j t sc st' with
        | .error c => (g₁.readReg64 (x 0)).toNat = c ∧ c ≠ 0
        | .ok st'' => g₁.readReg64 (x 0) = 0#64 ∧ CurAt m₁ a g₁ st'' ∧ StoresIn m₁ a st'') ∧
      (match kid m₂ a j t sc st' with
        | .error c => (g₂.readReg64 (x 0)).toNat = c ∧ c ≠ 0
        | .ok st'' => g₂.readReg64 (x 0) = 0#64 ∧ CurAt m₂ a g₂ st'' ∧ StoresIn m₂ a st'') := by
  have hS0 := pge_S0 pr
  obtain ⟨v₁, sg₁, cv₁, pcv₁, x0₁, x1₁, x2₁, x3₁, wp₁, wb₁, wf₁, ws₁, kv₁, mv₁⟩ :=
    de_setup_e pr.A₁ core₁ dc pc₁ ho ho' hs17 hn0 hn17
  obtain ⟨v₂, sg₂, cv₂, pcv₂, x0₂, x1₂, x2₂, x3₂, wp₂, wb₂, wf₂, ws₂, kv₂, mv₂⟩ :=
    de_setup_e pr.A₂ core₂ dc pc₂ ho ho' hs17 hn0 hn17
  have slotSt₁ : ∀ q, Within (S0 e₁.state + 96#64) 32 q → Contract.stack e₁ q := fun q hq =>
    in_frame pr.A₁ (by unfold Within at hq; unfold S0 at hq ⊢; bv_omega)
  have slotSt₂ : ∀ q, Within (S0 e₂.state + 96#64) 32 q → Contract.stack e₂ q := fun q hq =>
    in_frame pr.A₂ (by unfold Within at hq; unfold S0 at hq ⊢; bv_omega)
  have curv₁ : CurAt m₁ a v₁ st' := curAt_keep pr.he₁ pr.A₁ cur₁ si₁ (fun q hq => mv₁ q (fun hw => hq (slotSt₁ q hw)))
  have curv₂ : CurAt m₂ a v₂ st' := curAt_keep pr.he₂ pr.A₂ cur₂ si₂ (fun q hq => mv₂ q (fun hw => hq (slotSt₂ q hw)))
  have tgt₁ : v₁.pc + off = e₁.base + BitVec.ofNat 64 5200 := by rw [pcv₁, BitVec.add_assoc, hd]
  have tgt₂ : v₂.pc + off = e₂.base + BitVec.ofNat 64 5200 := by rw [pcv₂, BitVec.add_assoc, hd]
  have haC : Ssz.Proofs.Reference.Frame.AgreeOn (DecRdN m₁ a) m₁ m₂ := fun q hq => (pr.ag q hq).symm
  obtain ⟨hS, -, -, -, -, -, -, hw⟩ := nums_frame_narrow pr.he₁ haC
  obtain ⟨hco₁, -⟩ := Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk pr.he₁ h₁
  have hj : j < (D m₁ a).nodesCount := hco₁.1.1.1
  have hj₂ : j < (D m₂ a).nodesCount := by rw [hS.nodesCount]; exact hj
  have hpos : pos m₁ a ≤ st'.pos ∧ st'.pos ≤ endAddr m₁ a := ⟨hco₁.1.2.1, hco₁.1.1.2.2.2.1⟩
  have hsz : (nodeRec (D m₂ a) j).sszSize = (nodeRec (D m₁ a) j).sszSize := by
    rw [Ssz.Proofs.Reference.Frame.nodeRec_same hS hj]
  have x2₁' : v₁.readReg64 (.gpr 2#5) = S0 e₁.state + 96#64 := x2₁
  have key : ∃ f₁ f₂ L₁ L₂, CallOut e₁ m₁ a (o + 36) v₁ f₁ (mkEvent e₁.sha (.bl off) v₁ :: L₁) (kid m₁ a j t sc st') ∧
      CallOut e₂ m₂ a (o + 36) v₂ f₂ (mkEvent e₂.sha (.bl off) v₂ :: L₂) (kid m₂ a j t sc st') ∧
      (mkEvent e₁.sha (.bl off) v₁ :: L₁) = (mkEvent e₂.sha (.bl off) v₂ :: L₂) := by
    obtain ⟨⟨tb, tf, tsc⟩, hpos₁, hfit₁⟩ := Ssz.Proofs.Reference.DecodeRequests2.top_fit m₁ a pr.he₁ h₁
    obtain ⟨⟨tb₂, tf₂, tsc₂⟩, hpos₂, hfit₂⟩ := Ssz.Proofs.Reference.DecodeRequests2.top_fit m₂ a pr.he₂ h₂
    by_cases hv : writes m₁ a = true ∨ (nodeRec (D m₁ a) j).sszSize = 0
    · have hv₂ : writes m₂ a = true ∨ (nodeRec (D m₂ a) j).sszSize = 0 := by rw [hw, hsz]; exact hv
      obtain ⟨tp, hnext⟩ := hfit₁ hv
      obtain ⟨tp₂, hnext₂⟩ := hfit₂ hv₂
      exact pge_pair pr ihp cv₁ cv₂ pcv₁ pcv₂ tgt₁ tgt₂ (by rw [x0₁, core₁.x19]) (by rw [x1₁, vn₁])
        x2₁ (by rw [x3₁, core₁.x21]) (by rw [x0₂, core₂.x19]) (by rw [x1₂, vn₂]) x2₂ (by rw [x3₂, core₂.x21])
        hj hpos
        (self_call_e en cs pr.he₁ pr.A₁ (ihB m₁ a) cv₁ pcv₁ ho' cbl tgt₁ (by rw [x0₁, core₁.x19])
          (by rw [x1₁, vn₁]) x2₁ (by rw [x3₁, core₁.x21]) (by rw [wp₁, vp₁]) (by rw [wb₁, vb₁])
          (by rw [wf₁, vf]) (by rw [ws₁, vs₁]) tp tb tf tsc curv₁ hpos₁ hnext h₁)
        (self_call_e en cs pr.he₂ pr.A₂ (ihB m₂ a) cv₂ pcv₂ ho' cbl tgt₂ (by rw [x0₂, core₂.x19])
          (by rw [x1₂, vn₂]) x2₂ (by rw [x3₂, core₂.x21]) (by rw [wp₂, vp₂]) (by rw [wb₂, vb₂])
          (by rw [wf₂, vf]) (by rw [ws₂, vs₂]) tp₂ tb₂ tf₂ tsc₂ curv₂ hpos₂ hnext₂ h₂)
    · have hv₂ : ¬(writes m₂ a = true ∨ (nodeRec (D m₂ a) j).sszSize = 0) := by rw [hw, hsz]; exact hv
      have hw0 : writes m₁ a = false := by
        cases hw' : writes m₁ a
        · rfl
        · exact absurd (Or.inl hw') hv
      have hw0₂ : writes m₂ a = false := by rw [hw]; exact hw0
      have hfix : (nodeRec (D m₁ a) j).sszSize ≠ 0 := fun h0 => hv (Or.inr h0)
      have hfix₂ : (nodeRec (D m₂ a) j).sszSize ≠ 0 := by rw [hsz]; exact hfix
      have curw₁ : CurAt m₁ a v₁ st' := curv₁
      exact pge_pair pr ihp cv₁ cv₂ pcv₁ pcv₂ tgt₁ tgt₂ (by rw [x0₁, core₁.x19]) (by rw [x1₁, vn₁])
        x2₁ (by rw [x3₁, core₁.x21]) (by rw [x0₂, core₂.x19]) (by rw [x1₂, vn₂]) x2₂ (by rw [x3₂, core₂.x21])
        hj (t := wrapSlot t) (st := wrapState st') hpos
        (self_call_w_x pr.he₁ hw0 en pr.A₁ (ihB m₁ a) cv₁ pcv₁ ho' cbl tgt₁ (by rw [x0₁, core₁.x19])
          (by rw [x1₁, vn₁]) x2₁ (by rw [x3₁, core₁.x21]) (by rw [wp₁, vp₁]) (by rw [wb₁, vb₁])
          (by rw [wf₁, vf]) (by rw [ws₁, vs₁]) curv₁ h₁ hfix)
        (self_call_w_x pr.he₂ hw0₂ en pr.A₂ (ihB m₂ a) cv₂ pcv₂ ho' cbl tgt₂ (by rw [x0₂, core₂.x19])
          (by rw [x1₂, vn₂]) x2₂ (by rw [x3₂, core₂.x21]) (by rw [wp₂, vp₂]) (by rw [wb₂, vb₂])
          (by rw [wf₂, vf]) (by rw [ws₂, vs₂]) curv₂ h₂ hfix₂)
  obtain ⟨f₁, f₂, L₁, L₂, co₁, co₂, hsm⟩ := key
  obtain ⟨c₁, p₁, k₁, r₁, m₁'⟩ := de_finish pr.he₁ pr.A₁ cv₁ kv₁ mv₁ co₁ si₁ h₁
  obtain ⟨c₂, p₂, k₂, r₂, m₂'⟩ := de_finish pr.he₂ pr.A₂ cv₂ kv₂ mv₂ co₂ si₂ h₂
  have hde : deEvE e₁.base (T0 e₁).sp (S0 e₁.state) o = deEvE e₂.base (T0 e₂).sp (S0 e₂.state) o := by
    simp only [sp_T0, pr.base, hS0]
  refine ⟨f₁, f₂, _, _, ⟨_, _, sg₁.trans co₁.seg, sg₂.trans co₂.seg, congrArg₂ List.append hde hsm⟩,
    c₁, c₂, p₁, p₂, k₁, k₂, r₁, r₂, m₁', m₂'⟩

end pairs

end Ssz.ARM64.ssz_decode_value.Pub
