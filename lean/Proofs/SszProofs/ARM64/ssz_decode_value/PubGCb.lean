import SszProofs.ARM64.ssz_decode_value.PubGCa
import SszProofs.ARM64.ssz_decode_value.PubRChild
import SszProofs.ARM64.ssz_decode_value.Equal

/-!
Public trace, group C (label 20), part 2: one `DE_CHILD` call of the vector loop (one run) with the callee's
walk and the data the pair lemma `child_pr` needs.

- `dec_lcall_x`, `self_call_of_x`: copies of `dec_lcall`, `self_call_of` (SelfCall2) with the callee's `DWalk`
  as one more conclusion; `self_call_of_x` takes the child's package for an explicit `room`.
- `ihG`: the induction hypothesis `IHyp stB m a` for every call, from the proved `equalB`.
- `child_pkg0`, `child_pkg0w`: the child's package of `child_pkg`, `child_pkg_w` with `room = 0` (a fixed
  size child in place: `childRoom` is 0), write mode and measure mode.
- `de_call_c_x`: `DE_CHILD` at 5512 and its BL, from `Core` at 5512; gives the BL state with the facts of
  `child_pr`, the segments with the explicit events, the callee's walk and the verdict of the call.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At HoldsU64 SlotRef slotAt slotScope HoldsWritten)
open Ssz.Reference (DState DecChild decWalk decStep nodeRec decodeValue)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores)
open Ssz.Proofs.Reference.CallSite.DecodeChild (childArgs ChildSetup childFuel TopCall childRoom)
open Ssz.Proofs.Reference.DecodeEntry2 (AccOk RegionOf)
open Ssz.Proofs.Reference.DecodeMeasureWrap (wrapSlot wrapState)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

/-- A BL at a word of `ssz_decode_value` and the whole callee, as one segment (a copy of
`MerkleRec.step_lcall` for the `Ctx` of `ssz_value_level`). -/
theorem dec_lcall_x {Args : Type} {spec : Ssz.Contract.Spec Args} {stB : Bytes → Args → Nat} {d : Nat}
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

/-- One self call at a BL, from the child's package (`pkg`: its entry at the call memory, its result as the
walk's verdict with the cursor word `next % 2^64`, its reads and writes, its rank). `self_call` and
`self_call_w` build `pkg` for the call as the routine makes it. -/
theorem self_call_of_x (en : ErrNZ) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a)
    {u : State} {evs : List Event} {o : Nat} {off : BitVec 64} {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (core : Core e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.bl off)) (tgt : u.pc + off = e.base + BitVec.ofNat 64 5200)
    (x0 : u.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (x1 : u.readReg64 (.gpr 1#5) = BitVec.ofNat 64 ((D m a).nodeAddr j))
    (x2 : u.readReg64 (.gpr 2#5) = S0 e.state + 96#64)
    (x3 : u.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.cursor)
    (cur : CurAt m a u st') {room : Nat}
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
      DWalk e.base e.sha 0 (calleeEnv e.base e.sha (.bl off) u 0).state f evs' := by
  obtain ⟨ent, res, Crd, Cwr, hlt⟩ := pkg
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
    dec_lcall_x (ret := ret e) core.ctx pc ho code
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


end

/-- The induction hypothesis at every call: the contract's `Equal` is proved. -/
theorem ihG (m : Bytes) (a : Args) : IHyp stB m a := fun e' m' a' _ he adm => equalB e' m' a' he adm

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The child's package, write mode, `room = 0` (a fixed size child in place). -/
theorem child_pkg0 (cs : CallStores) (he : entry m a) (hw : writes m a = true) {m' : Bytes} {sl j : Nat}
    {t : SlotRef} {sc : Nat} {st' : DState} (hs : ChildSetup m m' a sl t sc st') (h : TopCall m a j t sc st')
    (hpl : t.form = Ssz.Layout.formPlace) (hfix : (nodeRec (D m a) j).sszSize ≠ 0) :
    entry m' (childArgs m a j sl 0) ∧
      (∀ status m'', result m' (childArgs m a j sl 0) status m'' →
        match kid m a j t sc st' with
        | .error c => status = c
        | .ok st'' => status = 0 ∧ HoldsU64 m'' a.cursor st''.pos ∧ HoldsU64 m'' (a.cursor + 8) st''.next ∧
          (writes m a = true → ∀ m1 : Bytes, HoldsStores m1 st'.writes →
            (∀ p, valueRegion m a p → ¬valueRegion m' (childArgs m a j sl 0) p → m'' p = m1 p) →
            HoldsStores m'' st''.writes)) ∧
      (∀ p, readable m' (childArgs m a j sl 0) p → readable m a p ∨ Ssz.Layout.Within sl 32 p) ∧
      (∀ p, writable m' (childArgs m a j sl 0) p → writable m a p) := by
  obtain ⟨v, N, hacc, ent, res, rd, wr⟩ := Ssz.Proofs.Reference.CallSite.DecodeChild.write_call he hw hs h
  have hr0 : childRoom (D m a) j t st' N = 0 := by
    unfold childRoom; rw [if_pos hpl, if_pos hfix]
  have hb0 := res
  have hk : ∀ status m'', result m' (childArgs m a j sl (childRoom (D m a) j t st' N)) status m'' →
        match kid m a j t sc st' with
        | .error c => status = c
        | .ok st'' => status = 0 ∧ HoldsU64 m'' a.cursor st''.pos ∧ HoldsU64 m'' (a.cursor + 8) st''.next ∧
          (writes m a = true → ∀ m1 : Bytes, HoldsStores m1 st'.writes →
            (∀ p, valueRegion m a p → ¬valueRegion m' (childArgs m a j sl (childRoom (D m a) j t st' N)) p →
              m'' p = m1 p) → HoldsStores m'' st''.writes) := by
    intro status m'' hr
    have hb := res status m'' hr
    obtain ⟨_, hN, hE⟩ := Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry m a he []
    obtain ⟨hle1, hle2⟩ := acc_le hN hE hacc
    have hj := (Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk he h).1.1.1.1
    have hk : ∀ st'', kid m a j t sc st' = .ok st'' →
        ∀ m1 : Bytes, HoldsStores m1 st'.writes →
          (∃ r, decodeValue (D m a) m j t sc st'.pos st'.next (endAddr m a) = .ok r ∧
            ∀ w ∈ r.writes, HoldsWritten m'' w.1 w.2) →
          (∀ p, valueRegion m a p → ¬valueRegion m' (childArgs m a j sl (childRoom (D m a) j t st' N)) p →
            m'' p = m1 p) → HoldsStores m'' st''.writes := by
      intro st'' hok m1 h1 h2 h3
      refine cs m a he hw j t sc st' v N st'' h hacc hok m1 m'' h1 h2 (fun p hp hnr => h3 p hp (fun hvr => hnr ?_))
      exact Ssz.Proofs.Reference.CallSite.DecodeChild.child_vr he.1 hs rfl hj hle1 hle2 p hvr
    revert hk
    unfold kid
    generalize decWalk (D m a) m (endAddr m a) (childFuel (D m a)) j t sc st' = W at hb ⊢
    intro hk
    cases W with
    | error c => exact hb
    | ok st'' =>
      obtain ⟨h1, h2, h3, h4⟩ := hb
      exact ⟨h1, h2, h3, fun _ m1 hm1 hun => hk st'' rfl m1 hm1 (h4 hw) hun⟩
  rw [hr0] at ent hk rd wr
  exact ⟨ent, hk, rd, wr⟩

/-- The child's package, measure mode, a fixed size child in place: `room = 0`. -/
theorem child_pkg0w (he : entry m a) (hw0 : writes m a = false) {m' : Bytes} {sl j : Nat} {t : SlotRef}
    {sc : Nat} {st' : DState} (hs : ChildSetup m m' a sl (wrapSlot t) sc (wrapState st'))
    (h : TopCall m a j t sc st') (hfix : (nodeRec (D m a) j).sszSize ≠ 0) :
    entry m' (childArgs m a j sl 0) ∧
      (∀ status m'', result m' (childArgs m a j sl 0) status m'' →
        match kid m a j t sc st' with
        | .error c => status = c
        | .ok st'' => status = 0 ∧ HoldsU64 m'' a.cursor st''.pos ∧
            u64At m'' (a.cursor + 8) = st''.next % 2 ^ 64) ∧
      (∀ p, readable m' (childArgs m a j sl 0) p → readable m a p ∨ Ssz.Layout.Within sl 32 p) ∧
      (∀ p, writable m' (childArgs m a j sl 0) p → writable m a p) := by
  obtain ⟨hco, hlev⟩ := Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk he h
  obtain ⟨ent, res, rd, wr⟩ := Ssz.Proofs.Reference.DecodeMeasureWrap.wrap_call (room := 0) he hw0 hs hco hlev hfix
  refine ⟨ent, fun status m'' hr => ?_, rd, wr⟩
  have hb := res status m'' hr
  unfold kid
  generalize decWalk (D m a) m (endAddr m a) (childFuel (D m a)) j t sc st' = W at hb ⊢
  cases W with
  | error c => exact hb
  | ok st'' =>
    obtain ⟨h1, h2, h3, h4⟩ := hb
    exact ⟨h1, h2, by rw [h4]; exact h3.2⟩

end

section
variable {e : Env} {m : Bytes} {a : Args}

/-- What `de_call_c_x` gives: the BL state `v`, the state `g` after the callee and its events `evs'`. -/
structure CCall (e : Env) (m : Bytes) (a : Args) (u : State) (evs : List Event) (off : BitVec 64) (j : Nat)
    (t : SlotRef) (sc : Nat) (st' : DState) (t0 : SlotRef) (st0 : DState) (v g : State) (evs' : List Event) : Prop where
  core : Core e m a v (evs ++ deEv e.base (T0 e).sp (S0 e.state) 5512)
  seg : Seg e.base e.sha (ret e) u v (deEv e.base (T0 e).sp (S0 e.state) 5512)
  pc : v.pc = e.base + BitVec.ofNat 64 5548
  tgt : v.pc + off = e.base + BitVec.ofNat 64 5200
  x0 : v.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx
  x1 : v.readReg64 (.gpr 1#5) = BitVec.ofNat 64 ((D m a).nodeAddr j)
  x2 : v.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (S0 e.state + 96#64).toNat
  x3 : v.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.cursor
  hj : j < (D m a).nodesCount
  hBc : 192 + levelStack (fun q => v.mem.read8 q) (childArgs m a j (S0 e.state + 96#64).toNat 0) ≤ levelStack m a
  hlt : rank (fun q => v.mem.read8 q) (childArgs m a j (S0 e.state + 96#64).toNat 0) + 1 ≤ rank m a
  Crd : ∀ q, readable (fun q => v.mem.read8 q) (childArgs m a j (S0 e.state + 96#64).toNat 0) q →
      readable m a q ∨ Ssz.Layout.Within (S0 e.state + 96#64).toNat 32 q
  Cwr : ∀ q, writable (fun q => v.mem.read8 q) (childArgs m a j (S0 e.state + 96#64).toNat 0) q → writable m a q
  ent : entry (fun q => v.mem.read8 q) (childArgs m a j (S0 e.state + 96#64).toNat 0)
  cs : ChildSetup m (fun q => v.mem.read8 q) a (S0 e.state + 96#64).toNat t0 sc st0
  hl1 : pos m a ≤ st0.pos
  hl2 : st0.pos ≤ endAddr m a
  coreG : Core e m a g (evs ++ deEv e.base (T0 e).sp (S0 e.state) 5512 ++ (mkEvent e.sha (.bl off) v :: evs'))
  segC : Seg e.base e.sha (ret e) v g (mkEvent e.sha (.bl off) v :: evs')
  walk : DWalk e.base e.sha 0 (calleeEnv e.base e.sha (.bl off) v 0).state g evs'
  pcG : g.pc = e.base + BitVec.ofNat 64 5552
  kept : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → g.readReg64 (.gpr j) = u.readReg64 (.gpr j)
  frame : ∀ p, Within (S0 e.state + 128#64) 64 p → g.mem.read8 p = u.mem.read8 p
  res : match kid m a j t sc st' with
    | .error c => (g.readReg64 (x 0)).toNat = c ∧ c ≠ 0
    | .ok st'' => g.readReg64 (x 0) = 0#64 ∧ CurAt m a g st'' ∧ StoresIn m a st''

/-- `DE_CHILD` at 5512 and its BL for one run of the vector loop. `t0`, `st0` are the slot and cursor state
of the child's setup: the walk's `t`, `st'` in write mode, `wrapSlot t`, `wrapState st'` in measure mode. -/
theorem de_call_c_x (en : ErrNZ) (cs : CallStores) (he : entry m a) (A : Adm e m a)
    {u : State} {evs : List Event} (core : Core e m a u evs)
    {off : BitVec 64} (cbl : instrAt (5512 + 36) = some (.bl off))
    (hd : BitVec.ofNat 64 (5512 + 36) + off = BitVec.ofNat 64 5200)
    {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState} {t0 : SlotRef} {st0 : DState}
    (pcu : u.pc = e.base + BitVec.ofNat 64 5512)
    (vp : u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 t.p) (vb : u.readReg64 (.gpr 23#5) = BitVec.ofNat 64 t.b)
    (vf : (0#16 : BitVec 16).zeroExtend 64 = BitVec.ofNat 64 t.form)
    (vs : u.readReg64 (.gpr 24#5) = BitVec.ofNat 64 sc)
    (vn : u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 ((D m a).nodeAddr j))
    (cur : CurAt m a u st') (si : StoresIn m a st') (h : TopCall m a j t sc st')
    (hpl : t.form = Ssz.Layout.formPlace) (hfix : (nodeRec (D m a) j).sszSize ≠ 0)
    (hw : (writes m a = true ∧ t0 = t ∧ st0 = st') ∨ (writes m a = false ∧ t0 = wrapSlot t ∧ st0 = wrapState st')) :
    ∃ v g evs', CCall e m a u evs off j t sc st' t0 st0 v g evs' := by
  have ho' : Plain (5512 + 36) := by unfold Plain; omega
  obtain ⟨v, cv, sv, pcv, x0v, x1v, x2v, x3v, wpv, wbv, wfv, wsv, kv, mv⟩ :=
    de_setup_x A core (o := 5512) (rp := 28#5) (rb := 23#5) (rs := 24#5) (rn := 26#5) (f := 0#16) dc5512 pcu
      (by unfold Plain; omega) ho' (by decide) (by decide) (by decide)
  have slotSt : ∀ q, Within (S0 e.state + 96#64) 32 q → Contract.stack e q := fun q hq =>
    in_frame A (by unfold Within at hq; unfold S0 at hq ⊢; bv_omega)
  have curv : CurAt m a v st' := curAt_keep he A cur si (fun q hq => mv q (fun hw => hq (slotSt q hw)))
  have tgt : v.pc + off = e.base + BitVec.ofNat 64 5200 := by rw [pcv, BitVec.add_assoc, hd]
  obtain ⟨⟨tb, tf, tsc⟩, hpos, hfit⟩ := Ssz.Proofs.Reference.DecodeRequests2.top_fit m a he h
  have hj : j < (D m a).nodesCount := (Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk he h).1.1.1.1
  obtain ⟨hco, _⟩ := Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk he h
  have l1 : pos m a ≤ st'.pos := hco.1.2.1
  have l2 : st'.pos ≤ endAddr m a := hco.1.1.2.2.2.1
  have wp : v.mem.read64 (S0 e.state + 96#64) = BitVec.ofNat 64 t.p := by rw [wpv, vp]
  have wb : v.mem.read64 (S0 e.state + 96#64 + 8#64) = BitVec.ofNat 64 t.b := by rw [wbv, vb]
  have wf : v.mem.read64 (S0 e.state + 96#64 + 16#64) = BitVec.ofNat 64 t.form := by rw [wfv, vf]
  have ws : v.mem.read64 (S0 e.state + 96#64 + 24#64) = BitVec.ofNat 64 sc := by rw [wsv, vs]
  have x0 : v.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx := by rw [x0v, core.x19]
  have x1 : v.readReg64 (.gpr 1#5) = BitVec.ofNat 64 ((D m a).nodeAddr j) := by rw [x1v, vn]
  have x3 : v.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.cursor := by rw [x3v, core.x21]
  -- the child's setup and package (room 0), in the two modes
  obtain ⟨hs, ent, res, Crd, Cwr, hlt, p0, p1⟩ : ChildSetup m (fun q => v.mem.read8 q) a
        (S0 e.state + 96#64).toNat t0 sc st0 ∧
      entry (fun q => v.mem.read8 q) (childArgs m a j (S0 e.state + 96#64).toNat 0) ∧
      (∀ status m'', result (fun q => v.mem.read8 q) (childArgs m a j (S0 e.state + 96#64).toNat 0) status m'' →
        match kid m a j t sc st' with
        | .error c => status = c
        | .ok st'' => status = 0 ∧ HoldsU64 m'' a.cursor st''.pos ∧ u64At m'' (a.cursor + 8) = st''.next % 2 ^ 64 ∧
          (writes m a = true → ∀ m1 : Bytes, HoldsStores m1 st'.writes →
            (∀ p, valueRegion m a p →
              ¬valueRegion (fun p => v.mem.read8 p) (childArgs m a j (S0 e.state + 96#64).toNat 0) p →
              m'' p = m1 p) → HoldsStores m'' st''.writes)) ∧
      (∀ q, readable (fun q => v.mem.read8 q) (childArgs m a j (S0 e.state + 96#64).toNat 0) q →
        readable m a q ∨ Ssz.Layout.Within (S0 e.state + 96#64).toNat 32 q) ∧
      (∀ q, writable (fun q => v.mem.read8 q) (childArgs m a j (S0 e.state + 96#64).toNat 0) q → writable m a q) ∧
      rank (fun q => v.mem.read8 q) (childArgs m a j (S0 e.state + 96#64).toNat 0) + 1 ≤ rank m a ∧
      pos m a ≤ st0.pos ∧ st0.pos ≤ endAddr m a := by
    rcases hw with ⟨hw1, rfl, rfl⟩ | ⟨hw0, rfl, rfl⟩
    · obtain ⟨tp, hnext⟩ := hfit (Or.inl hw1)
      have hs := child_setup he A cv wp wb wf ws tp tb tf tsc curv hpos hnext
      obtain ⟨ent, res, rd, wr⟩ := child_pkg0 cs he hw1 hs h hpl hfix
      refine ⟨hs, ent, fun status m'' hr => ?_, rd, wr, child_rank (room := 0) he hs rfl h, l1, l2⟩
      have hb := res status m'' hr
      revert hb
      cases kid m a j t0 sc st0 with
      | error c => exact id
      | ok st'' =>
        intro hb
        obtain ⟨h1, h2, h3, h4⟩ := hb
        exact ⟨h1, h2, by rw [h3.2, Nat.mod_eq_of_lt h3.1], h4⟩
    · have curw : CurAt m a v (wrapState st') :=
        ⟨curv.pos, by rw [curv.next]; exact (Nat.mod_mod _ _).symm, fun hw => absurd hw (by rw [hw0]; decide)⟩
      have hs := child_setup (t := wrapSlot t) (st' := wrapState st') he A cv
        (by rw [wp]; exact (Ssz.Proofs.Reference.DecodeMeasureWrap.ofNat_mod64 _).symm) wb wf ws
        (Nat.mod_lt _ (by decide)) tb tf tsc curw hpos (Nat.mod_lt _ (by decide))
      obtain ⟨ent, res, rd, wr⟩ := child_pkg0w he hw0 hs h hfix
      refine ⟨hs, ent, fun status m'' hr => ?_, rd, wr, child_rank (t := t) (room := 0) he hs rfl h, l1, l2⟩
      have hb := res status m'' hr
      revert hb
      cases kid m a j t sc st' with
      | error c => exact id
      | ok st'' =>
        intro hb
        exact ⟨hb.1, hb.2.1, hb.2.2, fun hw => absurd hw (by rw [hw0]; decide)⟩
  have hBc : 192 + levelStack (fun q => v.mem.read8 q) (childArgs m a j (S0 e.state + 96#64).toNat 0) ≤
      levelStack m a := by
    rw [levelStack_eq, levelStack_eq]
    have := Nat.mul_le_mul_right 192 hlt
    rw [Nat.add_mul, Nat.one_mul] at this
    omega
  have x2 : v.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (S0 e.state + 96#64).toNat := by
    rw [x2v, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨g, evs', co, cw⟩ := self_call_of_x (room := 0) en he A (ihG m a) (core := cv) (pc := pcv) (ho := ho')
    cbl tgt x0 x1 x2v x3 curv ⟨ent, res, Crd, Cwr, hlt⟩ h
  have cg := cv.ext co.seg co.ctx co.good
    (fun j hj => by rcases hj with rfl | rfl | rfl <;> exact co.kept _ (Or.inr ⟨by decide, by decide⟩))
    (fun p hp => by rw [co.frame p (by unfold Within at hp ⊢; unfold S0 at hp ⊢; bv_omega)])
  have kept : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → g.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
    intro j h1 h2
    rw [co.kept j (Or.inr ⟨h1, h2⟩)]
    apply kv j <;> intro hj <;> subst hj <;> simp at h1
  have fr : ∀ p, Within (S0 e.state + 128#64) 64 p → g.mem.read8 p = u.mem.read8 p := by
    intro p hp
    rw [co.frame p (by unfold Within at hp ⊢; unfold S0 at hp ⊢; bv_omega)]
    exact mv p (by unfold Within at hp ⊢; bv_omega)
  refine ⟨v, g, evs', ⟨cv, sv, pcv, tgt, x0, x1, x2, x3, hj, hBc, hlt, Crd, Cwr, ent, hs, p0, p1, cg, co.seg, cw, ?_, kept,
    fr, ?_⟩⟩
  · rw [co.pc]
  · have r := co.res
    revert r
    cases hk : kid m a j t sc st' with
    | error c => exact id
    | ok st'' =>
      intro r
      exact ⟨r.1, r.2, call_storesIn he h hk si⟩

end

end Ssz.ARM64.ssz_decode_value.Pub
