import SszProofs.ARM64.ssz_decode_value.SelfCall

/-!
`self_call`: one self call of `ssz_decode_value` at a BL at `o` of the body, from the
induction hypothesis (`IHyp stB m a`, `stB` the bound of `Paths`), with `CallOut`.

At the BL: `Core`, X0 = ctx, X1 = the child's node address, X2 = `S0 + 96` (the child
slot), X3 = cursor, the four slot words at `S0 + 96` (`p`, `b`, `form`, scope), the
cursor words of the walk state `st'` (`CurAt`), and the walk's call `TopCall m a j t sc st'`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At HoldsU64 SlotRef slotAt slotScope HoldsWritten)
open Ssz.Reference (DState DecChild decWalk decStep nodeRec decodeValue)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores)
open Ssz.Proofs.Reference.CallSite.DecodeChild (childArgs ChildSetup childFuel TopCall childRoom)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

/-- A BL at a word of `ssz_decode_value` and the whole callee, as one segment (a copy of
`MerkleRec.step_lcall` for the `Ctx` of `ssz_value_level`). -/
theorem dec_lcall_with_walk {Args : Type} {spec : Ssz.Contract.Spec Args} {stB : Bytes → Args → Nat} {d : Nat}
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


theorem dec_lcall {Args : Type} {spec : Ssz.Contract.Spec Args} {stB : Bytes → Args → Nat} {d : Nat}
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
      (∀ p, ¬spec.writable mc ac p → ¬stack (calleeEnv base sha (.bl off) t bytes) p → f.mem.read8 p = t.mem.read8 p) := by
  obtain ⟨f, evs, sg, ctx, pc', sp', regs, guarantees, unchanged, _⟩ :=
    dec_lcall_with_walk c pc ho code hF adm callee hW
  exact ⟨f, evs, sg, ctx, pc', sp', regs, guarantees, unchanged⟩
end

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The child's rank is below the caller's. -/
theorem child_rank (he : entry m a) {m' : Bytes} {sl j room : Nat} {t t0 : SlotRef} {sc : Nat} {st' st0 : DState}
    (hs : ChildSetup m m' a sl t0 sc st0) (hform : t0.form = t.form) (h : TopCall m a j t sc st') :
    rank m' (childArgs m a j sl room) + 1 ≤ rank m a := by
  obtain ⟨hco, _⟩ := Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk he h
  have hj : j < (D m a).nodesCount := hco.1.1.1
  obtain ⟨hco0, hN, _⟩ := Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry m a he []
  have hco0' : Ssz.Proofs.Reference.DecodeEntry2.CallOk (D m a) (endAddr m a) (pos m a)
      (childFuel (D m a) + 1) (nodeIndex m a) (slotRef m a) (scope m a) ⟨pos m a, next m a, []⟩ := by
    rw [← Ssz.Proofs.Reference.CallSite.DecodeChild.valueFuel_eq]; exact hco0
  have hf := Ssz.Proofs.Reference.CallSite.DecodeBounds.call_frames hN hco0' h hj
  obtain ⟨hS, hi, hr, _⟩ := Ssz.Proofs.Reference.CallSite.DecodeChild.child_nums (j := j) (room := room) he.1 hs
  have hrk : rank m' (childArgs m a j sl room) = Ssz.Proofs.Reference.CallSite.DecodeBounds.decRank (D m a) j t := by
    unfold rank Ssz.Proofs.Reference.CallSite.DecodeBounds.decRank
    rw [hi, hr]
    unfold Ssz.Proofs.Reference.CallSite.Measure.levelsOf Ssz.Proofs.Reference.CallSite.DecodeBounds.extra
    rw [hform, Ssz.Proofs.Reference.Frame.fuel_same hS, Ssz.Proofs.Reference.Frame.info_same hS,
      Ssz.Proofs.Reference.Frame.nodeRec_same hS hj]
  rw [hrk]
  have : rank m a = Ssz.Proofs.Reference.CallSite.DecodeBounds.decRank (D m a) (nodeIndex m a) (slotRef m a) := rfl
  omega

/-- The callee's admissible entry at the BL. -/
theorem call_adm (he : entry m a) (A : Adm e m a) {u : State} {evs : List Event} (core : Core e m a u evs)
    {off : BitVec 64} {j sl room : Nat} (tgt : u.pc + off = e.base + BitVec.ofNat 64 5200)
    (x0 : u.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (x1 : u.readReg64 (.gpr 1#5) = BitVec.ofNat 64 ((D m a).nodeAddr j))
    (x2 : u.readReg64 (.gpr 2#5) = BitVec.ofNat 64 sl)
    (x3 : u.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.cursor)
    (hsl : (S0 e.state + 96#64).toNat = sl) (hj : j < (D m a).nodesCount)
    (hBc : 192 + levelStack (fun p => u.mem.read8 p) (childArgs m a j sl room) ≤ levelStack m a)
    (Crd : ∀ p, readable (fun p => u.mem.read8 p) (childArgs m a j sl room) p →
      readable m a p ∨ Ssz.Layout.Within sl 32 p)
    (Cwr : ∀ p, writable (fun p => u.mem.read8 p) (childArgs m a j sl room) p → writable m a p) :
    bmachine.admissible (calleeEnv e.base e.sha (.bl off) u
      (levelStack (fun p => u.mem.read8 p) (childArgs m a j sl room)))
      (fun p => u.mem.read8 p) (childArgs m a j sl room) := by
  obtain ⟨s1, s2, s3⟩ := s0_nat A
  have slN := sl_nat A
  rw [hsl] at slN
  have room0 := A.stackRoom
  have ls := (stack192 : 192 ≤ levelStack m a)
  have usp : u.sp = S0 e.state := by rw [core.ctx.sp, sp_T0]
  have spl := e.state.sp.isLt
  have hcf : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  have hsp : u.sp = e.state.sp - BitVec.ofNat 64 192 := by rw [usp]; unfold S0; bv_omega
  have al : u.sp.toNat % 16 = 0 := by rw [usp]; exact s3
  refine Ssz.ARM64.MerkleRec.callee_adm (k := 192) (L := fun p => Ssz.Layout.Within sl 32 p)
    (Bc := levelStack (fun p => u.mem.read8 p) (childArgs m a j sl room)) (spec' := bspec) (d := 5200)
    (argsF := argList) A (keep_T0.trans core.ctx.keep) core.ctx.linked core.ctx.running ls hsp rfl hBc al
    tgt ?_ (by simp [argList]) ?_ ?_ (fun p hp => ?_) Cwr
  · intro i hi
    simp only [argList, childArgs, List.length_cons, List.length_nil] at hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
    · exact x0
    · exact x1
    · exact x2
    · exact x3
  · intro v hv
    simp only [argList, childArgs, List.mem_cons, List.mem_nil_iff, or_false] at hv
    have c1 := A.argFit a.ctx (by simp [argList])
    have c2 := (node_bytes he j hj 0 (by omega)).1
    rcases hv with h' | h' | h' | h' <;> rw [h'] <;> omega
  · intro p hp
    unfold Ssz.Layout.Within at hp
    omega
  · rcases Crd p hp with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inr h1)

/-- One self call at a BL, from the child's package (`pkg`: its entry at the call memory, its result as the
walk's verdict with the cursor word `next % 2^64`, its reads and writes, its rank). `self_call` and
`self_call_w` build `pkg` for the call as the routine makes it. -/
theorem self_call_of (en : ErrNZ) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a)
    {u : State} {evs : List Event} {o : Nat} {off : BitVec 64} {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (core : Core e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.bl off)) (tgt : u.pc + off = e.base + BitVec.ofNat 64 5200)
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
    ∃ f evs', CallOut e m a o u f (mkEvent e.sha (.bl off) u :: evs') (kid m a j t sc st') := by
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
  obtain ⟨f, evs', sg, cf, fpc, fsp, kept, g, unch⟩ :=
    dec_lcall (ret := ret e) core.ctx pc ho code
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
  refine ⟨f, evs', ⟨sg, cf, fpc, by rw [fsp], kept, gbl.append gev, ?_, ?_, ?_⟩⟩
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

/-- One self call at a BL (the routine's slot and cursor words are the walk's numbers; both below 2^64). -/
theorem self_call (en : ErrNZ) (cs : CallStores) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a)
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
    ∃ f evs', CallOut e m a o u f (mkEvent e.sha (.bl off) u :: evs') (kid m a j t sc st') := by
  have hs := child_setup he A core wp wb wf ws tp tb tf tsc cur hpos hnext
  obtain ⟨room, ent, res, Crd, Cwr⟩ := child_pkg cs he hs h
  refine self_call_of en he A ih core pc ho code tgt x0 x1 x2 x3 cur
    ⟨room, ent, fun status m'' hr => ?_, Crd, Cwr, child_rank (t := t) (room := room) he hs rfl h⟩ h
  have hb := res status m'' hr
  revert hb
  cases kid m a j t sc st' with
  | error c => exact id
  | ok st'' =>
    intro hb
    obtain ⟨h1, h2, h3, h4⟩ := hb
    exact ⟨h1, h2, by rw [h3.2, Nat.mod_eq_of_lt h3.1], h4⟩

/-- One self call at a BL in measure mode, a child of fixed size type: the slot and cursor words are the
walk's `t.p` and `st'.next` modulo 2^64 (no bound on either). -/
theorem self_call_w (he : entry m a) (hw0 : writes m a = false) (en : ErrNZ) (A : Adm e m a) (ih : IHyp stB m a)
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
    ∃ f evs', CallOut e m a o u f (mkEvent e.sha (.bl off) u :: evs') (kid m a j t sc st') := by
  obtain ⟨⟨tb, tf, tsc⟩, hpos, _⟩ := Ssz.Proofs.Reference.DecodeRequests2.top_fit m a he h
  have curw : CurAt m a u (Ssz.Proofs.Reference.DecodeMeasureWrap.wrapState st') :=
    ⟨cur.pos, by rw [cur.next]; exact (Nat.mod_mod _ _).symm, fun hw => absurd hw (by rw [hw0]; decide)⟩
  have hs := child_setup (t := Ssz.Proofs.Reference.DecodeMeasureWrap.wrapSlot t)
    (st' := Ssz.Proofs.Reference.DecodeMeasureWrap.wrapState st') he A core
    (by rw [wp]; exact (Ssz.Proofs.Reference.DecodeMeasureWrap.ofNat_mod64 _).symm) wb wf ws (Nat.mod_lt _ (by decide)) tb tf tsc
    curw hpos (Nat.mod_lt _ (by decide))
  obtain ⟨room, ent, res, Crd, Cwr⟩ := child_pkg_w he hw0 hs h hfix
  refine self_call_of en he A ih core pc ho code tgt x0 x1 x2 x3 cur
    ⟨room, ent, fun status m'' hr => ?_, Crd, Cwr, child_rank (t := t) (room := room) he hs rfl h⟩ h
  have hb := res status m'' hr
  revert hb
  cases kid m a j t sc st' with
  | error c => exact id
  | ok st'' =>
    intro hb
    exact ⟨hb.1, hb.2.1, hb.2.2, fun hw => absurd hw (by rw [hw0]; decide)⟩

/-- One self call at a BL, whatever the walk's numbers: the call is made with the slot and cursor words the
routine holds (`t.p` and `st'.next` modulo 2^64). In write mode and for a child of variable size type they
are below 2^64 (`top_fit`); for a child of fixed size type in measure mode the call is the wrapped call
(`self_call_w`). -/
theorem self_call_any (en : ErrNZ) (cs : CallStores) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a)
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
    (cur : CurAt m a u st') (h : TopCall m a j t sc st') :
    ∃ f evs', CallOut e m a o u f (mkEvent e.sha (.bl off) u :: evs') (kid m a j t sc st') := by
  obtain ⟨⟨tb, tf, tsc⟩, hpos, hfit⟩ := Ssz.Proofs.Reference.DecodeRequests2.top_fit m a he h
  by_cases hv : writes m a = true ∨ (nodeRec (D m a) j).sszSize = 0
  · obtain ⟨tp, hnext⟩ := hfit hv
    exact self_call en cs he A ih core pc ho code tgt x0 x1 x2 x3 wp wb wf ws tp tb tf tsc cur hpos hnext h
  · have hw0 : writes m a = false := by
      cases hw : writes m a
      · rfl
      · exact absurd (Or.inl hw) hv
    exact self_call_w he hw0 en A ih core pc ho code tgt x0 x1 x2 x3 wp wb wf ws cur h
      (fun h0 => hv (Or.inr h0))

end

end Ssz.ARM64.ssz_decode_value
