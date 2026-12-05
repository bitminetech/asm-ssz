import SszProofs.ARM64.ssz_decode_value.SelfCall2
import SszProofs.ARM64.ssz_decode_value.KeepChild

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


open Ssz.Proofs.Reference.DecodePadding (resultKeep)

section
variable {e : Env} {m : Bytes} {a : Args}

private theorem self_call_of_keeping (en : ErrNZ) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a) (keep : KeepIH m a)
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
      rank (fun p => u.mem.read8 p) (childArgs m a j (S0 e.state + 96#64).toNat room) + 1 ≤ rank m a ∧
      (∀ f, resultKeep (fun p => u.mem.read8 p) (childArgs m a j (S0 e.state + 96#64).toNat room)
        (f.readReg64 (x 0)).toNat (fun p => f.mem.read8 p) →
        (∀ p, writes m a = true → valueRegion m a p →
          ¬valueRegion (fun p => u.mem.read8 p) (childArgs m a j (S0 e.state + 96#64).toNat room) p →
           f.mem.read8 p = u.mem.read8 p) →
        match kid m a j t sc st' with
        | .error _ => True
        | .ok st'' => KeepsUnstored m a f st''))
    (h : TopCall m a j t sc st') :
    ∃ f evs', CallOut e m a o u f (mkEvent e.sha (.bl off) u :: evs') (kid m a j t sc st') ∧
      (match kid m a j t sc st' with
      | .error _ => True
      | .ok st'' => KeepsUnstored m a f st'') := by
  obtain ⟨room, ent, res, Crd, Cwr, hlt, packKeep⟩ := pkg
  have hj : j < (D m a).nodesCount :=
    (Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk he h).1.1.1.1
  generalize hsl : (S0 e.state + 96#64).toNat = sl at ent res Crd Cwr hlt packKeep
  generalize hac : childArgs m a j sl room = ac at ent res Crd Cwr hlt packKeep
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
  obtain ⟨f, evs', sg, cf, fpc, fsp, kept, g, unch, walk⟩ :=
    dec_lcall_with_walk (ret := ret e) core.ctx pc ho code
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
  have outside : ∀ p, writes m a = true → valueRegion m a p → ¬valueRegion (fun p => u.mem.read8 p) ac p →
      f.mem.read8 p = u.mem.read8 p := by
    intro p hw hp hnr
    have wr := Ssz.Proofs.Reference.DecodeEntry3.writeRegion_of_entry m a he
    obtain ⟨_, hv, _⟩ := (writeRegion_iff m a).mp wr hw
    obtain ⟨n1, _, _, _⟩ := hv p hp
    apply unch p
    · rintro (hc | ⟨_, hvr⟩)
      · rw [← hac] at hc; exact n1 hc
      · exact hnr hvr
    · intro hs'
      exact (A.stackApart p (stC p hs').1).2.2 (Or.inr ⟨hw, hp⟩)
  have stronger := (keep _ _ _ (by omega) ent adm) f evs' walk
  have preservation := packKeep f stronger outside
  refine ⟨f, evs', ⟨sg, cf, fpc, by rw [fsp], kept, gbl.append gev, ?_, ?_, ?_⟩, preservation⟩
  · have hlt' : rank (fun p => u.mem.read8 p) ac < rank m a := hlt
    have hle : stB (fun p => u.mem.read8 p) ac ≤ 2 ^ (72 * rank m a) :=
      @stB_child m (fun p => u.mem.read8 p) a ac hlt'
    have len : evs'.length ≤ stB (fun p => u.mem.read8 p) ac := g.steps
    simpa only [List.length_cons, Nat.add_comm 1] using Nat.succ_le_succ (len.trans hle)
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
      exact h4 hw _ (cur.stores hw) (fun p hp hnr => outside p hw hp hnr)

theorem self_call_keeping (en : ErrNZ) (cs : CallStores) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a) (keep : KeepIH m a)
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
    (h : TopCall m a j t sc st') (before : KeepsUnstored m a u st') :
    ∃ f evs', CallOut e m a o u f (mkEvent e.sha (.bl off) u :: evs') (kid m a j t sc st') ∧
      (match kid m a j t sc st' with
      | .error _ => True
      | .ok st'' => KeepsUnstored m a f st'') := by
  have hs := child_setup he A core wp wb wf ws tp tb tf tsc cur hpos hnext
  obtain ⟨room, ent, res, Crd, Cwr⟩ := child_pkg cs he hs h
  refine self_call_of_keeping en he A ih keep core pc ho code tgt x0 x1 x2 x3 cur
    ⟨room, ent, fun status m'' hr => ?_, Crd, Cwr, child_rank (t := t) (room := room) he hs rfl h, ?_⟩ h
  swap
  · intro f result outside
    split
    · trivial
    · rename_i resultEq
      intro hw p hp absent
      exact keepsUnstored_child he hs h resultEq before result (fun q hq hn => outside q hw hq hn) hw p hp absent
  have hb := res status m'' hr
  revert hb
  cases kid m a j t sc st' with
  | error c => exact id
  | ok st'' =>
    intro hb
    obtain ⟨h1, h2, h3, h4⟩ := hb
    exact ⟨h1, h2, by rw [h3.2, Nat.mod_eq_of_lt h3.1], h4⟩


theorem self_call_any_keeping (en : ErrNZ) (cs : CallStores) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a) (keep : KeepIH m a)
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
    (cur : CurAt m a u st') (h : TopCall m a j t sc st') (before : KeepsUnstored m a u st') :
    ∃ f evs', CallOut e m a o u f (mkEvent e.sha (.bl off) u :: evs') (kid m a j t sc st') ∧
      (match kid m a j t sc st' with
      | .error _ => True
      | .ok st'' => KeepsUnstored m a f st'') := by
  obtain ⟨⟨tb, tf, tsc⟩, hpos, hfit⟩ := Ssz.Proofs.Reference.DecodeRequests2.top_fit m a he h
  by_cases hv : writes m a = true ∨ (nodeRec (D m a) j).sszSize = 0
  · obtain ⟨tp, hnext⟩ := hfit hv
    exact self_call_keeping en cs he A ih keep core pc ho code tgt x0 x1 x2 x3 wp wb wf ws tp tb tf tsc cur hpos hnext h before
  · have hw0 : writes m a = false := by
      cases hw : writes m a
      · rfl
      · exact absurd (Or.inl hw) hv
    obtain ⟨f, L, call⟩ := self_call_w he hw0 en A ih core pc ho code tgt x0 x1 x2 x3 wp wb wf ws cur h
      (fun h0 => hv (Or.inr h0))
    refine ⟨f, L, call, ?_⟩
    split
    · trivial
    · exact fun hw => absurd hw (by rw [hw0]; decide)


end
end Ssz.ARM64.ssz_decode_value
