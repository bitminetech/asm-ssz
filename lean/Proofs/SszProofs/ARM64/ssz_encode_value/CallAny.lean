import SszProofs.ARM64.ssz_encode_value.LoopH
import SszProofs.Reference.FrameCodecWalk

/-!
One native child call with its exact walk and return status. The result includes
the child's public trace, the reference's verdict, and memory preservation outside
the child's writable region and stack.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.ARM64.ssz_verify_merkle_proof (Keep pc_next pc_jump)
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.MerkleRec (keep_of_permInv linked_keep callee_reg callee_sp callee_mem)
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.Layout (u64At HoldsU64 HoldsBytes SlotRef slotAt descriptorAt)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure encStack)
open Ssz.Proofs.Reference.CallSite.EncodeChild (ParentCall CallFacts ChildOk)
open Ssz.Proofs.Reference.CallSite.EncodeCall (childArgs ChildSetup)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

theorem ser_call_x {Args : Type} {spec : Ssz.Contract.Spec Args} {stB : Bytes → Args → Nat} {d : Nat}
    {args : Args → List Nat} {t : State} {o : Nat} {off : BitVec 64} {bytes : Nat} {mc : Bytes} {ac : Args}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.bl off))
    (hF : ∀ j : BitVec 5, F j.toNat = true → KeptR j)
    (adm : (Ssz.ARM64.Contract.machine spec d args).admissible (calleeEnv base sha (.bl off) t bytes) mc ac)
    (callee : EqualAt spec stB (Ssz.ARM64.Contract.machine spec d args) (calleeEnv base sha (.bl off) t bytes) mc ac)
    (hW : ∀ p, spec.writable mc ac p ∨ Contract.stack (calleeEnv base sha (.bl off) t bytes) p → W p) :
    ∃ f evs, Seg base sha ret t f (mkEvent sha (.bl off) t :: evs) ∧ Ctx base sha s F W f ∧
      CallRes0 base o t f ∧
      spec.Guarantees .arm64 stB (Contract.stack (calleeEnv base sha (.bl off) t bytes)) mc ac
        (project (calleeEnv base sha (.bl off) t bytes) f evs) ∧
      (∀ p, ¬spec.writable mc ac p → ¬Contract.stack (calleeEnv base sha (.bl off) t bytes) p → f.mem.read8 p = t.mem.read8 p) ∧
      DWalk base sha 0 (calleeEnv base sha (.bl off) t bytes).state f evs := by
  have A : Admissible d (args ac) (spec.stackBound .arm64 mc ac) (spec.readable mc ac) (spec.writable mc ac)
      (calleeEnv base sha (.bl off) t bytes) mc := adm
  obtain ⟨f, evs, sg, walk, g, r⟩ := local_call_walk (ret := ret) c.running (fetch_at c pc ho code) rfl callee
  have pinv : PermInv t.mem f.mem := by
    have h := Contract.DWalk.permInv walk
    rwa [callee_mem] at h
  have unch : ∀ p, ¬spec.writable mc ac p → ¬Contract.stack (calleeEnv base sha (.bl off) t bytes) p →
      f.mem.read8 p = t.mem.read8 p := by
    intro p hw hs
    have h := g.unchanged p hw hs
    simp only [project_after] at h
    rw [h, ← A.memory p, callee_mem]
  have regs : ∀ j : BitVec 5, KeptR j → f.readReg64 (.gpr j) = t.readReg64 (.gpr j) := by
    intro j hj
    have hne : j ≠ 30#5 := by intro h; subst h; simp [KeptR] at hj
    rw [← callee_reg base sha off t bytes j hne]
    rcases hj with h18 | ⟨h1, h2⟩
    · have e : j = BitVec.ofNat 5 18 := by apply BitVec.eq_of_toNat_eq; simp [h18]
      rw [e]; exact r.2.2.2
    · have e : j = BitVec.ofNat 5 j.toNat := by apply BitVec.eq_of_toNat_eq; simp
      rw [e]; exact r.2.2.1 j.toNat h1 h2
  have fsp : f.sp = t.sp := by rw [r.2.1, callee_sp]
  have fpc : f.pc = base + BitVec.ofNat 64 (o + 4) := by
    rw [r.1, local_call_ret, pc, pc_next]
  refine ⟨f, evs, sg, ?_, ⟨fpc, regs⟩, g, unch, walk⟩
  refine ⟨?_, walk.alive, by rw [fsp]; exact c.sp, fun j hj => by rw [regs j (hF j hj)]; exact c.regs j hj,
    c.keep.trans (keep_of_permInv pinv), fun p hp => ?_⟩
  · apply linked_keep c.linked pinv A.placed.1 A.placed.2.1
    intro p hp
    apply unch p
    · intro hw; exact A.dataApart p hw hp
    · intro hs; exact (A.stackApart p hs).1 hp
  · rw [unch p (fun hw => hp (hW p (Or.inl hw))) (fun hs => hp (hW p (Or.inr hs)))]
    exact c.same p hp

end

section
variable {e : Env} {m : Bytes} {a : Args}

theorem call_any_x (he : entry m a) (A : Adm e m a) (ih : IHyp m a) {u : State} {o : Nat} {off : BitVec 64}
    {j : Nat} {t : SlotRef} {pre : ByteArray}
    (c : Ctx e.base e.sha (T0 e) F18 (WS e m a) u) (pc : u.pc = e.base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.bl off)) (tgt : u.pc + off = e.base + BitVec.ofNat 64 4880)
    (x0 : u.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (x1 : u.readReg64 (.gpr 1#5) = BitVec.ofNat 64 ((D m a).nodeAddr j))
    (x2 : u.readReg64 (.gpr 2#5) = slA e) (x3 : u.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.cursor)
    (hslot : slotAt (fun p => u.mem.read8 p) (slA e).toNat = t)
    (hcur : HoldsU64 (fun p => u.mem.read8 p) a.cursor (out m a + pre.size))
    (hc : ParentCall m a j t pre) :
    ∃ f evs cb ok, Seg e.base e.sha (ret e) u f (mkEvent e.sha (.bl off) u :: evs) ∧
      Ctx e.base e.sha (T0 e) F18 (WS e m a) f ∧ CallRes0 e.base o u f ∧
      GoodE e m a (mkEvent e.sha (.bl off) u :: evs) ∧
      evs.length ≤ 128 * (2 * (encMeasure m a - 1) * cb.size + 1) ∧
      ChildOk (descriptorAt m a.desc) m j t cb ok ∧
      cw m a j t pre = pre ++ cb ∧ pre.size + cb.size ≤ encodedLength m a ∧
      f.readReg64 (.gpr 0#5) = (if ok then 0#64 else 31#64) ∧
      (ok = true → HoldsU64 (fun p => f.mem.read8 p) a.cursor (out m a + pre.size + cb.size) ∧
        (writes m a = true → HoldsBytes (fun p => f.mem.read8 p) (out m a + pre.size) cb)) ∧
      (∀ p, ¬Ssz.Layout.Within a.cursor 8 p →
        ¬(writes m a = true ∧ Ssz.Layout.Within (out m a + pre.size) cb.size p) →
        ¬(Contract.stack e p ∧ p.toNat < (T0 e).sp.toNat) → f.mem.read8 p = u.mem.read8 p) ∧
      DWalk e.base e.sha 0 (calleeEnv e.base e.sha (.bl off) u
        (levelStack (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat))).state f evs ∧
      entry (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat) ∧
      Adm (calleeEnv e.base e.sha (.bl off) u (levelStack (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat)))
        (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat) ∧
      encMeasure (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat) < encMeasure m a := by
  obtain ⟨tsp, tspN, tal⟩ := T0_sp he A
  have h144 := stack144 he
  have room := A.stackRoom
  have slN : (slA e).toNat = (T0 e).sp.toNat + 96 := by
    unfold slA; rw [BitVec.toNat_add]; simp; omega
  have agree : ∀ p, RdV m a p → (fun p => u.mem.read8 p) p = m p := fun p hp => val8 he A c hp
  have hlen0 := Ssz.Proofs.Reference.CallSite.EncodeChild.call_len_pos he hc
  have hcf := cur_fits he
  have ho64 := out_fits he
  have hs : ChildSetup m (fun p => u.mem.read8 p) a j t (slA e).toNat pre.size := by
    refine ⟨fun p hp => agree p (Or.inl hp), fun p hp => agree p (Or.inr (Or.inr hp)), hslot, by omega,
      by unfold Ssz.Layout.Fits; omega, ?_, ?_, hcur⟩
    · refine apart_of_sep (P := fun p => ¬Contract.stack e p) (by decide) (by decide) hcf (by omega) ?_ ?_
      · intro p hp hs'; exact (A.stackApart p hs').2.1 (Or.inr (Or.inr (Or.inl hp)))
      · intro p hp h'; exact h' (slot_stack he A hp).1
    · intro hw
      refine apart_of_sep (P := fun p => ¬Contract.stack e p) hlen0 (by decide) (by omega) (by omega) ?_ ?_
      · intro p hp hs'; exact (A.stackApart p hs').2.2 (Or.inr ⟨hw, hp⟩)
      · intro p hp h'; exact h' (slot_stack he A hp).1
  obtain ⟨cb, ok, hok, hwalk, hroom, hlv, _, _, Cent, Cres, Crd, Cwr⟩ :=
    Ssz.Proofs.Reference.CallSite.EncodeChild.encode_call_child he hs hc
  obtain ⟨hslotValid, hslotSub⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.child_slot he hc
  have hAg : Ssz.Proofs.Reference.Frame.SlotAgree m (fun p => u.mem.read8 p) a.desc j t :=
    ⟨he.1.1, hslotValid, fun p hp => hs.shared p (Or.inl hp),
      fun p hp => hs.span p (hslotSub p hp)⟩
  have hS : Ssz.Proofs.Reference.Frame.DescSame (descriptorAt m a.desc) (descriptorAt (fun p => u.mem.read8 p) a.desc) :=
    Ssz.Proofs.Reference.Frame.descSame_of_agree he.1.1 (fun p hp => hs.shared p (Or.inl hp))
  have hni : nodeIndex (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat) = j := by
    show (descriptorAt (fun p => u.mem.read8 p) a.desc).nodeIndex ((descriptorAt m a.desc).nodeAddr j) = j
    rw [Ssz.Proofs.Reference.Frame.nodeIndex_same hS, Ssz.Proofs.Reference.MerkleLevels.nodeIndex_nodeAddr]
  have hmeas : encMeasure (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat) =
      Ssz.Proofs.Reference.CallSite.Measure.levelsOf (descriptorAt m a.desc) j := by
    unfold encMeasure Ssz.Proofs.Reference.CallSite.Measure.levelsOf
    rw [hni]
    show ((Ssz.Layout.Builder.info (descriptorAt (fun p => u.mem.read8 p) a.desc)
      (descriptorAt (fun p => u.mem.read8 p) a.desc).fuel j).map (·.levels)).getD 0 = _
    rw [Ssz.Proofs.Reference.Frame.fuel_same hS, Ssz.Proofs.Reference.Frame.info_same hS]
  have hlt : encMeasure (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat) + 1 ≤ encMeasure m a := by
    rw [hmeas]; exact hlv
  have hBc : 144 + levelStack (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat) ≤ levelStack m a := by
    unfold levelStack; exact Ssz.Proofs.Reference.CallSite.EncodeLevels.encStack_call hlt
  have jlt : j < (D m a).nodesCount := (Ssz.Proofs.Reference.CallSite.EncodeChild.child_slot he hc).1.1
  have nfit := (node_bytes he j jlt 0 (by omega)).1
  have usp : u.sp = (T0 e).sp := c.sp
  have adm := adm_at he A (u := u) (off := off) (j := j) c tsp tal tgt x0 x1 x2 x3 hBc nfit Crd Cwr
  have callee := ih _ _ _ (by omega) Cent adm
  have stC : ∀ p, Contract.stack (calleeEnv e.base e.sha (.bl off) u
      (levelStack (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat))) p →
      Contract.stack e p ∧ p.toNat < (T0 e).sp.toNat := by
    intro p hp
    unfold Contract.stack at hp ⊢
    rw [Ssz.ARM64.MerkleRec.callee_sp] at hp
    simp only [calleeEnv] at hp
    rw [A.stackBytes, usp, tspN] at *
    omega
  obtain ⟨f, evs, sg, cf, cr, g, unch, walk⟩ := ser_call_x (ret := ret e) c pc ho code (fun j h => f18_kept j h) adm callee
    (fun p hp => by
      rcases hp with hp | hp
      · exact Or.inl (Cwr p hp)
      · obtain ⟨h1, h2⟩ := stC p hp
        refine Or.inr ⟨h1, fun hw => ?_⟩
        unfold Within at hw; rw [← sp_T0] at hw
        have := (T0 e).sp.isLt
        bv_omega)
  have r : result (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat)
      (project (calleeEnv e.base e.sha (.bl off) u
        (levelStack (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat))) f evs).status
      (fun p => f.mem.read8 p) := g.result
  have access := Cres _ _ r
  have hx0 : f.readReg64 (.gpr 0#5) = (if ok then 0#64 else 31#64) := by
    apply BitVec.eq_of_toNat_eq
    cases ok
    · exact access.2 rfl
    · exact (access.1 rfl).1
  have ho' : out (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat) = out m a + pre.size := hcur.2
  have hElen : encodedLength (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat) = cb.size := by
    unfold encodedLength
    rw [hni, show slotRef (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat) = t from hs.slot]
    rw [show D (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat) =
      descriptorAt (fun p => u.mem.read8 p) a.desc from rfl, Ssz.Proofs.Reference.Frame.encodeWalk_frame hAg]
    exact congrArg ByteArray.size hok.2.2.2
  have hwrt : writes (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat) = writes m a := by
    have hx := ctx_fits he
    unfold writes
    show decide (u64At _ (a.ctx + 16) = 1) = decide (u64At m (a.ctx + 16) = 1)
    rw [Ssz.Proofs.Reference.Frame.u64At_same (m := m) (fun i hi => agree _ (ctxw_rdv _ (by
      have := within_offset_nat (a := a.ctx + 16) (n := 8) (k := i) (by omega) hi; rwa [ofNat_add] at this)))]
  have hne : u.pc + off ≠ e.sha := by
    rw [tgt]; exact Ssz.ARM64.MerkleRec.local_ne_sha (by have ts : textBytes = 11728 := rfl; omega) A.placed
  have gbl : GoodE e m a [mkEvent e.sha (.bl off) u] :=
    Ssz.ARM64.MerkleRec.good_bl hne rfl (by rw [usp]; exact low0' he A)
      (by rw [tgt, Ssz.ARM64.MerkleRec.name_at 4880 _ name0 (by rw [← tgt]; exact hne)]; simp)
  have hcsp : (calleeEnv e.base e.sha (.bl off) u
      (levelStack (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat))).state.sp = u.sp :=
    Ssz.ARM64.MerkleRec.callee_sp _ _ _ _ _
  have gev : GoodE e m a evs :=
    Good.of_callee (k := 144) (Bc := levelStack (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat))
      (ec := calleeEnv e.base e.sha (.bl off) u
      (levelStack (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat))) ⟨rfl, rfl, fun p hp => (stC p hp).1⟩ (fun p hp => g.reads p hp)
      (fun p hp => g.writes p hp) (fun c hc => g.calls c hc) g.stack
      (fun p h hs' => by
        rcases h with h | h
        · rcases Crd p h with h1 | h1
          · exact Or.inl h1
          · exact absurd (slot_stack he A h1).1 hs'
        · exact Or.inr (Cwr p h))
      (fun p h _ => Cwr p h) (fun c h => h) (by omega) (by rw [hcsp, usp, tsp])
      (by rw [hcsp, usp, tspN]; omega) hBc
  refine ⟨f, evs, cb, ok, sg, cf, cr, gbl.append gev, ?_, hok, hwalk, hroom, hx0,
    (fun hr => (access.1 hr).2), ?_, walk, Cent, adm, by omega⟩
  · have st := g.steps
    have hle : encMeasure (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat) ≤ encMeasure m a - 1 := by omega
    show evs.length ≤ _
    have : evs.length ≤ stepBound (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat) := st
    unfold stepBound at this
    rw [hElen] at this
    have := Nat.mul_le_mul_right cb.size (Nat.mul_le_mul_left 2 hle)
    omega
  · intro p h1 h2 h3
    apply unch p
    · rintro (h | ⟨hw, h⟩)
      · exact h1 h
      · rw [hwrt] at hw; rw [ho', hElen] at h; exact h2 ⟨hw, h⟩
    · exact fun hp => h3 (stC p hp)

end

end Ssz.ARM64.ssz_encode_value
