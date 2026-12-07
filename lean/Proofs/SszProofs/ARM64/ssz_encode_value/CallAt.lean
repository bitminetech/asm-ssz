import SszProofs.ARM64.ssz_encode_value.Part30
import SszProofs.Reference.CallSiteEncodeChildLen
import SszProofs.Reference.FrameDescriptor

/-!
One recursive call of `ssz_encode_value` at a BL of the call, from the induction
hypothesis (`call_at`): the child slot at SP + 96, the child's arguments in X0 to X3,
`cursor.out` at the parent's plus `pre.size`, and the call named by the parent's walk
(`ParentCall`). It gives the BL and the callee as one segment with `Ctx`, the
guarantees of its events towards the parent, the child's encoding `cb` written after
`pre`, the bytes it leaves alone, and its step count.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At HoldsU64 HoldsBytes SlotRef slotAt descriptorAt)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure encStack)
open Ssz.Proofs.Reference.CallSite.EncodeChild (ParentCall CallFacts)
open Ssz.Proofs.Reference.CallSite.EncodeCall (childArgs ChildSetup)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The induction hypothesis of the step. -/
def IHyp (m : Bytes) (a : Args) : Prop :=
  ∀ e' m' a', encMeasure m' a' < encMeasure m a → entry m' a' → bmachine.admissible e' m' a' →
    EqualAt bspec stepBound bmachine e' m' a'

/-- The child slot address. -/
abbrev slA (e : Env) : BitVec 64 := (T0 e).sp + 0x60#64

theorem name0 : ((functions.find? fun f => decide (BitVec.ofNat 64 f.offset = BitVec.ofNat 64 3632)).map (·.name)).getD "?" =
    "ssz_encode_value" := by decide +kernel

theorem apart_of_sep {x n y k : Nat} (hn : 0 < n) (hk : 0 < k) (hx : x + n ≤ 2 ^ 64) (hy : y + k ≤ 2 ^ 64)
    {P : Address → Prop} (h1 : ∀ p, Ssz.Layout.Within x n p → P p) (h2 : ∀ p, Ssz.Layout.Within y k p → ¬P p) :
    Ssz.Layout.Apart x n y k := by
  unfold Ssz.Layout.Apart
  by_contra hc
  have hq : Ssz.Layout.Within x n (BitVec.ofNat 64 (max x y)) ∧ Ssz.Layout.Within y k (BitVec.ofNat 64 (max x y)) := by
    unfold Ssz.Layout.Within
    rw [toNat_ofNat_lt (by omega)]
    omega
  exact h2 _ hq.2 (h1 _ hq.1)

section
variable {e : Env} {m : Bytes} {a : Args}

theorem keep_T0 : Ssz.ARM64.ssz_verify_merkle_proof.Keep e.state.mem (T0 e).mem := fun p => by
  rw [(enter_regs e.state 144).2.2.2.2.2]
  exact ⟨fun h => enter_canRead _ _ _ _ 1 h, enter_canWrite _ _ _ _ 1⟩

theorem T0_sp (he : entry m a) (A : Adm e m a) :
    (T0 e).sp = e.state.sp - BitVec.ofNat 64 144 ∧ (T0 e).sp.toNat = e.state.sp.toNat - 144 ∧
      (T0 e).sp.toNat % 16 = 0 := by
  have h1 := Nat.le_trans (stack144 he) A.stackRoom
  have h2 := A.spAligned
  rw [sp_T0]; unfold S0
  refine ⟨by bv_omega, by bv_omega, by bv_omega⟩

theorem slot_stack (he : entry m a) (A : Adm e m a) {p : Address}
    (hp : Ssz.Layout.Within (slA e).toNat 32 p) : Contract.stack e p ∧ p.toNat < e.state.sp.toNat := by
  obtain ⟨_, ht, _⟩ := T0_sp he A
  have h1 := stack144 he
  have h2 := A.stackRoom
  have hs : (slA e).toNat = (T0 e).sp.toNat + 96 := by
    unfold slA; rw [BitVec.toNat_add]; rw [ht]; simp; omega
  unfold Contract.stack; rw [A.stackBytes]
  unfold Ssz.Layout.Within at hp
  omega

theorem args_at {u : State} {j : Nat} {sl : Nat} (x0 : u.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (x1 : u.readReg64 (.gpr 1#5) = BitVec.ofNat 64 ((D m a).nodeAddr j))
    (x2 : u.readReg64 (.gpr 2#5) = BitVec.ofNat 64 sl) (x3 : u.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.cursor) :
    ∀ i (h : i < (argList (childArgs m a j sl)).length),
      u.readReg64 (x i) = BitVec.ofNat 64 (argList (childArgs m a j sl))[i] := by
  intro i hi
  simp only [argList, childArgs, List.length_cons, List.length_nil] at hi
  rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl
  · exact x0
  · exact x1
  · exact x2
  · exact x3

theorem adm_at (he : entry m a) (A : Adm e m a) {u : State} {off : BitVec 64} {j : Nat}
    (c : Ctx e.base e.sha (T0 e) F18 (WS e m a) u) (tsp : (T0 e).sp = e.state.sp - BitVec.ofNat 64 144)
    (tal : (T0 e).sp.toNat % 16 = 0) (tgt : u.pc + off = e.base + BitVec.ofNat 64 3632)
    (x0 : u.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (x1 : u.readReg64 (.gpr 1#5) = BitVec.ofNat 64 ((D m a).nodeAddr j))
    (x2 : u.readReg64 (.gpr 2#5) = slA e) (x3 : u.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.cursor)
    (hBc : 144 + levelStack (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat) ≤ levelStack m a)
    (nfit : (D m a).nodeAddr j + 0 + 8 ≤ 2 ^ 64)
    (Crd : ∀ p, readable (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat) p →
      readable m a p ∨ Ssz.Layout.Within (slA e).toNat 32 p)
    (Cwr : ∀ p, writable (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat) p → writable m a p) :
    bmachine.admissible (calleeEnv e.base e.sha (.bl off) u
      (levelStack (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat))) (fun p => u.mem.read8 p)
      (childArgs m a j (slA e).toNat) := by
  have h144 := stack144 he
  have usp : u.sp = (T0 e).sp := c.sp
  exact
    Ssz.ARM64.MerkleRec.callee_adm (k := 144) (L := fun p => Ssz.Layout.Within (slA e).toNat 32 p)
      (Bc := levelStack (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat)) (spec' := bspec) (d := 3632)
      (argsF := argList) A
      (keep_T0.trans c.keep) c.linked c.running h144 (by rw [usp]; exact tsp) rfl hBc (by rw [usp]; exact tal)
      (by rw [tgt]) (args_at x0 x1 (by rw [x2, BitVec.ofNat_toNat, BitVec.setWidth_eq]) x3)
      (Nat.le_of_ble_eq_true rfl)
      (fun v hv => by
        simp only [argList, childArgs, List.mem_cons, List.mem_nil_iff, or_false] at hv
        have := ctx_fits he
        have := cur_fits he
        have := (slA e).isLt
        rcases hv with h | h | h | h <;> rw [h] <;> omega)
      (fun p hp => by
        have := slot_stack he A hp
        obtain ⟨_, tspN, _⟩ := T0_sp he A
        have slN : (slA e).toNat = (T0 e).sp.toNat + 96 := by
          unfold slA; rw [BitVec.toNat_add]; simp; have := A.stackRoom; omega
        unfold Ssz.Layout.Within at hp; omega)
      (fun p hp => by
        rcases Crd p hp with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inr h))
      Cwr

/-- A fixed-size child's encoding has the node's `ssz_size` bytes. -/
theorem fixed_cb_size {m : Bytes} {a : Args} (he : entry m a) {j : Nat} {t : Ssz.Layout.SlotRef} {pre cb : ByteArray}
    {p q : Nat} (ht : t = ⟨p, q, Ssz.Layout.formPlace⟩) (hc : ParentCall m a j t pre)
    (hcb : Ssz.Reference.encodeValue (descriptorAt m a.desc) m j t = .ok cb)
    {c : Ssz.Layout.TypeNode} (hn : (descriptorAt m a.desc).node? j = some c) (hs : c.sszSize ≠ 0) :
    cb.size = c.sszSize := by
  subst ht
  have hsv := (Ssz.Proofs.Reference.CallSite.EncodeChild.child_slot he hc).1
  have hw := (Ssz.Proofs.Reference.EncodeComposes.encodeComposes m a.desc j _ he.1.1 hsv.1 hsv.2.1).2.1 cb hcb
  have := Ssz.Proofs.Reference.CallSite.EncodeChild.fixed_size (allValid he)
    he.1.1.2.2.2.2.2.2.2.2.2.2.2.1 hn hs hsv.2.1
  have this' : (Ssz.Reference.encodeWalk (descriptorAt m a.desc) m j ⟨p, q, Ssz.Layout.formPlace⟩).size = c.sszSize := this
  rw [hw] at this'; exact this'

open Ssz.Proofs.Reference.CallSite.EncodeChild Ssz.Proofs.Reference in
/-- The child call at a call site of an accepted parent: the child is accepted too, and its walk
facts (`ChildOk` with `ok = true`, the room, the levels, `CallFacts`). -/
theorem encode_call_child_ok {m m' : Bytes} {a : Args} {j sl : Nat} {t : Ssz.Layout.SlotRef} {pre : ByteArray}
    (he : EntryK m a) (hs : ChildSetup m m' a j t sl pre.size) (hc : ParentCall m a j t pre) :
    ∃ cb, ChildOk (descriptorAt m a.desc) m j t cb true ∧
      Ssz.Reference.encWalk (descriptorAt m a.desc) m (fuelC (descriptorAt m a.desc)) j t pre = pre ++ cb ∧
      pre.size + cb.size ≤ encodedLength m a ∧
      CallSite.Measure.levelsOf (descriptorAt m a.desc) j + 1 ≤
        CallSite.Measure.levelsOf (descriptorAt m a.desc) (nodeIndex m a) ∧
      CallFacts m m' a j sl pre cb true := by
  obtain ⟨hx, _, _, _, hsv, _, _, _, _, _, hwo, _⟩ := id he.1
  have hdv : Ssz.Layout.DescriptorValid m a.desc := hx.1
  have hN : MerkleSeq.AllValid (descriptorAt m a.desc) := hdv.2.2.2.2.2.2.2.2.1
  have hne : (descriptorAt m a.desc).NoEmptyVector := hdv.2.2.2.2.2.2.2.2.2.2.2.1
  have hsv' : SlotValid (descriptorAt m a.desc) m (nodeIndex m a) (slotRef m a) := hsv
  obtain ⟨cb, ok, hok, hwalk, hroom, hlv, hfx, hacc⟩ := call_ok hN hne hsv' hc
  have hok1 : ok = true := hacc he.2
  subst hok1
  obtain ⟨hcv, hsub⟩ := child_slot he.1 hc
  exact ⟨cb, hok, hwalk, hroom, hlv, CallSite.EncodeCall.encode_call he.1 hs hcv hsub hok.1 hok.2.2.2 hroom
    (by omega) (fun _ => rfl)⟩

open Ssz.Proofs.Reference.CallSite.EncodeChild in
/-- A call to a fixed-size child cannot refuse. An accepted parent also entails
acceptance of every child reached by either pass. -/
theorem child_accept {m : Bytes} {a : Args} {j : Nat} {t : SlotRef} {pre : ByteArray}
    (he : entry m a) (hc : ParentCall m a j t pre)
    (hOk : (Ssz.Reference.nodeRec (descriptorAt m a.desc) j).sszSize ≠ 0 ∨
      (∃ bytes, Ssz.Reference.encodeValue (D m a) m (nodeIndex m a) (slotRef m a) = .ok bytes)) :
    ∃ bytes, Ssz.Reference.encodeValue (descriptorAt m a.desc) m j t = .ok bytes := by
  have hdv : Ssz.Layout.DescriptorValid m a.desc := he.1.1
  have hN : Ssz.Proofs.Reference.MerkleSeq.AllValid (D m a) := hdv.2.2.2.2.2.2.2.2.1
  have hne : (D m a).NoEmptyVector := hdv.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨cb, ok, hok, _, _, _, fixed, parent⟩ := call_ok hN hne (slotValid he) hc
  have h : ok = true := hOk.elim fixed parent
  subst ok
  exact ⟨cb, hok.1⟩

/-- One accepted child call at a BL. -/
theorem call_at (he : entry m a) (A : Adm e m a) (ih : IHyp m a) {u : State} {o : Nat} {off : BitVec 64}
    {j : Nat} {t : SlotRef} {pre : ByteArray}
    (c : Ctx e.base e.sha (T0 e) F18 (WS e m a) u) (pc : u.pc = e.base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.bl off)) (tgt : u.pc + off = e.base + BitVec.ofNat 64 3632)
    (x0 : u.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (x1 : u.readReg64 (.gpr 1#5) = BitVec.ofNat 64 ((D m a).nodeAddr j))
    (x2 : u.readReg64 (.gpr 2#5) = slA e) (x3 : u.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.cursor)
    (hslot : slotAt (fun p => u.mem.read8 p) (slA e).toNat = t)
    (hcur : HoldsU64 (fun p => u.mem.read8 p) a.cursor (out m a + pre.size))
    (hc : ParentCall m a j t pre)
    (hcok : ∃ bytes, Ssz.Reference.encodeValue (descriptorAt m a.desc) m j t = .ok bytes) :
    ∃ f evs cb, Seg e.base e.sha (ret e) u f (mkEvent e.sha (.bl off) u :: evs) ∧
      Ctx e.base e.sha (T0 e) F18 (WS e m a) f ∧ CallRes e.base o u f ∧
      GoodE e m a (mkEvent e.sha (.bl off) u :: evs) ∧
      evs.length ≤ 128 * (2 * (encMeasure m a - 1) * cb.size + 1) ∧
      Ssz.Reference.encodeValue (descriptorAt m a.desc) m j t = .ok cb ∧
      cw m a j t pre = pre ++ cb ∧ pre.size + cb.size ≤ encodedLength m a ∧
      HoldsU64 (fun p => f.mem.read8 p) a.cursor (out m a + pre.size + cb.size) ∧
      (writes m a = true → HoldsBytes (fun p => f.mem.read8 p) (out m a + pre.size) cb) ∧
      (∀ p, ¬Ssz.Layout.Within a.cursor 8 p →
        ¬(writes m a = true ∧ Ssz.Layout.Within (out m a + pre.size) cb.size p) →
        ¬(Contract.stack e p ∧ p.toNat < (T0 e).sp.toNat) → f.mem.read8 p = u.mem.read8 p) := by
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
  obtain ⟨cb, ok, hok, hwalk, hroom, hlv, _, _, CF⟩ :=
    Ssz.Proofs.Reference.CallSite.EncodeChild.encode_call_child he hs hc
  obtain ⟨bs, hbs⟩ := hcok
  have hOk : ok = true :=
    (Ssz.Proofs.Reference.EncodeComposes.verdict_ok_inj (hok.1.symm.trans hbs)).1
  subst ok
  obtain ⟨hcb0, _, _, _⟩ := hok
  obtain ⟨Cent, Cres, Crd, Cwr⟩ := CF
  have hcb : Ssz.Reference.encodeValue (descriptorAt m a.desc) m j t = .ok cb := by
    rw [hcb0]; rfl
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
  obtain ⟨f, evs, sg, cf, cr, g, unch⟩ := ser_call (ret := ret e) c pc ho code (fun j h => f18_kept j h) adm callee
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
  obtain ⟨st0, cur', bytes'⟩ := (Cres _ _ r).1 rfl
  have hx0 : f.readReg64 (.gpr 0#5) = 0#64 := by
    have h : (f.readReg64 (x 0)).toNat = 0 := st0
    exact BitVec.eq_of_toNat_eq h
  have ho' : out (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat) = out m a + pre.size := hcur.2
  have hElen : encodedLength (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat) = cb.size := by
    have r2 := r
    unfold result at r2
    have hcc : (childArgs m a j (slA e).toNat).cursor = a.cursor := rfl
    obtain ⟨⟨hdv, _⟩, _, _, _, hsv, _⟩ := Cent
    have hcomp := Ssz.Proofs.Reference.EncodeComposes.encodeComposes (fun p => u.mem.read8 p)
      (childArgs m a j (slA e).toNat).desc _ _ hdv hsv.1 hsv.2.1
    cases hv : Ssz.Reference.encodeValue (D (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat))
        (fun p => u.mem.read8 p) (nodeIndex (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat))
        (slotRef (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat)) with
    | error c' =>
      rw [hv] at r2
      have hr := hcomp.2.2 c' hv
      exfalso
      have h1 : (project (calleeEnv e.base e.sha (.bl off) u
          (levelStack (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat))) f evs).status = c' := r2
      rw [st0] at h1
      rw [hr] at h1
      exact absurd h1 (by decide)
    | ok bs =>
      rw [hv] at r2
      obtain ⟨_, hu, _⟩ := r2
      have e1 := hu.2; have e2 := cur'.2
      rw [ho'] at e1
      rw [hcc] at e1
      have hE : encodedLength (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat) = bs.size := by
        unfold encodedLength; exact congrArg ByteArray.size (hcomp.2.1 bs hv)
      omega
  have hwrt : writes (fun p => u.mem.read8 p) (childArgs m a j (slA e).toNat) = writes m a := by
    have hx := ctx_fits he
    unfold writes
    show decide (u64At _ (a.ctx + 16) = 1) = decide (u64At m (a.ctx + 16) = 1)
    rw [Ssz.Proofs.Reference.Frame.u64At_same (m := m) (fun i hi => agree _ (ctxw_rdv _ (by
      have := within_offset_nat (a := a.ctx + 16) (n := 8) (k := i) (by omega) hi; rwa [ofNat_add] at this)))]
  have hne : u.pc + off ≠ e.sha := by
    rw [tgt]; exact Ssz.ARM64.MerkleRec.local_ne_sha (by have ts : textBytes = 10480 := rfl; omega) A.placed
  have gbl : GoodE e m a [mkEvent e.sha (.bl off) u] :=
    Ssz.ARM64.MerkleRec.good_bl hne rfl (by rw [usp]; exact low0' he A)
      (by rw [tgt, Ssz.ARM64.MerkleRec.name_at 3632 _ name0 (by rw [← tgt]; exact hne)]; simp)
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
  refine ⟨f, evs, cb, sg, cf, ⟨cr, hx0⟩, gbl.append gev, ?_, hcb, hwalk, hroom, cur', bytes', ?_⟩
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
