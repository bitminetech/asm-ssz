import SszProofs.ARM64.ssz_decode_value.Disp
import SszProofs.Reference.CallSiteDecodeWrite2
import SszProofs.Reference.CallSiteDecodeBounds
import SszProofs.Reference.FrameCodecWalk
import SszProofs.Reference.DecodeMeasureWrap

/-!
One self call of `ssz_decode_value` at a BL of the body (any of the six `DE_CHILD` sites),
from the induction hypothesis, for the path groups C to F.

- `ErrNZ`, `CallStores`: two reference facts carried as hypotheses (see the handoff note,
  "Reference requests"): a refusal code of the walk is not 0; in write mode the stores of
  the walk after a child call hold when the child's images hold and the caller's value
  region outside the child's region is kept.
- `CallOut`: the state after the BL and the callee: segment, `Ctx`, PC after the BL, SP,
  X18 to X29 kept, the guarantees of the events, at most `1 + 2 ^ (72 × rank)` events, the
  frame `[S0, S0 + 192)` kept, and the result: on a refusal of the walk's call X0 is its
  code (not 0); on acceptance X0 = 0 and the cursor words and stores of the walk after
  the call (`CurAt`).
- `child_setup`: the call memory (`ChildSetup`) from `Core`, the four slot words at
  `S0 + 96` and the cursor.
- `self_call`: the BL at `o` and the callee as one stretch with `CallOut`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At HoldsU64 SlotRef slotAt slotScope HoldsWritten)
open Ssz.Reference (DState DecChild decWalk decStep nodeRec decodeValue)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores)
open Ssz.Proofs.Reference.CallSite.DecodeChild (childArgs ChildSetup childFuel TopCall childRoom)
open Ssz.Proofs.Reference.DecodeEntry2 (AccOk RegionOf)
open Ssz.Proofs.Reference.DecodeMeasureWrap (wrapSlot wrapState)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## Reference facts carried as hypotheses -/

/-- Reference request: a refusal code of the walk is not 0 (the codes are `Status`
constants and `noCode = 2 ^ 64`). -/
def ErrNZ : Prop :=
  ∀ (D : Ssz.Layout.Descriptor) (m : Bytes) (en F i : Nat) (s : SlotRef) (sc : Nat) (st : DState) (c : Nat),
    decWalk D m en F i s sc st = .error c → c ≠ 0

/-- Reference request: write mode, the stores of the walk after a child call `(j, t, sc)`
from `st'` (an `AccOk` call for `[v, N)`) hold in `m2` when the stores before hold in `m1`,
the call's reference images hold in `m2`, and `m2` equals `m1` on the caller's value
region outside the call's region. -/
def CallStores : Prop :=
  ∀ (m : Bytes) (a : Args), entry m a → writes m a = true →
    ∀ (j : Nat) (t : SlotRef) (sc : Nat) (st' : DState) (v N : Nat) (st'' : DState),
      TopCall m a j t sc st' →
      AccOk (D m a) m (endAddr m a) (pos m a) v N (childFuel (D m a)) j t sc st' →
      kid m a j t sc st' = .ok st'' →
      ∀ m1 m2 : Bytes, HoldsStores m1 st'.writes →
        (∃ r, decodeValue (D m a) m j t sc st'.pos st'.next (endAddr m a) = .ok r ∧
          ∀ w ∈ r.writes, HoldsWritten m2 w.1 w.2) →
        (∀ p : Address, valueRegion m a p → ¬RegionOf (D m a) j t st' N p.toNat → m2 p = m1 p) →
        HoldsStores m2 st''.writes

/-! ## The state after a call -/

/-- After the BL at `o` and the callee, for the walk's verdict `R` of the call. -/
structure CallOut (e : Env) (m : Bytes) (a : Args) (o : Nat) (u f : State) (evs : List Event)
    (R : Except Nat DState) : Prop where
  seg : Seg e.base e.sha (ret e) u f evs
  ctx : Ctx e.base e.sha (T0 e) F18 (WS e m a) f
  pc : f.pc = e.base + BitVec.ofNat 64 (o + 4)
  sp : f.sp = u.sp
  kept : ∀ j : BitVec 5, Ssz.ARM64.MerkleRec.Kept j → f.readReg64 (.gpr j) = u.readReg64 (.gpr j)
  good : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a) evs
  len : evs.length ≤ 1 + 2 ^ (72 * rank m a)
  frame : ∀ p, Within (S0 e.state) 192 p → f.mem.read8 p = u.mem.read8 p
  res : match R with
    | .error c => (f.readReg64 (x 0)).toNat = c ∧ c ≠ 0
    | .ok st'' => f.readReg64 (x 0) = 0#64 ∧ CurAt m a f st''

theorem name5200 :
    ((functions.find? fun f => decide (BitVec.ofNat 64 f.offset = BitVec.ofNat 64 6448)).map (·.name)).getD "?" =
      "ssz_decode_value" := by decide +kernel

theorem apart_sep {x n y k : Nat} (hn : 0 < n) (hk : 0 < k) (hx : x + n ≤ 2 ^ 64) (hy : y + k ≤ 2 ^ 64)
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
  rw [(enter_regs e.state 192).2.2.2.2.2]
  exact ⟨fun h => enter_canRead _ _ _ _ 1 h, enter_canWrite _ _ _ _ 1⟩

/-- The frame base in numbers. -/
theorem s0_nat (A : Adm e m a) :
    (S0 e.state).toNat = e.state.sp.toNat - 192 ∧ 192 ≤ e.state.sp.toNat ∧ (S0 e.state).toNat % 16 = 0 := by
  have h1 := (stack192 : 192 ≤ levelStack m a)
  have h2 := A.stackRoom
  have h3 := A.spAligned
  unfold S0
  refine ⟨by bv_omega, by omega, by bv_omega⟩

theorem sl_nat (A : Adm e m a) : (S0 e.state + 96#64).toNat = (S0 e.state).toNat + 96 := by
  obtain ⟨h1, h2, _⟩ := s0_nat A
  rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]
  have := e.state.sp.isLt
  rw [Nat.mod_eq_of_lt (by omega)]

/-- A byte of the child slot is a byte of the frame (stack). -/
theorem slot_stack' (A : Adm e m a) {p : Address} (hp : Ssz.Layout.Within (S0 e.state + 96#64).toNat 32 p) :
    Contract.stack e p ∧ p.toNat < e.state.sp.toNat := by
  obtain ⟨h1, h2, _⟩ := s0_nat A
  have hs := sl_nat A
  have h3 := (stack192 : 192 ≤ levelStack m a)
  unfold Contract.stack; rw [A.stackBytes]
  unfold Ssz.Layout.Within at hp
  omega

/-- A byte the caller's `Ctx` keeps that is outside the stack: its entry value. -/
theorem keep_val (he : entry m a) (A : Adm e m a) {u : State}
    (c : Ctx e.base e.sha (T0 e) F18 (WS e m a) u) {p : Address} (h : RdV m a p) : u.mem.read8 p = m p := by
  rw [c.same p (rdv_not_w he A h)]
  exact read8_T0' A (rdv_not_stack A h)

theorem slot_rd (A : Adm e m a) (u : State) (k : Nat) (hk : k + 8 ≤ 32) :
    u64At (fun p => u.mem.read8 p) ((S0 e.state + 96#64).toNat + k) =
      (u.mem.read64 (S0 e.state + 96#64 + BitVec.ofNat 64 k)).toNat := by
  have hsl := sl_nat A
  obtain ⟨h1, h2, h3⟩ := s0_nat A
  have spl := e.state.sp.isLt
  rw [u64At_read64 _ u.mem (fun _ => rfl)]
  have q : BitVec.ofNat 64 ((S0 e.state + 96#64).toNat + k) = S0 e.state + 96#64 + BitVec.ofNat 64 k := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofNat, BitVec.toNat_add (S0 e.state + 96#64), BitVec.toNat_ofNat, hsl]
    omega
  rw [q]

theorem slot_at (A : Adm e m a) {u : State} {t : SlotRef}
    (wp : u.mem.read64 (S0 e.state + 96#64) = BitVec.ofNat 64 t.p)
    (wb : u.mem.read64 (S0 e.state + 96#64 + 8#64) = BitVec.ofNat 64 t.b)
    (wf : u.mem.read64 (S0 e.state + 96#64 + 16#64) = BitVec.ofNat 64 t.form)
    (tp : t.p < 2 ^ 64) (tb : t.b < 2 ^ 64) (tf : t.form < 2 ^ 64) :
    slotAt (fun p => u.mem.read8 p) (S0 e.state + 96#64).toNat = t := by
  unfold slotAt Ssz.Layout.slotP Ssz.Layout.slotB Ssz.Layout.slotForm
  have e0 := slot_rd A u 0 (by omega)
  have e8 := slot_rd A u 8 (by omega)
  have e16 := slot_rd A u 16 (by omega)
  have z : S0 e.state + 96#64 + BitVec.ofNat 64 0 = S0 e.state + 96#64 := by bv_omega
  rw [Nat.add_zero, z, wp] at e0
  rw [show BitVec.ofNat 64 8 = 8#64 from rfl, wb] at e8
  rw [show BitVec.ofNat 64 16 = 16#64 from rfl, wf] at e16
  rw [e0, e8, e16, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt tp,
    Nat.mod_eq_of_lt tb, Nat.mod_eq_of_lt tf]

theorem slot_sc (A : Adm e m a) {u : State} {sc : Nat}
    (ws : u.mem.read64 (S0 e.state + 96#64 + 24#64) = BitVec.ofNat 64 sc) (tsc : sc < 2 ^ 64) :
    slotScope (fun p => u.mem.read8 p) (S0 e.state + 96#64).toNat = sc := by
  unfold slotScope
  have e24 := slot_rd A u 24 (by omega)
  rw [show BitVec.ofNat 64 24 = 24#64 from rfl, ws] at e24
  rw [e24, BitVec.toNat_ofNat, Nat.mod_eq_of_lt tsc]

theorem cur_sl (he : entry m a) (A : Adm e m a) : Ssz.Layout.Apart a.cursor 16 (S0 e.state + 96#64).toNat 32 := by
  have hsl := sl_nat A
  obtain ⟨h1, h2, h3⟩ := s0_nat A
  have spl := e.state.sp.isLt
  have hcf : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  refine apart_sep (P := fun p => ¬Contract.stack e p) (by decide) (by decide) hcf (by rw [hsl]; omega) ?_ ?_
  · intro p hp; exact cur_not_stack A hp
  · intro p hp h'; exact h' (slot_stack' A hp).1

/-- The call memory of a child call from the state at the BL. -/
theorem child_setup (he : entry m a) (A : Adm e m a) {u : State} {evs : List Event} {t : SlotRef} {sc : Nat}
    {st' : DState} (core : Core e m a u evs)
    (wp : u.mem.read64 (S0 e.state + 96#64) = BitVec.ofNat 64 t.p)
    (wb : u.mem.read64 (S0 e.state + 96#64 + 8#64) = BitVec.ofNat 64 t.b)
    (wf : u.mem.read64 (S0 e.state + 96#64 + 16#64) = BitVec.ofNat 64 t.form)
    (ws : u.mem.read64 (S0 e.state + 96#64 + 24#64) = BitVec.ofNat 64 sc)
    (tp : t.p < 2 ^ 64) (tb : t.b < 2 ^ 64) (tf : t.form < 2 ^ 64) (tsc : sc < 2 ^ 64)
    (cur : CurAt m a u st') (hpos : st'.pos < 2 ^ 64) (hnext : st'.next < 2 ^ 64) :
    ChildSetup m (fun p => u.mem.read8 p) a (S0 e.state + 96#64).toNat t sc st' := by
  have hsl := sl_nat A
  obtain ⟨h1, h2, h3⟩ := s0_nat A
  have spl := e.state.sp.isLt
  refine ⟨fun p hp => keep_val he A core.ctx (Or.inl hp), fun p hp => keep_val he A core.ctx (Or.inr (Or.inr hp)),
    slot_at A wp wb wf tp tb tf, slot_sc A ws tsc, by rw [hsl]; omega, by unfold Ssz.Layout.Fits; rw [hsl]; omega,
    cur_sl he A, ?_, ⟨hpos, cur.pos⟩, ⟨hnext, by rw [cur.next, Nat.mod_eq_of_lt hnext]⟩⟩
  intro hw p hp hs
  exact (A.stackApart p (slot_stack' A hs).1).2.2 (Or.inr ⟨hw, hp⟩)

/-- The bounds `child_vr` asks of an `AccOk` call. -/
theorem acc_le {D : Ssz.Layout.Descriptor} {m0 : Bytes} {en pos0 v N F j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (hN : Ssz.Proofs.Reference.MerkleSeq.AllValid D) (hE : D.NoEmptyVector)
    (hacc : AccOk D m0 en pos0 v N F j t sc st') :
    (t.form = Ssz.Layout.formPlace → (nodeRec D j).sszSize = 0 → st'.next ≤ N) ∧
      (t.form ≠ Ssz.Layout.formPlace → t.p ≤ N) := by
  obtain ⟨hco, ⟨r, hr, hrN⟩, _, hin, _⟩ := hacc
  refine ⟨fun hpl h0 => ?_, fun _ => by omega⟩
  have hnx := Ssz.Proofs.Reference.DecodeEntry.next_ge_of_walk D m0 hN hE en F j t sc st' r hco.1.1 hpl hco.2 hr
  rcases hrN with h | h
  · exact absurd h0 h
  · omega

/-- The child's contract from the caller's, in both modes. -/
theorem child_pkg (cs : CallStores) (he : entry m a) {m' : Bytes} {sl j : Nat} {t : SlotRef} {sc : Nat}
    {st' : DState} (hs : ChildSetup m m' a sl t sc st') (h : TopCall m a j t sc st') :
    ∃ room, entry m' (childArgs m a j sl room) ∧
      (∀ status m'', result m' (childArgs m a j sl room) status m'' →
        match kid m a j t sc st' with
        | .error c => status = c
        | .ok st'' => status = 0 ∧ HoldsU64 m'' a.cursor st''.pos ∧ HoldsU64 m'' (a.cursor + 8) st''.next ∧
          (writes m a = true → ∀ m1 : Bytes, HoldsStores m1 st'.writes →
            (∀ p, valueRegion m a p → ¬valueRegion m' (childArgs m a j sl room) p → m'' p = m1 p) →
            HoldsStores m'' st''.writes)) ∧
      (∀ p, readable m' (childArgs m a j sl room) p → readable m a p ∨ Ssz.Layout.Within sl 32 p) ∧
      (∀ p, writable m' (childArgs m a j sl room) p → writable m a p) := by
  cases hw : writes m a with
  | false =>
    obtain ⟨ent, res, rd, wr⟩ := Ssz.Proofs.Reference.CallSite.DecodeChild.measure_call he hw hs h 0
    refine ⟨0, ent, fun status m'' hr => ?_, rd, wr⟩
    have hb := res status m'' hr
    unfold kid
    generalize decWalk (D m a) m (endAddr m a) (childFuel (D m a)) j t sc st' = W at hb ⊢
    cases W with
    | error c => exact hb
    | ok st'' => exact ⟨hb.1, hb.2.1, hb.2.2, fun h' => absurd h' (by decide)⟩
  | true =>
    obtain ⟨v, N, hacc, ent, res, rd, wr⟩ := Ssz.Proofs.Reference.CallSite.DecodeChild.write_call he hw hs h
    refine ⟨_, ent, fun status m'' hr => ?_, rd, wr⟩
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

/-- The child's contract from the caller's, measure mode, a child of fixed size type: the call is made
with the slot `wrapSlot t` and the cursor `wrapState st'` (the walk's numbers modulo 2^64), and the
result is the caller's walk verdict for the unwrapped call (`DecodeMeasureWrap.wrap_call`); the
cursor word after an accepted call is `st''.next % 2^64`. -/
theorem child_pkg_w (he : entry m a) (hw0 : writes m a = false) {m' : Bytes} {sl j : Nat} {t : SlotRef}
    {sc : Nat} {st' : DState} (hs : ChildSetup m m' a sl (wrapSlot t) sc (wrapState st'))
    (h : TopCall m a j t sc st') (hfix : (nodeRec (D m a) j).sszSize ≠ 0) :
    ∃ room, entry m' (childArgs m a j sl room) ∧
      (∀ status m'', result m' (childArgs m a j sl room) status m'' →
        match kid m a j t sc st' with
        | .error c => status = c
        | .ok st'' => status = 0 ∧ HoldsU64 m'' a.cursor st''.pos ∧
            u64At m'' (a.cursor + 8) = st''.next % 2 ^ 64) ∧
      (∀ p, readable m' (childArgs m a j sl room) p → readable m a p ∨ Ssz.Layout.Within sl 32 p) ∧
      (∀ p, writable m' (childArgs m a j sl room) p → writable m a p) := by
  obtain ⟨hco, hlev⟩ := Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk he h
  obtain ⟨ent, res, rd, wr⟩ := Ssz.Proofs.Reference.DecodeMeasureWrap.wrap_call (room := 0) he hw0 hs hco hlev hfix
  refine ⟨0, ent, fun status m'' hr => ?_, rd, wr⟩
  have hb := res status m'' hr
  unfold kid
  generalize decWalk (D m a) m (endAddr m a) (childFuel (D m a)) j t sc st' = W at hb ⊢
  cases W with
  | error c => exact hb
  | ok st'' =>
    obtain ⟨h1, h2, h3, h4⟩ := hb
    exact ⟨h1, h2, by rw [h4]; exact h3.2⟩

end

end Ssz.ARM64.ssz_decode_value
