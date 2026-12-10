import SszProofs.ARM64.ssz_decode_value.Tail
import SszProofs.Reference.DecodeEntry3

/-!
The end of one call of `ssz_decode_value` for the induction step.

- `wv m a`: the walk verdict of the call (`decWalk` at `valueFuel`, from the entry's
  cursor, no stores yet). Irreducible: a type that `whnf` could open at it would run the
  descriptor readers.
- `result_ok`, `result_err`: the contract result from the walk's verdict
  (`decodeValue_link_entry`).
- `DoneOk e m a stB u evs st`: the state `u` at label 289 (8336) after the events `evs`
  from the state after ENTER: `Ctx` (X18 kept, writes only in `Wset`), the guarantees
  of the events towards the caller (`Good`), the walk accepted with `st`, the cursor
  words `st.pos` and `st.next`, the stores of `st` in write mode, and the step count.
- `DoneErr e m a stB u evs c`: the state `u` at label 280 (8460) with X0 = `c`, the walk
  refused with `c`, X21 = cursor, the 16 bytes at `S0 + 128` equal to the cursor at entry.
- `equalAt_of_done`: `EqualAt` of the induction contract from `Done` (either end):
  ENTER, the body, the tail (label 289 or label 280), LEAVE and RET.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.Contract.DecodeValue
open Ssz.ARM64.ssz_value_level (Ctx pev)
open Ssz.ARM64.MerkleRec (pairEv)
open Ssz.Reference (DState decWalk)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The walk verdict of the call. -/
@[irreducible] def wv (m : Bytes) (a : Args) : Except Nat DState :=
  decWalk (D m a) m (endAddr m a) (Ssz.Layout.valueFuel (D m a)) (nodeIndex m a) (slotRef m a) (scope m a)
    ⟨pos m a, next m a, []⟩

section
variable {e : Env} {m : Bytes} {a : Args}

theorem result_ok (he : entry m a) {st : DState} (hw : wv m a = .ok st) {m' : Bytes}
    (h1 : Ssz.Layout.u64At m' a.cursor = st.pos) (h2 : Ssz.Layout.u64At m' (a.cursor + 8) = st.next)
    (h3 : writes m a = true → HoldsStores m' st.writes) : spec.result m a 0 m' := by
  apply Ssz.Proofs.Reference.DecodeEntry3.decodeValue_link_entry m a he
  unfold wv at hw
  rw [hw]
  exact ⟨rfl, h1, h2, h3⟩

/-- `result_ok` with the cursor word `st.next % 2^64` (an accepted walk's `next` is below 2^64). -/
theorem result_ok' (he : entry m a) {st : DState} (hw : wv m a = .ok st) {m' : Bytes}
    (h1 : Ssz.Layout.u64At m' a.cursor = st.pos) (h2 : Ssz.Layout.u64At m' (a.cursor + 8) = st.next % 2 ^ 64)
    (h3 : writes m a = true → HoldsStores m' st.writes) : spec.result m a 0 m' := by
  have hb := Ssz.Proofs.Reference.DecodeEntry3.walk_bounds_entry m a he st (by unfold wv at hw; exact hw)
  rw [Nat.mod_eq_of_lt hb.2] at h2
  exact result_ok he hw h1 h2 h3

theorem result_err (he : entry m a) {c : Nat} (hw : wv m a = .error c) (m' : Bytes) : spec.result m a c m' := by
  apply Ssz.Proofs.Reference.DecodeEntry3.decodeValue_link_entry m a he
  unfold wv at hw
  rw [hw]

abbrev Adm (e : Env) (m : Bytes) (a : Args) : Prop :=
  Admissible 6448 (argList a) (levelStack m a) (readable m a) (writable m a) e m

theorem rank_pos (m : Bytes) (a : Args) : 1 ≤ rank m a := by
  unfold rank Ssz.Proofs.Reference.CallSite.DecodeBounds.decRank Ssz.Proofs.Reference.CallSite.DecodeBounds.frames
  omega

theorem stack192 : 192 ≤ levelStack m a := by
  rw [levelStack_eq]; have := rank_pos m a; omega

theorem in_frame (A : Adm e m a) {p : BitVec 64} (h : (p - S0 e.state).toNat < 192) : Contract.stack e p := by
  have h1 := (stack192 : 192 ≤ levelStack m a)
  have h2 := A.stackRoom
  unfold Contract.stack; rw [A.stackBytes]
  unfold S0 at h
  bv_omega

theorem frame_k (A : Adm e m a) {k : Nat} (hk : k < 192) :
    Contract.stack e (e.state.sp + (0 - BitVec.ofNat 64 192) + BitVec.ofNat 64 k) := by
  apply in_frame A
  have : e.state.sp + (0 - BitVec.ofNat 64 192) + BitVec.ofNat 64 k - S0 e.state = BitVec.ofNat 64 k := by
    unfold S0; bv_omega
  rw [this, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; exact hk

theorem within_frame (A : Adm e m a) {c : Nat} (hc : c + 8 ≤ 192) {p : BitVec 64}
    (h : Within (S0 e.state + BitVec.ofNat 64 c) 8 p) : Contract.stack e p := by
  apply in_frame A
  unfold Within at h
  have : p - (S0 e.state + BitVec.ofNat 64 c) = p - S0 e.state - BitVec.ofNat 64 c := by bv_omega
  rw [this] at h
  bv_omega

theorem ready (A : Adm e m a) : EnterReady e.base e.sha 6448 192 e.state :=
  ⟨A.linked, A.running, A.pc, A.spAligned, by decide, by decide, Nat.le_trans stack192 A.stackRoom,
    fun k hk => (A.stackPerm _ (frame_k A (by omega))).2⟩

theorem low0 (A : Adm e m a) : (e.state.sp - S0 e.state).toNat ≤ levelStack m a := by
  have h1 := (stack192 : 192 ≤ levelStack m a)
  have : e.state.sp - S0 e.state = BitVec.ofNat 64 192 := by unfold S0; bv_omega
  rw [this]; exact h1

theorem frame_pair (A : Adm e m a) (c : Nat) (hc : c + 16 ≤ 192) (p : BitVec 64)
    (hp : Within (S0 e.state + BitVec.ofNat 64 c) 8 p ∨ Within (S0 e.state + BitVec.ofNat 64 c + 8#64) 8 p) :
    Contract.stack e p := by
  rcases hp with hp | hp
  · exact within_frame A (by omega) hp
  · have : S0 e.state + BitVec.ofNat 64 c + 8#64 = S0 e.state + BitVec.ofNat 64 (c + 8) := by bv_omega
    rw [this] at hp; exact within_frame A (by omega) hp

theorem good_enter (A : Adm e m a) :
    Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
      (enterTrace e.base 6448 e.state.sp 192) := by
  apply good_of_own
  have fr := frame_pair A
  have l0 := low0 A
  simp only [enterTrace, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨ownOk_pairEvent (by rw [BitVec.sub_self]; exact Nat.zero_le _) fun p hp => Or.inl (fr 0 (by omega) p
      (by
        rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
        exact hp)), ownOk_plainEvent l0, ?_, ?_, ?_, ?_, ?_⟩
  · exact ownOk_pairEvent l0 fun p hp => Or.inl (fr 16 (by omega) p hp)
  · exact ownOk_pairEvent l0 fun p hp => Or.inl (fr 32 (by omega) p hp)
  · exact ownOk_pairEvent l0 fun p hp => Or.inl (fr 48 (by omega) p hp)
  · exact ownOk_pairEvent l0 fun p hp => Or.inl (fr 64 (by omega) p hp)
  · exact ownOk_pairEvent l0 fun p hp => Or.inl (fr 80 (by omega) p hp)

theorem good_leave (A : Adm e m a) :
    Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
      (leaveTrace e.base 8468 (S0 e.state) 192) := by
  apply good_of_own
  have fr := frame_pair A
  have l0 := low0 A
  simp only [leaveTrace, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ownOk_plainEvent ?_⟩
  · exact ownOk_pairEvent l0 fun p hp => Or.inl (fr 80 (by omega) p hp)
  · exact ownOk_pairEvent l0 fun p hp => Or.inl (fr 64 (by omega) p hp)
  · exact ownOk_pairEvent l0 fun p hp => Or.inl (fr 48 (by omega) p hp)
  · exact ownOk_pairEvent l0 fun p hp => Or.inl (fr 32 (by omega) p hp)
  · exact ownOk_pairEvent l0 fun p hp => Or.inl (fr 16 (by omega) p hp)
  · exact ownOk_pairEvent l0 fun p hp => Or.inl (fr 0 (by omega) p (by simpa using hp))
  · have : e.state.sp - (S0 e.state + BitVec.ofNat 64 192) = 0#64 := by unfold S0; bv_omega
    rw [this]; exact Nat.zero_le _

theorem good_ok (A : Adm e m a) :
    Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
      (pev e.base 8336 (S0 e.state) :: pev e.base 8340 (S0 e.state) :: leaveTrace e.base 8468 (S0 e.state) 192) := by
  have g : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
      [pev e.base 8336 (S0 e.state), pev e.base 8340 (S0 e.state)] := by
    apply good_of_own
    simp only [pev, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨ownOk_plainEvent (low0 A), ownOk_plainEvent (low0 A)⟩
  exact g.append (good_leave A)

/-- The cursor bytes as two doublewords. -/
theorem cur_within {c : Nat} (hc : c + 16 ≤ 2 ^ 64) {p : BitVec 64}
    (h : Within (BitVec.ofNat 64 c + 0#64) 8 p ∨ Within (BitVec.ofNat 64 c + 0#64 + 8#64) 8 p) :
    Ssz.Layout.Within c 16 p := by
  unfold Ssz.Layout.Within; unfold Within at h
  rcases h with h | h <;> bv_omega

theorem good_err (A : Adm e m a) (hc : a.cursor + 16 ≤ 2 ^ 64) :
    Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
      (pairEv e.base 8460 (S0 e.state) false (S0 e.state + 128#64) ::
        pairEv e.base 8464 (S0 e.state) true (BitVec.ofNat 64 a.cursor + 0#64) ::
        leaveTrace e.base 8468 (S0 e.state) 192) := by
  have g : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
      [pairEv e.base 8460 (S0 e.state) false (S0 e.state + 128#64),
        pairEv e.base 8464 (S0 e.state) true (BitVec.ofNat 64 a.cursor + 0#64)] := by
    apply good_of_own
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨ownOk_pair (low0 A) fun p hp => Or.inl (frame_pair A 128 (by omega) p hp),
      ownOk_pair (low0 A) fun p hp => Or.inr (Or.inr ⟨fun _ => Or.inl (cur_within hc hp), fun h => absurd h (by decide)⟩)⟩
  exact g.append (good_leave A)

end

/-- The state at label 289 (8336) of one accepted call. -/
structure DoneOk (e : Env) (m : Bytes) (a : Args) (stB : Bytes → Args → Nat) (u : State) (evs : List Event)
    (st : DState) : Prop where
  seg : Seg e.base e.sha (ret e) (enterState e.state 192) u evs
  ctx : Ctx e.base e.sha (enterState e.state 192) F18 (Wset e (writable m a)) u
  pc : u.pc = e.base + BitVec.ofNat 64 8336
  good : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a) evs
  walk : wv m a = .ok st
  pos : Ssz.Layout.u64At (fun p => u.mem.read8 p) a.cursor = st.pos
  next : Ssz.Layout.u64At (fun p => u.mem.read8 p) (a.cursor + 8) = st.next % 2 ^ 64
  stores : writes m a = true → HoldsStores (fun p => u.mem.read8 p) st.writes
  len : evs.length + 16 ≤ stB m a

/-- The state at label 280 (8460) of one refused call, X0 the refusal code `c`. -/
structure DoneErr (e : Env) (m : Bytes) (a : Args) (stB : Bytes → Args → Nat) (u : State) (evs : List Event)
    (c : Nat) : Prop where
  seg : Seg e.base e.sha (ret e) (enterState e.state 192) u evs
  ctx : Ctx e.base e.sha (enterState e.state 192) F18 (Wset e (writable m a)) u
  pc : u.pc = e.base + BitVec.ofNat 64 8460
  good : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a) evs
  walk : wv m a = .error c
  code : (u.readReg64 (x 0)).toNat = c
  cur : u.readReg64 (.gpr 21#5) = BitVec.ofNat 64 a.cursor
  saved : ∀ k, k < 16 → u.mem.read8 (S0 e.state + 128#64 + BitVec.ofNat 64 k) =
    m (BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 k)
  len : evs.length + 16 ≤ stB m a

/-- One of the two ends of the body. -/
def Done (e : Env) (m : Bytes) (a : Args) (stB : Bytes → Args → Nat) : Prop :=
  (∃ u evs st, DoneOk e m a stB u evs st) ∨ (∃ u evs c, DoneErr e m a stB u evs c)

end Ssz.ARM64.ssz_decode_value
