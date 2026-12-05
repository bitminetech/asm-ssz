import SszProofs.ARM64.ssz_decode_value.PubDef
import SszProofs.ARM64.ssz_decode_value.DoneEq

/-!
Public trace, groups G and B: the tails without an event count bound.

The label statements for two runs (`J288P` ..) carry no bound on the number of events so far, so the
tail pieces cannot ask for `DoneOk.len` / `DoneErr.len`. `DoneOkN` / `DoneErrN` are `DoneOk` /
`DoneErr` without `len`; `TailOkN` / `TailErrN` are `TailOkP` / `TailErrP` for them. Both are proved
here (`tail_ok_n`, `tail_err_n`): the events of the tail are fixed by the load base and the frame base.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue
open Ssz.ARM64.ssz_value_level (Ctx pev)
open Ssz.ARM64.MerkleRec (pairEv)
open Ssz.Reference (DState decStep decFinish)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- `DoneOk` without the event count. -/
structure DoneOkN (e : Env) (m : Bytes) (a : Args) (u : State) (evs : List Event) (st : DState) : Prop where
  seg : Seg e.base e.sha (ret e) (enterState e.state 192) u evs
  ctx : Ctx e.base e.sha (enterState e.state 192) F18 (Wset e (writable m a)) u
  pc : u.pc = e.base + BitVec.ofNat 64 7088
  good : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a) evs
  walk : wv m a = .ok st
  pos : Ssz.Layout.u64At (fun p => u.mem.read8 p) a.cursor = st.pos
  next : Ssz.Layout.u64At (fun p => u.mem.read8 p) (a.cursor + 8) = st.next % 2 ^ 64
  stores : writes m a = true → HoldsStores (fun p => u.mem.read8 p) st.writes

/-- `DoneErr` without the event count. -/
structure DoneErrN (e : Env) (m : Bytes) (a : Args) (u : State) (evs : List Event) (c : Nat) : Prop where
  seg : Seg e.base e.sha (ret e) (enterState e.state 192) u evs
  ctx : Ctx e.base e.sha (enterState e.state 192) F18 (Wset e (writable m a)) u
  pc : u.pc = e.base + BitVec.ofNat 64 7212
  good : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a) evs
  walk : wv m a = .error c
  code : (u.readReg64 (x 0)).toNat = c
  cur : u.readReg64 (.gpr 21#5) = BitVec.ofNat 64 a.cursor
  saved : ∀ k, k < 16 → u.mem.read8 (S0 e.state + 128#64 + BitVec.ofNat 64 k) =
    m (BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 k)

/-- Label 289, accepted: the rest of both runs. -/
def TailOkN : Prop :=
  ∀ e₁ e₂ m₁ m₂ a, Pr e₁ e₂ m₁ m₂ a → ∀ u₁ evs₁ u₂ evs₂ st,
    DoneOkN e₁ m₁ a u₁ evs₁ st → DoneOkN e₂ m₂ a u₂ evs₂ st → RestTwo e₁ e₂ u₁ u₂

/-- Label 280, refused with status `c`: the rest of both runs. -/
def TailErrN : Prop :=
  ∀ e₁ e₂ m₁ m₂ a, Pr e₁ e₂ m₁ m₂ a → ∀ u₁ evs₁ u₂ evs₂ c,
    DoneErrN e₁ m₁ a u₁ evs₁ c → DoneErrN e₂ m₂ a u₂ evs₂ c → RestTwo e₁ e₂ u₁ u₂

/-- The events of the tail at 7088. -/
def tailOkEv (base S : BitVec 64) : List Event :=
  pev base 7088 S :: pev base 7092 S :: leaveTrace base 7220 S 192

/-- The events of the tail at 7212. -/
def tailErrEv (base S : BitVec 64) (cur : Nat) : List Event :=
  pairEv base 7212 S false (S + 128#64) :: pairEv base 7216 S true (BitVec.ofNat 64 cur + 0#64) ::
    leaveTrace base 7220 S 192

section
variable {e : Env} {m : Bytes} {a : Args}

theorem tail_frames (A : Adm e m a) :
    (∀ p, Within (S0 e.state) 96 p → ¬Wset e (writable m a) p) ∧
    (∀ k, k < 96 → e.state.mem.canRead (S0 e.state + BitVec.ofNat 64 k) 1 = true) ∧
    (S0 e.state).toNat % 16 = 0 := by
  refine ⟨?_, fun k hk => (A.stackPerm _ (frame_k A (by omega))).1, ?_⟩
  · intro p hp hw
    have hs : Contract.stack e p := in_frame A (by unfold Within at hp; omega)
    rcases hw with hw | ⟨_, hn⟩
    · exact (A.stackApart p hs).2.2 hw
    · exact hn hp
  · have h1 := A.spAligned; have h2 := Nat.le_trans stack192 A.stackRoom
    unfold S0; bv_omega

/-- The walk of the tail at 7088: the events are fixed by the load base and the frame base. -/
theorem tail_ok_walk (A : Adm e m a) {u : State} {evs : List Event} {st : DState} (D : DoneOkN e m a u evs st) :
    ∃ fin, Walk e.base e.sha (ret e) u fin (tailOkEv e.base (S0 e.state)) := by
  obtain ⟨fo, fr, al⟩ := tail_frames A
  obtain ⟨fin, tw, -⟩ := tail_ok (F := F18) D.ctx D.pc (by decide) rfl fo fr al
  exact ⟨fin, tw⟩

/-- The walk of the tail at 7212. -/
theorem tail_err_walk (he : entry m a) (A : Adm e m a) {u : State} {evs : List Event} {c : Nat}
    (D : DoneErrN e m a u evs c) :
    ∃ fin, Walk e.base e.sha (ret e) u fin (tailErrEv e.base (S0 e.state) a.cursor) := by
  obtain ⟨fo, fr, al⟩ := tail_frames A
  have hc : a.cursor + 16 ≤ 2 ^ 64 := by
    obtain ⟨_, _, _, _, _, h, _⟩ := he
    exact h
  have e8 : BitVec.ofNat 64 a.cursor + 0#64 + 8#64 = BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 8 := by
    bv_omega
  have cw : ∀ j, j + 8 ≤ 16 → u.mem.canWrite (BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 j) 8 = true :=
    fun j hj => canWrite_range _ _ 16 j 8 hj (fun k hk => cur_wr_u A hc D.ctx hk)
  have lr : ∀ j, j + 8 ≤ 192 → u.mem.canRead (S0 e.state + BitVec.ofNat 64 j) 8 = true :=
    fun j hj => canRead_range _ _ 192 j 8 hj (fun k hk => frame_rd_u A D.ctx hk)
  have l8 : S0 e.state + 128#64 + 8#64 = S0 e.state + BitVec.ofNat 64 136 := by bv_omega
  obtain ⟨fin, tw, -⟩ :=
    tail_err D.ctx D.pc rfl rfl rfl fo fr al D.cur (lr 128 (by omega)) (by rw [l8]; exact lr 136 (by omega))
      (cw 0 (by omega)) (by rw [e8]; exact cw 8 (by omega))
      (fun p hp => Or.inl (Or.inl (cur_within hc hp)))
  exact ⟨fin, tw⟩

end

theorem tail_ok_n : TailOkN := by
  intro e₁ e₂ m₁ m₂ a pr u₁ evs₁ u₂ evs₂ st D₁ D₂
  obtain ⟨f₁, w₁⟩ := tail_ok_walk pr.A₁ D₁
  obtain ⟨f₂, w₂⟩ := tail_ok_walk pr.A₂ D₂
  have hS : S0 e₂.state = S0 e₁.state := by unfold S0; rw [pr.sp]
  have h : tailOkEv e₂.base (S0 e₂.state) = tailOkEv e₁.base (S0 e₁.state) := by rw [hS, pr.base]
  rw [h] at w₂
  exact RestTwo.of_eq w₁ w₂

theorem tail_err_n : TailErrN := by
  intro e₁ e₂ m₁ m₂ a pr u₁ evs₁ u₂ evs₂ c D₁ D₂
  obtain ⟨f₁, w₁⟩ := tail_err_walk pr.he₁ pr.A₁ D₁
  obtain ⟨f₂, w₂⟩ := tail_err_walk pr.he₂ pr.A₂ D₂
  have hS : S0 e₂.state = S0 e₁.state := by unfold S0; rw [pr.sp]
  have h : tailErrEv e₂.base (S0 e₂.state) a.cursor = tailErrEv e₁.base (S0 e₁.state) a.cursor := by
    rw [hS, pr.base]
  rw [h] at w₂
  exact RestTwo.of_eq w₁ w₂

end Ssz.ARM64.ssz_decode_value.Pub
