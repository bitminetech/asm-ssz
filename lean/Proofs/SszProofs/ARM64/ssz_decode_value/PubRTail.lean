import SszProofs.ARM64.ssz_decode_value.PubDef
import SszProofs.ARM64.ssz_decode_value.DoneEq

/-!
Pieces T1 and T2 of the two-run proof of `ssz_decode_value.publicTrace` on ARM64: label 289 (7088)
and label 280 (7212) to the RET. In each run the rest is the fixed event list of `tail_ok` /
`tail_err` (the base, `S0` and the cursor address `a.cursor`, the same in both runs), so both runs
end with equal events.

- `tailOk_walk`, `tailErr_walk`: the walk of one run to the RET with its fixed event list.
- `TailOkP_proved`, `TailErrP_proved`: the pieces `TailOkP`, `TailErrP`.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue
open Ssz.ARM64.ssz_value_level (Ctx pev)
open Ssz.ARM64.MerkleRec (pairEv)
open Ssz.Reference (DState)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

/-- One accepted run from label 289 to the RET. -/
theorem tailOk_walk (A : Adm e m a) {u : State} {evs : List Event} {st : DState}
    (D : DoneOk e m a stB u evs st) :
    ∃ fin, Walk e.base e.sha (ret e) u fin
      (Ssz.ARM64.ssz_value_level.pev e.base 7088 (S0 e.state) :: Ssz.ARM64.ssz_value_level.pev e.base 7092 (S0 e.state) :: leaveTrace e.base 7220 (S0 e.state) 192) := by
  have frameOut : ∀ p, Within (S0 e.state) 96 p → ¬Wset e (writable m a) p := by
    intro p hp hw
    have hs : Contract.stack e p := in_frame A (by unfold Within at hp; omega)
    rcases hw with hw | ⟨_, hn⟩
    · exact (A.stackApart p hs).2.2 hw
    · exact hn hp
  have frameRd : ∀ k, k < 96 → e.state.mem.canRead (S0 e.state + BitVec.ofNat 64 k) 1 = true :=
    fun k hk => (A.stackPerm _ (frame_k A (by omega))).1
  have al : (S0 e.state).toNat % 16 = 0 := by
    have h1 := A.spAligned; have h2 := Nat.le_trans stack192 A.stackRoom
    unfold S0; bv_omega
  obtain ⟨fin, tw, -⟩ := tail_ok D.ctx D.pc (by decide) rfl frameOut frameRd al
  exact ⟨fin, tw⟩

/-- One refused run from label 280 to the RET. -/
theorem tailErr_walk (he : entry m a) (A : Adm e m a) {u : State} {evs : List Event} {c : Nat}
    (D : DoneErr e m a stB u evs c) :
    ∃ fin, Walk e.base e.sha (ret e) u fin
      (pairEv e.base 7212 (S0 e.state) false (S0 e.state + 128#64) ::
        pairEv e.base 7216 (S0 e.state) true (BitVec.ofNat 64 a.cursor + 0#64) ::
        leaveTrace e.base 7220 (S0 e.state) 192) := by
  have frameOut : ∀ p, Within (S0 e.state) 96 p → ¬Wset e (writable m a) p := by
    intro p hp hw
    have hs : Contract.stack e p := in_frame A (by unfold Within at hp; omega)
    rcases hw with hw | ⟨_, hn⟩
    · exact (A.stackApart p hs).2.2 hw
    · exact hn hp
  have frameRd : ∀ k, k < 96 → e.state.mem.canRead (S0 e.state + BitVec.ofNat 64 k) 1 = true :=
    fun k hk => (A.stackPerm _ (frame_k A (by omega))).1
  have al : (S0 e.state).toNat % 16 = 0 := by
    have h1 := A.spAligned; have h2 := Nat.le_trans stack192 A.stackRoom
    unfold S0; bv_omega
  have hc : a.cursor + 16 ≤ 2 ^ 64 := by
    obtain ⟨_, _, _, _, _, h, _⟩ := he
    exact h
  have hK := D.cur
  have e8 : BitVec.ofNat 64 a.cursor + 0#64 + 8#64 = BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 8 := by
    bv_omega
  have cw : ∀ j, j + 8 ≤ 16 → u.mem.canWrite (BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 j) 8 = true :=
    fun j hj => canWrite_range _ _ 16 j 8 hj (fun k hk => cur_wr_u A hc D.ctx hk)
  have lr : ∀ j, j + 8 ≤ 192 → u.mem.canRead (S0 e.state + BitVec.ofNat 64 j) 8 = true :=
    fun j hj => canRead_range _ _ 192 j 8 hj (fun k hk => frame_rd_u A D.ctx hk)
  have l8 : S0 e.state + 128#64 + 8#64 = S0 e.state + BitVec.ofNat 64 136 := by bv_omega
  obtain ⟨fin, tw, -⟩ :=
    tail_err D.ctx D.pc rfl rfl rfl frameOut frameRd al hK (lr 128 (by omega)) (by rw [l8]; exact lr 136 (by omega))
      (cw 0 (by omega)) (by rw [e8]; exact cw 8 (by omega))
      (fun p hp => Or.inl (Or.inl (cur_within hc hp)))
  exact ⟨fin, tw⟩

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem S0_eq (p : Pr e₁ e₂ m₁ m₂ a) : S0 e₂.state = S0 e₁.state := by
  unfold S0; rw [p.sp]

/-- Piece T1. -/
theorem TailOkP_proved : TailOkP := by
  intro e₁ e₂ m₁ m₂ a p u₁ evs₁ u₂ evs₂ st D₁ D₂
  obtain ⟨f₁, w₁⟩ := tailOk_walk p.A₁ D₁
  obtain ⟨f₂, w₂⟩ := tailOk_walk p.A₂ D₂
  refine ⟨f₁, f₂, _, _, w₁, w₂, ?_⟩
  rw [S0_eq p, ← p.base]

/-- Piece T2. -/
theorem TailErrP_proved : TailErrP := by
  intro e₁ e₂ m₁ m₂ a p u₁ evs₁ u₂ evs₂ c D₁ D₂
  obtain ⟨f₁, w₁⟩ := tailErr_walk p.he₁ p.A₁ D₁
  obtain ⟨f₂, w₂⟩ := tailErr_walk p.he₂ p.A₂ D₂
  refine ⟨f₁, f₂, _, _, w₁, w₂, ?_⟩
  rw [S0_eq p, ← p.base]

end

end Ssz.ARM64.ssz_decode_value.Pub
