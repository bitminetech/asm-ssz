import SszProofs.ARM64.ssz_encode_value.PubW
import SszProofs.ARM64.ssz_encode_value.Refused

/-! The rollback path has a fixed trace determined by the stack and cursor addresses. -/
namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.Contract.EncodeValue
open Ssz.ARM64.ssz_value_level (pev)

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

structure RefusedW (e : Env) (m : Bytes) (a : Args) (u : State) (evs : List Event) : Prop where
  at_ : AtW e m a u evs
  pc : u.pc = e.base + BitVec.ofNat 64 4572

def RefusedW2 (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) : Prop :=
  ∃ u₁ u₂ evs, RefusedW e₁ m₁ a u₁ evs ∧ RefusedW e₂ m₂ a u₂ evs

theorem walkW_of_refused {e : Env} {m : Bytes} {a : Args} {u : State} {evs : List Event}
    (he : entry m a) (A : Adm e m a) (R : RefusedW e m a u evs) :
    ∃ fin, DWalk e.base e.sha 0 e.state fin
      (enterTrace e.base 3632 e.state.sp 144 ++ (evs ++ refuseTailTrace e a)) := by
  have frameOut : ∀ p, Within (S0 e.state) 96 p → ¬WS e m a p := by
    intro p hp hw
    have ha : Contract.stack e p := in_frame A he (by unfold Within at hp; omega)
    rcases hw with hw | ⟨_, hn⟩
    · exact (A.stackApart p ha).2.2 hw
    · exact hn hp
  have frameRd : ∀ k, k < 96 → e.state.mem.canRead (S0 e.state + BitVec.ofNat 64 k) 1 = true :=
    fun k hk => (A.stackPerm _ (frame_k A he (by omega))).1
  have aligned : (S0 e.state).toNat % 16 = 0 := by
    have h1 := A.spAligned
    have h2 := Nat.le_trans (stack144 he) A.stackRoom
    unfold S0
    bv_omega
  have savedRead : u.mem.canRead (S0 e.state + 136#64) 8 = true := by
    apply caller_read_of_bytes
    intro i hi
    apply (R.at_.ctx.keep _).1
    rw [(enter_regs e.state 144).2.2.2.2.2]
    apply enter_canRead
    have eq : S0 e.state + 136#64 + BitVec.ofNat 64 i =
        e.state.sp + (0 - BitVec.ofNat 64 144) + BitVec.ofNat 64 (136 + i) := by
      unfold S0
      simp only [BitVec.ofNat_add, BitVec.add_assoc]
    rw [eq]
    exact (A.stackPerm _ (frame_k A he (k := 136 + i) (by omega))).1
  have cw : u.mem.canWrite (Kc a) 8 = true := by
    simpa only [k0] using ((curS he A).cur R.at_.ctx).2.1
  have cwReg : ∀ p, Within (Kc a) 8 p → WS e m a p :=
    fun p hp => Or.inl (cur_w he p (by simpa only [k0] using hp))
  obtain ⟨fin, tailWalk, _⟩ :=
    refusal_tail R.at_.ctx R.pc (by decide) (by decide) R.at_.x21 rfl savedRead cw cwReg frameOut frameRd aligned
  have start := (enter (ret := ret e) (W := WS e m a) (ready A he)).1
  exact ⟨fin, (start.walk (R.at_.seg.walk tailWalk)).1⟩

theorem pubE_of_refusedW2 {m₁ : Bytes} {a : Args}
    (h : ∀ (e₁ e₂ : Env) (m₂ : Bytes), EntryPair e₁ e₂ m₁ m₂ a → RefusedW2 e₁ e₂ m₁ m₂ a)
    (he₁ : entry m₁ a) : PubE m₁ a := by
  intro e₁ e₂ m₂ f₁ f₂ evs₁ evs₂ he₂ A₁ A₂ hb hs hsp ag w₁ w₂
  have P : EntryPair e₁ e₂ m₁ m₂ a := ⟨he₁, he₂, A₁, A₂, hb.symm, hs.symm, hsp.symm, ag⟩
  obtain ⟨u₁, u₂, evs, R₁, R₂⟩ := h e₁ e₂ m₂ P
  obtain ⟨_, k₁⟩ := walkW_of_refused he₁ A₁ R₁
  obtain ⟨_, k₂⟩ := walkW_of_refused he₂ A₂ R₂
  rw [(w₁.unique k₁).2, (w₂.unique k₂).2]
  simp only [refuseTailTrace, S0, hb, hsp]

end Ssz.ARM64.ssz_encode_value
