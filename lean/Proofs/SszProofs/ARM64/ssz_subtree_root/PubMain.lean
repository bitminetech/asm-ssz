import SszProofs.ARM64.ssz_subtree_root.PubSetupX
import SszProofs.ARM64.ssz_subtree_root.PubCloseTwo
import SszProofs.ARM64.ssz_subtree_root.PubLoopTwo2

/-!
`MerkleRec.SubPubStep` for `ssz_subtree_root` (`sub_pub`): two runs from entries that agree
on `RdS`, with the same placement and SP, have walks with `SameEv`.

Each run is the head, then either the zero path, or the setup, the leaf loop
(`leaf_loop_two`: each leaf call by the induction hypothesis, each hash call by
`hash_same`), the closing loop (`close_loop_two`) and the end (`fin_part_x`). The own
event lists of the straight parts are functions of the placement, SP, argument
registers and the public numbers `count`, `lo`, `depth`, equal in both runs.
-/

namespace Ssz.ARM64.ssz_subtree_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

section
variable {e : Env} {m : Bytes} {a : SubtreeRoot.Args}

/-- The `level` bytes at the loop start are as at entry. -/
theorem s1_level (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a) {s1 : State}
    (so : SOut e m a s1) (i : Nat) (hi : i < 80) :
    s1.mem.read8 (addr (a.level + i)) = m (addr (a.level + i)) := by
  obtain ⟨w8, hW, hhN, hlw, hlws, lw8, _⟩ := nums he
  have hsz : sz m a = workSize m a.work := rfl
  have hF := level_fit he
  have h11 := he.2.2.2.2.2.2.2.2.2.2.2.1
  unfold Ssz.Layout.Apart at h11; unfold levelSize at h11
  have hp : Ssz.Layout.Within a.level 80 (addr (a.level + i)) := byte_addr hi (by omega)
  have hr : SubtreeRoot.readable m a (addr (a.level + i)) :=
    Or.inr (Or.inl (by unfold Ssz.Layout.Within at hp ⊢; unfold levelSize; omega))
  have ns := notStack A (Or.inl hr)
  rw [so.out _ (fun h => ns (local_stack he A h)) (fun hm h => by
      have := lws_ge he hz hm
      unfold levelSize at this
      unfold Ssz.Layout.Within at hp h; rw [hlw, hhN] at h hlws; omega),
    m0_byte he A ns]

theorem lvEq_of {f₁ f₂ : State} (h : LvEq a (fun p => f₁.mem.read8 p) (fun p => f₂.mem.read8 p)) :
    MerkleRec.LvEq a.level f₁ f₂ := fun p hp => by
  obtain ⟨q, hq, rfl⟩ := within_addr' hp
  exact h q hq

end

theorem sub_pub (IL : ∀ (m : Bytes) (a : SubtreeRoot.Args), IHLeaf m a) : SubPubStep := by
  intro m₁ a he₁ ih e₁ e₂ m₂ f₁ f₂ evs₁ evs₂ he₂ adm₁ adm₂ hb hs hsp agree w₁ w₂
  have A₁ := adm_of adm₁
  have A₂ := adm_of adm₂
  have P : P2 e₁ e₂ m₁ m₂ a := ⟨he₁, he₂, A₁, A₂, hb, hs, hsp, agree⟩
  have hC : rC e₁.state = rC e₂.state := by
    show e₁.state.readReg64 (.gpr 0#5) = e₂.state.readReg64 (.gpr 0#5); rw [reg0 A₁, reg0 A₂]
  have hK : rK e₁.state = rK e₂.state := by
    show e₁.state.readReg64 (.gpr 3#5) = e₂.state.readReg64 (.gpr 3#5); rw [reg3 A₁, reg3 A₂]
  obtain ⟨u₁, sgH₁, c0₁, ho₁⟩ := head he₁ A₁
  obtain ⟨u₂, sgH₂, c0₂, ho₂⟩ := head he₂ A₂
  have hH : enterTrace e₁.base 1424 e₁.state.sp 128 ++ headTr e₁.base e₁.state =
      enterTrace e₂.base 1424 e₂.state.sp 128 ++ headTr e₂.base e₂.state := by
    rw [P.headTr, hb, hsp]
  by_cases hz : cnt m₁ a ≤ lo m₁ a
  · have hz₂ : cnt m₂ a ≤ lo m₂ a := by rw [P.cnt, P.lo]; exact hz
    obtain ⟨fin₁, W₁, lz₁⟩ := zero_path_x he₁ A₁ hz c0₁ ho₁
    obtain ⟨fin₂, W₂, lz₂⟩ := zero_path_x he₂ A₂ hz₂ c0₂ ho₂
    obtain ⟨rfl, rfl⟩ := w₁.unique (sgH₁.walk W₁).1
    obtain ⟨rfl, rfl⟩ := w₂.unique (sgH₂.walk W₂).1
    refine ⟨?_, lvEq_of fun i hi => by show f₁.mem.read8 _ = f₂.mem.read8 _; rw [lz₁ i hi, lz₂ i hi]; exact P.lvEq0 i hi⟩
    refine SameEv.append (SameEv.of_eq hH) (SameEv.of_eq ?_)
    rw [P.S0, hb, hC, P.ctxZero_eq, P.dp]
  · have hz' : lo m₁ a < cnt m₁ a := by omega
    have hz₂ : lo m₂ a < cnt m₂ a := by rw [P.cnt, P.lo]; exact hz'
    obtain ⟨t1₁, sgA₁, cA₁, ao₁⟩ := setup_a_x he₁ A₁ hz' c0₁ ho₁
    obtain ⟨t1₂, sgA₂, cA₂, ao₂⟩ := setup_a_x he₂ A₂ hz₂ c0₂ ho₂
    obtain ⟨g₁, sgB₁, cB₁, bo₁⟩ := setup_b he₁ A₁ cA₁ ho₁ ao₁
    obtain ⟨g₂, sgB₂, cB₂, bo₂⟩ := setup_b he₂ A₂ cA₂ ho₂ ao₂
    obtain ⟨s1₁, sgC₁, c1₁, so₁⟩ := setup_c_x he₁ A₁ hz' cB₁ ho₁ bo₁ ho₁.mem
    obtain ⟨s1₂, sgC₂, c1₂, so₂⟩ := setup_c_x he₂ A₂ hz₂ cB₂ ho₂ bo₂ ho₂.mem
    have L0₁ : LSt e₁ m₁ a s1₁ s1₁ 0 (fun i => rootAt (fun p => s1₁.mem.read8 p) (slot a i))
        (rootAt (fun p => s1₁.mem.read8 p) (hN m₁ a)) :=
      ⟨Ctx.start c1₁.linked c1₁.running, so₁.pc, by rw [so₁.x26], start_inv he₁ A₁ hz' so₁, rfl⟩
    have L0₂ : LSt e₂ m₂ a s1₂ s1₂ 0 (fun i => rootAt (fun p => s1₂.mem.read8 p) (slot a i))
        (rootAt (fun p => s1₂.mem.read8 p) (hN m₂ a)) :=
      ⟨Ctx.start c1₂.linked c1₂.running, so₂.pc, by rw [so₂.x26], start_inv he₂ A₂ hz₂ so₂, rfl⟩
    have lv0 : LvEq a (fun p => s1₁.mem.read8 p) (fun p => s1₂.mem.read8 p) := fun i hi => by
      show s1₁.mem.read8 _ = s1₂.mem.read8 _
      rw [s1_level he₁ A₁ hz' so₁ i hi, s1_level he₂ A₂ hz₂ so₂ i hi]
      exact P.lvEq0 i hi
    have Q : L2 e₁ e₂ m₁ m₂ a s1₁ s1₂ := ⟨P, hz', c1₁, c1₂, so₁, so₂⟩
    obtain ⟨u2₁, u2₂, evsL₁, evsL₂, F₁, h₁, F₂, h₂, sgL₁, sgL₂, LL₁, LL₂, seL, lvL⟩ :=
      leaf_loop_two IL Q ih (mm m₁ a - 0) 0 _ _ _ _ s1₁ s1₂ rfl (Nat.zero_le _) L0₁ L0₂ lv0
    obtain ⟨u3₁, sgS₁, C3₁, kS₁⟩ := close_start_lv he₁ A₁ hz' c1₁ so₁ LL₁
    obtain ⟨u3₂, sgS₂, C3₂, kS₂⟩ := close_start_lv he₂ A₂ hz₂ c1₂ so₂ LL₂
    obtain ⟨u4₁, u4₂, evsK₁, evsK₂, p', hh₁, hh₂, sgK₁, sgK₂, C4₁, C4₂, seK, kC₁, kC₂⟩ :=
      close_loop_two Q (dp m₁ a - 0) 0 false _ _ u3₁ u3₂ rfl (Nat.zero_le _) C3₁ C3₂
    obtain ⟨fin₁, wF₁, -, kF₁⟩ := fin_part_x he₁ A₁ hz' c1₁ so₁ C4₁
    obtain ⟨fin₂, wF₂, -, kF₂⟩ := fin_part_x he₂ A₂ hz₂ c1₂ so₂ C4₂
    obtain ⟨rfl, rfl⟩ := w₁.unique (sgH₁.walk (sgA₁.walk (sgB₁.walk (sgC₁.walk (sgL₁.walk (sgS₁.walk
      (sgK₁.walk wF₁))))))).1
    obtain ⟨rfl, rfl⟩ := w₂.unique (sgH₂.walk (sgA₂.walk (sgB₂.walk (sgC₂.walk (sgL₂.walk (sgS₂.walk
      (sgK₂.walk wF₂))))))).1
    refine ⟨?_, lvEq_of (LvEq.keep lvL (LvK.trans kS₁ (LvK.trans kC₁ kF₁)) (LvK.trans kS₂ (LvK.trans kC₂ kF₂)))⟩
    refine SameEv.append (SameEv.of_eq hH) (SameEv.append (SameEv.of_eq ?_) (SameEv.append (SameEv.of_eq ?_)
      (SameEv.append (SameEv.of_eq ?_) (SameEv.append seL (SameEv.append (SameEv.of_eq ?_)
        (SameEv.append seK (SameEv.of_eq ?_)))))))
    · rw [P.S0, hb, P.dp]
    · rw [P.S0, hb, P.rL]
    · rw [P.S0, hb, hK, P.lw, P.L]
    · rw [P.S0, hb]
    · rw [P.S0, hb, P.hN, P.dp]

end Ssz.ARM64.ssz_subtree_root

namespace Ssz.ARM64.MerkleRec

theorem sub_pub (IL : ∀ (m : Ssz.ARM64.Contract.Bytes) (a : Ssz.Contract.SubtreeRoot.Args),
    Ssz.ARM64.ssz_subtree_root.IHLeaf m a) : SubPubStep :=
  Ssz.ARM64.ssz_subtree_root.sub_pub IL

end Ssz.ARM64.MerkleRec
