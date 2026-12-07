import SszProofs.ARM64.ssz_build_proof.PubSubLv

/-!
`ssz_build_proof` public trace: `SubLvEq m a` and its proof `sub_lvEq`. Two runs of the tight
`ssz_subtree_root` from entries that agree on `RdSn`, with the same placement and SP, leave the
80 bytes of `level` equal at the end. The proof is that of `sub_pubT` with the level bytes
tracked (`leaf_loop_lv`, `close_start_k`, `close_loop_lv`, `fin_part_k`, `zero_path_k`).
-/

namespace Ssz.ARM64.ssz_subtree_root.T
open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The `level` bytes at the exit of two runs of `ssz_subtree_root` that agree on `RdSn`. -/
def SubLvEq (m₁ : Bytes) (a : SubtreeRoot.Args) : Prop :=
  ∀ (e₁ e₂ : Env) (m₂ : Bytes) (f₁ f₂ : Arm64.State) (evs₁ evs₂ : List Event),
    SubtreeRoot.entry m₂ a → subMT.admissible e₁ m₁ a → subMT.admissible e₂ m₂ a →
    e₁.base = e₂.base → e₁.sha = e₂.sha → e₁.state.sp = e₂.state.sp →
    (∀ p, RdSn m₁ a p → m₁ p = m₂ p) →
    DWalk e₁.base e₁.sha 0 e₁.state f₁ evs₁ → DWalk e₂.base e₂.sha 0 e₂.state f₂ evs₂ →
    LvEq a (fun p => f₁.mem.read8 p) (fun p => f₂.mem.read8 p)

theorem sub_lvEq (m₁ : Bytes) (a : SubtreeRoot.Args) (he₁ : SubtreeRoot.entry m₁ a) : SubLvEq m₁ a := by
  intro e₁ e₂ m₂ f₁ f₂ evs₁ evs₂ he₂ adm₁ adm₂ hb hs hsp agree w₁ w₂
  have ih := ihP_all m₁ a
  have A₁ := adm_of adm₁
  have A₂ := adm_of adm₂
  have P : P2 e₁ e₂ m₁ m₂ a := ⟨he₁, he₂, A₁, A₂, hb, hs, hsp, agree⟩
  obtain ⟨u₁, sgH₁, c0₁, ho₁⟩ := head he₁ A₁
  obtain ⟨u₂, sgH₂, c0₂, ho₂⟩ := head he₂ A₂
  by_cases hz : cnt m₁ a ≤ lo m₁ a
  · have hz₂ : cnt m₂ a ≤ lo m₂ a := by rw [P.cnt, P.lo]; exact hz
    obtain ⟨fin₁, W₁, K₁⟩ := zero_path_k he₁ A₁ hz c0₁ ho₁
    obtain ⟨fin₂, W₂, K₂⟩ := zero_path_k he₂ A₂ hz₂ c0₂ ho₂
    obtain ⟨rfl, -⟩ := w₁.unique (sgH₁.walk W₁).1
    obtain ⟨rfl, -⟩ := w₂.unique (sgH₂.walk W₂).1
    intro i hi
    show f₁.mem.read8 _ = f₂.mem.read8 _
    rw [K₁ i hi, head_level he₁ A₁ ho₁ i hi, K₂ i hi, head_level he₂ A₂ ho₂ i hi]
    exact P.lvEq0 i hi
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
    obtain ⟨u2₁, u2₂, evsL₁, evsL₂, F₁, h₁, F₂, h₂, sgL₁, sgL₂, LL₁, LL₂, lvL⟩ :=
      leaf_loop_lv Q ih (mm m₁ a - 0) 0 _ _ _ _ s1₁ s1₂ rfl (Nat.zero_le _) L0₁ L0₂ lv0
    obtain ⟨u3₁, sgS₁, C3₁, LS₁⟩ := close_start_k he₁ A₁ hz' c1₁ so₁ LL₁
    obtain ⟨u3₂, sgS₂, C3₂, LS₂⟩ := close_start_k he₂ A₂ hz₂ c1₂ so₂ LL₂
    obtain ⟨u4₁, p₁, hh₁, evsK₁, sgK₁, C4₁, LC₁⟩ :=
      close_loop_lv he₁ A₁ hz' c1₁ so₁ (dp m₁ a - 0) 0 false _ u3₁ rfl (Nat.zero_le _) C3₁
    obtain ⟨u4₂, p₂, hh₂, evsK₂, sgK₂, C4₂, LC₂⟩ :=
      close_loop_lv he₂ A₂ hz₂ c1₂ so₂ (dp m₂ a - 0) 0 false _ u3₂ rfl (Nat.zero_le _) C3₂
    obtain ⟨fin₁, wF₁, -, LF₁⟩ := fin_part_k he₁ A₁ hz' c1₁ so₁ C4₁
    obtain ⟨fin₂, wF₂, -, LF₂⟩ := fin_part_k he₂ A₂ hz₂ c1₂ so₂ C4₂
    obtain ⟨rfl, -⟩ := w₁.unique (sgH₁.walk (sgA₁.walk (sgB₁.walk (sgC₁.walk (sgL₁.walk (sgS₁.walk
      (sgK₁.walk wF₁))))))).1
    obtain ⟨rfl, -⟩ := w₂.unique (sgH₂.walk (sgA₂.walk (sgB₂.walk (sgC₂.walk (sgL₂.walk (sgS₂.walk
      (sgK₂.walk wF₂))))))).1
    exact LvEq.keep (LvEq.keep (LvEq.keep lvL LS₁ LS₂) LC₁ LC₂) LF₁ LF₂

end Ssz.ARM64.ssz_subtree_root.T
