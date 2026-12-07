import SszProofs.ARM64.ssz_hash_tree_root.PTRoot.PubAgree
import SszProofs.ARM64.ssz_hash_tree_root.TSub.Equal
import SszProofs.ARM64.ssz_hash_tree_root.TLeaf.Equal
import SszProofs.ARM64.MerkleRecPubHash
import SszProofs.ARM64.ssz_hash_tree_root.PubTDef
/-!
`MerkleRec.RootPubStep` for `ssz_level_root` (`root_pubT`): two runs from entries that
agree on `RdRn`, with the same placement and SP, have walks with `SameEv`.

Each run is the head (`enterTrace` and `preTr`, functions of the base, SP and the
`level` argument), the BL to `ssz_subtree_root` and its callee (`SameEv` by the
induction hypothesis: the call memories agree on `RdSn`, `rdS_call`), and the tail
from 1136: the branch on `level.mixin` (the same in both runs), the mix-in stores,
the BL to `ssz_hash_pair` and its callee (`hash_same`: the same `ctx.sha` pointer),
and the epilogue.
-/

namespace Ssz.ARM64.ssz_level_root.T
open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.Frame Ssz.Reference
  Ssz.Contract.L0 Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite.Measure
  Ssz.Proofs.Reference.CallSite.Bounds

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- The `EqualAt` of `ssz_subtree_root` at every measure (the jointT induction is proved). -/
theorem ihSub_all (m : Bytes) (a : LevelRoot.Args) : IHSub m a :=
  fun e' m' a' he' _ adm' => (jointT Ssz.ARM64.ssz_subtree_root.T.subStep Ssz.ARM64.ssz_level_leaf.T.leafStep _).2.1
    e' m' a' he' (Nat.lt_succ_self _) adm'

theorem preTr_eq (base : BitVec 64) {s₁ s₂ : State} (h1 : S0 s₁ = S0 s₂) (h2 : rL s₁ = rL s₂) :
    preTr base s₁ = preTr base s₂ := by
  unfold preTr; rw [h1, h2]

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : LevelRoot.Args}

/-- The hash call memories hold the same `ctx.sha` pointer. -/
theorem buf_call (he₁ : LevelRoot.entry m₁ a) (he₂ : LevelRoot.entry m₂ a) (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a)
    (hsp : e₁.state.sp = e₂.state.sp) (agree : ∀ p, RdRn m₁ a p → m₁ p = m₂ p) {t₁ t₂ : State}
    (k₁ : ∀ p, ¬LevelRoot.writable m₁ a p → ¬stack e₁ p → t₁.mem.read8 p = m₁ p)
    (k₂ : ∀ p, ¬LevelRoot.writable m₂ a p → ¬stack e₂ p → t₂.mem.read8 p = m₂ p) (x : Nat) :
    ssz_hash_pair.bufOf (fun p => t₁.mem.read8 p) (LevelRootCall.hpArgs a x) =
      ssz_hash_pair.bufOf (fun p => t₂.mem.read8 p) (LevelRootCall.hpArgs a x) := by
  have fit : a.ctx + 64 ≤ 2 ^ 64 := he₁.1.2.2.1
  have hu : u64At (fun p => t₁.mem.read8 p) (a.ctx + 32) = u64At (fun p => t₂.mem.read8 p) (a.ctx + 32) := by
    apply u64At_congr
    intro i hi
    have hw : Ssz.Layout.Within a.ctx 48 (addr (a.ctx + 32 + i)) := by
      rw [Nat.add_assoc]; exact within_addr a.ctx 48 (32 + i) (by omega) (by omega)
    have hw64 : Ssz.Layout.Within a.ctx 64 (addr (a.ctx + 32 + i)) := by unfold Ssz.Layout.Within at *; omega
    have hR : RdRn m₁ a (addr (a.ctx + 32 + i)) := Or.inl (Or.inr (Or.inl hw))
    have ns₁ : ¬stack e₁ (addr (a.ctx + 32 + i)) := notStack A₁ (Or.inl (rdRn_readable hR))
    have ns₂ : ¬stack e₂ (addr (a.ctx + 32 + i)) := fun h => ns₁ ((stack_same he₁ A₁ A₂ hsp agree _).mp h)
    show t₁.mem.read8 _ = t₂.mem.read8 _
    rw [k₁ _ (shared_notW he₁ (Or.inl hw64)) ns₁, k₂ _ (shared_notW he₂ (Or.inl hw64)) ns₂]
    exact agree _ hR
  show BitVec.ofNat 64 (ctxSha (fun p => t₁.mem.read8 p) a.ctx) = BitVec.ofNat 64 (ctxSha (fun p => t₂.mem.read8 p) a.ctx)
  unfold ctxSha
  rw [hu]

end

theorem root_pubT : RootPubStepT := by
  intro m₁ a he₁ ih e₁ e₂ m₂ f₁ f₂ evs₁ evs₂ he₂ adm₁ adm₂ hb hs hsp agree w₁ w₂
  have A₁ := adm_of adm₁
  have A₂ := adm_of adm₂
  obtain ⟨u₁, sgH₁, c0₁, po₁⟩ := head (ret := e₁.state.readReg64 (x 30)) he₁ A₁
  obtain ⟨u₂, sgH₂, c0₂, po₂⟩ := head (ret := e₂.state.readReg64 (x 30)) he₂ A₂
  obtain ⟨g₁, evs1₁, sgS₁, so₁, entC₁, admC₁, cw₁⟩ :=
    call_sub_x (ret := e₁.state.readReg64 (x 30)) he₁ A₁ (ihSub_all m₁ a) c0₁ po₁
  obtain ⟨g₂, evs1₂, sgS₂, so₂, entC₂, admC₂, cw₂⟩ :=
    call_sub_x (ret := e₂.state.readReg64 (x 30)) he₂ A₂ (ihSub_all m₂ a) c0₂ po₂
  obtain ⟨fin₁, evs2₁, fo₁, t0₁, t1₁⟩ := after_sub_x he₁ A₁ c0₁ po₁ so₁
  obtain ⟨fin₂, evs2₂, fo₂, t0₂, t1₂⟩ := after_sub_x he₂ A₂ c0₂ po₂ so₂
  obtain ⟨-, rfl⟩ := w₁.unique (sgH₁.walk (sgS₁.walk fo₁.1)).1
  obtain ⟨-, rfl⟩ := w₂.unique (sgH₂.walk (sgS₂.walk fo₂.1)).1
  have hS : S0 e₁.state = S0 e₂.state := by rw [S0_eq, S0_eq, hsp]
  have hL : rL e₁.state = rL e₂.state := by rw [reg1 A₁, reg1 A₂]
  have hr : rA e₂.state = rA e₁.state := by
    show (S0 e₂.state + 96#64).toNat = (S0 e₁.state + 96#64).toNat
    rw [hS]
  have hx : xA e₂.state = xA e₁.state := by
    show (S0 e₂.state + 112#64).toNat = (S0 e₁.state + 112#64).toNat
    rw [hS]
  rw [hr] at entC₂ admC₂
  -- the head
  refine SameEv.append (SameEv.of_eq (by rw [hb, hsp, preTr_eq e₂.base hS hL])) (SameEv.append ?_ ?_)
  -- the subtree call
  · have ne : u₁.pc + 84#64 ≠ e₁.sha := by
      have h : u₁.pc + 84#64 = e₁.base + BitVec.ofNat 64 1216 := by rw [po₁.pc]; bv_omega
      rw [h]; exact local_ne_sha (by decide) A₁.placed
    refine SameEv.cons2 (show mkEvent e₁.sha (.bl 84#64) u₁ = mkEvent e₂.sha (.bl 84#64) u₂ by
      rw [← hs]; exact mkEvent_bl_congr (by rw [po₁.pc, po₂.pc, hb]) (by rw [po₁.sp, po₂.sp, hS]) ne) ?_
    have rs := range_setup he₁ A₁ c0₁ po₁
    have hdesc : AgreeOn (descriptorBytes m₁ a.desc) m₁ (fun p => u₁.mem.read8 p) :=
      rs.agree.mono fun p hp => Or.inl (Or.inl hp)
    have hmeas : measure (SubtreeRoot.D (fun p => u₁.mem.read8 p) (LevelRootCall.stArgs a (rA e₁.state)))
        (LevelRootCall.stArgs a (rA e₁.state)).node .subtree < measure (LevelRoot.D m₁ a) a.node .root := by
      show measure (descriptorAt (fun p => u₁.mem.read8 p) a.desc) a.node .subtree <
        measure (descriptorAt m₁ a.desc) a.node .root
      rw [measure_agree he₁.1.1 hdesc]; exact measure_root_sub _ _
    exact ih _ _ entC₁ hmeas (calleeEnv e₁.base e₁.sha (.bl 84#64) u₁ (subT (rootLv m₁ a)))
      (calleeEnv e₂.base e₂.sha (.bl 84#64) u₂ (subT (rootLv m₂ a))) (fun p => u₂.mem.read8 p) g₁ g₂ evs1₁ evs1₂ entC₂ admC₁ admC₂ hb hs
      (by rw [callee_sp, callee_sp, po₁.sp, po₂.sp, hS])
      (fun p hp => rdS_call he₁ he₂ A₁ A₂ c0₁ po₁ c0₂ po₂ hsp agree p hp) cw₁ cw₂
  -- from 1136 to the return
  · have hmix : (LevelRoot.L m₂ a).mixin = (LevelRoot.L m₁ a).mixin := by rw [L_same he₁ agree]
    by_cases h0 : (LevelRoot.L m₁ a).mixin = 0
    · rw [t0₁ h0, t0₂ (by rw [hmix]; exact h0)]
      apply SameEv.of_eq
      rw [hS, hL, hb]
    · obtain ⟨t₁, gh₁, evsH₁, eq₁, tpc₁, tsp₁, entH₁, admH₁, wH₁, tk₁⟩ := t1₁ h0
      obtain ⟨t₂, gh₂, evsH₂, eq₂, tpc₂, tsp₂, entH₂, admH₂, wH₂, tk₂⟩ := t1₂ (by rw [hmix]; exact h0)
      rw [hx] at entH₂ admH₂
      rw [eq₁, eq₂]
      have ne : t₁.pc + 0xfffffffffffffb68#64 ≠ e₁.sha := by
        have h : t₁.pc + 0xfffffffffffffb68#64 = e₁.base + BitVec.ofNat 64 0 := by rw [tpc₁]; bv_omega
        rw [h]; exact local_ne_sha (by decide) A₁.placed
      refine SameEv.append (SameEv.of_eq (by rw [hS, hL, hb])) (SameEv.append (SameEv.of_eq (by rw [hS, hb]))
        (SameEv.append (SameEv.of_eq (by rw [hS, hL, hb])) (SameEv.append ?_ (SameEv.of_eq (by rw [hS, hb])))))
      refine SameEv.cons2 (show mkEvent e₁.sha (.bl 0xfffffffffffffb68#64) t₁ =
          mkEvent e₂.sha (.bl 0xfffffffffffffb68#64) t₂ by
        rw [← hs]; exact mkEvent_bl_congr (by rw [tpc₁, tpc₂, hb]) (by rw [tsp₁, tsp₂, hS]) ne) ?_
      exact hash_same entH₁ entH₂ admH₁ admH₂ hb hs (by rw [callee_sp, callee_sp, tsp₁, tsp₂, hS])
        (buf_call he₁ he₂ A₁ A₂ hsp agree tk₁ tk₂ _) wH₁ wH₂

end Ssz.ARM64.ssz_level_root.T
namespace Ssz.ARM64.MerkleRec

theorem root_pubT : RootPubStepT := Ssz.ARM64.ssz_level_root.T.root_pubT

end Ssz.ARM64.MerkleRec
