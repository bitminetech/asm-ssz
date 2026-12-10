import SszProofs.ARM64.ssz_subtree_root.PubLeafX
import SszProofs.ARM64.ssz_subtree_root.PubHashX

/-!
One call in both runs of `ssz_subtree_root`.

- `hash_two`: two BLs to `ssz_hash_pair` at the same offset with the same nodes have
  walks with `SameEv` (`hash_same`: the `ctx.sha` pointer is kept in both runs and equal).
- `leaf_two`: two BLs to `ssz_level_leaf` for the same leaf, from states whose `level`
  bytes are equal, have walks with `SameEv` (the induction hypothesis: the call memories
  agree on `RdL`), and the `level` bytes stay equal (the walk fields the leaf writes are
  `childLevel` of agreeing memories, `childLevel_frame`).
-/

namespace Ssz.ARM64.MerkleRec

open Ssz.Layout Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite Ssz.Contract.L0

theorem pub_eq_l0 {m mt : Crypto.Baseline.Memory} {c d : Nat} (hv : DescriptorValid m d) (h : L0Agree m mt c d) :
    pubShared mt c d = pubShared m c d := by
  have hsha : ctxSha mt c = ctxSha m c := (ctx_fields_frame h.ctx).2.2.2.2.1
  have hzero : ctxZero mt c = ctxZero m c := (ctx_fields_frame h.ctx).2.2.2.2.2
  unfold pubShared
  rw [descriptorBytes_frame hv h.desc, hsha, hzero]

theorem pub_val_l0 {m mt : Crypto.Baseline.Memory} {c d : Nat} (h : L0Agree m mt c d)
    {p : Crypto.Baseline.Address} (hp : pubShared m c d p) : mt p = m p := by
  rcases hp with hp | hp | hp | hp
  · exact h.desc p hp
  · obtain ⟨i, hi, rfl⟩ := within_addr' hp.1; exact h.ctx i (by omega)
  · obtain ⟨i, hi, rfl⟩ := within_addr' hp; exact h.sha i hi
  · exact h.zero p hp

end Ssz.ARM64.MerkleRec

namespace Ssz.ARM64.ssz_subtree_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall Ssz.Proofs.Reference.CallSite.Bounds
  Ssz.Proofs.Reference.CallSite.Measure

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

section
variable {e : Env} {m : Bytes} {a : SubtreeRoot.Args}

/-- The shared reads of a loop state are as at entry. -/
theorem l0_of (he : SubtreeRoot.entry m a) (A : Adm e m a) {t : State}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t) : L0Agree m (fun p => t.mem.read8 p) a.ctx a.desc :=
  (kept_agree he (kept_of_ctx he A c)).1

theorem span_of (he : SubtreeRoot.entry m a) (A : Adm e m a) {t : State}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t) :
    AgreeOn (slotSpan (SubtreeRoot.D m a) m a.node a.slot) m (fun p => t.mem.read8 p) :=
  (kept_agree he (kept_of_ctx he A c)).2

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : SubtreeRoot.Args}

/-- The `sha` and `zero` pointers of the `Ctx` agree (bytes 32..48, inside the narrow `ctxRd`). -/
theorem P2.ctxSZ (P : P2 e₁ e₂ m₁ m₂ a) :
    ctxSha m₂ a.ctx = ctxSha m₁ a.ctx ∧ ctxZero m₂ a.ctx = ctxZero m₁ a.ctx := by
  have hs : SameBytes m₁ m₂ (a.ctx + 32) 16 :=
    sameBytes_of_agree (P.agS.mono fun p hp => Or.inl (Or.inr (Or.inl ⟨by
      unfold Ssz.Layout.Within at hp ⊢; omega, by unfold Ssz.Layout.Within at hp ⊢; omega⟩)))
      (by have h : a.ctx + 64 ≤ 2 ^ 64 := P.he₁.1.2.2.1; omega)
  have h1 := u64_in hs 0 (by omega)
  have h2 := u64_in hs 8 (by omega)
  exact ⟨by unfold ctxSha; simpa using h1, by unfold ctxZero; rw [show a.ctx + 40 = a.ctx + 32 + 8 by omega]; exact h2⟩

theorem P2.pubEq (P : P2 e₁ e₂ m₁ m₂ a) : pubShared m₂ a.ctx a.desc = pubShared m₁ a.ctx a.desc := by
  unfold pubShared
  rw [descriptorBytes_frame P.he₁.1.1 P.desc, P.ctxSZ.1, P.ctxSZ.2]

theorem P2.ctxSha_eq (P : P2 e₁ e₂ m₁ m₂ a) : ctxSha m₂ a.ctx = ctxSha m₁ a.ctx := P.ctxSZ.1

theorem P2.xI_eq (P : P2 e₁ e₂ m₁ m₂ a) : xI e₂.state = xI e₁.state := by
  show (Ssz.ARM64.ssz_subtree_root.S0 e₂.state + 96#64).toNat = (Ssz.ARM64.ssz_subtree_root.S0 e₁.state + 96#64).toNat
  rw [P.S0]

theorem P2.hashArgs_eq (P : P2 e₁ e₂ m₁ m₂ a) (L R : Nat) :
    SubtreeCall.hashArgs m₂ a L R = SubtreeCall.hashArgs m₁ a L R := by
  unfold SubtreeCall.hashArgs; rw [show SubtreeRoot.depth m₂ a = SubtreeRoot.depth m₁ a from P.dp]

theorem P2.leafArgs_eq (P : P2 e₁ e₂ m₁ m₂ a) :
    SubtreeCall.leafArgs m₂ a (xI e₂.state) = SubtreeCall.leafArgs m₁ a (xI e₁.state) := by
  rw [P.xI_eq]; unfold SubtreeCall.leafArgs; rw [show SubtreeRoot.depth m₂ a = SubtreeRoot.depth m₁ a from P.dp]

/-- Two hash calls at one offset with the same nodes. -/
theorem hash_two (P : P2 e₁ e₂ m₁ m₂ a) {t₁ t₂ g₁ g₂ : State} {evs₁ evs₂ : List Event} {L R : Nat}
    {off : BitVec 64}
    (c₁ : Ctx e₁.base e₁.sha (s0 e₁.state) F18 (Wall e₁ m₁ a) t₁)
    (c₂ : Ctx e₂.base e₂.sha (s0 e₂.state) F18 (Wall e₂ m₂ a) t₂)
    (pc : t₁.pc = t₂.pc) (ne : t₁.pc + off ≠ e₁.sha)
    (en₁ : HashPair.entry (fun p => t₁.mem.read8 p) (hashArgs m₁ a L R))
    (en₂ : HashPair.entry (fun p => t₂.mem.read8 p) (hashArgs m₂ a L R))
    (ad₁ : ssz_hash_pair.Adm (calleeEnv e₁.base e₁.sha (.bl off) t₁ 512) (fun p => t₁.mem.read8 p) (hashArgs m₁ a L R))
    (ad₂ : ssz_hash_pair.Adm (calleeEnv e₂.base e₂.sha (.bl off) t₂ 512) (fun p => t₂.mem.read8 p) (hashArgs m₂ a L R))
    (w₁ : DWalk e₁.base e₁.sha 0 (calleeEnv e₁.base e₁.sha (.bl off) t₁ 512).state g₁ evs₁)
    (w₂ : DWalk e₂.base e₂.sha 0 (calleeEnv e₂.base e₂.sha (.bl off) t₂ 512).state g₂ evs₂) :
    SameEv e₁.sha (mkEvent e₁.sha (.bl off) t₁ :: evs₁) (mkEvent e₂.sha (.bl off) t₂ :: evs₂) := by
  have tsp : t₁.sp = t₂.sp := by rw [c₁.sp, c₂.sp]; exact P.S0
  rw [P.hashArgs_eq] at en₂ ad₂
  refine SameEv.cons2 (by rw [← P.hs]; exact mkEvent_bl_congr pc tsp ne) ?_
  refine hash_same en₁ en₂ ad₁ ad₂ P.hb P.hs (by rw [callee_sp, callee_sp, tsp]) ?_ w₁ w₂
  have k₁ : ctxSha (fun p => t₁.mem.read8 p) a.ctx = ctxSha m₁ a.ctx :=
    (ctx_fields_frame (l0_of P.he₁ P.A₁ c₁).ctx).2.2.2.2.1
  have k₂ : ctxSha (fun p => t₂.mem.read8 p) a.ctx = ctxSha m₂ a.ctx :=
    (ctx_fields_frame (l0_of P.he₂ P.A₂ c₂).ctx).2.2.2.2.1
  show BitVec.ofNat 64 (ctxSha (fun p => t₁.mem.read8 p) a.ctx) = BitVec.ofNat 64 (ctxSha (fun p => t₂.mem.read8 p) a.ctx)
  rw [k₁, k₂, P.ctxSha_eq]

/-- The index word of a leaf call. -/
theorem idx_u64 {e : Env} {m : Bytes} (he : SubtreeRoot.entry m a) {t : State} {k : Nat} (hk : k < mm m a)
    (hx : t.mem.read64 (S0 e.state + 96#64) = BitVec.ofNat 64 (lo m a + k)) :
    u64At (fun p => t.mem.read8 p) (xI e.state) = lo m a + k := by
  have hlk : lo m a + k < cnt m a := Ssz.Proofs.Reference.MerkleWalkBounds.subtree_index_lt _ _ _ _ hk
  have cntL := cnt_lt m a
  refine (holds_of_read ?_ (show lo m a + k < 2 ^ 64 by omega)).2
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hx

end

end Ssz.ARM64.ssz_subtree_root
