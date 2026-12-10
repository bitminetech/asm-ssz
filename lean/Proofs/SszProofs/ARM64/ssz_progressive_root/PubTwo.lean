import SszProofs.ARM64.ssz_progressive_root.Fold2

/-!
One call in both runs of `ssz_progressive_root`: the two subtree call memories agree on the
callee's `RdS` (`sub_agree`), and the two hash calls have the same events (`hash_two`).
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

namespace Ssz.ARM64.ssz_progressive_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.ProgressiveCall
  Ssz.Proofs.Reference.CallSite.ProgressiveBounds Ssz.Proofs.Reference.CallSite.MeasureP

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : ProgressiveRoot.Args}

theorem l0_of (he : ProgressiveRoot.entry m a) (A : Adm e m a) {t : State}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t) : L0Agree m (fun p => t.mem.read8 p) a.ctx a.desc :=
  (pkept_agree he (kept_of_ctx he A c)).1

theorem span_of (he : ProgressiveRoot.entry m a) (A : Adm e m a) {t : State}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t) :
    AgreeOn (slotSpan (ProgressiveRoot.D m a) m a.node a.slot) m (fun p => t.mem.read8 p) :=
  (pkept_agree he (kept_of_ctx he A c)).2

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : ProgressiveRoot.Args}

theorem P2.pctx_byte (P : P2 e₁ e₂ m₁ m₂ a) {o i : Nat} (ho : o = 32 ∨ o = 40) (hi : i < 8) :
    m₂ (addr (a.ctx + o + i)) = m₁ (addr (a.ctx + o + i)) := by
  have hf : a.ctx + 64 ≤ 2 ^ 64 := P.he₁.1.2.2.1
  symm
  apply P.ag
  refine Or.inl (Or.inr (Or.inl ⟨?_, ?_⟩))
  · unfold Ssz.Layout.Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega
  · unfold Ssz.Layout.Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

theorem P2.pctxSha_eq (P : P2 e₁ e₂ m₁ m₂ a) : ctxSha m₂ a.ctx = ctxSha m₁ a.ctx :=
  u64At_same (fun i hi => by simpa [Nat.add_assoc] using P.pctx_byte (o := 32) (i := i) (Or.inl rfl) hi)

theorem P2.pctxZero_eq (P : P2 e₁ e₂ m₁ m₂ a) : ctxZero m₂ a.ctx = ctxZero m₁ a.ctx :=
  u64At_same (fun i hi => by simpa [Nat.add_assoc] using P.pctx_byte (o := 40) (i := i) (Or.inr rfl) hi)

theorem P2.ppub_eq (P : P2 e₁ e₂ m₁ m₂ a) : pubShared m₂ a.ctx a.desc = pubShared m₁ a.ctx a.desc := by
  unfold pubShared
  rw [descriptorBytes_frame P.he₁.1.1 P.desc, P.pctxSha_eq, P.pctxZero_eq]

theorem prN_eq (P : P2 e₁ e₂ m₁ m₂ a) : rN e₂.state = rN e₁.state := by
  show (S0 e₂.state + 96#64).toNat = (S0 e₁.state + 96#64).toNat
  rw [P.S0]

theorem ptN_eq (P : P2 e₁ e₂ m₁ m₂ a) : tN e₂.state = tN e₁.state := by
  show (S0 e₂.state + 112#64).toNat = (S0 e₁.state + 112#64).toNat
  rw [P.S0]

theorem word_eq {t₁ t₂ : State} {x v : Nat} (hv : v < 2 ^ 64)
    (h₁ : t₁.mem.read64 (BitVec.ofNat 64 x) = BitVec.ofNat 64 v)
    (h₂ : t₂.mem.read64 (BitVec.ofNat 64 x) = BitVec.ofNat 64 v) :
    u64At (fun p => t₁.mem.read8 p) x = u64At (fun p => t₂.mem.read8 p) x :=
  ((holds_of_read h₁ hv).2).trans ((holds_of_read h₂ hv).2).symm

/-- The two subtree call memories agree on the callee's `RdS`. -/
theorem sub_agree (P : P2 e₁ e₂ m₁ m₂ a) {u₁ u₂ : State} {lo' d' : Nat} (hlo : lo' < 2 ^ 64) (hd : d' < 2 ^ 64)
    (c₁ : Ctx e₁.base e₁.sha (s0 e₁.state) F18 (Wall e₁ m₁ a) u₁)
    (c₂ : Ctx e₂.base e₂.sha (s0 e₂.state) F18 (Wall e₂ m₂ a) u₂)
    (r₁ : u₁.mem.read64 (S0 e₁.state + 96#64) = BitVec.ofNat 64 lo')
    (q₁ : u₁.mem.read64 (S0 e₁.state + 104#64) = BitVec.ofNat 64 d')
    (r₂ : u₂.mem.read64 (S0 e₂.state + 96#64) = BitVec.ofNat 64 lo')
    (q₂ : u₂.mem.read64 (S0 e₂.state + 104#64) = BitVec.ofNat 64 d')
    (lv : LvE a (fun p => u₁.mem.read8 p) (fun p => u₂.mem.read8 p)) :
    ∀ p, RdS (fun p => u₁.mem.read8 p) (stArgs a (rN e₁.state) (tN e₁.state)) p →
      u₁.mem.read8 p = u₂.mem.read8 p := by
  have l1 := l0_of P.he₁ P.A₁ c₁
  have l2 := l0_of P.he₂ P.A₂ c₂
  have hv := P.he₁.1.1
  have hv2 := P.he₂.1.1
  have SA1 : SlotAgree m₁ (fun p => u₁.mem.read8 p) a.desc a.node a.slot :=
    ⟨hv, P.he₁.2.1.1, l1.desc, span_of P.he₁ P.A₁ c₁⟩
  have SA2 : SlotAgree m₂ (fun p => u₂.mem.read8 p) a.desc a.node a.slot :=
    ⟨hv2, P.he₂.2.1.1, l2.desc, span_of P.he₂ P.A₂ c₂⟩
  have SA12 : SlotAgree m₁ m₂ a.desc a.node a.slot :=
    ⟨hv, P.he₁.2.1.1, P.desc, P.agS.mono fun _ hp => Or.inr (Or.inr (Or.inr hp))⟩
  have span1 := SA1.slotSame.span
  have span2 := SA2.slotSame.span
  have span12 := SA12.slotSame.span
  have w0 : u64At (fun p => u₁.mem.read8 p) (rN e₁.state) = u64At (fun p => u₂.mem.read8 p) (rN e₁.state) := by
    refine word_eq hlo ?_ ?_
    · rw [show BitVec.ofNat 64 (rN e₁.state) = S0 e₁.state + 96#64 by
        show BitVec.ofNat 64 (S0 e₁.state + 96#64).toNat = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]]
      exact r₁
    · rw [show BitVec.ofNat 64 (rN e₁.state) = S0 e₂.state + 96#64 by
        show BitVec.ofNat 64 (S0 e₁.state + 96#64).toNat = _; rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, P.S0]]
      exact r₂
  have w8 : u64At (fun p => u₁.mem.read8 p) (rN e₁.state + 8) =
      u64At (fun p => u₂.mem.read8 p) (rN e₁.state + 8) := by
    refine word_eq hd ?_ ?_
    · rw [show BitVec.ofNat 64 (rN e₁.state + 8) = S0 e₁.state + 104#64 by
        show BitVec.ofNat 64 ((S0 e₁.state + 96#64).toNat + 8) = _
        rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega]
      exact q₁
    · rw [show BitVec.ofNat 64 (rN e₁.state + 8) = S0 e₂.state + 104#64 by
        show BitVec.ofNat 64 ((S0 e₁.state + 96#64).toNat + 8) = _
        rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, P.S0]; bv_omega]
      exact q₂
  intro p hp
  rcases hp with h | h | h | h
  · have h1 : pubShared m₁ a.ctx a.desc p := by rw [← pub_eq_l0 hv l1]; exact h
    have h2 : pubShared m₂ a.ctx a.desc p := by rw [P.ppub_eq]; exact h1
    exact (pub_val_l0 l1 h1).trans ((P.ag p (Or.inl h1)).trans (pub_val_l0 l2 h2).symm)
  · obtain ⟨i, hi, rfl⟩ := within_addr' h
    exact lv i hi
  · obtain ⟨i, hi, rfl⟩ := within_addr' h
    by_cases hi8 : i < 8
    · exact byte_of_u64 (m₁ := fun p => u₁.mem.read8 p) (m₂ := fun p => u₂.mem.read8 p) w0 hi8
    · have := byte_of_u64 (m₁ := fun p => u₁.mem.read8 p) (m₂ := fun p => u₂.mem.read8 p) w8 (i := i - 8) (by omega)
      rw [show rN e₁.state + 8 + (i - 8) = rN e₁.state + i by omega] at this
      exact this
  · have h1 : slotSpan (ProgressiveRoot.D m₁ a) m₁ a.node a.slot p := by
      have h' : slotSpan (descriptorAt (fun p => u₁.mem.read8 p) a.desc) (fun p => u₁.mem.read8 p) a.node a.slot p := h
      rw [span1] at h'; exact h'
    have h2 : slotSpan (descriptorAt m₂ a.desc) m₂ a.node a.slot p := by rw [span12]; exact h1
    exact (span_of P.he₁ P.A₁ c₁ p h1).trans ((P.ag p (Or.inr (Or.inr (Or.inr h1)))).trans
      (span_of P.he₂ P.A₂ c₂ p h2).symm)

end

end Ssz.ARM64.ssz_progressive_root
