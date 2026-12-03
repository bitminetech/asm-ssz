import SszProofs.ARM64.ssz_level_root.PubAfter

/-!
Two runs of `ssz_level_root` from entries that agree on `RdR`: the call memories of
`ssz_subtree_root` agree on the callee's `RdS` (`rdS_call`), and the hash call
memories agree on the `ctx.sha` pointer (`buf_call`).
-/

namespace Ssz.ARM64.MerkleRec

open Ssz.Layout Ssz.Proofs.Reference

/-- Equal little-endian words have equal bytes. -/
theorem byteAt_of_readLE {m₁ m₂ : Crypto.Baseline.Memory} : ∀ (w a : Nat), readLE m₁ a w = readLE m₂ a w →
    ∀ i, i < w → byteAt m₁ (a + i) = byteAt m₂ (a + i)
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | w + 1, a, h, i, hi => by
    simp only [readLE] at h
    have b1 := (byteAt m₁ a).toNat_lt
    have b2 := (byteAt m₂ a).toNat_lt
    have e0 : (byteAt m₁ a).toNat = (byteAt m₂ a).toNat := by omega
    have er : readLE m₁ (a + 1) w = readLE m₂ (a + 1) w := by omega
    cases i with
    | zero => exact UInt8.toNat.inj e0
    | succ j =>
      have := byteAt_of_readLE w (a + 1) er j (by omega)
      rwa [Nat.add_assoc, Nat.add_comm 1 j] at this

theorem byte_of_u64 {m₁ m₂ : Crypto.Baseline.Memory} {a : Nat} (h : u64At m₁ a = u64At m₂ a) {i : Nat} (hi : i < 8) :
    m₁ (addr (a + i)) = m₂ (addr (a + i)) := by
  have := byteAt_of_readLE 8 a h i hi
  exact congrArg UInt8.toBitVec this

/-- A byte of `[a, a + n)` below 2^64 is `addr (a + i)` for some `i < n`. -/
theorem within_addr' {a n : Nat} {p : Crypto.Baseline.Address} (h : Ssz.Layout.Within a n p) : ∃ i, i < n ∧ p = addr (a + i) := by
  unfold Ssz.Layout.Within at h
  refine ⟨p.toNat - a, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [show a + (p.toNat - a) = p.toNat by omega]
  simp [addr]

end Ssz.ARM64.MerkleRec

namespace Ssz.ARM64.ssz_level_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.Frame Ssz.Reference
  Ssz.Contract.L0 Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite.Bounds

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : LevelRoot.Args}

theorem agreeR (agree : ∀ p, RdR m₁ a p → m₁ p = m₂ p) : AgreeOn (RdR m₁ a) m₁ m₂ :=
  fun p hp => (agree p hp).symm

theorem desc_agree (agree : ∀ p, RdR m₁ a p → m₁ p = m₂ p) : AgreeOn (descriptorBytes m₁ a.desc) m₁ m₂ :=
  (agreeR agree).mono fun _ hp => Or.inl (Or.inl hp)

theorem level_same (he : LevelRoot.entry m₁ a) (agree : ∀ p, RdR m₁ a p → m₁ p = m₂ p) :
    SameBytes m₁ m₂ a.level 80 :=
  sameBytes_of_agree ((agreeR agree).mono fun _ hp => Or.inr (Or.inl hp))
    (by have := he.2.2.2.1; unfold Fits levelSize at this; omega)

theorem L_same (he : LevelRoot.entry m₁ a) (agree : ∀ p, RdR m₁ a p → m₁ p = m₂ p) :
    LevelRoot.L m₂ a = LevelRoot.L m₁ a :=
  Ssz.Proofs.Reference.Frame.levelAt_same (level_same he agree)

theorem bnd_same (he : LevelRoot.entry m₁ a) (agree : ∀ p, RdR m₁ a p → m₁ p = m₂ p) : Bnd m₂ a = Bnd m₁ a := by
  have h : rootLv m₂ a = rootLv m₁ a := levelsOf_agree he.1.1 (desc_agree agree) a.node
  unfold Bnd; rw [h]

theorem stack_same (he : LevelRoot.entry m₁ a) (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a)
    (hsp : e₁.state.sp = e₂.state.sp) (agree : ∀ p, RdR m₁ a p → m₁ p = m₂ p) (p : Address) :
    stack e₂ p ↔ stack e₁ p := by
  rw [stack_iff A₂ p, stack_iff A₁ p, bnd_same he agree, hsp]

/-- The bytes of `RdS` at the subtree call, outside the range, are `RdR` bytes at entry. -/
theorem rdS_rdR (he : LevelRoot.entry m₁ a) {mc : Bytes} (hag : AgreeOn (LevelRoot.readable m₁ a) m₁ mc)
    {r : Nat} {p : Address} (h : RdS mc (LevelRootCall.stArgs a r) p) (hr : ¬Ssz.Layout.Within r 16 p) : RdR m₁ a p := by
  have hd : AgreeOn (descriptorBytes m₁ a.desc) m₁ mc := hag.mono fun _ hp => Or.inl (Or.inl hp)
  have hc : SameBytes m₁ mc a.ctx 64 :=
    sameBytes_of_agree (hag.mono fun _ hp => Or.inl (Or.inr (Or.inl hp))) he.1.2.2.1
  have hsha : ctxSha mc a.ctx = ctxSha m₁ a.ctx := (ctx_fields_frame hc).2.2.2.2.1
  have hzero : ctxZero mc a.ctx = ctxZero m₁ a.ctx := (ctx_fields_frame hc).2.2.2.2.2
  have hspan : slotSpan (descriptorAt mc a.desc) mc a.node a.slot =
      slotSpan (descriptorAt m₁ a.desc) m₁ a.node a.slot :=
    (LevelRootCall.slotAgree he hag).slotSame.span
  rcases h with sh | lv | rg | sp
  · left
    unfold pubShared at sh ⊢
    simp only [LevelRootCall.stArgs] at sh
    rw [descriptorBytes_frame he.1.1 hd, hsha, hzero] at sh
    exact sh
  · exact Or.inr (Or.inl lv)
  · exact absurd rg hr
  · right; right
    simp only [LevelRootCall.stArgs, SubtreeRoot.D] at sp
    rw [hspan] at sp
    exact sp

/-- The two call memories of `ssz_subtree_root` agree on the callee's `RdS`. -/
theorem rdS_call (he₁ : LevelRoot.entry m₁ a) (he₂ : LevelRoot.entry m₂ a) (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a)
    {u₁ u₂ : State}
    (c₁ : Ctx e₁.base e₁.sha (s0 e₁.state) F18 (Wr e₁.state (fun _ => False) 0) u₁) (po₁ : PreOut e₁.base e₁.state u₁)
    (c₂ : Ctx e₂.base e₂.sha (s0 e₂.state) F18 (Wr e₂.state (fun _ => False) 0) u₂) (po₂ : PreOut e₂.base e₂.state u₂)
    (hsp : e₁.state.sp = e₂.state.sp) (agree : ∀ p, RdR m₁ a p → m₁ p = m₂ p) :
    ∀ p, RdS (fun p => u₁.mem.read8 p) (LevelRootCall.stArgs a (rA e₁.state)) p →
      u₁.mem.read8 p = u₂.mem.read8 p := by
  have rs₁ := range_setup he₁ A₁ c₁ po₁
  have rs₂ := range_setup he₂ A₂ c₂ po₂
  have hr : rA e₂.state = rA e₁.state := by
    show (S0 e₂.state + 96#64).toNat = (S0 e₁.state + 96#64).toNat
    rw [S0_eq, S0_eq, hsp]
  rw [hr] at rs₂
  intro p hp
  by_cases hin : Ssz.Layout.Within (rA e₁.state) 16 p
  · obtain ⟨i, hi, rfl⟩ := within_addr' hin
    by_cases h8 : i < 8
    · have h1 := rs₁.lo.2
      have h2 := rs₂.lo.2
      exact byte_of_u64 (by rw [h1, h2]) h8
    · have h1 := rs₁.depth.2
      have h2 := rs₂.depth.2
      rw [L_same he₁ agree] at h2
      have := byte_of_u64 (a := rA e₁.state + 8) (m₁ := fun p => u₁.mem.read8 p) (m₂ := fun p => u₂.mem.read8 p)
        (by rw [h1, h2]) (i := i - 8) (by omega)
      rwa [Nat.add_assoc, Nat.add_sub_cancel' (by omega)] at this
  · have hR := rdS_rdR he₁ rs₁.agree hp hin
    have ns₁ : ¬stack e₁ p := notStack A₁ (Or.inl (rdR_readable hR))
    have ns₂ : ¬stack e₂ p := fun h => ns₁ ((stack_same he₁ A₁ A₂ hsp agree p).mp h)
    rw [pre_byte he₁ A₁ c₁ ns₁, pre_byte he₂ A₂ c₂ ns₂]
    exact agree p hR

end

end Ssz.ARM64.ssz_level_root
