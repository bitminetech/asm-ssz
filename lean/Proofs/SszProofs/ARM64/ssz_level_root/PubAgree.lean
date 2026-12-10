import SszProofs.ARM64.ssz_level_root.Equal
import SszProofs.ARM64.MerkleRecPubHash
import SszProofs.ARM64.ssz_active_fields_word.Public

/-!
Two runs of `ssz_level_root` from entries that agree on `RdR`: the call memories of
`ssz_subtree_root` and `ssz_progressive_root` agree on the callee's `RdS` and `RdP`
(`rdS_call`, `rdP_call`), the `ssz_active_fields_word` calls have equal events (`af_same`), and the
hash call memories agree on the `ctx.sha` pointer (`buf_call`).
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

/-- The bytes of `RdP` at the progressive call, outside the range, are `RdR` bytes at entry. -/
theorem rdP_rdR (he : LevelRoot.entry m₁ a) {mc : Bytes} (hag : AgreeOn (LevelRoot.readable m₁ a) m₁ mc)
    {r : Nat} {p : Address} (h : RdP mc (ProgressiveCall.prArgs a r) p) (hr : ¬Ssz.Layout.Within r 16 p) :
    RdR m₁ a p := by
  have hd : AgreeOn (descriptorBytes m₁ a.desc) m₁ mc := hag.mono fun p hp => Or.inl (Or.inl hp)
  have hc : SameBytes m₁ mc a.ctx 64 :=
    sameBytes_of_agree (hag.mono fun p hp => Or.inl (Or.inr (Or.inl hp))) he.1.2.2.1
  have hsha : ctxSha mc a.ctx = ctxSha m₁ a.ctx := (ctx_fields_frame hc).2.2.2.2.1
  have hzero : ctxZero mc a.ctx = ctxZero m₁ a.ctx := (ctx_fields_frame hc).2.2.2.2.2
  have hspan : slotSpan (descriptorAt mc a.desc) mc a.node a.slot =
      slotSpan (descriptorAt m₁ a.desc) m₁ a.node a.slot :=
    (LevelRootCall.slotAgree he hag).slotSame.span
  rcases h with sh | lv | rg | sp
  · left
    unfold pubShared at sh ⊢
    simp only [ProgressiveCall.prArgs] at sh
    rw [descriptorBytes_frame he.1.1 hd, hsha, hzero] at sh
    exact sh
  · exact Or.inr (Or.inl lv)
  · exact absurd rg hr
  · right; right
    simp only [ProgressiveCall.prArgs, ProgressiveRoot.D] at sp
    rw [hspan] at sp
    exact sp

theorem rA_same (hsp : e₁.state.sp = e₂.state.sp) : rA e₂.state = rA e₁.state := by
  show (S0 e₂.state + 96#64).toNat = (S0 e₁.state + 96#64).toNat
  rw [S0_eq, S0_eq, hsp]

/-- The two call memories of `ssz_subtree_root` agree on the callee's `RdS`. -/
theorem rdS_call (he₁ : LevelRoot.entry m₁ a) (he₂ : LevelRoot.entry m₂ a) (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a)
    {u₁ u₂ : State}
    (c₁ : Ctx e₁.base e₁.sha (s0 e₁.state) F18 (Wr e₁.state (fun _ => False) 0) u₁)
    (po₁ : BlOut e₁.base 1300 e₁.state u₁ (dep e₁.state))
    (c₂ : Ctx e₂.base e₂.sha (s0 e₂.state) F18 (Wr e₂.state (fun _ => False) 0) u₂)
    (po₂ : BlOut e₂.base 1300 e₂.state u₂ (dep e₂.state))
    (hsp : e₁.state.sp = e₂.state.sp) (agree : ∀ p, RdR m₁ a p → m₁ p = m₂ p) :
    ∀ p, RdS (fun p => u₁.mem.read8 p) (LevelRootCall.stArgs a (rA e₁.state)) p →
      u₁.mem.read8 p = u₂.mem.read8 p := by
  have rs₁ := range_setup he₁ A₁ c₁ po₁
  have rs₂ := range_setup he₂ A₂ c₂ po₂
  have hr := rA_same hsp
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

/-- The two call memories of `ssz_progressive_root` agree on the callee's `RdP`. -/
theorem rdP_call (he₁ : LevelRoot.entry m₁ a) (he₂ : LevelRoot.entry m₂ a) (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a)
    {u₁ u₂ : State}
    (c₁ : Ctx e₁.base e₁.sha (s0 e₁.state) F18 (Wr e₁.state (fun _ => False) 0) u₁)
    (po₁ : BlOut e₁.base 1312 e₁.state u₁ 0#64)
    (c₂ : Ctx e₂.base e₂.sha (s0 e₂.state) F18 (Wr e₂.state (fun _ => False) 0) u₂)
    (po₂ : BlOut e₂.base 1312 e₂.state u₂ 0#64)
    (hsp : e₁.state.sp = e₂.state.sp) (agree : ∀ p, RdR m₁ a p → m₁ p = m₂ p) :
    ∀ p, RdP (fun p => u₁.mem.read8 p) (ProgressiveCall.prArgs a (rA e₁.state)) p →
      u₁.mem.read8 p = u₂.mem.read8 p := by
  have rs₁ := prog_setup he₁ A₁ c₁ po₁
  have rs₂ := prog_setup he₂ A₂ c₂ po₂
  have hr := rA_same hsp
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
      have := byte_of_u64 (a := rA e₁.state + 8) (m₁ := fun p => u₁.mem.read8 p) (m₂ := fun p => u₂.mem.read8 p)
        (by rw [h1, h2]) (i := i - 8) (by omega)
      rwa [Nat.add_assoc, Nat.add_sub_cancel' (by omega)] at this
  · have hR := rdP_rdR he₁ rs₁.agree hp hin
    have ns₁ : ¬stack e₁ p := notStack A₁ (Or.inl (rdR_readable hR))
    have ns₂ : ¬stack e₂ p := fun h => ns₁ ((stack_same he₁ A₁ A₂ hsp agree p).mp h)
    rw [pre_byte he₁ A₁ c₁ ns₁, pre_byte he₂ A₂ c₂ ns₂]
    exact agree p hR

theorem preTr_eq (base : BitVec 64) {s₁ s₂ : State} (h1 : S0 s₁ = S0 s₂) (h2 : rL s₁ = rL s₂) :
    preTr base s₁ = preTr base s₂ := by
  unfold preTr; rw [h1, h2]

/-- The hash call memories hold the same `ctx.sha` pointer. -/
theorem buf_call (he₁ : LevelRoot.entry m₁ a) (he₂ : LevelRoot.entry m₂ a) (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a)
    (hsp : e₁.state.sp = e₂.state.sp) (agree : ∀ p, RdR m₁ a p → m₁ p = m₂ p) {t₁ t₂ : State}
    (k₁ : ∀ p, ¬LevelRoot.writable m₁ a p → ¬stack e₁ p → t₁.mem.read8 p = m₁ p)
    (k₂ : ∀ p, ¬LevelRoot.writable m₂ a p → ¬stack e₂ p → t₂.mem.read8 p = m₂ p) (x : Nat) :
    ssz_hash_pair.bufOf (fun p => t₁.mem.read8 p) (LevelRootCall.hpArgs a x) =
      ssz_hash_pair.bufOf (fun p => t₂.mem.read8 p) (LevelRootCall.hpArgs a x) := by
  have fit : a.ctx + 64 ≤ 2 ^ 64 := he₁.1.2.2.1
  have hu : u64At (fun p => t₁.mem.read8 p) (a.ctx + 32) = u64At (fun p => t₂.mem.read8 p) (a.ctx + 32) := by
    apply u64At_congr
    intro i hi
    have hw : Ssz.Layout.Within a.ctx 64 (addr (a.ctx + 32 + i)) := by
      rw [Nat.add_assoc]; exact within_addr a.ctx 64 (32 + i) (by omega) fit
    have hR : RdR m₁ a (addr (a.ctx + 32 + i)) := Or.inl (Or.inr (Or.inl ⟨by
      unfold Ssz.Layout.Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega, by
      unfold Ssz.Layout.Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega⟩))
    have ns₁ : ¬stack e₁ (addr (a.ctx + 32 + i)) := notStack A₁ (Or.inl (rdR_readable hR))
    have ns₂ : ¬stack e₂ (addr (a.ctx + 32 + i)) := fun h => ns₁ ((stack_same he₁ A₁ A₂ hsp agree _).mp h)
    show t₁.mem.read8 _ = t₂.mem.read8 _
    rw [k₁ _ (shared_notW he₁ (Or.inl hw)) ns₁, k₂ _ (shared_notW he₂ (Or.inl hw)) ns₂]
    exact agree _ hR
  show BitVec.ofNat 64 (ctxSha (fun p => t₁.mem.read8 p) a.ctx) = BitVec.ofNat 64 (ctxSha (fun p => t₂.mem.read8 p) a.ctx)
  unfold ctxSha
  rw [hu]

/-- The `ssz_active_fields_word` call memories agree on the callee's readable bytes. -/
theorem af_agree (he₁ : LevelRoot.entry m₁ a) (he₂ : LevelRoot.entry m₂ a) (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a)
    (hsp : e₁.state.sp = e₂.state.sp) (agree : ∀ p, RdR m₁ a p → m₁ p = m₂ p) {t₁ t₂ : State}
    (k₁ : ∀ p, ¬LevelRoot.writable m₁ a p → ¬stack e₁ p → t₁.mem.read8 p = m₁ p)
    (k₂ : ∀ p, ¬LevelRoot.writable m₂ a p → ¬stack e₂ p → t₂.mem.read8 p = m₂ p) (x : Nat) :
    ∀ p, ActiveFieldsWord.readable (fun p => t₁.mem.read8 p) (LevelRootCall.afArgs m₁ a x) p →
      t₁.mem.read8 p = t₂.mem.read8 p := by
  have ag₁ := (LevelRootCall.kept_agree he₁ (m' := fun p => t₁.mem.read8 p)
    (fun p hr hw => k₁ p hw (notStack A₁ (Or.inl hr)))).1
  have ag₂ := (LevelRootCall.kept_agree he₂ (m' := fun p => t₂.mem.read8 p)
    (fun p hr hw => k₂ p hw (notStack A₂ (Or.inl hr)))).1
  have hd12 : descriptorBytes m₂ a.desc = descriptorBytes m₁ a.desc :=
    descriptorBytes_frame he₁.1.1 (desc_agree agree)
  intro p hp
  unfold ActiveFieldsWord.readable at hp
  simp only [LevelRootCall.afArgs] at hp
  rcases hp with h | h
  · have hw : Ssz.Layout.Within a.ctx 64 p := by unfold Ssz.Layout.Within at h ⊢; omega
    have hR : RdR m₁ a p := Or.inl (Or.inr (Or.inl ⟨by unfold Ssz.Layout.Within at h ⊢; omega,
      by unfold Ssz.Layout.Within at h ⊢; omega⟩))
    have ns₁ : ¬stack e₁ p := notStack A₁ (Or.inl (rdR_readable hR))
    have ns₂ : ¬stack e₂ p := fun h => ns₁ ((stack_same he₁ A₁ A₂ hsp agree p).mp h)
    rw [k₁ p (shared_notW he₁ (Or.inl hw)) ns₁, k₂ p (shared_notW he₂ (Or.inl hw)) ns₂]
    exact agree p hR
  · rw [descriptorBytes_frame he₁.1.1 ag₁.desc] at h
    have h2 : descriptorBytes m₂ a.desc p := by rw [hd12]; exact h
    have e1 : t₁.mem.read8 p = m₁ p := ag₁.desc p h
    have e2 : t₂.mem.read8 p = m₂ p := ag₂.desc p h2
    rw [e1, e2]
    exact agree p (Or.inl (Or.inl h))

theorem afArgs_same (he : LevelRoot.entry m₁ a) (agree : ∀ p, RdR m₁ a p → m₁ p = m₂ p) (x : Nat) :
    LevelRootCall.afArgs m₂ a x = LevelRootCall.afArgs m₁ a x := by
  simp only [LevelRootCall.afArgs, L_same he agree]

/-- `trAF_same` with the placement and the SP only. -/
theorem trAF_same' {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a' : ActiveFieldsWord.Args}
    (he₁ : ActiveFieldsWord.entry m₁ a') (adm₁ : ssz_active_fields_word.Adm e₁ m₁ a')
    (adm₂ : ssz_active_fields_word.Adm e₂ m₂ a') (hb : e₁.base = e₂.base) (hsp : e₁.state.sp = e₂.state.sp)
    (same : ∀ p, ActiveFieldsWord.readable m₁ a' p → m₁ p = m₂ p) :
    ssz_active_fields_word.trAF e₁.base e₁.state.sp (BitVec.ofNat 64 a'.ctx) (BitVec.ofNat 64 a'.node)
        (BitVec.ofNat 64 a'.out) e₁.state.mem =
      ssz_active_fields_word.trAF e₂.base e₂.state.sp (BitVec.ofNat 64 a'.ctx) (BitVec.ofNat 64 a'.node)
        (BitVec.ofNat 64 a'.out) e₂.state.mem := by
  obtain ⟨hC, hE, hL, hfl⟩ := ssz_active_fields_word.reads_of he₁ adm₁
  have rs : ∀ {A : BitVec 64}, ssz_active_fields_word.AfRd8 (ActiveFieldsWord.readable m₁ a') A →
      e₁.state.mem.read64 A = e₂.state.mem.read64 A :=
    fun {A} h => read64_congr fun k hk => by
      rw [adm₁.memory, adm₂.memory]
      exact same _ (h _ (within_offset A k 8 hk (by omega)))
  have h8 := rs hL
  have hF : ssz_active_fields_word.firstRec e₁.state.mem (BitVec.ofNat 64 a'.ctx) (BitVec.ofNat 64 a'.node) =
      ssz_active_fields_word.firstRec e₂.state.mem (BitVec.ofNat 64 a'.ctx) (BitVec.ofNat 64 a'.node) := by
    unfold ssz_active_fields_word.firstRec
    rw [rs hC, rs hE]
  have flags := ssz_active_fields_word.flags_same (ActiveFieldsWord.readable m₁ a') e₁.state.mem e₂.state.mem
    (fun A hA => rs hA) _ _ hfl
  have lt := ssz_active_fields_word.loopTr_congr e₂.base e₂.state.sp (BitVec.ofNat 64 a'.out) e₁.state.mem
    e₂.state.mem _ _ flags
  unfold ssz_active_fields_word.trAF
  rw [hb, hsp, ← h8, ← hF, lt]

/-- Two `ssz_active_fields_word` calls with the same placement and SP and the same readable bytes have
the same events. -/
theorem af_same {e₁ e₂ : Env} {mA₁ mA₂ : Bytes} {a' : ActiveFieldsWord.Args}
    (he₁ : ActiveFieldsWord.entry mA₁ a') (he₂ : ActiveFieldsWord.entry mA₂ a')
    (A₁ : ssz_active_fields_word.Adm e₁ mA₁ a') (A₂ : ssz_active_fields_word.Adm e₂ mA₂ a')
    (hb : e₁.base = e₂.base) (hsp : e₁.state.sp = e₂.state.sp)
    (same : ∀ p, ActiveFieldsWord.readable mA₁ a' p → mA₁ p = mA₂ p) {g₁ g₂ : State} {evs₁ evs₂ : List Event}
    (w₁ : DWalk e₁.base e₁.sha 0 e₁.state g₁ evs₁) (w₂ : DWalk e₂.base e₂.sha 0 e₂.state g₂ evs₂) :
    evs₁ = evs₂ := by
  obtain ⟨f₁, wk₁, -⟩ := ssz_active_fields_word.run_of he₁ A₁
  obtain ⟨f₂, wk₂, -⟩ := ssz_active_fields_word.run_of he₂ A₂
  obtain ⟨-, rfl⟩ := w₁.unique wk₁.1
  obtain ⟨-, rfl⟩ := w₂.unique wk₂.1
  exact trAF_same' he₁ A₁ A₂ hb hsp same

end

end Ssz.ARM64.ssz_level_root
