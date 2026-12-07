import SszProofs.ARM64.ssz_encode_value.PElems

/-!
Helpers for the loops with child calls: the child slot bytes (`slotW0`, `slot_ser`,
`ser_same`), output bytes across a call (`holds_append`, `holds_congr`, `u64_congr`),
the events of `SER_CHILD` (`serTr_ok`).
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At bytesAt byteAt HoldsBytes HoldsU64 SlotRef slotAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem holds_append {M : Bytes} {x : Nat} {p q : ByteArray} (hp : HoldsBytes M x p)
    (hq : HoldsBytes M (x + p.size) q) : HoldsBytes M x (p ++ q) := by
  intro i
  show byteAt M (x + i.val) = (p ++ q)[i.val]'i.isLt
  by_cases hi : i.val < p.size
  · rw [ByteArray.getElem_append_left hi]; exact hp ⟨i.val, hi⟩
  · rw [ByteArray.getElem_append_right (by omega)]
    have hl : i.val - p.size < q.size := by
      have h1 := i.isLt; have h2 : (p ++ q).size = p.size + q.size := ByteArray.size_append; omega
    have := hq ⟨i.val - p.size, hl⟩
    simp only at this
    rw [show x + p.size + (i.val - p.size) = x + i.val by omega] at this
    exact this

theorem holds_congr {M M' : Bytes} {x : Nat} {p : ByteArray} (h : HoldsBytes M x p)
    (hs : ∀ i, i < p.size → M' (BitVec.ofNat 64 (x + i)) = M (BitVec.ofNat 64 (x + i))) : HoldsBytes M' x p := by
  intro i
  have := h i
  unfold byteAt at this ⊢
  rw [hs i.val i.isLt]; exact this

theorem u64_congr {M M' : Bytes} {x v : Nat} (h : HoldsU64 M x v)
    (hs : ∀ i, i < 8 → M' (BitVec.ofNat 64 (x + i)) = M (BitVec.ofNat 64 (x + i))) : HoldsU64 M' x v :=
  ⟨h.1, by rw [Ssz.Proofs.Reference.Frame.u64At_same (m := M) hs]; exact h.2⟩

theorem tgt_bl (base : BitVec 64) (o : Nat) (off : BitVec 64) (h : BitVec.ofNat 64 o + off = BitVec.ofNat 64 3632) :
    base + BitVec.ofNat 64 o + off = base + BitVec.ofNat 64 3632 := by
  rw [BitVec.add_assoc, h]

section
variable {e : Env} {m : Bytes} {a : Args}

theorem slot_byte (he : entry m a) (A : Adm e m a) {k : Nat} (hk : k < 32) :
    ((T0 e).sp + 0x60#64 + BitVec.ofNat 64 k).toNat = (T0 e).sp.toNat + 96 + k ∧
      Contract.stack e ((T0 e).sp + 0x60#64 + BitVec.ofNat 64 k) := by
  obtain ⟨_, tspN, _⟩ := T0_sp he A
  have h1 := stack144 he
  have h2 := A.stackRoom
  have hv : ((T0 e).sp + 0x60#64 + BitVec.ofNat 64 k).toNat = (T0 e).sp.toNat + 96 + k := by
    rw [BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 96 < 2 ^ 64 by decide), Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  refine ⟨hv, ?_⟩
  unfold Contract.stack; rw [A.stackBytes, hv]; omega

theorem slotW0 (he : entry m a) (A : Adm e m a) : SlotW (T0 e) (WS e m a) := by
  obtain ⟨_, tspN, tal⟩ := T0_sp he A
  refine ⟨tal, fun k hk => ?_⟩
  obtain ⟨hv, hs⟩ := slot_byte he A (k := k) (by omega)
  refine ⟨?_, Or.inr ⟨hs, fun hw => ?_⟩⟩
  · rw [(enter_regs e.state 144).2.2.2.2.2, enter_canWrite]; exact (A.stackPerm _ hs).2
  · unfold Within at hw
    rw [← sp_T0] at hw
    rw [BitVec.toNat_sub, hv] at hw
    have := (T0 e).sp.isLt
    omega

/-- The child slot after `SER_CHILD`. -/
theorem slot_ser (he : entry m a) (A : Adm e m a) {t u : State} {P B F : BitVec 64}
    (hm : u.mem = ((t.mem.write64 ((T0 e).sp + 0x60#64) P).write64 ((T0 e).sp + 0x68#64) B).write64
      ((T0 e).sp + 0x70#64) F) :
    slotAt (fun p => u.mem.read8 p) (slA e).toNat = ⟨P.toNat, B.toNat, F.toNat⟩ := by
  obtain ⟨_, tspN, _⟩ := T0_sp he A
  have h1 := stack144 he
  have h2 := A.stackRoom
  have v0 := (slot_byte he A (k := 0) (by omega)).1
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at v0
  have e0 : BitVec.ofNat 64 (slA e).toNat = (T0 e).sp + 0x60#64 := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have e8 : BitVec.ofNat 64 ((slA e).toNat + 8) = (T0 e).sp + 0x68#64 := by
    apply BitVec.eq_of_toNat_eq
    unfold slA
    rw [v0, toNat_ofNat_lt (by omega), BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 104 < 2 ^ 64 by decide), Nat.mod_eq_of_lt (by omega)]
  have e16 : BitVec.ofNat 64 ((slA e).toNat + 16) = (T0 e).sp + 0x70#64 := by
    apply BitVec.eq_of_toNat_eq
    unfold slA
    rw [v0, toNat_ofNat_lt (by omega), BitVec.toNat_add, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt (show 112 < 2 ^ 64 by decide), Nat.mod_eq_of_lt (by omega)]
  have s1 := sep8_offsets ((T0 e).sp) 0x70 0x60 (by omega) (by decide) (by decide)
  have s2 := sep8_offsets ((T0 e).sp) 0x70 0x68 (by omega) (by decide) (by decide)
  have s3 := sep8_offsets ((T0 e).sp) 0x68 0x60 (by omega) (by decide) (by decide)
  unfold slotAt Ssz.Layout.slotP Ssz.Layout.slotB Ssz.Layout.slotForm
  rw [u64At_read64 _ u.mem (fun _ => rfl), u64At_read64 _ u.mem (fun _ => rfl),
    u64At_read64 _ u.mem (fun _ => rfl), e0, e8, e16, hm]
  rw [read64_write64_sep _ _ _ _ s1, read64_write64_sep _ _ _ _ s3, read64_write64_same,
    read64_write64_sep _ _ _ _ s2, read64_write64_same, read64_write64_same]

/-- Bytes outside the stack are as they were before `SER_CHILD`. -/
theorem ser_same (he : entry m a) (A : Adm e m a) {t u : State} {P B F : BitVec 64}
    (hm : u.mem = ((t.mem.write64 ((T0 e).sp + 0x60#64) P).write64 ((T0 e).sp + 0x68#64) B).write64
      ((T0 e).sp + 0x70#64) F) {p : Address} (hp : ¬Contract.stack e p) : u.mem.read8 p = t.mem.read8 p := by
  have nw : ∀ c, c + 8 ≤ 32 → ¬Within ((T0 e).sp + 0x60#64 + BitVec.ofNat 64 c) 8 p := by
    intro c hc hw
    apply hp
    unfold Within at hw
    obtain ⟨hv, hs⟩ := slot_byte he A (k := c) (by omega)
    obtain ⟨_, tspN, _⟩ := T0_sp he A
    have h1 := stack144 he
    have h2 := A.stackRoom
    unfold Contract.stack at hs ⊢
    rw [A.stackBytes] at hs ⊢
    rw [BitVec.toNat_sub, hv] at hw
    have := p.isLt
    omega
  have a0 : (T0 e).sp + 0x60#64 = (T0 e).sp + 0x60#64 + BitVec.ofNat 64 0 := by rw [BitVec.add_zero]
  have a8 : (T0 e).sp + 0x68#64 = (T0 e).sp + 0x60#64 + BitVec.ofNat 64 8 := by
    rw [BitVec.add_assoc]; rfl
  have a16 : (T0 e).sp + 0x70#64 = (T0 e).sp + 0x60#64 + BitVec.ofNat 64 16 := by
    rw [BitVec.add_assoc]; rfl
  rw [hm, read8_write64_out _ _ _ _ (by rw [a16]; exact nw 16 (by omega)),
    read8_write64_out _ _ _ _ (by rw [a8]; exact nw 8 (by omega)),
    read8_write64_out _ _ _ _ (by rw [a0]; exact nw 0 (by omega))]

/-- The events of `SER_CHILD` before the BL. -/
theorem serTr_ok (he : entry m a) (A : Adm e m a) (o : Nat) :
    ∀ ev ∈ serTr e.base o (T0 e).sp, OwnOk e (readable m a) (writable m a) (levelStack m a) ev := by
  have l := low0' he A
  have st0 : ∀ c, c + 8 ≤ 32 → ∀ p, Within ((T0 e).sp + 0x60#64 + BitVec.ofNat 64 c) 8 p →
      Contract.stack e p := by
    intro c hc p hw
    obtain ⟨hv, hs⟩ := slot_byte he A (k := c) (by omega)
    obtain ⟨_, tspN, _⟩ := T0_sp he A
    have h1 := stack144 he
    have h2 := A.stackRoom
    unfold Within at hw
    unfold Contract.stack at hs ⊢
    rw [A.stackBytes] at hs ⊢
    rw [BitVec.toNat_sub, hv] at hw
    have := p.isLt
    omega
  have st : ∀ c, 96 ≤ c → c + 8 ≤ 128 → ∀ p, Within ((T0 e).sp + BitVec.ofNat 64 c) 8 p → Contract.stack e p := by
    intro c h1 h2 p hw
    have : (T0 e).sp + BitVec.ofNat 64 c = (T0 e).sp + 0x60#64 + BitVec.ofNat 64 (c - 96) := by
      rw [BitVec.add_assoc, show (0x60#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, ofNat_add]
      congr 2; omega
    rw [this] at hw
    exact st0 (c - 96) (by omega) p hw
  intro ev hev
  simp only [serTr, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ownOk_aev l fun p hp => Or.inl (st 96 (by omega) (by omega) p hp)
  · exact ownOk_aev l fun p hp => Or.inl (st 104 (by omega) (by omega) p hp)
  · exact ok_pev l
  · exact ownOk_aev l fun p hp => Or.inl (st 112 (by omega) (by omega) p hp)
  · exact ok_pev l
  · exact ok_pev l
  · exact ok_pev l
  · exact ok_pev l

end

end Ssz.ARM64.ssz_encode_value
