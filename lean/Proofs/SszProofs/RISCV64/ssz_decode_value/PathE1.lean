import SszProofs.RISCV64.ssz_decode_value.PathE0

/-! Group E, tools: branch conditions on in-range numbers, the encoding bytes (read only),
and `LOAD32` (four `lbu`, three `slli`, three `or`: the u32 at `q`). -/

namespace Ssz.RISCV64.ssz_decode_value.PathE

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.RISCV64.ssz_decode_value

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-! ## Branches -/

theorem tk_ltu {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Branch.taken .ltu (ofN a) (ofN b) = decide (a < b) := by
  simp only [Branch.taken, BitVec.ult, toNat_ofN_small ha, toNat_ofN_small hb]

theorem tk_geu {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Branch.taken .geu (ofN a) (ofN b) = decide (b ≤ a) := by
  simp only [Branch.taken, BitVec.ult, toNat_ofN_small ha, toNat_ofN_small hb]
  by_cases h : a < b
  · simp [h]
  · simp [h]; omega

theorem tk_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Branch.taken .eq (ofN a) (ofN b) = decide (a = b) := by
  simp only [Branch.taken]
  by_cases h : a = b
  · subst h; simp
  · simp [h, ofN_ne_of ha hb h]

theorem tk_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Branch.taken .ne (ofN a) (ofN b) = decide (a ≠ b) := by
  simp only [Branch.taken]
  by_cases h : a = b
  · subst h; simp
  · simp [h, ofN_ne_of ha hb h]

theorem ofN_zero : (0 : Addr) = ofN 0 := rfl

/-! ## Bits -/

theorem or_shl (x y : Addr) (k : Nat) (hx : x.toNat < 2 ^ k) (hy : y.toNat * 2 ^ k < 2 ^ 64) :
    (x ||| y <<< k).toNat = x.toNat + y.toNat * 2 ^ k := by
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hy, Nat.or_comm,
    ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hx, Nat.shiftLeft_eq]
  omega

theorem zx_byte (b : UInt8) : b.toBitVec.zeroExtend 64 = ofN b.toNat := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, toNat_ofN_small (by have := b.toNat_lt; omega)]
  have := b.toBitVec.isLt
  exact Nat.mod_eq_of_lt (by omega)

theorem u32_eq (m : Crypto.Baseline.Memory) (q : Nat) :
    readLE m q 4 = (byteAt m q).toNat + (byteAt m (q + 1)).toNat * 2 ^ 8 +
      (byteAt m (q + 2)).toNat * 2 ^ 16 + (byteAt m (q + 3)).toNat * 2 ^ 24 := by
  simp only [readLE, Nat.add_assoc, Nat.reduceAdd]
  omega

/-- The u32 of `LOAD32` from its four bytes. -/
theorem load32_val (b0 b1 b2 b3 : UInt8) :
    ofN b0.toNat ||| ofN b1.toNat <<< 8 ||| ofN b2.toNat <<< 16 ||| ofN b3.toNat <<< 24 =
      ofN (b0.toNat + b1.toNat * 2 ^ 8 + b2.toNat * 2 ^ 16 + b3.toNat * 2 ^ 24) := by
  have h0 := b0.toNat_lt; have h1 := b1.toNat_lt; have h2 := b2.toNat_lt; have h3 := b3.toNat_lt
  have t : ∀ (b : UInt8), (ofN b.toNat).toNat = b.toNat := fun b => toNat_ofN_small (by have := b.toNat_lt; omega)
  apply BitVec.eq_of_toNat_eq
  rw [toNat_ofN_small (by omega)]
  rw [or_shl _ _ 24 (by rw [or_shl _ _ 16 (by rw [or_shl _ _ 8 (by rw [t]; omega) (by rw [t]; omega), t, t]; omega)
      (by rw [t]; omega), or_shl _ _ 8 (by rw [t]; omega) (by rw [t]; omega), t, t, t]; omega) (by rw [t]; omega)]
  rw [or_shl _ _ 16 (by rw [or_shl _ _ 8 (by rw [t]; omega) (by rw [t]; omega), t, t]; omega) (by rw [t]; omega)]
  rw [or_shl _ _ 8 (by rw [t]; omega) (by rw [t]; omega), t, t, t, t]

/-! ## The encoding bytes -/

section
variable {C : Call} (g : Good C)
include g

theorem Good.encFitE : pos C.m C.a ≤ endAddr C.m C.a ∧ endAddr C.m C.a ≤ 2 ^ 63 ∧
    endAddr C.m C.a - pos C.m C.a < 2 ^ 64 := by
  obtain ⟨-, -, -, -, -, -, hpe, -, -, -, -, -, -, -, -, he56, -⟩ := g.ent
  exact ⟨hpe, by omega, by omega⟩

/-- An encoding byte is read only. -/
theorem Good.encROE {x : Nat} (h1 : pos C.m C.a ≤ x) (h2 : x < endAddr C.m C.a) : RO C (ofN x) := by
  obtain ⟨hpe, he63, -⟩ := (Good.encFitE g)
  have hx : (ofN x).toNat = x := toNat_ofN_small (by omega)
  have hw : Within (pos C.m C.a) (endAddr C.m C.a - pos C.m C.a) (ofN x) := by
    unfold Within; rw [hx]; omega
  refine ⟨Or.inr (Or.inr (Or.inr hw)), notW_of (C := C) (p := ofN x) ?_ fun hwr hv => ?_⟩
  · intro hc
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hce, _⟩ := g.ent
    rcases hce with hz | hce
    · unfold Within at hw; omega
    · unfold Within at hc hw; unfold Apart at hce; omega
  · have hwr' := Ssz.Proofs.Reference.DecodeEntry3.writeRegion_of_entry C.m C.a g.ent
    obtain ⟨_, hap, _⟩ := (writeRegion_iff C.m C.a).mp hwr' hwr
    obtain ⟨_, _, h3, _⟩ := hap (ofN x) hv
    exact h3 hw

/-- One `lbu` of an encoding byte. -/
theorem lbuEnc {N : Nat} {R : Regs} {M : Memory → Prop} {dst b : Reg} {imm vb : Addr} {x : Nat}
    (listed : localAt N = some (.base (.scalar ⟨.load .byte dst b imm, 4⟩))) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hb : R b = some vb) (hx : vb + imm = ofN x)
    (h1 : pos C.m C.a ≤ x) (h2 : x < endAddr C.m C.a) (hM : ∀ mem, M mem → Frm C mem) :
    RunC C N R M (N + 4) (Function.update R dst (some (ofN (byteAt C.m x).toNat))) M 1 := by
  have ro := (Good.encROE g) h1 h2
  refine RunC.f2 (ssz_encode_value.E.lbu listed hN even hd0 hb ?_ fun mem h => ?_) ?_
  · rw [hx]; exact g.adm.readPerm _ ro.1
  · rw [hx, g.roKeep (hM mem h) ro, ← ContractBridge.byteAt_read8 C.m C.e.cpu.mem g.adm.memory x]
    exact zx_byte _
  · rw [hx]
    exact Footprint.ok_read _ _ fun i hi _ _ => by
      have : i = 0 := by simp [Width.bytes] at hi; omega
      subst this; rw [BitVec.add_zero]; exact Or.inl ro.1

/-- `LOAD32 dst, off, ar` (tmp a6) of the encoding bytes `q .. q+3`: ten instructions. -/
theorem load32 {N : Nat} {R : Regs} {M : Memory → Prop} {dst ar : Reg} {va i0 i1 i2 i3 : Addr} {q : Nat}
    (l0 : localAt N = some (.base (.scalar ⟨.load .byte dst ar i0, 4⟩)))
    (l1 : localAt (N + 4) = some (.base (.scalar ⟨.load .byte 16 ar i1, 4⟩)))
    (l2 : localAt (N + 8) = some (.base (.scalar ⟨.slli 16 16 8, 2⟩)))
    (l3 : localAt (N + 10) = some (.base (.scalar ⟨.or dst dst 16, 4⟩)))
    (l4 : localAt (N + 14) = some (.base (.scalar ⟨.load .byte 16 ar i2, 4⟩)))
    (l5 : localAt (N + 18) = some (.base (.scalar ⟨.slli 16 16 16, 2⟩)))
    (l6 : localAt (N + 20) = some (.base (.scalar ⟨.or dst dst 16, 4⟩)))
    (l7 : localAt (N + 24) = some (.base (.scalar ⟨.load .byte 16 ar i3, 4⟩)))
    (l8 : localAt (N + 28) = some (.base (.scalar ⟨.slli 16 16 24, 2⟩)))
    (l9 : localAt (N + 30) = some (.base (.scalar ⟨.or dst dst 16, 4⟩)))
    (hN : N + 34 ≤ imageSpan) (ev : N % 2 = 0) (hd0 : dst ≠ 0) (hd16 : dst ≠ 16) (har : ar ≠ 16) (hard : ar ≠ dst)
    (hb : R ar = some va)
    (e0 : va + i0 = ofN q) (e1 : va + i1 = ofN (q + 1)) (e2 : va + i2 = ofN (q + 2)) (e3 : va + i3 = ofN (q + 3))
    (h1 : pos C.m C.a ≤ q) (h2 : q + 4 ≤ endAddr C.m C.a) (hM : ∀ mem, M mem → Frm C mem) :
    RunC C N R M (N + 34) (Function.update (Function.update R 16 (some (ofN (byteAt C.m (q + 3)).toNat <<< 24)))
      dst (some (ofN (readLE C.m q 4)))) M 10 := by
  have hA : ∀ {R' : Regs}, R' ar = some va → ∀ v, Function.update R' dst (some v) ar = some va := fun h v => by
    rw [Function.update_of_ne hard]; exact h
  have hB : ∀ {R' : Regs}, R' ar = some va → ∀ v, Function.update R' 16 (some v) ar = some va := fun h v => by
    rw [Function.update_of_ne har]; exact h
  have hD : ∀ {R' : Regs} {w : Addr}, R' dst = some w → ∀ v, Function.update R' 16 (some v) dst = some w := fun h v => by
    rw [Function.update_of_ne hd16]; exact h
  let b0 := ofN (byteAt C.m q).toNat
  let b1 := ofN (byteAt C.m (q + 1)).toNat
  let b2 := ofN (byteAt C.m (q + 2)).toNat
  let b3 := ofN (byteAt C.m (q + 3)).toNat
  have S0 := lbuEnc g (R := R) (M := M) l0 (by omega) ev hd0 hb e0 h1 (by omega) hM
  have S1 := RunC.snoc S0 (lbuEnc g l1 (by omega) (by omega) (by decide) (hA hb _) e1 (by omega) (by omega) hM)
  have S2 := RunC.snoc S1 (RunC.f1 (ssz_encode_value.E.slli (vx := b1) (val := b1 <<< 8) l2 (by omega)
    (by omega) (by decide) rfl rfl))
  have S3 := RunC.snoc S2 (RunC.f1 (ssz_encode_value.E.orR (vx := b0) (vy := b1 <<< 8) l3 (by omega) (by omega) hd0
    (hD (hD (by rw [Function.update_self]) _) _) rfl rfl))
  have S4 := RunC.snoc S3 (lbuEnc g l4 (by omega) (by omega) (by decide) (hA (hB (hB (hA hb _) _) _) _) e2
    (by omega) (by omega) hM)
  have S5 := RunC.snoc S4 (RunC.f1 (ssz_encode_value.E.slli (vx := b2) (val := b2 <<< 16) l5 (by omega)
    (by omega) (by decide) rfl rfl))
  have S6 := RunC.snoc S5 (RunC.f1 (ssz_encode_value.E.orR (vx := b0 ||| b1 <<< 8) (vy := b2 <<< 16) l6 (by omega)
    (by omega) hd0 (hD (hD (by rw [Function.update_self]) _) _) rfl rfl))
  have S7 := RunC.snoc S6 (lbuEnc g l7 (by omega) (by omega) (by decide)
    (hA (hB (hB (hA (hB (hB (hA hb _) _) _) _) _) _) _) e3 (by omega) (by omega) hM)
  have S8 := RunC.snoc S7 (RunC.f1 (ssz_encode_value.E.slli (vx := b3) (val := b3 <<< 24) l8 (by omega)
    (by omega) (by decide) rfl rfl))
  have S9 := RunC.snoc S8 (RunC.f1 (ssz_encode_value.E.orR (vx := b0 ||| b1 <<< 8 ||| b2 <<< 16) (vy := b3 <<< 24) l9
    (by omega) (by omega) hd0 (hD (hD (by rw [Function.update_self]) _) _) rfl rfl))
  refine S9.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)
  intro x v hx
  by_cases ed : x = dst
  · subst ed
    simp only [Function.update_self, Option.some.injEq] at hx ⊢
    rw [← hx, u32_eq, ← load32_val]
  · rw [Function.update_of_ne ed] at hx ⊢
    by_cases e16 : x = 16
    · subst e16
      simp only [Function.update_self, Option.some.injEq] at hx ⊢
      exact hx
    · simp only [Function.update_of_ne ed, Function.update_of_ne e16] at hx ⊢
      exact hx

end

end Ssz.RISCV64.ssz_decode_value.PathE
