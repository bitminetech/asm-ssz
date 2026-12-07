import SszProofs.RISCV64.ssz_decode_value.PubSelf2
import SszProofs.RISCV64.ssz_decode_value.PubA6

/-! The self call for two calls (P1 of the public trace of `ssz_decode_value`).

- `childPubAgree`: the two child memories of two agreeing calls agree on the child's `pubRead`.
- `childPair`: two child calls whose memories agree on the child's `pubRead` and whose arguments are equal
  up to `room` have the same accesses (the induction hypothesis `DecTraceAt` of the child, which ignores `room`).
- `selfCallPair`, `selfCallMPair`, `selfCallWAnyPair`: the pair forms of `Good.selfCall`, `Good.selfCallM`
  and `Good.selfCallWAny` (`RunPair`; each call keeps its own `childOf` view, and `Agree2.childOf` makes them
  equal). -/

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (Op localAt routineBase)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value
open Ssz.Proofs.Reference.CallSite.DecodeChild (ChildSetup childArgs TopCall)
open Ssz.Proofs.Reference.DecodeMeasureWrap (wrapSlot wrapState)
open Ssz.Proofs.Reference.DecodeRequests (WalkStoresIn)
open Ssz.Proofs.Reference.Frame

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-- Equal little-endian numbers have equal bytes. -/
theorem readLE_bytes_eq (M M' : Crypto.Baseline.Memory) : ∀ (w A : Nat), readLE M A w = readLE M' A w →
    ∀ i < w, M (addr (A + i)) = M' (addr (A + i))
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | w + 1, A, h, i, hi => by
    simp only [readLE] at h
    have b1 : (byteAt M A).toNat < 256 := UInt8.toNat_lt _
    have b2 : (byteAt M' A).toNat < 256 := UInt8.toNat_lt _
    have hb : (byteAt M A).toNat = (byteAt M' A).toNat := by omega
    have hr : readLE M (A + 1) w = readLE M' (A + 1) w := by omega
    rcases i with _ | i
    · have := UInt8.toNat_inj.mp hb
      simp only [byteAt] at this
      simpa using this
    · have := readLE_bytes_eq M M' w (A + 1) hr i (by omega)
      rwa [show A + 1 + i = A + (i + 1) by omega] at this

/-- A byte inside a u64 word whose value is the same. -/
theorem byte_of_word {M M' : Crypto.Baseline.Memory} {x n : Nat} (h : u64At M x = u64At M' x) (h1 : x ≤ n)
    (h2 : n < x + 8) : M (addr n) = M' (addr n) := by
  have := readLE_bytes_eq M M' 8 x h (n - x) (by omega)
  rwa [show x + (n - x) = n by omega] at this

/-- A byte of `[a, a + n)` is `addr (a + i)`. -/
theorem within_addr'' {a n : Nat} {p : Crypto.Baseline.Address} (h : Within a n p) : ∃ i, i < n ∧ p = addr (a + i) := by
  unfold Within at h
  refine ⟨p.toNat - a, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [show a + (p.toNat - a) = p.toNat by omega]
  simp [addr]

theorem slot_words {m : Bytes} {sl : Nat} {t : SlotRef} {sc : Nat} (h : slotAt m sl = t) (hs : slotScope m sl = sc) :
    u64At m sl = t.p ∧ u64At m (sl + 8) = t.b ∧ u64At m (sl + 16) = t.form ∧ u64At m (sl + 24) = sc := by
  subst h; subst hs
  exact ⟨rfl, rfl, rfl, rfl⟩

section
variable {C₁ C₂ : Call}

/-- **The two child memories agree on the child's public bytes.** -/
theorem childPubAgree (g₁ : Good C₁) (h : Agree2 C₁ C₂) {j : Nat} {t' : SlotRef} {sc : Nat} {st'' : DState}
    {sl r : Nat} {mc₁ mc₂ : Bytes}
    (hs₁ : ChildSetup C₁.m mc₁ C₁.a sl t' sc st'') (hs₂ : ChildSetup C₂.m mc₂ C₂.a sl t' sc st'')
    (hp1 : pos C₁.m C₁.a ≤ st''.pos) (hp2 : st''.pos ≤ endAddr C₁.m C₁.a) :
    ∀ p, pubRead mc₁ (childArgs C₁.m C₁.a j sl r) p → mc₂ p = mc₁ p := by
  intro p hp
  have hx := g₁.ent.1
  obtain ⟨hS1, -, -, -, hpos1, -, hend1, -⟩ :=
    Ssz.Proofs.Reference.CallSite.DecodeChild.child_nums (j := j) (room := r) hx hs₁
  obtain ⟨hSA, -⟩ := Agree2.nums g₁ h
  have hpA := Agree2.pos g₁ h
  have heA := Agree2.endAddr g₁ h
  have hcx : C₁.a.ctx + 64 ≤ 2 ^ 64 := hx.2.2.1
  have hcu : C₁.a.cursor + 16 ≤ 2 ^ 64 := g₁.ent.2.2.2.2.2.1
  rcases hp with hd | hc | hsl | hcu' | he
  · change Within C₁.a.desc (descriptorAt mc₁ C₁.a.desc).size p at hd
    have e : (descriptorAt mc₁ C₁.a.desc).size = (descriptorAt C₁.m C₁.a.desc).size := hS1.size
    rw [e] at hd
    have a1 := hs₁.shared p (Or.inl hd)
    have hd₂ : descriptorBytes C₂.m C₂.a.desc p := by
      show Within C₂.a.desc (descriptorAt C₂.m C₂.a.desc).size p
      rw [h.desc]
      have e2 : (descriptorAt C₂.m C₁.a.desc).size = (descriptorAt C₁.m C₁.a.desc).size := hSA.size
      rw [e2]; exact hd
    have a2 := hs₂.shared p (Or.inl hd₂)
    have a3 := h.mem p (Or.inl hd)
    rw [a2, a3, a1]
  · change Within C₁.a.ctx 32 p at hc
    have hc64 : Within C₁.a.ctx 64 p := by unfold Within at *; omega
    have a1 := hs₁.shared p (Or.inr (Or.inl hc64))
    have hc₂ : Within C₂.a.ctx 64 p := by rw [h.ctx]; exact hc64
    have a2 := hs₂.shared p (Or.inr (Or.inl hc₂))
    have a3 := h.mem p (Or.inr (Or.inl hc))
    rw [a2, a3, a1]
  · change Within sl 32 p at hsl
    obtain ⟨i, hi, rfl⟩ := within_addr'' hsl
    obtain ⟨w0, w8, w16, w24⟩ := slot_words hs₁.slot hs₁.slotSc
    obtain ⟨v0, v8, v16, v24⟩ := slot_words hs₂.slot hs₂.slotSc
    have q0 : u64At mc₂ sl = u64At mc₁ sl := by rw [w0, v0]
    have q8 : u64At mc₂ (sl + 8) = u64At mc₁ (sl + 8) := by rw [w8, v8]
    have q16 : u64At mc₂ (sl + 16) = u64At mc₁ (sl + 16) := by rw [w16, v16]
    have q24 : u64At mc₂ (sl + 24) = u64At mc₁ (sl + 24) := by rw [w24, v24]
    by_cases c0 : i < 8
    · exact byte_of_word q0 (by omega) (by omega)
    by_cases c1 : i < 16
    · exact byte_of_word q8 (by omega) (by omega)
    by_cases c2 : i < 24
    · exact byte_of_word q16 (by omega) (by omega)
    · exact byte_of_word q24 (by omega) (by omega)
  · change Within C₁.a.cursor 16 p at hcu'
    obtain ⟨i, hi, rfl⟩ := within_addr'' hcu'
    have q0 : u64At mc₂ C₁.a.cursor = u64At mc₁ C₁.a.cursor := by
      have b1 := hs₁.cpos.2
      have b2 := hs₂.cpos.2
      rw [h.cursor] at b2
      rw [b1, b2]
    have q8 : u64At mc₂ (C₁.a.cursor + 8) = u64At mc₁ (C₁.a.cursor + 8) := by
      have b1 := hs₁.cnext.2
      have b2 := hs₂.cnext.2
      rw [h.cursor] at b2
      rw [b1, b2]
    by_cases c0 : i < 8
    · exact byte_of_word q0 (by omega) (by omega)
    · exact byte_of_word q8 (by omega) (by omega)
  · have hpos1' : pos mc₁ (childArgs C₁.m C₁.a j sl r) = st''.pos := hpos1
    have hend1' : endAddr mc₁ (childArgs C₁.m C₁.a j sl r) = endAddr C₁.m C₁.a := hend1
    change Within (pos mc₁ (childArgs C₁.m C₁.a j sl r)) (endAddr mc₁ (childArgs C₁.m C₁.a j sl r) -
      pos mc₁ (childArgs C₁.m C₁.a j sl r)) p at he
    rw [hpos1', hend1'] at he
    have hw : Within (pos C₁.m C₁.a) (endAddr C₁.m C₁.a - pos C₁.m C₁.a) p := by
      unfold Within at *; omega
    have a1 := hs₁.enc p hw
    have hw₂ : Within (pos C₂.m C₂.a) (endAddr C₂.m C₂.a - pos C₂.m C₂.a) p := by
      rw [hpA, heA]; exact hw
    have a2 := hs₂.enc p hw₂
    have a3 := h.mem p (Or.inr (Or.inr (Or.inr (Or.inr hw))))
    rw [a2, a3, a1]

/-- The rank is the same for two agreeing calls. -/
theorem Agree2.rank (g : Good C₁) (h : Agree2 C₁ C₂) : rank C₂.m C₂.a = rank C₁.m C₁.a := by
  rw [h.a, rank_room]; exact rank_same g.ent h.mem

/-- **The children of two agreeing calls have the same accesses.** The two child memories agree on the child's
public bytes (`childPubAgree`) and the child arguments differ at most in `room`; the child's `DecTraceAt`
(`ChildTr`) then gives the same accesses, and the segments of the two callers over the call have the same
accesses. -/
theorem childPair (gp : GoodPair C₁ C₂) {j : Nat} {t' : SlotRef} {sc : Nat} {st'' : DState} {s₁ s₂ out₁ out₂ : CPU}
    (hp1 : pos C₁.m C₁.a ≤ st''.pos) (hp2 : st''.pos ≤ endAddr C₁.m C₁.a) (hpc : s₁.pc = s₂.pc)
    (T₁ : ChildTr C₁ j t' sc st'' s₁ out₁) (T₂ : ChildTr C₂ j t' sc st'' s₂ out₂) :
    ∃ (A : List Access) (n₁ n₂ : Nat) (cs₁ cs₂ : List String),
      (∀ x ∈ cs₁, x = "ssz_decode_value") ∧ (∀ x ∈ cs₂, x = "ssz_decode_value") ∧
      Seg C₁.e.base C₁.e.cpu.mem s₁ 0 out₁ 0 A n₁ cs₁ ∧ Seg C₂.e.base C₂.e.cpu.mem s₂ 0 out₂ 0 A n₂ cs₂ := by
  have g₁ := gp.g₁
  have h := gp.agree
  obtain ⟨r₁, ec₁, tr₁, hs₁, he₁, hb₁, hsp₁, adm₁, DT₁, run₁, cl₁, seg₁⟩ := T₁
  obtain ⟨r₂, ec₂, tr₂, hs₂, he₂, hb₂, hsp₂, adm₂, -, run₂, cl₂, seg₂⟩ := T₂
  have e1 : sp1 C₂ = sp1 C₁ := Agree2.sp1 h
  rw [e1] at hs₂ he₂ hsp₂ adm₂
  obtain ⟨A, n, cs, H⟩ := DT₁ C₁.e.base (sp1 C₁)
  have R1 := H ec₁ (fun p => s₁.mem.read8 p) _ ⟨r₁, rfl⟩ hb₁ hsp₁ he₁ adm₁ (fun _ _ => rfl) tr₁.length out₁ tr₁
    (by rw [hb₁]; exact run₁)
  have hnode : (D C₂.m C₂.a).nodeAddr j = (D C₁.m C₁.a).nodeAddr j := by
    obtain ⟨hSA, -⟩ := Agree2.nums g₁ h
    have e : D C₂.m C₂.a = D C₂.m C₁.a := by unfold D; rw [h.desc]
    rw [e]
    unfold Descriptor.nodeAddr
    have b : (descriptorAt C₂.m C₁.a.desc).base = (descriptorAt C₁.m C₁.a.desc).base := hSA.base
    have o : (descriptorAt C₂.m C₁.a.desc).nodesOffset = (descriptorAt C₁.m C₁.a.desc).nodesOffset :=
      hSA.nodesOffset
    change (descriptorAt C₂.m C₁.a.desc).base + (descriptorAt C₂.m C₁.a.desc).nodesOffset + nodeStride * j =
      (descriptorAt C₁.m C₁.a.desc).base + (descriptorAt C₁.m C₁.a.desc).nodesOffset + nodeStride * j
    rw [b, o]
  have hca : childArgs C₂.m C₂.a j (sp1 C₁).toNat r₂ = (childArgs C₁.m C₁.a j (sp1 C₁).toNat r₁).setRoom r₂ := by
    unfold childArgs Ssz.Contract.DecodeValue.Args.setRoom
    rw [h.ctx, h.cursor, h.desc, hnode]
  have agr := childPubAgree g₁ h (j := j) (r := r₁) hs₁ hs₂ hp1 hp2
  have R2 := H ec₂ (fun p => s₂.mem.read8 p) _ ⟨r₂, hca⟩ (by rw [hb₂, h.base]) hsp₂ he₂
    (by have := adm₂; rw [h.B] at this; exact this) agr tr₂.length out₂ tr₂ (by rw [hb₂]; exact run₂)
  obtain ⟨a1, -, c1⟩ := R1
  obtain ⟨a2, -, c2⟩ := R2
  rw [hb₁] at c1
  rw [hb₂] at c2
  rw [a1] at seg₁
  rw [a2, ← hpc] at seg₂
  rw [c1] at seg₁
  rw [c2] at seg₂
  refine ⟨_, _, _, _, _, ?_, ?_, seg₁, seg₂⟩
  · intro x hx
    rcases List.mem_cons.mp hx with h | h
    · exact h
    · exact cl₁ x (by rw [c1]; exact h)
  · intro x hx
    rcases List.mem_cons.mp hx with h | h
    · exact h
    · exact cl₂ x (by rw [c2]; exact h)

end

end Ssz.RISCV64.ssz_decode_value.Pub
