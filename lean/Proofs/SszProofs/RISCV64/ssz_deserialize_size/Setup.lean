import SszProofs.RISCV64.ssz_deserialize_size.CallMem
import SszProofs.Reference.CallSiteDecodeTop
import SszProofs.Reference.ZeroTable
import SszProofs.RISCV64.ssz_serialize_size.Setup

/-! The callee's setup at the call: `TopSetup` of the call-site lemmas
`CallSite.DecodeTop` for the call memory `mcOf`. -/

namespace Ssz.RISCV64.ssz_deserialize_size

open Crypto.RISCV64
open Ssz.Contract.DeserializeSize
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.FrameMacros (enterWrites)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.DecodeTop (TopSetup deSlot)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64 (routineBase Routine)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-- Two byte ranges with no common byte are apart. -/
theorem apart_of_bytes {x n y k : Nat} (hx : x + n ≤ 2 ^ 64) (hy : y + k ≤ 2 ^ 64) (hn : 0 < n) (hk : 0 < k)
    (h : ∀ p : Crypto.Baseline.Address, Within x n p → ¬Within y k p) : Apart x n y k := by
  unfold Apart
  by_contra hc
  have hlt : max x y < 2 ^ 64 := by omega
  apply h (ofN (max x y))
  · unfold Within; rw [toNat_of hlt]; omega
  · unfold Within; rw [toNat_of hlt]; omega

/-- The call's `sp` (`sl`) and cursor (`sl + 32`). -/
def slN (P : Pub) : Nat := (P.sp - ofN 160).toNat

/-- The encoding's start and count in the contract's terms. -/
def startOf (m : Bytes) (a : Args) : Nat := a.serialized + byteListOffset m a.serialized
def countOf (m : Bytes) (a : Args) : Nat := byteListCount m a.serialized

/-- Bytes outside the frame region and outside `[scratch + 8, scratch + 144)` keep their
entry value. -/
theorem mc_outside {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (C : CallFacts e m a P)
    {x : List (Addr × Addr)} (hx : XN P x)
    (hm : ∀ p, e.cpu.mem.read8 p = m p) (p : Addr)
    (hs : ¬(0 < (P.sp - p).toNat ∧ (P.sp - p).toNat ≤ 160))
    (hc : ¬(a.scratch + 8 ≤ p.toNat ∧ p.toNat < a.scratch + 144)) :
    mcOf base e a P x p = m p := by
  unfold mcOf
  rw [Ssz.RISCV64.Mem.writes_read8_outside _ _ _ ?_, hm]
  have sp := C.spR
  have sF := scF C
  unfold bound at sp
  intro w hw
  simp only [WN, List.mem_append] at hw
  rcases hw with hw | hw | hw | hw
  · obtain ⟨j, hj8, hj, hwj⟩ := (C.sp ▸ inFrame_enter e.cpu) w hw
    rw [hwj]
    generalize P.sp = sp at *
    bv_omega
  · simp only [scrN, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (simp only; rw [BitVec.toNat_sub, toNat_of (by omega)]; omega)
  · simp only [topN, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl <;> (simp only; generalize P.sp = sp at *; bv_omega)
  · rcases hx w hw with h | h <;> (rw [h]; generalize P.sp = sp at *; bv_omega)

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) (C : CallFacts e m a P)
include g C

theorem slN_eq : slN P = P.sp.toNat - 160 := by
  have := spBig C; unfold slN; bv_omega

/-- A byte of the call's slot or cursor is a stack byte. -/
theorem loc_stack {p : Crypto.Baseline.Address} (hp : Within (slN P) 48 p) : Machine.stack bound e p := by
  have s := slN_eq g C
  have big := spBig C
  unfold Within at hp
  unfold Machine.stack bound
  rw [← C.sp]
  rw [s] at hp
  generalize P.sp = sp at *
  bv_omega

theorem stk_iff (p : Crypto.Baseline.Address) :
    Machine.stack bound e p ↔ 0 < (P.sp - p).toNat ∧ (P.sp - p).toNat ≤ 4384 := by
  unfold Machine.stack bound; rw [C.sp]

/-- Bytes outside the stack and the written scratch words keep their entry value. -/
theorem mc_eq {x : List (Addr × Addr)} (hx : XN P x) (p : Crypto.Baseline.Address) (hs : ¬Machine.stack bound e p)
    (hc : ¬(a.scratch + 8 ≤ p.toNat ∧ p.toNat < a.scratch + 144)) : mcOf base e a P x p = m p := by
  rw [stk_iff g C] at hs
  exact mc_outside C hx g.adm.memory p (fun h => hs ⟨h.1, by omega⟩) hc

theorem scr_w {p : Crypto.Baseline.Address} (hp : Within a.scratch (scratchSize m a.scratch) p) : writable m a p :=
  Or.inr hp

/-- A byte of the frame locals is not readable, not writable and not in the image. -/
theorem loc_apart {p : Crypto.Baseline.Address} (hp : Within (slN P) 48 p) :
    ¬Machine.image e p ∧ ¬readable m a p ∧ ¬writable m a p := g.adm.stackApart p (loc_stack g C hp)

theorem no_lt : a.type + P.nOff < 2 ^ 64 := by
  have tF := desc_facts g.ent
  rw [← (pubv g).2.1]; have := tF.2.1; have := tF.2.2.2.2.2.1; omega

theorem fo_lt : a.type + P.fOff < 2 ^ 64 := by
  have tF := desc_facts g.ent
  have hd : descriptorBytes m a.type (ofN (a.type + u64At m a.type - 1)) := by
    unfold descriptorBytes Within; simp only [descriptorAt]
    have := tF.2.1; have := tF.2.2.2.2.2.2
    rw [toNat_of (by omega)]; omega
  have hlow := read_low g.adm (Or.inl hd)
  have := tF.2.1; have := tF.2.2.2.2.2.2
  rw [toNat_of (by omega)] at hlow
  obtain ⟨-, -, -, -, -, -, hff, -⟩ := g.ent.1
  simp only [descriptorAt, fieldStride] at hff
  rw [← (pubv g).2.2.2.1]; unfold fOff; omega

theorem st_eq : stP a P = startOf m a := by
  unfold stP startOf; rw [← (pubv2 g).2.2.1]; rfl

theorem cnt_eq : cntP P = countOf m a := by
  unfold cntP countOf; rw [← (pubv2 g).2.2.2]; rfl

end

/-! ## The zero table in the image -/

theorem zt_mem : Image.zeroTable ∈ Image.routines := ssz_serialize_size.zt_mem

theorem zt_size : Image.zeroTable.image.size = 2080 := ssz_serialize_size.zt_size

theorem zt_bytes : Image.zeroTable.image.toList = Ssz.Reference.ZeroTableBytes.bytes := ssz_serialize_size.zt_bytes

theorem zt_off : Image.zeroTable.offset = 0x1c60 := rfl

theorem span_big : 0x1c60 + 2080 ≤ imageSpan := by unfold imageSpan Image.shaOffset; omega

theorem zv_eq (base : Addr) : zv base = base + ofN 0x1c60 := by unfold zv; bv_omega

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
include g

theorem base_fit : base.toNat + imageSpan ≤ 0x100000000 := by
  have := g.adm.placed.window; rw [g.base] at this; exact this.2

theorem zv_toNat : (zv base).toNat = base.toNat + 0x1c60 := by
  have := base_fit g; have := span_big; rw [zv_eq]; bv_omega

/-- A byte of the zero table is an image byte. -/
theorem zt_image {p : Crypto.Baseline.Address} (hp : Within (zv base).toNat 2080 p) : Machine.image e p := by
  unfold Machine.image; rw [g.base]
  have := base_fit g; have := span_big
  rw [zv_toNat g] at hp; unfold Within at hp
  bv_omega

/-- Memory that agrees with the entry on the image holds the zero table there. -/
theorem zt_holds {mc : Bytes} (hmc : ∀ p, Machine.image e p → mc p = m p) : ZeroTable mc (zv base).toNat := by
  have bf := base_fit g
  have sb := span_big
  apply Ssz.Proofs.Reference.ZeroTable.zeroTable_of_bytes mc _ _ zt_bytes
    (by unfold Fits; rw [zv_toNat g]; omega)
  intro i hi
  have hi' : i < Image.zeroTable.image.size := by rw [zt_size]; exact hi
  have ad : Ssz.Layout.addr ((zv base).toNat + i) = routineBase base Image.zeroTable + ofN i := by
    rw [Ssz.RISCV64.SailRun.routine_address, zt_off, zv_toNat g]
    unfold Ssz.Layout.addr; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hmc _ (zt_image g ?_), ← g.adm.memory, ad]
  · have L := g.adm.placed.loaded.1 _ zt_mem i hi'
    rw [g.base] at L
    rw [L, Array.getElem?_toList, Array.getElem?_eq_getElem hi']
    simp [Routine.read, hi']
  · unfold Within Ssz.Layout.addr; rw [toNat_of (by rw [zv_toNat g]; omega)]; omega

end

theorem within_sub {x n y k : Nat} {p : Crypto.Baseline.Address} (h1 : y ≤ x) (h2 : x + n ≤ y + k) (hp : Within x n p) :
    Within y k p := by unfold Within at *; omega

/-! ## The setup -/

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) (C : CallFacts e m a P)
include g C

set_option maxHeartbeats 2000000 in
/-- The setup of the call, for the stores `x` of the form word (and `cursor.next`). The
cursor and an empty encoding are apart (`hE`): see the handoff note (finding E0). -/
theorem setup {x : List (Addr × Addr)} (hx : XN P x)
    (hform : u64At (mcOf base e a P x) (slN P + 16) = (deSlot (descriptorAt m a.type) 0).form)
    (hnx : (Ssz.Reference.nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 →
      u64At (mcOf base e a P x) (slN P + 40) =
        (Ssz.Reference.nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).memSize)
    (hE : countOf m a = 0 → Apart (slN P + 32) 16 (startOf m a) 0) :
    TopSetup m (mcOf base e a P x) a.type (a.scratch + 96) (slN P) (slN P + 32) (startOf m a) (countOf m a) 0
      (u64At (mcOf base e a P x) (slN P + 40)) := by
  have V := pubv g
  have tF := desc_facts g.ent
  have sl := slN_eq g C
  have big := spBig C
  have spA := C.spA
  have sF := C.sF
  have sbig := C.big
  unfold scr at sF sbig
  have hstE := st_eq g C
  have hcnE := cnt_eq g C
  obtain ⟨hv, ⟨bA, b24, -, bS, bF⟩, ⟨sA, s8, sFit⟩, -, -, -, -, -, apScrT, apScrB, encLt, cnt32, end63, b1, b2, b3, dEnd⟩ :=
    g.ent
  unfold Fits byteListOffset byteListSize byteListCount at *
  simp only [startOf, countOf, byteListOffset, byteListCount] at hE hstE hcnE ⊢
  unfold Apart scratchSize at apScrT apScrB
  simp only [D, descriptorAt] at apScrT
  have dAg : AgreeOn (descriptorBytes m a.type) m (mcOf base e a P x) := by
    intro p hp
    refine mc_eq g C hx p (notStack g.adm (Or.inl hp)) ?_
    unfold descriptorBytes Within at hp; simp only [descriptorAt] at hp
    omega
  have eAg : AgreeOn (Within (a.serialized + u64At m (a.serialized + 8)) (u64At m (a.serialized + 16))) m
      (mcOf base e a P x) := by
    intro p hp
    refine mc_eq g C hx p (notStack g.adm (Or.inr (Or.inr (Or.inl hp)))) ?_
    unfold Within at hp
    omega
  have hS := Ssz.Proofs.Reference.Frame.descSame_of_agree hv dAg
  have nO := no_lt g C
  have fO := fo_lt g C
  have imgEq : ∀ p, Machine.image e p → mcOf base e a P x p = m p := by
    intro p hi
    refine mc_eq g C hx p (fun hs => (g.adm.stackApart p hs).1 hi) ?_
    intro hc
    exact g.adm.dataApart p (show writable m a p from scr_w g C (by unfold Within scratchSize; omega)) hi
  have zt := zt_holds g imgEq
  have hz : ctxZero (mcOf base e a P x) (a.scratch + 96) = (zv base).toNat := by
    unfold ctxZero; rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega]; exact w_zero C hx
  have hsha : ctxSha (mcOf base e a P x) (a.scratch + 96) = a.scratch + 8 := by
    unfold ctxSha; rw [show a.scratch + 96 + 32 = a.scratch + 128 by omega]; exact w_sha C hx
  have stkByte : ∀ p, Within (slN P + 32) 16 p → ¬Machine.image e p ∧ ¬readable m a p ∧ ¬writable m a p :=
    fun p hp => loc_apart g C (within_sub (y := slN P) (k := 48) (by omega) (by omega) hp)
  have zImg : ∀ p, Within (zv base).toNat 2080 p → Machine.image e p := fun p hp => zt_image g hp
  have bf := base_fit g
  have zvt := zv_toNat g
  have e128 : slN P + 32 = (P.sp - ofN 128).toNat := by rw [sl]; bv_omega
  have e152 : slN P + 8 = (P.sp - ofN 152).toNat := by rw [sl]; bv_omega
  have e136 : slN P + 24 = (P.sp - ofN 136).toNat := by rw [sl]; bv_omega
  have st64 : stP a P < 2 ^ 64 := by rw [hstE]; omega
  have cn64 : cntP P < 2 ^ 64 := by rw [hcnE]; omega
  refine ⟨hv, dAg, eAg, ?_, ?_, ?_, ?_, by rw [sl]; omega, by unfold Fits; rw [sl]; omega, by rw [sl]; omega,
    by unfold Fits; rw [sl]; omega, by unfold Apart; omega, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨by omega, ?_⟩, ⟨u64_lt _ _, rfl⟩,
    fun h => by rw [hnx h]; omega, by unfold Fits; omega, cnt32, end63, ⟨b1, b2, b3⟩, dEnd⟩
  · -- the Ctx
    refine ⟨by omega, by unfold Fits; omega, ?_, ?_, ?_, ?_, ?_⟩
    · unfold ctxNodes; rw [w_nodes C hx nO, hS.nodesOffset]; simp only [descriptorAt]; rw [← V.2.1]; rfl
    · unfold ctxFields; rw [show a.scratch + 96 + 8 = a.scratch + 104 by omega, w_fields C hx fO,
        hS.fieldsOffset]; simp only [descriptorAt]; rw [← V.2.2.2.1]; rfl
    · rw [hsha]
      refine ⟨by omega, by unfold Fits; omega, w_sha0 C hx, ?_, ?_⟩
      · rw [show a.scratch + 8 + 8 = a.scratch + 16 by omega]; exact w_sha1 C hx
      · rw [show a.scratch + 8 + 16 = a.scratch + 24 by omega]; exact w_sha2 C hx
    · rw [hz]; exact zt
    · left; unfold ctxWrite; rw [show a.scratch + 96 + 16 = a.scratch + 112 by omega]; exact w_write C hx
  · unfold ctxEnd; rw [show a.scratch + 96 + 24 = a.scratch + 120 by omega, w_end C hx (by omega), hstE, hcnE]
  · -- the slot
    obtain ⟨h1, h2⟩ := Ssz.Proofs.Reference.CallSite.DecodeTop.deSlot_bp (descriptorAt m a.type) 0
    have hp0 : u64At (mcOf base e a P x) (slN P) = 0 := by unfold slN; exact w_p C hx
    have hb0 : u64At (mcOf base e a P x) (slN P + 8) = 0 := by rw [e152]; exact w_b C hx
    unfold slotAt slotP slotB slotForm
    rw [hp0, hb0, hform]
    generalize deSlot (descriptorAt m a.type) 0 = s at h1 h2 ⊢
    cases s; simp_all
  · unfold slotScope; rw [e136, w_scope C hx cn64, hcnE]
  · -- the cursor and the descriptor
    apply apart_of_bytes (by omega) (by rw [hS.size]; simp only [descriptorAt]; omega) (by omega)
      (by rw [hS.size]; simp only [descriptorAt]; omega)
    intro p hp hd
    rw [hS.size] at hd
    exact (stkByte p hp).2.1 (Or.inl hd)
  · apply apart_of_bytes (by omega) (by omega) (by omega) (by omega)
    intro p hp hd
    exact (stkByte p hp).2.2 (scr_w g C (within_sub (by omega) (by unfold scratchSize; omega) hd))
  · rw [hsha]
    apply apart_of_bytes (by omega) (by omega) (by omega) (by omega)
    intro p hp hd
    exact (stkByte p hp).2.2 (scr_w g C (within_sub (by omega) (by unfold scratchSize; omega) hd))
  · rw [hz]
    apply apart_of_bytes (by omega) (by omega) (by omega) (by omega)
    intro p hp hd
    exact (stkByte p hp).1 (zImg p hd)
  · by_cases h0 : u64At m (a.serialized + 16) = 0
    · rw [h0]; exact hE h0
    · apply apart_of_bytes (by omega) (by omega) (by omega) (by omega)
      intro p hp hd
      exact (stkByte p hp).2.1 (Or.inr (Or.inr (Or.inl hd)))
  · rw [e128, w_pos C hx st64, hstE]

end

end Ssz.RISCV64.ssz_deserialize_size
