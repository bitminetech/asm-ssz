import SszProofs.RISCV64.ssz_serialize_size.CallWords
import SszProofs.Reference.CallSiteEncodeTop2
import SszProofs.Reference.ZeroTable

/-! The callee's entry at the call: `StackSetup` of the call-site lemma
`CallSite.EncodeTop.serializeSize_call` for the call memory `mcOf`. -/

namespace Ssz.RISCV64.ssz_serialize_size

open Crypto.RISCV64
open Ssz.Contract.SerializeSize
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.EncodeTop (StackSetup)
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
def slN (P : Pub) : Nat := (P.sp - ofN 144).toNat

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) (W : WordFacts e m a P)
include g W

theorem slN_eq : slN P = P.sp.toNat - 144 := by
  have := spBig W; unfold slN; bv_omega

/-- A byte of the call's slot or cursor is a stack byte. -/
theorem loc_stack {p : Crypto.Baseline.Address} (hp : Within (slN P) 48 p) : Machine.stack bound e p := by
  have s := slN_eq g W
  have big := spBig W
  unfold Within at hp
  unfold Machine.stack bound
  rw [← W.C.sp]
  rw [s] at hp
  generalize P.sp = sp at *
  bv_omega

end

/-! ## The zero table in the image -/

theorem zt_mem : Image.zeroTable ∈ Image.routines := by simp [Image.routines]

theorem zt_size : Image.zeroTable.image.size = 2080 := by decide +kernel

theorem zt_bytes : Image.zeroTable.image.toList = Ssz.Reference.ZeroTableBytes.bytes := by decide +kernel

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

/-! ## The setup -/

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) (W : WordFacts e m a P)
include g W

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
  obtain ⟨-, -, -, -, -, -, hff, -⟩ := g.ent.1.1
  simp only [descriptorAt, fieldStride] at hff
  rw [← (pubv g).2.2.2.1]; unfold fOff; omega

/-- The stack region in numbers. -/
theorem stk_iff (p : Crypto.Baseline.Address) :
    Machine.stack bound e p ↔ 0 < (P.sp - p).toNat ∧ (P.sp - p).toNat ≤ 1872 := by
  unfold Machine.stack bound; rw [W.C.sp]

/-- Bytes outside the stack and the written scratch words keep their entry value. -/
theorem mc_eq (p : Crypto.Baseline.Address) (hs : ¬Machine.stack bound e p)
    (hc : ¬(a.scratch + 8 ≤ p.toNat ∧ p.toNat < a.scratch + 144)) : mcOf base e a P p = m p := by
  rw [stk_iff g W] at hs
  exact mc_outside W.C g.adm.memory p (fun h => hs ⟨h.1, by omega⟩) hc

theorem scr_w {p : Crypto.Baseline.Address} (hp : Within a.scratch (scratchSize m a.scratch) p) : writable m a p :=
  Or.inr hp

/-- A byte of the frame locals is not readable, not writable and not in the image. -/
theorem loc_apart {p : Crypto.Baseline.Address} (hp : Within (slN P) 48 p) :
    ¬Machine.image e p ∧ ¬readable m a p ∧ ¬writable m a p := g.adm.stackApart p (loc_stack g W hp)

theorem within_sub {x n y k : Nat} {p : Crypto.Baseline.Address} (h1 : y ≤ x) (h2 : x + n ≤ y + k) (hp : Within x n p) :
    Within y k p := by unfold Within at *; omega

/-- The setup of the call. -/
theorem setup (hp : P.nScr ≤ P.scr) :
    StackSetup m (mcOf base e a P) a.type a.value a.scratch a.size 8 (slN P) (slN P + 32) := by
  have C := W.C
  have V := pubv g
  have ent := g.ent
  have hv := ent.1.1
  have tF := desc_facts ent
  have sl := slN_eq g W
  have big := spBig W
  have spA := C.spA
  have sF := C.sF
  have sbig := C.big
  unfold scr at sF sbig
  obtain ⟨-, -, ⟨sA, s8, sFit⟩, zA, zF, apSz, apIn, apScr, -⟩ := ent
  have hval : a.value < 2 ^ 64 := g.adm.argFit _ (by simp [args])
  -- agreement on the descriptor and the value
  have dAg : AgreeOn (descriptorBytes m a.type) m (mcOf base e a P) := by
    intro p hp
    refine mc_eq g W p (notStack g.adm (Or.inl hp)) ?_
    have := apScr.1
    unfold descriptorBytes Within at hp; simp only [descriptorAt] at hp
    unfold Apart scratchSize at this; simp only [descriptorAt] at this; omega
  have vAg : AgreeOn (valueBytes m a.type a.value) m (mcOf base e a P) := by
    intro p hp
    refine mc_eq g W p (notStack g.adm (Or.inr (Or.inl hp))) ?_
    intro hc
    exact apScr.2 p hp (by unfold Within scratchSize; omega)
  have hS := Ssz.Proofs.Reference.Frame.descSame_of_agree hv dAg
  have nO := no_lt g W
  have fO := fo_lt g W
  have imgEq : ∀ p, Machine.image e p → mcOf base e a P p = m p := by
    intro p hi
    refine mc_eq g W p (fun hs => (g.adm.stackApart p hs).1 hi) ?_
    intro hc
    exact g.adm.dataApart p (show writable m a p from scr_w g W (by unfold Within scratchSize; omega)) hi
  have zt := zt_holds g imgEq
  have hz : ctxZero (mcOf base e a P) (a.scratch + scrCtx) = (zv base).toNat := by
    unfold ctxZero scrCtx; rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega]; exact w_zero W
  have hsha : ctxSha (mcOf base e a P) (a.scratch + scrCtx) = a.scratch + scrSha := by
    unfold ctxSha scrCtx scrSha; rw [show a.scratch + 96 + 32 = a.scratch + 128 by omega]; exact w_sha W
  have stkByte : ∀ p, Within (slN P + 32) 16 p → ¬Machine.image e p ∧ ¬readable m a p ∧ ¬writable m a p :=
    fun p hp => loc_apart g W (within_sub g W (y := slN P) (k := 48) (by omega) (by omega) hp)
  have slByte : ∀ p, Within (slN P) 32 p → ¬Machine.image e p ∧ ¬readable m a p ∧ ¬writable m a p :=
    fun p hp => loc_apart g W (within_sub g W (y := slN P) (k := 48) (by omega) (by omega) hp)
  have zImg : ∀ p, Within (zv base).toNat 2080 p → Machine.image e p := fun p hp => zt_image g hp
  have bf := base_fit g
  have zvt := zv_toNat g
  refine ⟨dAg, vAg, ?_, hsha, ?_, by rw [sl]; omega, by unfold Fits; rw [sl]; omega, by rw [sl]; omega,
    by unfold Fits; rw [sl]; omega, by unfold Apart; omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the Ctx
    refine ⟨by unfold scrCtx; omega, by unfold Fits scrCtx; omega, ?_, ?_, ?_, ?_, ?_⟩
    · unfold ctxNodes scrCtx; rw [w_nodes W nO, hS.nodesOffset]; simp only [descriptorAt]; rw [← V.2.1]; rfl
    · unfold ctxFields scrCtx; rw [show a.scratch + 96 + 8 = a.scratch + 104 by omega, w_fields W fO,
        hS.fieldsOffset]; simp only [descriptorAt]; rw [← V.2.2.2.1]; rfl
    · rw [hsha]; unfold scrSha
      refine ⟨by omega, by unfold Fits; omega, w_sha0 W, ?_, ?_⟩
      · rw [show a.scratch + 8 + 8 = a.scratch + 16 by omega]; exact w_sha1 W
      · rw [show a.scratch + 8 + 16 = a.scratch + 24 by omega]; exact w_sha2 W
    · rw [hz]; exact zt
    · left; unfold ctxWrite scrCtx; rw [show a.scratch + 96 + 16 = a.scratch + 112 by omega]; exact w_write W
  · -- the slot
    unfold slotAt slotP slotB slotForm Ssz.Reference.topSlot
    have e8 : slN P + 8 = (P.sp - ofN 136).toNat := by rw [sl]; bv_omega
    have e16 : slN P + 16 = (P.sp - ofN 128).toNat := by rw [sl]; bv_omega
    rw [e8, e16]
    unfold slN
    rw [w_p W, w_b W, w_form W, Nat.mod_eq_of_lt hval]
    have hn : (Ssz.Reference.nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize = P.nSsz := by
      rw [← V.2.2.2.2.2.2]; rfl
    rw [hn]
    have hl : P.nSsz < 2 ^ 64 := by rw [← V.2.2.2.2.2.2]; exact u64_lt _ _
    unfold fv
    by_cases h0 : P.nSsz = 0
    · rw [if_pos h0, if_pos (by rw [h0]; decide)]; rfl
    · rw [if_neg h0, if_neg (by rw [toNat_of hl]; show ¬P.nSsz < 1; omega)]; rfl
  · apply apart_of_bytes (by omega) (by simp only [descriptorAt]; omega) (by omega) (by simp only [descriptorAt]; omega)
    intro p hp hd
    exact (stkByte p hp).2.1 (Or.inl hd)
  · apply apart_of_bytes (by omega) (by unfold scratchSize; omega) (by omega) (by unfold scratchSize; omega)
    intro p hp hd
    exact (stkByte p hp).2.2 (Or.inr hd)
  · rw [hz]
    apply apart_of_bytes (by omega) (by omega) (by omega) (by omega)
    intro p hp hd
    exact (stkByte p hp).1 (zImg p hd)
  · intro p hp hc
    exact (stkByte p hc).2.1 (Or.inr (Or.inl hp))
  · apply apart_of_bytes (by omega) (by unfold Fits at zF; omega) (by omega) (by omega)
    intro p hp hd
    exact (slByte p hp).2.2 (Or.inl hd)
  · apply apart_of_bytes (by omega) (by unfold Fits at zF; omega) (by omega) (by omega)
    intro p hp hd
    exact (stkByte p hp).2.2 (Or.inl hd)
  · rw [hz]
    apply apart_of_bytes (by omega) (by unfold Fits at zF; omega) (by omega) (by omega)
    intro p hp hd
    exact g.adm.dataApart p (Or.inl hd) (zImg p hp)

end

end Ssz.RISCV64.ssz_serialize_size
