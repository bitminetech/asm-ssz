import SszProofs.RISCV64.ssz_hash_tree_root.Ctx3
import SszProofs.RISCV64.ssz_serialize_size.Setup

/-! `ssz_hash_tree_root`: the memory of the first call (`mc1`): the bytes it keeps from the
entry, the words SETUP_CTX and TOP_SLOT wrote, and the zero table in the image. -/

namespace Ssz.RISCV64.ssz_hash_tree_root

open Crypto.RISCV64
open Ssz.Contract.HashTreeRoot
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt routineBase Routine)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites)

local notation "ofN" => BitVec.ofNat 64

/-- The memory of the first call. -/
def mc1 (e : Env) (m : Bytes) (a : Args) : Bytes := fun p => (writes e.cpu.mem (W1 e m a)).read8 p

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- A byte that is neither a stack byte nor a SETUP_CTX byte keeps its entry value. -/
theorem mc1_keep (adm : Adm b e m a) (hb : 128 ≤ b) (hF : a.scratch + 144 ≤ 2 ^ 64) {p : Address}
    (hs : ¬Machine.stack b e p) (hc : ¬InScr a p) : mc1 e m a p = m p := by
  unfold mc1
  rw [writes_read8_keep, adm.memory]
  intro w hw i hi he
  rcases w1_in adm hb hF w hw i hi with h | h
  · rw [← he] at h; exact hs h
  · rw [← he] at h; exact hc h

theorem inScr_notStack (adm : Adm b e m a) (hs : 144 ≤ scr m a) {p : Address} (h : InScr a p) :
    ¬Machine.stack b e p := fun h2 => (adm.stackApart p h2).2.2 (inScr_w hs h)

/-- A readable byte keeps its entry value. -/
theorem mc1_readable (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (hs : 144 ≤ scr m a) {p : Address}
    (hp : readable m a p) : mc1 e m a p = m p := by
  have sF := (facts ent adm).sF
  refine mc1_keep adm hb (by omega) (fun h => (adm.stackApart p h).2.1 hp) (fun hc => ?_)
  rcases hp with hp | hp | hp
  · exact input_notW ent (Or.inl hp) (inScr_w hs hc)
  · exact input_notW ent (Or.inr hp) (inScr_w hs hc)
  · unfold InScr Within at hc; unfold Within at hp; omega

/-- An image byte keeps its entry value. -/
theorem mc1_image (adm : Adm b e m a) (hb : 128 ≤ b) (hs : 144 ≤ scr m a) (hF : a.scratch + 144 ≤ 2 ^ 64)
    {p : Address} (hp : Machine.image e p) : mc1 e m a p = m p :=
  mc1_keep adm hb hF (fun h => (adm.stackApart p h).1 hp) (fun hc => adm.dataApart p (inScr_w hs hc) hp)

/-- A word written by SETUP_CTX, read in the call memory: the stores of TOP_SLOT are stack
stores away from it. -/
theorem mc1_scr (adm : Adm b e m a) (hb : 128 ≤ b) (hs : 144 ≤ scr m a) (hF : a.scratch + 144 ≤ 2 ^ 64)
    (i : Nat) (hi : i < (scrW e.base m a).length) (x : Nat) (hx : ((scrW e.base m a)[i]'hi).1 = ofN x)
    (hin : ∀ j < 8, InScr a (ofN x + ofN j))
    (apart : ∀ w ∈ (scrW e.base m a).drop (i + 1), ∀ j < 8, 8 ≤ (((scrW e.base m a)[i]'hi).1 + ofN j - w.1).toNat) :
    u64At (mc1 e m a) x = ((scrW e.base m a)[i]'hi).2.toNat := by
  rw [Ssz.RISCV64.ContractBridge.u64At_read64 (mc1 e m a) (writes e.cpu.mem (W1 e m a)) (fun _ => rfl)]
  unfold W1
  rw [Ssz.RISCV64.Mem.writes_append, Ssz.RISCV64.Mem.writes_read64_outside _ _ _ (fun w hw j hj => ?_),
    Ssz.RISCV64.Mem.writes_append, ← hx, ssz_serialize_size.read64_entry _ _ i hi apart]
  by_contra hc
  obtain ⟨k, hk, he⟩ := near (Nat.lt_of_not_le hc)
  have h1 := slotW_stack adm hb w hw k hk
  rw [← he] at h1
  exact inScr_notStack adm hs (hin j hj) h1

end

/-! ## The zero table -/

theorem base_fit {r : Routine} {args : List Nat} {b : Nat} {R W : Address → Prop} {e : Env} {m : Bytes}
    (adm : MachineL.Admissible r args b R W e m) : e.base.toNat + imageSpan ≤ 0x100000000 :=
  adm.placed.window.2

theorem zv_toNat {base : Addr} (h : base.toNat + imageSpan ≤ 0x100000000) : (zv base).toNat = base.toNat + 0x1c60 := by
  have := span_ge; unfold zv; bv_omega

theorem zv_al {r : Routine} {args : List Nat} {b : Nat} {R W : Address → Prop} {e : Env} {m : Bytes}
    (adm : MachineL.Admissible r args b R W e m) : (zv e.base).toNat % 8 = 0 := by
  rw [zv_toNat (base_fit adm)]; have := adm.placed.aligned; omega

/-- A byte of the zero table is an image byte. -/
theorem zt_image {r : Routine} {args : List Nat} {b : Nat} {R W : Address → Prop} {e : Env} {m : Bytes}
    (adm : MachineL.Admissible r args b R W e m) {p : Address} (hp : Within (zv e.base).toNat 2080 p) :
    Machine.image e p := by
  unfold Machine.image
  have bf := base_fit adm
  have := span_ge
  rw [zv_toNat bf] at hp; unfold Within at hp
  bv_omega

/-- Memory that agrees with the entry on the image holds the zero table there. -/
theorem zt_holds {r : Routine} {args : List Nat} {b : Nat} {R W : Address → Prop} {e : Env} {m : Bytes}
    (adm : MachineL.Admissible r args b R W e m) {mc : Bytes} (hmc : ∀ p, Machine.image e p → mc p = m p) :
    ZeroTable mc (zv e.base).toNat := by
  have bf := base_fit adm
  have sb := ssz_serialize_size.span_big
  apply Ssz.Proofs.Reference.ZeroTable.zeroTable_of_bytes mc _ _ ssz_serialize_size.zt_bytes
    (by unfold Fits; rw [zv_toNat bf]; omega)
  intro i hi
  have hi' : i < Image.zeroTable.image.size := by rw [ssz_serialize_size.zt_size]; exact hi
  have ad : Ssz.Layout.addr ((zv e.base).toNat + i) = routineBase e.base Image.zeroTable + ofN i := by
    rw [Ssz.RISCV64.SailRun.routine_address, ssz_serialize_size.zt_off, zv_toNat bf]
    unfold Ssz.Layout.addr; apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hmc _ (zt_image adm ?_), ← adm.memory, ad]
  · have L := adm.placed.loaded.1 _ ssz_serialize_size.zt_mem i hi'
    rw [L, Array.getElem?_toList, Array.getElem?_eq_getElem hi']
    simp [Routine.read, hi']
  · unfold Within Ssz.Layout.addr; rw [toNat_of (by rw [zv_toNat bf]; omega)]; omega

/-- The zero table is apart from every writable byte range. -/
theorem zt_apart {r : Routine} {args : List Nat} {b : Nat} {R W : Address → Prop} {e : Env} {m : Bytes}
    (adm : MachineL.Admissible r args b R W e m) {x n : Nat} (hn : 0 < n) (hx : x + n ≤ 2 ^ 64)
    (hw : ∀ p, Within x n p → W p) : Apart (zv e.base).toNat (65 * 32) x n := by
  have bf := base_fit adm
  have := span_ge
  apply apart_of_disj (by omega) hn (by rw [zv_toNat bf]; omega) hx
  intro p h1 h2
  exact adm.dataApart p (hw p h2) (zt_image adm h1)

end Ssz.RISCV64.ssz_hash_tree_root
