import SszProofs.RISCV64.ssz_hash_tree_root.Pre

/-! `ssz_hash_tree_root` after the scratch check (offsets 0x7de to the `jal` at 0x844):
SETUP_CTX fills the `Ctx` at `scratch + 96` and the `sha` header at `scratch + 8`, TOP_SLOT
writes the slot at the new `sp`, and the arguments of `ssz_value_level`. -/

namespace Ssz.RISCV64.ssz_hash_tree_root

open Crypto.RISCV64
open Ssz.Contract.HashTreeRoot
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.VL2
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_hash_tree_root.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites)

local notation "ofN" => BitVec.ofNat 64

/-- The scratch passes the check only when it has at least 256 bytes. -/
theorem big_scr {m : Bytes} {a : Args} (hv : DescriptorValid m a.type) (h : ¬scr m a < nScr m a) : 256 ≤ scr m a := by
  have e1 := need_eq hv
  have e2 := Ssz.Proofs.Reference.HashTreeRootWalk.scratchNeed_eq m a.type hv
  unfold scrWork at e2
  omega

/-- The zero table address that `lla` computes. -/
def zv (base : Addr) : Addr := base + ofN 0x81c + 0x2000 + 0xfffffffffffff83c

/-- The form word of the slot. -/
def fv (m : Bytes) (a : Args) : Addr :=
  (if (ofN (nSsz m a)).toNat < (1 : Addr).toNat then (1 : Addr) else 0) <<< (1 : BitVec 6).toNat

/-- The stores of SETUP_CTX. -/
def scrW (base : Addr) (m : Bytes) (a : Args) : List (Addr × Addr) :=
  [(ofN (a.scratch + 96) + 0x0, ofN (a.type + nOff m a)), (ofN (a.scratch + 96) + 0x8, ofN (a.type + fOff m a)),
    (ofN (a.scratch + 96) + 0x10, 0), (ofN (a.scratch + 96) + 0x18, 0), (ofN (a.scratch + 96) + 0x20, ofN (a.scratch + 8)),
    (ofN (a.scratch + 8) + 0x0, 0x58), (ofN (a.scratch + 8) + 0x8, 0x18), (ofN (a.scratch + 8) + 0x10, 0x40),
    (ofN (a.scratch + 96) + 0x28, zv base)]

/-- The stores of TOP_SLOT. -/
def slotW (e : Env) (m : Bytes) (a : Args) : List (Addr × Addr) :=
  [(sp1 e + 0x0, ofN a.value), (sp1 e + 0x8, ofN a.value), (sp1 e + 0x10, fv m a)]

/-- The stores before the first call. -/
def W1 (e : Env) (m : Bytes) (a : Args) : List (Addr × Addr) := enterWrites e.cpu ++ scrW e.base m a ++ slotW e m a

/-- The view at the first call. -/
def viewJ (m : Bytes) (a : Args) (e : Env) : Regs :=
  regsOf [(0, 0), (2, sp1 e), (19, ofN a.value), (20, ofN a.root), (21, ofN a.scratch), (18, ofN (nd m a)),
    (9, ofN (a.scratch + 96)), (22, ofN (a.scratch + 160)), (10, ofN (a.scratch + 96)), (11, ofN (nd m a)),
    (12, sp1 e), (13, ofN (a.scratch + 160))]

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The bytes `[scratch + 8, scratch + 144)` that SETUP_CTX writes. -/
def InScr (a : Args) (p : Address) : Prop := Within (a.scratch + 8) 136 p

theorem inScr_of (hF : a.scratch + 144 ≤ 2 ^ 64) {j : Nat} (hj : 8 ≤ j) (hj' : j + 8 ≤ 144) {ad : Addr}
    (had : ad = ofN (a.scratch + j)) {i : Nat} (hi : i < 8) : InScr a (ad + ofN i) := by
  subst had
  unfold InScr Within
  rw [← BitVec.ofNat_add, toNat_of (by omega)]; omega

theorem scrW_in (hF : a.scratch + 144 ≤ 2 ^ 64) (base : Addr) : ∀ w ∈ scrW base m a, ∀ i < 8, InScr a (w.1 + ofN i) := by
  intro w hw i hi
  simp only [scrW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact inScr_of hF (j := 96) (by omega) (by omega) (by addrEqH) hi
  · exact inScr_of hF (j := 104) (by omega) (by omega) (by addrEqH) hi
  · exact inScr_of hF (j := 112) (by omega) (by omega) (by addrEqH) hi
  · exact inScr_of hF (j := 120) (by omega) (by omega) (by addrEqH) hi
  · exact inScr_of hF (j := 128) (by omega) (by omega) (by addrEqH) hi
  · exact inScr_of hF (j := 8) (by omega) (by omega) (by addrEqH) hi
  · exact inScr_of hF (j := 16) (by omega) (by omega) (by addrEqH) hi
  · exact inScr_of hF (j := 24) (by omega) (by omega) (by addrEqH) hi
  · exact inScr_of hF (j := 136) (by omega) (by omega) (by addrEqH) hi

/-- A scratch byte of SETUP_CTX is writable once the check passes. -/
theorem inScr_w (hs : 144 ≤ scr m a) {p : Address} (h : InScr a p) : writable m a p := by
  right; unfold scratchBytes Within scratchSize; unfold InScr Within at h; unfold scr at hs; omega

/-- A store of SETUP_CTX: aligned, writable, passing the footprint check. -/
theorem st_scr (ent : entry m a) (adm : Adm b e m a) (hs : 144 ≤ scr m a) {j : Nat} (hj8 : 8 ≤ j)
    (hj : j + 8 ≤ 144) (hjA : j % 8 = 0) {ad : Addr} (had : ad = ofN (a.scratch + j)) :
    ad.toNat % 8 = 0 ∧ e.cpu.mem.canWrite ad 8 = true ∧ Q b e m a (.write ad .double) := by
  have F := facts ent adm
  have sF := F.sF
  have sA := F.sA
  have wr : ∀ i < 8, writable m a (ad + ofN i) := fun i hi => inScr_w hs (inScr_of (by omega) hj8 hj had hi)
  subst had
  refine ⟨by rw [toNat_of (by omega)]; omega, ?_, ?_⟩
  · apply Ssz.RISCV64.Bytes.canWrite_of_bytes
    intro i hi
    exact (adm.writePerm _ (wr i hi)).2
  · apply Footprint.ok_write
    intro i hi _ _
    exact wr i hi

/-- A word of the descriptor is neither a stack byte nor a SETUP_CTX byte. -/
theorem desc_away (ent : entry m a) (adm : Adm b e m a) (hs144 : 144 ≤ scr m a) {x : Nat} (h : ReadOk m a x)
    (hd : ∀ i < 8, descriptorBytes m a.type (ofN (x + i))) {W : List (Addr × Addr)}
    (hW : ∀ w ∈ W, ∀ i < 8, Machine.stack b e (w.1 + ofN i) ∨ InScr a (w.1 + ofN i)) : Away W (ofN x) := by
  apply away_of (fun p => Machine.stack b e p ∨ InScr a p) hW
  intro i hi hc
  rw [← BitVec.ofNat_add] at hc
  rcases hc with hc | hc
  · exact (adm.stackApart _ hc).2.1 (h.rd i hi)
  · have h1 := hd i hi
    have hS := ent.2.2.2.2.2.1.1
    unfold descriptorBytes Within at h1
    unfold InScr Within at hc
    unfold Apart scratchSize at hS
    unfold scr at hs144
    omega

theorem desc_in (hv : DescriptorValid m a.type) {k : Nat} (hk : k ≤ 40) (hk8 : k % 8 = 0) :
    ∀ i < 8, descriptorBytes m a.type (ofN (a.type + k + i)) := by
  obtain ⟨tA, tF, no, -, -, -, s48⟩ := desc_facts hv
  intro i hi
  unfold descriptorBytes Within
  rw [toNat_of (by omega)]
  simp only [descriptorAt]
  omega

theorem node_in (hv : DescriptorValid m a.type) {k : Nat} (hk : k ≤ 64) (hk8 : k % 8 = 0) :
    ∀ i < 8, descriptorBytes m a.type (ofN (nd m a + k + i)) := by
  obtain ⟨tA, tF, no, noA, hr, hnc, s48⟩ := desc_facts hv
  have : 72 * rootI m a + 72 ≤ 72 * u64At m (a.type + 16) := by omega
  intro i hi
  unfold nd descriptorBytes Within
  rw [toNat_of (by omega)]
  simp only [descriptorAt]
  omega

end

end Ssz.RISCV64.ssz_hash_tree_root
