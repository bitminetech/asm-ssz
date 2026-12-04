import SszProofs.RISCV64.ssz_serialize_size.Ctx

/-! The memory at the call of `ssz_encode_value` (`mcOf`): the entry memory after ENTER,
SETUP_CTX, TOP_SLOT and the zero cursor. Bytes outside the frame and the 136 scratch bytes
from `scratch + 8` keep their entry value; the words the code wrote hold their values. -/

namespace Ssz.RISCV64.ssz_serialize_size

open Crypto.RISCV64
open Ssz.Contract.SerializeSize
open Ssz.Layout
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-- All stores before the call. -/
def WL (base : Addr) (e : Env) (a : Args) (P : Pub) : List (Addr × Addr) :=
  enterWrites e.cpu ++ scrW base a P ++ slotW a P

/-- The contract memory at the call. -/
def mcOf (base : Addr) (e : Env) (a : Args) (P : Pub) : Bytes := fun p => (writes e.cpu.mem (WL base e a P)).read8 p

/-- A read after a list of stores, at the address of entry `i`, when no later store
touches it. -/
theorem read64_entry (m : Memory) (L : List (Addr × Addr)) (i : Nat) (hi : i < L.length)
    (apart : ∀ w ∈ L.drop (i + 1), ∀ j < 8, 8 ≤ ((L[i]'hi).1 + BitVec.ofNat 64 j - w.1).toNat) :
    (writes m L).read64 (L[i]'hi).1 = (L[i]'hi).2 := by
  have e : L.take i ++ ((L[i]'hi).1, (L[i]'hi).2) :: L.drop (i + 1) = L := by
    rw [Prod.mk.eta, List.getElem_cons_drop hi, List.take_append_drop]
  have := Ssz.RISCV64.Mem.writes_read64_at m (L.take i) (L.drop (i + 1)) (L[i]'hi).1 (L[i]'hi).2 apart
  rw [e] at this
  exact this

/-- A byte away from every store keeps its value. -/
theorem read8_away (m : Memory) (L : List (Addr × Addr)) (p : Addr) (h : ∀ w ∈ L, 8 ≤ (p - w.1).toNat) :
    (writes m L).read8 p = m.read8 p := Ssz.RISCV64.Mem.writes_read8_outside L m p h

/-- The entry facts on the path to the call. -/
structure CallFacts (e : Env) (m : Bytes) (a : Args) (P : Pub) : Prop where
  sp : P.sp = e.cpu.reg 2
  spR : 0x80000000 + bound ≤ P.sp.toNat ∧ P.sp.toNat ≤ 0x100000000
  spA : P.sp.toNat % 16 = 0
  sA : a.scratch % 8 = 0
  sF : a.scratch + scr m a ≤ 2 ^ 64
  big : 256 ≤ scr m a

theorem callFacts {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    (hp : P.nScr ≤ P.scr) : CallFacts e m a P := by
  have F := facts g.ent g.adm
  have V := pubv g
  have g256 := nscr_ge g.ent
  rw [V.2.2.2.2.2.1] at g256
  refine ⟨V.1, by rw [V.1]; exact F.sp, by rw [V.1]; exact F.spA, F.sA, F.sF, ?_⟩
  rw [V.2.2.2.2.1]; omega

/-- Bytes outside the frame region and outside `[scratch + 8, scratch + 144)` keep their
entry value. -/
theorem mc_outside {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (C : CallFacts e m a P)
    (hm : ∀ p, e.cpu.mem.read8 p = m p) (p : Addr)
    (hs : ¬(0 < (P.sp - p).toNat ∧ (P.sp - p).toNat ≤ 144))
    (hc : ¬(a.scratch + 8 ≤ p.toNat ∧ p.toNat < a.scratch + 144)) :
    mcOf base e a P p = m p := by
  unfold mcOf
  rw [read8_away _ _ _ ?_, hm]
  have sp := C.spR
  have sF := C.sF
  have big := C.big
  unfold bound at sp
  intro w hw
  simp only [WL, List.mem_append] at hw
  rcases hw with (hw | hw) | hw
  · obtain ⟨j, hj8, hj, hwj⟩ := (C.sp ▸ inFrame_enter e.cpu) w hw
    rw [hwj]
    generalize P.sp = sp at *
    bv_omega
  · obtain ⟨j, hj8, hj, hwj⟩ := inScr_scrW base a P w hw
    rw [hwj]
    rw [BitVec.toNat_sub, toNat_of (by omega)]
    omega
  · obtain ⟨j, hj8, hj, hwj⟩ := inFrame_slotW a P w hw
    rw [hwj]
    generalize P.sp = sp at *
    bv_omega

end Ssz.RISCV64.ssz_serialize_size

namespace Ssz.RISCV64.ssz_serialize_size

open Crypto.RISCV64
open Ssz.Contract.SerializeSize
open Ssz.Layout
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)

local notation "ofN" => BitVec.ofNat 64

/-! ## The stores in normal form -/

/-- The scratch stores with addresses `scratch + j`. -/
def scrN (base : Addr) (a : Args) (P : Pub) : List (Addr × Addr) :=
  [(ofN (a.scratch + 96), ofN (a.type + P.nOff)), (ofN (a.scratch + 104), ofN (a.type + P.fOff)),
   (ofN (a.scratch + 112), 0), (ofN (a.scratch + 120), 0), (ofN (a.scratch + 128), ofN (a.scratch + 8)),
   (ofN (a.scratch + 8), 0x58), (ofN (a.scratch + 16), 0x18), (ofN (a.scratch + 24), 0x40),
   (ofN (a.scratch + 136), zv base)]

/-- The slot and cursor stores with addresses `sp − k`. -/
def slotN (a : Args) (P : Pub) : List (Addr × Addr) :=
  [(P.sp - ofN 144, ofN a.value), (P.sp - ofN 136, ofN a.value), (P.sp - ofN 128, fv P), (P.sp - ofN 112, 0)]

theorem scrW_eq (base : Addr) (a : Args) (P : Pub) : scrW base a P = scrN base a P := by
  simp only [scrW, scrN, List.cons.injEq, Prod.mk.injEq, and_true]
  refine ⟨by addrEqS, by addrEqS, by addrEqS, by addrEqS, by addrEqS, by addrEqS, by addrEqS, by addrEqS, by addrEqS⟩

theorem slotW_eq (a : Args) (P : Pub) : slotW a P = slotN a P := by
  simp only [slotW, slotN, spc, List.cons.injEq, Prod.mk.injEq, and_true]
  refine ⟨by bv_omega, by bv_omega, by bv_omega, by bv_omega⟩

theorem WL_eq (base : Addr) (e : Env) (a : Args) (P : Pub) :
    WL base e a P = enterWrites e.cpu ++ (scrN base a P ++ slotN a P) := by
  rw [WL, scrW_eq, slotW_eq, List.append_assoc]

theorem enter_length (c : CPU) : (enterWrites c).length = 11 := by simp [enterWrites]

/-- A word of the call memory read through its entry `i` (counted after ENTER). -/
theorem mc_u64 (base : Addr) (e : Env) (a : Args) (P : Pub) (i : Nat)
    (hi : i < (scrN base a P ++ slotN a P).length) (x : Nat)
    (hx : ((scrN base a P ++ slotN a P)[i]'hi).1 = ofN x)
    (apart : ∀ w ∈ (scrN base a P ++ slotN a P).drop (i + 1), ∀ j < 8,
      8 ≤ (((scrN base a P ++ slotN a P)[i]'hi).1 + ofN j - w.1).toNat) :
    u64At (mcOf base e a P) x = ((scrN base a P ++ slotN a P)[i]'hi).2.toNat := by
  rw [Ssz.RISCV64.ContractBridge.u64At_read64 (mcOf base e a P) (writes e.cpu.mem (WL base e a P)) (fun _ => rfl),
    WL_eq, ← hx]
  have hi' : 11 + i < (enterWrites e.cpu ++ (scrN base a P ++ slotN a P)).length := by
    rw [List.length_append, enter_length]; omega
  have g : (enterWrites e.cpu ++ (scrN base a P ++ slotN a P))[11 + i]'hi' = (scrN base a P ++ slotN a P)[i]'hi := by
    rw [List.getElem_append_right (by rw [enter_length]; omega)]
    congr 1; rw [enter_length]; omega
  rw [← g, read64_entry]
  intro w hw j hj
  rw [g]
  apply apart w _ j hj
  rw [List.drop_append, List.drop_eq_nil_of_le (by rw [enter_length]; omega), List.nil_append, enter_length] at hw
  rwa [show 11 + i + 1 - 11 = i + 1 by omega] at hw

end Ssz.RISCV64.ssz_serialize_size
