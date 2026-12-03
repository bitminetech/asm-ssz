import SszProofs.RISCV64.ssz_value_level.Part

/-! Every path of `ssz_value_level` from the entry to label 90, and its stores. -/

namespace Ssz.RISCV64.ssz_value_level

open Crypto.RISCV64
open Ssz.Contract.ValueLevel
open Ssz.Layout
open Ssz.RISCV64.VL
open Ssz.RISCV64.Machine (Env)

local notation "ofN" => BitVec.ofNat 64

/-- The prologue: entry to the form test. -/
theorem pro (base : Addr) (a : Args) (P : Pub) :
    RunB base a P 0x10a0 (fun _ => []) (fun _ => regsOf (fixL a)) 0x10e0 (fun _ => Wpro a P) (viewD a P) 271 :=
  ((pro1 base a P).trans (pro2 base a P)).trans (pro3 base a P)

/-- The stores of label 40. -/
def Wf (a : Args) (W : List (Addr × Addr)) (st : Addr) (m : Bytes) : List (Addr × Addr) :=
  W ++ [(lv a 0x0, 0x3), (lv a 0x8, ofN (u64At m (a.node + 8))), (lv a 0x10, ofN a.node), (lv a 0x18, st)]

/-- The stores of label 50. -/
def Wp (a : Args) (W : List (Addr × Addr)) (ad ln : Addr) : List (Addr × Addr) :=
  W ++ [(lv a 0x0, 0x0), (lv a 0x10, ad), (lv a 0x18, ln), (lv a 0x8, (ln + 0x1f) >>> (5 : BitVec 6).toNat)]

/-- The stores of label 35. -/
def W35 (a : Args) (P : Pub) (W : List (Addr × Addr)) (cnt : Nat) (st : Addr) : List (Addr × Addr) :=
  W ++ [(lv a 0x0, 0x2), (lv a 0x8, ofN cnt), (lv a 0x10, ofN (eAddr P.nodes P.elem)), (lv a 0x18, st),
    (lv a 0x48, st)]

/-- The stores of label 32. -/
def W32 (a : Args) (P : Pub) (W : List (Addr × Addr)) (cnt : Nat) (st : Addr) (m : Bytes) : List (Addr × Addr) :=
  W ++ [(lv a 0x0, 0x1), (lv a 0x8, ofN cnt), (lv a 0x10, ofN (eAddr P.nodes P.elem)), (lv a 0x18, st),
    (lv a 0x20, ofN (u64At m (eAddr P.nodes P.elem + 32)))]

/-- The packed length of label 30 for basic elements. -/
def mulv (P : Pub) (cnt : Nat) (m : Bytes) : Addr :=
  ofN ((ofN cnt).toNat * (ofN (u64At m (eAddr P.nodes P.elem + 24))).toNat)

section
variable {base : Addr} {a : Args} {P : Pub}

theorem Whole.mono {W : Bytes → List (Addr × Addr)} {c c' : Nat} (h : Whole base a P W c) (hc : c ≤ c') :
    Whole base a P W c' := by
  obtain ⟨A, n, hn, r⟩ := h
  exact ⟨A, n, by omega, r⟩

end

/-- One path: its stores, its run, and the `level` it leaves. -/
def Res (base : Addr) (a : Args) (P : Pub) : Prop :=
  ∃ W : Bytes → List (Addr × Addr), (∀ m, InLevel a.level (W m)) ∧ Whole base a P W 320 ∧
    ∀ e m, Good base e m a P →
      HoldsLevel (fun p => (Ssz.RISCV64.Mem.writes e.cpu.mem (W m)).read8 p) a.level (asmLevel m a P)

end Ssz.RISCV64.ssz_value_level
