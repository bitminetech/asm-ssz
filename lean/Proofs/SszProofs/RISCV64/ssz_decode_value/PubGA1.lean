import SszProofs.RISCV64.ssz_decode_value.PathsP
import SszProofs.RISCV64.ssz_subtree_root.PubExtract

/-! Group A for two calls (pair version of `groupAP`), part 1: the dispatch blocks with explicit
access lists (`extract_lists`). -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

section
variable {C : Call} (g : Good C)
include g

theorem pre20 (hp : (sl C).form = formPlace) (hs : (nd C).sszSize ≠ 0) (hk : (nd C).kind ≠ kindContainer)
    (hv : (nd C).kind = kindVector) :
    RunC C 0x11c2 (V0' C) (M0 C) 0x1260 (V20 C) (fun mem => Frm C mem ∧ Cur C (st0 C) mem) 7 := by
  have pre : RunC C 0x11c2 (V0' C) (M0 C) 0x1260 (V3 C) (M0 C) 7 :=
    ((((((placeHead g hp).trans (sizeLd g)).trans (sizeNZ g hs)).trans (li9 g)).trans (kindN9 g hk)).trans
      (li7 g)).trans (kind7 g hv)
  exact pre.mono (fun _ _ h => h) (fun _ h => h) (by unfold V20 keep V3 V2 V1; wkr) (fun _ h => h)

theorem pre30p (hp : (sl C).form = formPlace) (hs : (nd C).sszSize = 0) :
    RunC C 0x11c2 (V0' C) (M0 C) 0x12a8 (V30 C) (fun mem => Frm C mem ∧ Cur C (stA C) mem) 3 := by
  have pre : RunC C 0x11c2 (V0' C) (M0 C) 0x12a8 (V1 C) (M0 C) 3 :=
    ((placeHead g hp).trans (sizeLd g)).trans (sizeZ g hs)
  refine pre.mono (fun _ _ h => h) (fun _ h => h) ?_ ?_
  · unfold V30; rw [rA_place hp, bA_place hp]; unfold keep V1; wkr
  · intro mem h; rw [stA_place hp]; exact h

theorem pre30n (hp : (sl C).form ≠ formPlace) (hk : (nd C).kind ≠ kindContainer) :
    RunC C 0x11c2 (V0' C) (M0 C) 0x12a8 (V30 C) (fun mem => Frm C mem ∧ Cur C (stA C) mem) 9 := by
  have hsp := span_ge
  have R1 := nonHead g hp
  have R2 := RunC.snoc R1 (RunC.f1 (ssz_encode_value.E.li at_50 (by omega) (by decide) (by decide)))
  have R3 := RunC.snoc R2 (RunC.f1 (ssz_encode_value.E.brF (vx := ofN (nd C).kind) (vy := ofN 9) at_52
    (by omega) (by decide) rfl rfl
    (by rw [tk_eq g.kindLt (by decide)]; simp only [decide_eq_false_iff_not]; exact hk)))
  have R4 := RunC.snoc R3 (RunC.f1 (ssz_encode_value.E.mv (vy := ofN (sl C).p) at_56 (by omega) (by decide)
    (by decide) rfl))
  have R5 := RunC.snoc R4 (RunC.f1 (ssz_encode_value.E.addi (v := ofN (sl C).p) (val := ofN ((sl C).p + 8)) at_58
    (by omega) (by decide) (by decide) rfl (addN _ 8)))
  have R6 := RunC.snoc R5 (RunC.f1 (ssz_encode_value.E.jump (T := 0x12a8) at_5a (by omega) (by decide)
    (pcAdd (k := 0xce) rfl)))
  refine R6.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)
  unfold V30; rw [rA_non hp, bA_non hp]; unfold keep VN; wkr

theorem pre40p (hp : (sl C).form = formPlace) (hs : (nd C).sszSize ≠ 0) (hk : (nd C).kind = kindContainer) :
    RunC C 0x11c2 (V0' C) (M0 C) 0x1428 (V40 C) (fun mem => Frm C mem ∧ Cur C (stA C) mem) 5 := by
  have pre : RunC C 0x11c2 (V0' C) (M0 C) 0x1428 (V2 C) (M0 C) 5 :=
    ((((placeHead g hp).trans (sizeLd g)).trans (sizeNZ g hs)).trans (li9 g)).trans (kind9 g hk)
  refine pre.mono (fun _ _ h => h) (fun _ h => h) ?_ ?_
  · unfold V40 keep V2 V1; wkr
  · intro mem h; rw [stA_place hp]; exact h

theorem pre40n (hp : (sl C).form ≠ formPlace) (hk : (nd C).kind = kindContainer) :
    RunC C 0x11c2 (V0' C) (M0 C) 0x1428 (V40 C) (fun mem => Frm C mem ∧ Cur C (stA C) mem) 6 := by
  have hsp := span_ge
  have R1 := nonHead g hp
  have R2 := RunC.snoc R1 (RunC.f1 (ssz_encode_value.E.li at_50 (by omega) (by decide) (by decide)))
  have R3 := RunC.snoc R2 (RunC.f1 (ssz_encode_value.E.brT (T := 0x1428) (vx := ofN (nd C).kind) (vy := ofN 9)
    at_52 (by omega) (by decide) rfl rfl (by rw [tk_eq g.kindLt (by decide), hk]; rfl)
    (pcAdd (k := 0x256) rfl)))
  refine R3.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)
  unfold V40 keep VN; wkr

theorem preLeaf (hp : (sl C).form = formPlace) (hs : (nd C).sszSize ≠ 0) (hk : (nd C).kind ≠ kindContainer)
    (hv : (nd C).kind ≠ kindVector) : RunC C 0x11c2 (V0' C) (M0 C) 0x11f0 (V3 C) (M0 C) 7 :=
  ((((((placeHead g hp).trans (sizeLd g)).trans (sizeNZ g hs)).trans (li9 g)).trans (kindN9 g hk)).trans
    (li7 g)).trans (kindN7 g hv)

end

section
variable {C : Call}

theorem pre20_u (g : Good C) (hp : (sl C).form = formPlace) (hs : (nd C).sszSize ≠ 0)
    (hk : (nd C).kind ≠ kindContainer) (hv : (nd C).kind = kindVector) :
    ∃ A n cs, n ≤ 7 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
      Run C.e.base C.e.cpu.mem 0x11c2 (V0' C) (M0 C) 0x1260 (V20 C) (fun mem => Frm C mem ∧ Cur C (st0 C) mem) A n cs :=
  pre20 g hp hs hk hv

theorem pre30p_u (g : Good C) (hp : (sl C).form = formPlace) (hs : (nd C).sszSize = 0) :
    ∃ A n cs, n ≤ 3 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
      Run C.e.base C.e.cpu.mem 0x11c2 (V0' C) (M0 C) 0x12a8 (V30 C) (fun mem => Frm C mem ∧ Cur C (stA C) mem) A n cs :=
  pre30p g hp hs

theorem pre30n_u (g : Good C) (hp : (sl C).form ≠ formPlace) (hk : (nd C).kind ≠ kindContainer) :
    ∃ A n cs, n ≤ 9 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
      Run C.e.base C.e.cpu.mem 0x11c2 (V0' C) (M0 C) 0x12a8 (V30 C) (fun mem => Frm C mem ∧ Cur C (stA C) mem) A n cs :=
  pre30n g hp hk

theorem pre40p_u (g : Good C) (hp : (sl C).form = formPlace) (hs : (nd C).sszSize ≠ 0)
    (hk : (nd C).kind = kindContainer) :
    ∃ A n cs, n ≤ 5 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
      Run C.e.base C.e.cpu.mem 0x11c2 (V0' C) (M0 C) 0x1428 (V40 C) (fun mem => Frm C mem ∧ Cur C (stA C) mem) A n cs :=
  pre40p g hp hs hk

theorem pre40n_u (g : Good C) (hp : (sl C).form ≠ formPlace) (hk : (nd C).kind = kindContainer) :
    ∃ A n cs, n ≤ 6 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
      Run C.e.base C.e.cpu.mem 0x11c2 (V0' C) (M0 C) 0x1428 (V40 C) (fun mem => Frm C mem ∧ Cur C (stA C) mem) A n cs :=
  pre40n g hp hk

theorem preLeaf_u (g : Good C) (hp : (sl C).form = formPlace) (hs : (nd C).sszSize ≠ 0)
    (hk : (nd C).kind ≠ kindContainer) (hv : (nd C).kind ≠ kindVector) :
    ∃ A n cs, n ≤ 7 ∧ (∀ x ∈ cs, x = "ssz_decode_value") ∧ (∀ x ∈ A, Q C x) ∧
      Run C.e.base C.e.cpu.mem 0x11c2 (V0' C) (M0 C) 0x11f0 (V3 C) (M0 C) A n cs :=
  preLeaf g hp hs hk hv

end

extract_lists pre20_u as pre20_acc
extract_lists pre30p_u as pre30p_acc
extract_lists pre30n_u as pre30n_acc
extract_lists pre40p_u as pre40p_acc
extract_lists pre40n_u as pre40n_acc
extract_lists preLeaf_u as preLeaf_acc

#check @pre20_acc
#print pre20_acc_A
#check @pre30n_acc
#print pre30n_acc_A

end Ssz.RISCV64.ssz_decode_value
