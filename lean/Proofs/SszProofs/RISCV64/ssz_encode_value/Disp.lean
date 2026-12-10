import SszProofs.RISCV64.ssz_encode_value.Ldp

/-! From ENTER to the dispatch (offsets 0x18 to 0x1046): the argument moves, the three slot
words and the node's kind. -/

namespace Ssz.RISCV64.ssz_encode_value

open Crypto.RISCV64
open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_child_level (regsOf regsOf_weaken)
open Ssz.RISCV64.ssz_encode_value.G (V Mp upd)
open Ssz.RISCV64.ssz_encode_value.Listed

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-- The registers every block keeps: zero, `sp`, s0 and s11 of the entry, `ctx`, `node`, `cursor`. -/
def coreL (C : Call) (e : Env) : List (Nat × Addr) :=
  [(0, 0), (2, C.sp + -(ofN 144)), (8, e.cpu.reg 8), (27, e.cpu.reg 27), (9, ofN C.a.ctx),
    (18, ofN C.a.node), (19, ofN C.a.cursor)]

/-- At the dispatch: s4 = p, s5 = b, t0 = form, s6 = kind, t5 = 9. -/
def view2 (C : Call) : V := fun e _ => regsOf (coreL C e ++
  [(20, ofN (u64At C.m C.a.slot)), (21, ofN (u64At C.m (C.a.slot + 8))), (5, ofN (u64At C.m (C.a.slot + 16))),
    (22, ofN (u64At C.m C.a.node)), (30, ofN 9)])

theorem Inv.any {C : Call} {W : ByteArray} {H : Nat → Prop} :
    ∀ e m' mem, Inv C e m' W H mem → ∃ W H, Inv C e m' W H mem := fun _ _ _ I => ⟨W, H, I⟩

theorem node_al {m : Bytes} {a : Args} (he : entry m a) : a.node % 8 = 0 ∧ a.node + 72 ≤ 2 ^ 64 := by
  obtain ⟨hn, hi⟩ := node_eq he
  obtain ⟨h8, hf, ho, hoa, hnf, hfa, hff⟩ := desc_layout he
  rw [hn]; unfold Descriptor.nodeAddr nodeStride D at *; simp only [descriptorAt] at *
  constructor <;> omega

theorem slot_al {m : Bytes} {a : Args} (he : entry m a) : a.slot % 8 = 0 ∧ a.slot + 32 ≤ 2 ^ 64 := by
  obtain ⟨-, -, h8, hf, -⟩ := id he; exact ⟨h8, hf⟩

theorem headG (C : Call) (href : entry C.m C.a) :
    RunG C 0x1028 (view1 C) (fun e m' => InvE C e m' .empty (fun _ => False)) (0x1010 + 0x36) (view2 C)
      (fun e m' => Inv C e m' .empty (fun _ => False)) 10 := by
  have sp := span_ge
  obtain ⟨s8, sf⟩ := slot_al href
  obtain ⟨n8, nf⟩ := node_al href
  have e40 : C.spc + 0x28 = C.spc + ofN 40 := rfl
  have S0 := (((G.mv at_18 (by omega) (by decide) (by decide) (C := C) (R := view1 C)
      (M := fun e m' => InvE C e m' .empty (fun _ => False)) (vy := fun _ _ => ofN C.a.ctx) (fun _ _ _ => rfl)).trans
    (G.mv at_1a (by omega) (by decide) (by decide) (vy := fun _ _ => ofN C.a.node) (fun _ _ _ => rfl))).trans
    (G.mv at_1c (by omega) (by decide) (by decide) (vy := fun _ _ => ofN C.a.cursor) (fun _ _ _ => rfl))).trans
    (G.ld at_1e (by omega) (by decide) (by decide) (dst := 5) (b := 13) (vb := ofN C.a.cursor) (imm := 0x0)
      (val := fun _ _ => ofN (out C.m C.a + ByteArray.empty.size)) (N' := 0x1010 + 0x22)
      (fun e m' g => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
      (fun e m' g => by rw [add0]; exact g.curAl) (fun e m' g => by rw [add0]; exact g.canRCur)
      (fun e m' g mem I => by rw [add0]; exact I.cur64 g) (fun e m' g => by rw [add0]; exact g.qCurR))
  have S1 := (S0.trans (G.sd at_22 (by omega) (by decide) (r := 5) (b := 2) (imm := 0x28) (vb := C.spc)
      (vr := fun _ _ => ofN (out C.m C.a)) (M' := fun e m' => Inv C e m' .empty (fun _ => False)) (N' := 0x1010 + 0x24)
      (fun e m' g => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
      (fun e m' g => by simp [upd])
      (fun e m' g => by rw [e40]; exact g.spcAl (o := 40) (by omega))
      (fun e m' g => by rw [e40]; exact g.canWStack fun i hi => g.stackLoc hi)
      (fun e m' g mem I => by rw [e40]; exact I.setLoc g)
      (fun e m' g => by
        rw [e40]
        have := g.qStack true (q := C.spc + ofN 40) (w := .double) fun i hi => g.stackLoc (by simpa [Width.bytes] using hi)
        simpa using this))).trans
    (G.ldp at_24 (by omega) (by decide) (by decide) (vb := ofN C.a.slot) (x := C.a.slot) (fun _ _ _ => rfl) (N' := 0x1010 + 0x28)
      (by rw [add0]) s8 (by omega) (by simpa using slot_nc href (k := 0) (by omega)) Inv.any)
  have S2 := (((S1.trans (G.ldp at_28 (by omega) (by decide) (by decide) (vb := ofN C.a.slot) (x := C.a.slot + 8)
      (fun _ _ _ => rfl) (by addrEq) (by omega) (by omega) (slot_nc href (k := 8) (by omega)) Inv.any)).trans
    (G.ldp at_2c (by omega) (by decide) (by decide) (vb := ofN C.a.slot) (x := C.a.slot + 16)
      (fun _ _ _ => rfl) (by addrEq) (by omega) (by omega) (slot_nc href (k := 16) (by omega)) Inv.any)).trans
    (G.ldp at_30 (by omega) (by decide) (by decide) (vb := ofN C.a.node) (x := C.a.node)
      (fun _ _ _ => rfl) (by rw [add0]) n8 (by omega)
      (by have := node_eq href; rw [this.1]; simpa using node_nc href this.2 (k := 0) (by omega)) Inv.any)).trans
    (G.li at_34 (by omega) (by decide) (by decide) (N' := 0x1010 + 0x36))
  exact (RunG.mono S2 (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun e m' _ => by unfold view2 coreL; wk)
    (fun _ _ _ _ h => h)).le (by omega)

end Ssz.RISCV64.ssz_encode_value
