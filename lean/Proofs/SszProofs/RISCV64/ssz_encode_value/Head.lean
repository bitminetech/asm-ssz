import SszProofs.RISCV64.ssz_encode_value.Ref

/-! ENTER 48 of `ssz_encode_value` (offsets 0 to 0x18) as a `RunG` block: from the entry
state to the invariant with the empty walk state. -/

namespace Ssz.RISCV64.ssz_encode_value

open Crypto.RISCV64
open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites)
open Ssz.RISCV64.ssz_child_level (regsOf regsOf_weaken)
open Ssz.RISCV64.ssz_encode_value.G (V Mp upd)
open Ssz.RISCV64.ssz_encode_value.Listed

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-- The entry view: the registers of the entry state that ENTER stores, and the arguments. -/
def view0 (C : Call) : V := fun e _ => regsOf
  [(0, 0), (2, C.sp), (1, e.cpu.reg 1), (9, e.cpu.reg 9), (18, e.cpu.reg 18), (19, e.cpu.reg 19),
    (20, e.cpu.reg 20), (21, e.cpu.reg 21), (22, e.cpu.reg 22), (23, e.cpu.reg 23), (24, e.cpu.reg 24),
    (25, e.cpu.reg 25), (26, e.cpu.reg 26), (8, e.cpu.reg 8), (27, e.cpu.reg 27),
    (10, ofN C.a.ctx), (11, ofN C.a.node), (12, ofN C.a.slot), (13, ofN C.a.cursor)]

/-- After ENTER. -/
def view1 (C : Call) : V := fun e _ => regsOf
  [(0, 0), (2, C.sp + -(ofN 144)), (8, e.cpu.reg 8), (27, e.cpu.reg 27),
    (10, ofN C.a.ctx), (11, ofN C.a.node), (12, ofN C.a.slot), (13, ofN C.a.cursor)]

def mem0 : Mp := fun e _ mem => mem = e.cpu.mem

theorem listed_enter : ∀ k, k < 11 → localAt (0xc50 + 2 + 2 * k) =
    some (.base (.scalar ⟨.store .double (savedReg k) 2 (BitVec.ofNat 64 (144 - 96 + 8 * k)), 2⟩)) := by
  intro k hk
  match k, hk with
  | 0, _ => exact at_2
  | 1, _ => exact at_4
  | 2, _ => exact at_6
  | 3, _ => exact at_8
  | 4, _ => exact at_a
  | 5, _ => exact at_c
  | 6, _ => exact at_e
  | 7, _ => exact at_10
  | 8, _ => exact at_12
  | 9, _ => exact at_14
  | 10, _ => exact at_16

theorem span_ge : 0x1100 ≤ imageSpan := by
  unfold imageSpan Image.shaOffset; omega

section
variable {C : Call} {e : Env} {m' : Bytes} (g : Good C e m')
include g

theorem Good.big : 144 ≤ C.sp.toNat ∧ C.sp.toNat % 16 = 0 := by
  have h1 := g.adm.stackRAM; have h2 := g.adm.spAligned; have := g.hB
  rw [g.sp] at h1 h2; exact ⟨by omega, h2⟩

/-- The invariant right after ENTER. -/
theorem inv_enter : InvE C e m' .empty (fun _ => False) (writes e.cpu.mem (enterWrites e.cpu)) := by
  have big := g.big
  have hsp := g.sp
  have hB := g.hB
  have notTop : ∀ p, ¬Machine.stack C.B e p → ¬Ssz.RISCV64.FrameMacros.InTop (e.cpu.reg 2) p := by
    intro p hp ht; apply hp; unfold Machine.stack; unfold Ssz.RISCV64.FrameMacros.InTop at ht; omega
  have rd : ∀ p, ¬Machine.stack C.B e p → (writes e.cpu.mem (enterWrites e.cpu)).read8 p = m' p := by
    intro p hp
    rw [Ssz.RISCV64.FrameMacros.enter_read8 _ _ (by rw [hsp]; omega) p (notTop p hp), g.adm.memory]
  refine ⟨fun k hk => ?_, Nat.zero_le _, ?_, fun _ i hi => absurd hi (by simp), fun p h1 _ _ => rd p h1⟩
  · rw [← hsp]; exact Ssz.RISCV64.FrameMacros.enter_read64 _ _ (by rw [hsp]; omega) hk
  · show u64At _ _ = _ + ByteArray.empty.size
    rw [ByteArray.size_empty, Nat.add_zero, ← g.outEq]
    unfold u64At out cursorOut u64At
    apply Ssz.Proofs.Reference.Frame.readLE_same
    intro i hi
    exact rd _ (g.notStack (Or.inr (g.curW (by
      have := g.curFit; unfold Within addr; rw [toNat_of (by omega)]; omega))))

end

/-- ENTER 48. -/
theorem enterG (C : Call) :
    RunG C 0xc50 (view0 C) mem0 0xc68 (view1 C) (fun e m' => InvE C e m' .empty (fun _ => False)) 12 := by
  refine RunG.ofRun (A := enterAcc C.base 0xc50 C.sp) (fun e m' g => ⟨?_, ?_⟩) (le_refl _)
  · intro pl s st
    have big := g.big
    have s2 : s.reg 2 = C.sp := st.known 2 _ rfl
    have sv : ∀ k, k < 11 → s.reg (savedReg k) = e.cpu.reg (savedReg k) := by
      intro k hk
      match k, hk with
      | 0, _ => exact st.known 1 _ rfl
      | 1, _ => exact st.known 9 _ rfl
      | 2, _ => exact st.known 18 _ rfl
      | 3, _ => exact st.known 19 _ rfl
      | 4, _ => exact st.known 20 _ rfl
      | 5, _ => exact st.known 21 _ rfl
      | 6, _ => exact st.known 22 _ rfl
      | 7, _ => exact st.known 23 _ rfl
      | 8, _ => exact st.known 24 _ rfl
      | 9, _ => exact st.known 25 _ rfl
      | 10, _ => exact st.known 26 _ rfl
    have hW : enterWrites s = enterWrites e.cpu := by
      unfold enterWrites
      apply List.map_congr_left
      intro k hk
      simp only [List.mem_range'_1] at hk
      rw [s2, ← g.sp, sv k (by omega)]
    have canW : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canWrite (s.reg 2 - BitVec.ofNat 64 j) 1 = true := by
      intro j h0 hj
      have hB := g.hB
      refine (g.adm.stackPerm _ ?_).2
      unfold Machine.stack; rw [s2, g.sp]; generalize C.sp = sp at *; bv_omega
    obtain ⟨t, sg, pt, t2, tx, tm⟩ := Ssz.RISCV64.FrameMacros.enter (F := 144) 0xc50 pl st.auth st.pc
      (by have := span_ge; omega) (by decide) (by decide) (by decide) (by rw [s2]; omega) (by rw [s2]; exact big.2)
      at_0 listed_enter canW
    rw [s2] at sg
    refine ⟨t, sg, ⟨pt, sg.auth, ?_, ?_⟩⟩
    · have hT : ∀ x v, view1 C e m' x = some v →
          Function.update (view0 C e m') 2 (some (C.sp + -(ofN 144))) x = some v := by
        unfold view1; wk
      intro x v hx
      have hx' := hT x v hx
      by_cases x2 : x = 2
      · subst x2; simp at hx'; rw [t2, s2, ← hx']; rfl
      · rw [Function.update_of_ne x2] at hx'
        rw [tx x x2]; exact st.known x v hx'
    · show InvE C e m' _ _ _
      rw [tm, st.mem, hW]; exact inv_enter g
  · intro x hx
    simp only [enterAcc, List.mem_cons, List.mem_flatMap, List.mem_range'_1] at hx
    rcases hx with rfl | ⟨k, hk, hx⟩
    · exact qFetch _ _
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact qFetch _ _
      · have := g.qStack true (q := slot C.sp k) (w := .double) fun i hi =>
          g.stackSlot (by omega) (by simpa [Width.bytes] using hi)
        simpa using this

end Ssz.RISCV64.ssz_encode_value
