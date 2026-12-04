import SszProofs.RISCV64.ssz_decode_value.PathB1

/-! Group B, `ByteList` (label 31, 0x12ea..0x1352): LIMIT, TRUNCATED, then `cursor.pos`
moves, `WRITE_PARTREF (next, scope)`, `COPY_IN`, `cursor.next := next + ROUND8 scope`.

Every walk state and every register value is written with the projections of `sB C`
(`(sB C).pos`, `(sB C).next`), as the reference verdict produces them: a definitional check
that compares them with `pos C.m C.a` or `nxA C` evaluates the memory reads behind them. -/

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
open Ssz.Proofs.Reference.DecodeWalk (lastStore HoldsStores)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/- Memory reads stay folded: a failing definitional check must not evaluate them. -/
attribute [local irreducible] Ssz.Layout.readLE Ssz.Layout.u64At nxA

/-- View weakening with `rfl` first (`decide` on a value that reads memory times out). -/
macro "wkrB" : tactic => `(tactic| (apply Ssz.RISCV64.MerkleRec.regsOf_weaken; simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; and_intros <;> first | rfl | decide))

theorem sB_pos (C : Call) : (sB C).pos = pos C.m C.a := by unfold sB; rfl
theorem sB_next (C : Call) : (sB C).next = nxA C := by unfold sB; rfl
theorem sB_writes (C : Call) : (sB C).writes = [] := by unfold sB; rfl

theorem store_pos (st : DState) (w : Nat × ByteArray) : (st.store w).pos = st.pos := rfl
theorem store_next (st : DState) (w : Nat × ByteArray) : (st.store w).next = st.next := rfl

/-- At 0x67a/*UNMAPPED*/: `t1 = length`, `t2 = pos`, `t3 = pos + scope`, `t4 = ctx.end`. -/
def B6 (C : Call) : Regs :=
  Function.update (Function.update (Function.update (Function.update (U2 C) 6 (some (ofN (nd C).length))) 7
    (some (ofN (sB C).pos))) 28 (some (ofN ((sB C).pos + scope C.m C.a)))) 29 (some (ofN (endAddr C.m C.a)))

/-- At 0x1322 (`COPY_IN`) and after it. -/
def VB (C : Call) : Regs := MerkleRec.regsOf (keep C ++
  [(7, ofN (sB C).pos), (23, ofN (scope C.m C.a)), (24, ofN (sB C).next)])

/-- The walk state after `cursor.pos` moves. -/
def blP (C : Call) : DState := ⟨(sB C).pos + scope C.m C.a, (sB C).next, (sB C).writes⟩

/-- The walk state after `WRITE_PARTREF`. -/
def bl1 (C : Call) : DState :=
  (⟨(sB C).pos + scope C.m C.a, (sB C).next, (sB C).writes⟩ : DState).store
    (partRefWrite (rA C) (sB C).next (bA C) (scope C.m C.a))

/-- The accepted `ByteList` state. -/
def blF (C : Call) : DState :=
  { (bl1 C).store ((sB C).next, bytesAt C.m (sB C).pos (scope C.m C.a)) with
    next := (sB C).next + roundUp8 (scope C.m C.a) }

/-- At 0x1312: `s8 = next`, `a6 = ctx.write`. -/
def B7 (C : Call) : Regs :=
  Function.update (Function.update (B6 C) 24 (some (ofN (sB C).next))) 16 (some (ofN (ctxWrite C.m C.a.ctx)))

section
variable {C : Call} (g : Good C)
include g

/-- A part's scope is below 2^32 (its node has `ssz_size` 0). -/
theorem Good.scope32 (h : Is30 C) : scope C.m C.a < 2 ^ 32 := by
  obtain ⟨⟨⟨⟨_, hform, _, _, _⟩, _, _, _, hsc⟩, _⟩, _⟩ :=
    Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry C.m C.a g.ent []
  have hs0 : (nd C).sszSize = 0 := by
    rcases h with ⟨_, hs⟩ | ⟨hp, _⟩
    · exact hs
    · unfold Ssz.Proofs.Reference.DecodeComposes.FormOk at hform
      rcases hform with hf | ⟨hs, _⟩
      · exact absurd hf hp
      · exact hs
  rcases hsc with h1 | h1
  · exact h1
  · have : scope C.m C.a = 0 := h1.trans hs0
    omega

/-- The end of the part's encoding is below 2^64. -/
theorem Good.posLtB (h : Is30 C) : (sB C).pos + scope C.m C.a < 2 ^ 64 := by
  have := g.scope32 h
  obtain ⟨hPE, -, hE⟩ := g.encFacts
  rw [sB_pos]; omega

theorem blK (hk : (nd C).kind = kindByteList) : RunC C 0x12e6 (U2 C) (MA C) 0x12ea (U2 C) (MA C) 1 :=
  RunC.f1 (ssz_encode_value.E.brF (vx := ofN (nd C).kind) (vy := ofN 4) at_166 (by have := span_ge; omega)
    (by decide) rfl rfl (by rw [tk_ne g.kindLt (by decide), hk]; rfl))

theorem blLen : RunC C 0x12ea (U2 C) (MA C) 0x12ee (Function.update (U2 C) 6 (some (ofN (nd C).length))) (MA C) 1 :=
  RunC.f2 (ssz_encode_value.E.ld (val := ofN (nd C).length) at_16a (by have := span_ge; omega) (by decide)
    (by decide) rfl (g.argAl (k := 8) (by decide) (by decide)) (g.roR (g.argRO (k := 8) (by decide)))
    (fun mem h => by rw [g.lengthEq]; exact g.ndRd h.1 (k := 8) (by decide)))
    (g.roQ (g.argRO (k := 8) (by decide)))

theorem blLimit (hL : (nd C).length < scope C.m C.a) :
    RunC C 0x12ea (U2 C) (MA C) 0x18fe (viewErr C 17) (Frm C) 4 := by
  have hsp := span_ge
  have R1 := RunC.snoc (blLen g) (RunC.f1 (ssz_encode_value.E.brT (T := 0x18d4) (vx := ofN (nd C).length)
    (vy := ofN (scope C.m C.a)) at_16e (by omega) (by decide) (by simp) rfl
    (by rw [tk_ltu g.lengthLt g.scopeLt]; simp [hL]) (pcAdd (k := 0x5e6) rfl)))
  exact R1.trans (refuse (N := 0x18d4) (c := 17) at_754 at_756 (pcAdd (k := 0x28) rfl) (by omega) (by decide)
    (by unfold viewOk keep; wkrB) (fun mem h => h.1))

theorem blPre (hL : ¬(nd C).length < scope C.m C.a) : RunC C 0x12ea (U2 C) (MA C) 0x67a/*UNMAPPED*/ (B6 C) (MA C) 5 := by
  have hsp := span_ge
  have R1 := RunC.snoc (blLen g) (RunC.f1 (ssz_encode_value.E.brF (vx := ofN (nd C).length)
    (vy := ofN (scope C.m C.a)) at_16e (by omega) (by decide) (by simp) rfl
    (by rw [tk_ltu g.lengthLt g.scopeLt]; simp [hL])))
  have R2 := RunC.snoc R1 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (sB C).pos) at_172 (by omega) (by decide)
    (by decide) rfl (g.curAl (k := 0) (by decide) (by decide)) (g.curR (k := 0) (by decide))
    (fun mem h => by rw [add0]; exact h.2.pos)) (by have := g.qCur (k := 0) (by decide) false; simpa using this))
  have R3 := RunC.snoc R2 (RunC.f1 (ssz_encode_value.E.add (vx := ofN (sB C).pos) (vy := ofN (scope C.m C.a))
    (val := ofN ((sB C).pos + scope C.m C.a)) at_182 (by omega) (by decide) (by decide) (by simp) rfl (addN _ _)))
  exact RunC.snoc R3 (RunC.f2 (ssz_encode_value.E.ld (val := ofN (endAddr C.m C.a)) at_176 (by omega)
    (by decide) (by decide) rfl (g.ctxAl (k := 24) (by decide) (by decide)) (g.roR (g.ctxRO (k := 24) (by decide)))
    (fun mem h => g.endRd h.1)) (g.roQ (g.ctxRO (k := 24) (by decide))))

theorem blTrunc (h30 : Is30 C) (h2 : endAddr C.m C.a < (sB C).pos + scope C.m C.a) :
    RunC C 0x67a/*UNMAPPED*/ (B6 C) (MA C) 0x18fe (viewErr C 5) (Frm C) 3 := by
  have hsp := span_ge
  obtain ⟨hPE, hlt, hE⟩ := g.encFacts
  have hPL := g.posLtB h30
  have R1 := RunC.f1 (C := C) (ssz_encode_value.E.brT (R := B6 C) (M := MA C) (T := 0x18c8)
    (vx := ofN (endAddr C.m C.a)) (vy := ofN ((sB C).pos + scope C.m C.a)) at_17a (by omega) (by decide)
    rfl rfl
    (by rw [tk_ltu (by omega) hPL]; simp [h2]) (pcAdd (k := 0x5be) rfl))
  exact R1.trans (refuse (N := 0x18c8) (c := 5) at_748 at_74a (pcAdd (k := 0x34) rfl) (by omega) (by decide)
    (by unfold viewOk keep; wkrB) (fun mem h => h.1))

/-- 0x67a/*UNMAPPED*/..0x1312: `cursor.pos` moves; `s8 := next`; `a6 := ctx.write`. -/
theorem blMidA (h30 : Is30 C) (h2 : ¬endAddr C.m C.a < (sB C).pos + scope C.m C.a) :
    RunC C 0x67a/*UNMAPPED*/ (B6 C) (MA C) 0x1312 (B7 C) (fun mem => Frm C mem ∧ Cur C (blP C) mem) 4 := by
  have hsp := span_ge
  obtain ⟨hPE, hlt, hE⟩ := g.encFacts
  have hPL := g.posLtB h30
  have M1 := RunC.f1 (C := C) (ssz_encode_value.E.brF (R := B6 C) (M := MA C)
    (vx := ofN (endAddr C.m C.a)) (vy := ofN ((sB C).pos + scope C.m C.a)) at_17a (by omega) (by decide)
    rfl rfl
    (by rw [tk_ltu (by omega) hPL]; simp [h2]))
  have M2 := RunC.snoc M1 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ Cur C (blP C) mem)
    (vb := cur C) (vr := ofN ((sB C).pos + scope C.m C.a)) at_186 (by omega) (by decide) rfl rfl
    (g.curAl (k := 0) (by decide) (by decide)) (g.curWr (k := 0) (by decide))
    (fun mem h => g.posStore (st := sB C) h.1 h.2 (nows _ (sB_writes C)) _))
    (by have := g.qCur (k := 0) (by decide) true; simpa using this))
  have M3 := RunC.snoc M2 (RunC.f2 (ssz_encode_value.E.ld (vb := cur C) (val := ofN (sB C).next) at_18a
    (by omega) (by decide) (by decide) rfl (g.curAl (k := 8) (by decide) (by decide)) (g.curR (k := 8) (by decide))
    (fun mem h => h.2.next)) (by have := g.qCur (k := 8) (by decide) false; simpa using this))
  exact RunC.snoc M3 (RunC.f2 (ssz_encode_value.E.ld (vb := ofN C.a.ctx) (val := ofN (ctxWrite C.m C.a.ctx))
    at_18e (by omega) (by decide) (by decide) rfl (g.ctxAl (k := 16) (by decide) (by decide))
    (g.roR (g.ctxRO (k := 16) (by decide))) (fun mem h => g.wrRd h.1)) (g.roQ (g.ctxRO (k := 16) (by decide))))

theorem blMidM (hw : writes C.m C.a = false) :
    RunC C 0x1312 (B7 C) (fun mem => Frm C mem ∧ Cur C (blP C) mem) 0x1322 (VB C)
      (fun mem => Frm C mem ∧ Cur C (bl1 C) mem) 1 := by
  have hsp := span_ge
  have w0 : ctxWrite C.m C.a.ctx = 0 := by
    rcases g.ctxW01 with h | h
    · exact h
    · rw [← g.writes_iff] at h; rw [hw] at h; cases h
  have M5 := RunC.zero (C := C) (RunC.f1 (C := C) (ssz_encode_value.E.brT (R := Function.update (B7 C) 0 (some 0))
    (M := fun mem => Frm C mem ∧ Cur C (blP C) mem) (T := 0x1322)
    (vx := ofN (ctxWrite C.m C.a.ctx)) (vy := 0) at_192 (by omega) (by decide) rfl (by simp)
    (by rw [w0]; decide) (pcAdd (k := 0x10) rfl)))
  refine M5.mono (fun _ _ h => h) (fun _ h => h) (by unfold VB keep; wkrB) ?_
  intro mem ⟨F, cu⟩
  have ep : (bl1 C).pos = (blP C).pos := store_pos _ _
  have en : (bl1 C).next = (blP C).next := store_next _ _
  exact ⟨F, cu.measure hw ep en⟩

theorem blMidW (hw : writes C.m C.a = true) (hal : rA C % 8 = 0) (hbc : bA C ≤ (sB C).next)
    (hc : (sB C).next < 2 ^ 64) (hr : rA C + 16 ≤ 2 ^ 64) (hX : ∀ i < 16, VR C (ofN (rA C + i))) :
    RunC C 0x1312 (B7 C) (fun mem => Frm C mem ∧ Cur C (blP C) mem) 0x1322 (VB C)
      (fun mem => Frm C mem ∧ Cur C (bl1 C) mem) 4 := by
  have hsp := span_ge
  have hS := g.scopeLt
  have w1 : ctxWrite C.m C.a.ctx = 1 := g.writes_iff.mp hw
  have M5 := (RunC.zero (C := C) (RunC.f1 (C := C) (ssz_encode_value.E.brF (R := Function.update (B7 C) 0 (some 0))
    (M := fun mem => Frm C mem ∧ Cur C (blP C) mem)
    (vx := ofN (ctxWrite C.m C.a.ctx)) (vy := 0) at_192 (by omega) (by decide) rfl (by simp)
    (by rw [w1]; decide)))).mono (fun _ _ h => h) (fun _ h => h) (upd_keep (R := B7 C) rfl) (fun _ h => h)
  have M6 := RunC.snoc M5 (RunC.f1 (ssz_encode_value.E.sub (vx := ofN (sB C).next) (vy := ofN (bA C))
    (val := ofN (sB C).next - ofN (bA C)) at_196 (by omega) (by decide) (by decide) rfl rfl rfl))
  have hr8 : (ofN (rA C) + 0x0 : Addr).toNat % 8 = 0 := by rw [add0, toNat_ofN_small (by omega)]; exact hal
  have hcw : ∀ k, k + 8 ≤ 16 → C.e.cpu.mem.canWrite (ofN (rA C) + ofN k) 8 = true := fun k hk =>
    Ssz.RISCV64.Bytes.canWrite_of_bytes _ _ _ fun i hi => (g.adm.writePerm _ (by
      rw [addN, addN]; exact wOf hw (by rw [Nat.add_assoc]; exact hX (k + i) (by omega)))).2
  have hq : ∀ k, k + 8 ≤ 16 → Q C (.write (ofN (rA C) + ofN k) .double) := fun k hk =>
    Footprint.ok_write _ _ fun i hi _ _ => by
      rw [addN, addN]; exact wOf hw (by rw [Nat.add_assoc]; exact hX (k + i) (by simp [Width.bytes] at hi; omega))
  have M7 := RunC.snoc M6 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ Cur C ⟨(sB C).pos + scope C.m C.a, (sB C).next,
      (sB C).writes ++ [(rA C, u64Bytes ((sB C).next - bA C))]⟩ mem)
    (vb := ofN (rA C)) (vr := ofN (sB C).next - ofN (bA C)) at_19a (by omega) (by decide) rfl
    (by simp) hr8 (hcw 0 (by decide))
    (fun mem h => g.pr1 hw h.1 h.2 hbc hc hr hX)) (hq 0 (by decide)))
  have M8 := RunC.snoc M7 (RunC.f2 (ssz_encode_value.E.sd (M' := fun mem => Frm C mem ∧ Cur C (bl1 C) mem)
    (vb := ofN (rA C)) (vr := ofN (scope C.m C.a)) at_19e (by omega) (by decide) rfl rfl
    (by rw [show (ofN (rA C) + 0x8 : Addr) = ofN (rA C + 8) from addN _ 8, toNat_ofN_small (by omega)]; omega)
    (hcw 8 (by decide))
    (fun mem h => by
      have e := g.pr2 hw h.1 h.2 hS hr hX
      have eq : bl1 C = ⟨(sB C).pos + scope C.m C.a, (sB C).next,
          (sB C).writes ++ [(rA C, u64Bytes ((sB C).next - bA C) ++ u64Bytes (scope C.m C.a))]⟩ := by
        unfold bl1 DState.store partRefWrite; rfl
      rw [eq]; exact e)) (hq 8 (by decide)))
  exact M8.mono (fun _ _ h => h) (fun _ h => h) (by unfold VB keep; wkrB) (fun _ h => h)

/-- 0x67a/*UNMAPPED*/..0x1322: `cursor.pos` moves and (write mode) `WRITE_PARTREF (next, scope)`. -/
theorem blMid (h30 : Is30 C) (h2 : ¬endAddr C.m C.a < (sB C).pos + scope C.m C.a)
    (hW : writes C.m C.a = true → rA C % 8 = 0 ∧ bA C ≤ (sB C).next ∧ (sB C).next < 2 ^ 64 ∧
      rA C + 16 ≤ 2 ^ 64 ∧ ∀ i < 16, VR C (ofN (rA C + i))) :
    RunC C 0x67a/*UNMAPPED*/ (B6 C) (MA C) 0x1322 (VB C) (fun mem => Frm C mem ∧ Cur C (bl1 C) mem) 8 := by
  cases hw : writes C.m C.a
  · exact ((blMidA g h30 h2).trans (blMidM g hw)).le (by omega)
  · obtain ⟨hal, hbc, hc, hr, hX⟩ := hW hw
    exact (blMidA g h30 h2).trans (blMidW g hw hal hbc hc hr hX)

theorem blCopy (hS : scope C.m C.a < 2 ^ 64)
    (hW : writes C.m C.a = true → (sB C).next + scope C.m C.a ≤ 2 ^ 64 ∧
      (∀ j < scope C.m C.a, VR C (ofN ((sB C).next + j))) ∧
      ∀ j < scope C.m C.a, pos C.m C.a ≤ (sB C).pos + j ∧ (sB C).pos + j < endAddr C.m C.a) :
    RunC C 0x1322 (VB C) (fun mem => Frm C mem ∧ Cur C (bl1 C) mem) 0x1344 (VB C)
      (cpM C (bl1 C) (sB C).next (sB C).pos (scope C.m C.a)) (7 * scope C.m C.a + 6) := by
  have L : CopyIn 0x1322 24 23 := ⟨at_1a2, at_1a6, at_1aa, at_1ac, at_1ae, at_1b0, at_1b4, at_1b8, at_1bc, at_1be,
    at_1c0, at_1c2, by have := span_ge; omega, by decide, by decide⟩
  exact copyIn g L (R := VB C) (c := (sB C).next) (src := (sB C).pos) (n := scope C.m C.a) (st := bl1 C)
    rfl rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl hS hW

theorem blTail (hS : scope C.m C.a < 2 ^ 32)
    (hws : writes C.m C.a = true → ∀ x b, lastStore ((bl1 C).store ((sB C).next,
      bytesAt C.m (sB C).pos (scope C.m C.a))).writes x = some b → x < 2 ^ 64 ∧ ¬Within C.a.cursor 16 (ofN x)) :
    RunC C 0x1344 (VB C) (cpM C (bl1 C) (sB C).next (sB C).pos (scope C.m C.a)) 0x18a2 (viewOk C)
      (fun mem => Frm C mem ∧ Cur C (blF C) mem) 6 := by
  have hsp := span_ge
  have T1 := RunC.f1 (C := C) (ssz_encode_value.E.mv (R := VB C)
    (M := cpM C (bl1 C) (sB C).next (sB C).pos (scope C.m C.a)) (vy := ofN (scope C.m C.a)) at_1c4 (by omega)
    (by decide) (by decide) rfl)
  have T2 := RunC.snoc T1 (RunC.f1 (ssz_encode_value.E.addi (v := ofN (scope C.m C.a))
    (val := ofN (scope C.m C.a + 7)) at_1c6 (by omega) (by decide) (by decide) (by simp) (addN _ 7)))
  have T3 := RunC.snoc T2 (RunC.f1 (ssz_encode_value.E.andi (vx := ofN (scope C.m C.a + 7))
    (val := ofN (roundUp8 (scope C.m C.a))) at_1c8 (by omega) (by decide) (by decide) (by simp) (rnd8 (by omega))))
  have T4 := RunC.snoc T3 (RunC.f1 (ssz_encode_value.E.add (vx := ofN (roundUp8 (scope C.m C.a)))
    (vy := ofN (sB C).next) (val := ofN ((sB C).next + roundUp8 (scope C.m C.a))) at_1cc (by omega) (by decide)
    (by decide) (by simp) rfl (by rw [addN, Nat.add_comm])))
  have T5 := RunC.snoc T4 (RunC.f2 (ssz_encode_value.E.sd (M' := fun mem => Frm C mem ∧ Cur C (blF C) mem)
    (vb := cur C) (vr := ofN ((sB C).next + roundUp8 (scope C.m C.a))) at_1ce (by omega) (by decide)
    rfl (by simp) (g.curAl (k := 8) (by decide) (by decide)) (g.curWr (k := 8) (by decide))
    (fun mem h => g.nextStore h.1 h.2 hws _)) (by have := g.qCur (k := 8) (by decide) true; simpa using this))
  have T6 := RunC.snoc T5 (RunC.f1 (ssz_encode_value.E.jump (T := 0x18a2) at_1d2 (by omega) (by decide)
    (pcAdd (k := 0x550) rfl)))
  exact T6.mono (fun _ _ h => h) (fun _ h => h) (by unfold viewOk keep; wkrB) (fun _ h => h)

end

end Ssz.RISCV64.ssz_decode_value
