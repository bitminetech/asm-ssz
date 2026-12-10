import SszProofs.ARM64.ssz_decode_value.PubAErr
import SszProofs.ARM64.ssz_decode_value.Leaf

/-!
Piece `PathAP`, the dispatch at 6524 of one run, with the events named (so that two runs can be
compared). For a call at 6524 the walk is decided by `slot.form`, `node.ssz_size` and `node.kind`;
each outcome lemma takes these decisions as hypotheses and gives the state at the next label with
the segment and its events.

- `AtPl e m a u evs p`: a part-or-leaf state at `p` (`Core`, the `PartRegs` of the slot, X10 = `ssz_size`,
  the cursor at entry); `AtPl.step` keeps it over a stretch that keeps all registers and the memory.
- `lP2 .. lP7`: the events of the place dispatch; `dp_place30`, `dp_place40`, `dp_place20`,
  `dp_leaf`: the four outcomes with a place slot.
- `lN6`, `lN10`: the events of the nested dispatch; `dp_nested40`, `dp_nested30`.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt PartAt)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- A part or leaf state at `p`: `Core`, the registers of the slot, X10 = `ssz_size`, the cursor as at entry. -/
structure AtPl (e : Env) (m : Bytes) (a : Args) (u : State) (evs : List Event) (p : Nat) : Prop where
  core : Core e m a u evs
  pc : u.pc = e.base + BitVec.ofNat 64 p
  regs : PartRegs m a u (slotRef m a).p (slotRef m a).b
  x10 : u.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (nd m a).sszSize
  cur : CurAt m a u (st0 m a)

theorem AtPl.at20 {e m a u evs} (d : AtPl e m a u evs 6720) : At20 e m a u evs :=
  ⟨d.core, d.pc, d.regs, d.x10, d.cur⟩

section
variable {e : Env} {m : Bytes} {a : Args} {u : State} {evs : List Event}

/-- A stretch that keeps the memory and every register but X11 to X15 keeps `AtPl` (the events
are collected to the right). -/
theorem AtPl.step' {p : Nat} {L₁ : List Event} (d : AtPl e m a u (evs ++ L₁) p) {v : State} {L : List Event}
    (sg : Seg e.base e.sha (ret e) u v L) (c : Ctx e.base e.sha (T0 e) F18 (WS e m a) v)
    (g : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a) L)
    (hr : ∀ j, j ≠ 11#5 → j ≠ 12#5 → j ≠ 13#5 → j ≠ 14#5 → j ≠ 15#5 →
      v.readReg64 (.gpr j) = u.readReg64 (.gpr j))
    (hm : v.mem = u.mem) {q : Nat} (hq : v.pc = e.base + BitVec.ofNat 64 q) :
    AtPl e m a v (evs ++ (L₁ ++ L)) q := by
  have h := d.core.ext sg c g (fun j hj => hr j (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
    (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
    (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [hm])
  rw [List.append_assoc] at h
  exact ⟨h, hq,
    ⟨by rw [hr _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact d.regs.x22,
      by rw [hr _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact d.regs.x23,
      by rw [hr _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact d.regs.x24,
      by rw [hr _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact d.regs.x25⟩,
    by rw [hr _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact d.x10, d.cur.mem_eq hm⟩

/-- A stretch that keeps every register and the memory keeps `AtPl`. -/
theorem AtPl.step {p : Nat} {L₁ : List Event} (d : AtPl e m a u (evs ++ L₁) p) {v : State} {L : List Event}
    (sg : Seg e.base e.sha (ret e) u v L) (c : Ctx e.base e.sha (T0 e) F18 (WS e m a) v)
    (g : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a) L)
    (hr : ∀ j, v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) (hm : v.mem = u.mem) {q : Nat}
    (hq : v.pc = e.base + BitVec.ofNat 64 q) : AtPl e m a v (evs ++ (L₁ ++ L)) q :=
  d.step' sg c g (fun j _ _ _ _ _ => hr j) hm hq

theorem AtPl.nil {p : Nat} (d : AtPl e m a u evs p) : AtPl e m a u (evs ++ []) p := by
  rw [List.append_nil]; exact d

/-- The events of the place dispatch: 6524, the load of `ssz_size` (6560), 5316. -/
def lP3 (b S N : BitVec 64) : List Event :=
  [pev b 6524 S, aev b 6560 S false (N + BitVec.ofNat 64 24), pev b 6564 S]

def lP5 (b S N : BitVec 64) : List Event :=
  [pev b 6524 S, aev b 6560 S false (N + BitVec.ofNat 64 24), pev b 6564 S, pev b 6568 S, pev b 6572 S]

def lP7 (b S N : BitVec 64) : List Event :=
  [pev b 6524 S, aev b 6560 S false (N + BitVec.ofNat 64 24), pev b 6564 S, pev b 6568 S, pev b 6572 S,
    pev b 6576 S, pev b 6580 S]

/-- 6524 with a place slot to 6564: X10 = `ssz_size`. -/
theorem dp_pre (he : entry m a) (A : Adm e m a) (core : Core e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 6524) (pr : PartRegs m a u (slotRef m a).p (slotRef m a).b)
    (r9 : u.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (slotRef m a).form)
    (cur : CurAt m a u (st0 m a)) (hpl : (slotRef m a).form = Ssz.Layout.formPlace) :
    ∃ v, Seg e.base e.sha (ret e) u v
        [pev e.base 6524 (T0 e).sp,
          aev e.base 6560 (T0 e).sp false (BitVec.ofNat 64 a.node + BitVec.ofNat 64 24)] ∧
      AtPl e m a v (evs ++ [pev e.base 6524 (T0 e).sp,
          aev e.base 6560 (T0 e).sp false (BitVec.ofNat 64 a.node + BitVec.ofNat 64 24)]) 6564 := by
  obtain ⟨u1, s1, c1, j1⟩ := step_cbz_taken (ret := ret e) (d := 6560) core.ctx pc (by decide) i6524 (by decide)
    (by rw [r9, hpl]; rfl)
  obtain ⟨ok, val, g2⟩ := node_word he A (c := 24) (by omega) 6560
  obtain ⟨u2, s2, c2, r2⟩ := step_ld (ret := ret e) c1 j1.pc (by decide) i6560 rfl (by decide)
    (by rw [j1.regs]; exact core.x20) ok
  have hs : u2.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (nd m a).sszSize := by
    rw [r2.val, val, nd, (node_of he).2.2]; rfl
  have k2 : ∀ j, j ≠ 10#5 → u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
    rw [r2.other _ hj, j1.regs]
  have m2 : u2.mem = u.mem := by rw [r2.mem, j1.mem]
  have core2 := core.ext (s1.trans s2) c2 ((good_pev1 A 6524).append g2) (keep_regs k2)
    (fun p _ => by rw [m2])
  exact ⟨u2, s1.trans s2, core2, r2.pc, partRegs_keep k2 pr, hs, cur.mem_eq m2⟩

/-- A place slot with `ssz_size = 0`: label 30. -/
theorem dp_place30 (he : entry m a) (A : Adm e m a) (core : Core e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 6524) (pr : PartRegs m a u (slotRef m a).p (slotRef m a).b)
    (r9 : u.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (slotRef m a).form)
    (cur : CurAt m a u (st0 m a)) (hpl : (slotRef m a).form = Ssz.Layout.formPlace)
    (hz : (nd m a).sszSize = 0) :
    ∃ v, Seg e.base e.sha (ret e) u v (lP3 e.base (T0 e).sp (BitVec.ofNat 64 a.node)) ∧
      AtPart e m a v (evs ++ lP3 e.base (T0 e).sp (BitVec.ofNat 64 a.node)) 6820 (slotRef m a).p
        (slotRef m a).b (st0 m a) := by
  obtain ⟨u2, s2, d⟩ := dp_pre he A core pc pr r9 cur hpl
  obtain ⟨u3, s3, c3, j3⟩ := step_cbz_taken (ret := ret e) (d := 6820) d.core.ctx d.pc (by decide) i6564
    (by decide) (by rw [d.x10, hz])
  have d3 := d.step s3 c3 (good_pev1 A 6564) j3.regs j3.mem j3.pc
  exact ⟨u3, s2.trans s3, d3.core, d3.pc, d3.regs, d3.cur⟩

/-- A place container: label 40. -/
theorem dp_place40 (he : entry m a) (A : Adm e m a) (core : Core e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 6524) (pr : PartRegs m a u (slotRef m a).p (slotRef m a).b)
    (r9 : u.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (slotRef m a).form)
    (cur : CurAt m a u (st0 m a)) (hpl : (slotRef m a).form = Ssz.Layout.formPlace)
    (hz : (nd m a).sszSize ≠ 0) (hk9 : (nd m a).kind = Ssz.Layout.kindContainer) :
    ∃ v, Seg e.base e.sha (ret e) u v (lP5 e.base (T0 e).sp (BitVec.ofNat 64 a.node)) ∧
      At40 e m a v (evs ++ lP5 e.base (T0 e).sp (BitVec.ofNat 64 a.node)) (slotRef m a).p (st0 m a) := by
  have sslt := ssz_lt he
  obtain ⟨u2, s2, d⟩ := dp_pre he A core pc pr r9 cur hpl
  obtain ⟨u3, s3, c3, j3⟩ := step_cbz_next (ret := ret e) d.core.ctx d.pc (by decide) i6564
    (by rw [d.x10]; intro h; exact hz ((ofNat_eq_iff sslt (by decide)).mp h))
  have d3 := d.step s3 c3 (good_pev1 A 6564) j3.regs j3.mem j3.pc
  obtain ⟨u4, s4, c4, f4⟩ := step_cmpi (ret := ret e) d3.core.ctx d3.pc (by decide) i6568
  have d4 := d3.step s4 c4 (good_pev1 A 6568) f4.regs f4.mem f4.pc
  obtain ⟨u5, s5, c5, j5⟩ := step_bcond_taken (ret := ret e) (d := 7276) d4.core.ctx d4.pc (by decide) i6572
    (by decide) (by rw [f4.pstate, eq_iff', d3.regs.x24, hk9]; rfl)
  have d5 := d4.step s5 c5 (good_pev1 A 6572) j5.regs j5.mem j5.pc
  exact ⟨u5, s2.trans (s3.trans (s4.trans s5)), d5.core, d5.pc, d5.regs.x22, d5.regs.x24, d5.regs.x25, d5.cur⟩

/-- A place vector: label 20. -/
theorem dp_place20 (he : entry m a) (A : Adm e m a) (core : Core e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 6524) (pr : PartRegs m a u (slotRef m a).p (slotRef m a).b)
    (r9 : u.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (slotRef m a).form)
    (cur : CurAt m a u (st0 m a)) (hpl : (slotRef m a).form = Ssz.Layout.formPlace)
    (hz : (nd m a).sszSize ≠ 0) (hk9 : (nd m a).kind ≠ Ssz.Layout.kindContainer)
    (hk7 : (nd m a).kind = Ssz.Layout.kindVector) :
    ∃ v, Seg e.base e.sha (ret e) u v (lP7 e.base (T0 e).sp (BitVec.ofNat 64 a.node)) ∧
      AtPl e m a v (evs ++ lP7 e.base (T0 e).sp (BitVec.ofNat 64 a.node)) 6720 := by
  have sslt := ssz_lt he
  have klt := kind_lt he
  obtain ⟨u2, s2, d⟩ := dp_pre he A core pc pr r9 cur hpl
  obtain ⟨u3, s3, c3, j3⟩ := step_cbz_next (ret := ret e) d.core.ctx d.pc (by decide) i6564
    (by rw [d.x10]; intro h; exact hz ((ofNat_eq_iff sslt (by decide)).mp h))
  have d3 := d.step s3 c3 (good_pev1 A 6564) j3.regs j3.mem j3.pc
  obtain ⟨u4, s4, c4, f4⟩ := step_cmpi (ret := ret e) d3.core.ctx d3.pc (by decide) i6568
  have d4 := d3.step s4 c4 (good_pev1 A 6568) f4.regs f4.mem f4.pc
  obtain ⟨u5, s5, c5, j5⟩ := step_bcond_next (ret := ret e) d4.core.ctx d4.pc (by decide) i6572
    (by rw [f4.pstate, eq_iff', d3.regs.x24]; simp only [decide_eq_false_iff_not]; intro h
        exact hk9 ((ofNat_eq_iff klt (by decide)).mp h))
  have d5 := d4.step s5 c5 (good_pev1 A 6572) j5.regs j5.mem j5.pc
  obtain ⟨u6, s6, c6, f6⟩ := step_cmpi (ret := ret e) d5.core.ctx d5.pc (by decide) i6576
  have d6 := d5.step s6 c6 (good_pev1 A 6576) f6.regs f6.mem f6.pc
  obtain ⟨u7, s7, c7, j7⟩ := step_bcond_taken (ret := ret e) (d := 6720) d6.core.ctx d6.pc (by decide) i6580
    (by decide) (by rw [f6.pstate, eq_iff', d5.regs.x24, hk7]; rfl)
  have d7 := d6.step s7 c7 (good_pev1 A 6580) j7.regs j7.mem j7.pc
  exact ⟨u7, s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))), d7⟩

/-- A place leaf: label 10 (6584). -/
theorem dp_leaf (he : entry m a) (A : Adm e m a) (core : Core e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 6524) (pr : PartRegs m a u (slotRef m a).p (slotRef m a).b)
    (r9 : u.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (slotRef m a).form)
    (cur : CurAt m a u (st0 m a)) (hpl : (slotRef m a).form = Ssz.Layout.formPlace)
    (hz : (nd m a).sszSize ≠ 0) (hk9 : (nd m a).kind ≠ Ssz.Layout.kindContainer)
    (hk7 : (nd m a).kind ≠ Ssz.Layout.kindVector) :
    ∃ v, Seg e.base e.sha (ret e) u v (lP7 e.base (T0 e).sp (BitVec.ofNat 64 a.node)) ∧
      AtPl e m a v (evs ++ lP7 e.base (T0 e).sp (BitVec.ofNat 64 a.node)) 6584 := by
  have sslt := ssz_lt he
  have klt := kind_lt he
  obtain ⟨u2, s2, d⟩ := dp_pre he A core pc pr r9 cur hpl
  obtain ⟨u3, s3, c3, j3⟩ := step_cbz_next (ret := ret e) d.core.ctx d.pc (by decide) i6564
    (by rw [d.x10]; intro h; exact hz ((ofNat_eq_iff sslt (by decide)).mp h))
  have d3 := d.step s3 c3 (good_pev1 A 6564) j3.regs j3.mem j3.pc
  obtain ⟨u4, s4, c4, f4⟩ := step_cmpi (ret := ret e) d3.core.ctx d3.pc (by decide) i6568
  have d4 := d3.step s4 c4 (good_pev1 A 6568) f4.regs f4.mem f4.pc
  obtain ⟨u5, s5, c5, j5⟩ := step_bcond_next (ret := ret e) d4.core.ctx d4.pc (by decide) i6572
    (by rw [f4.pstate, eq_iff', d3.regs.x24]; simp only [decide_eq_false_iff_not]; intro h
        exact hk9 ((ofNat_eq_iff klt (by decide)).mp h))
  have d5 := d4.step s5 c5 (good_pev1 A 6572) j5.regs j5.mem j5.pc
  obtain ⟨u6, s6, c6, f6⟩ := step_cmpi (ret := ret e) d5.core.ctx d5.pc (by decide) i6576
  have d6 := d5.step s6 c6 (good_pev1 A 6576) f6.regs f6.mem f6.pc
  obtain ⟨u7, s7, c7, j7⟩ := step_bcond_next (ret := ret e) d6.core.ctx d6.pc (by decide) i6580
    (by rw [f6.pstate, eq_iff', d5.regs.x24]; simp only [decide_eq_false_iff_not]; intro h
        exact hk7 ((ofNat_eq_iff klt (by decide)).mp h))
  have d7 := d6.step s7 c7 (good_pev1 A 6580) j7.regs j7.mem j7.pc
  exact ⟨u7, s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))), d7⟩

/-- The cursor state of a nested value: `next := slot.p + value_fixed`. -/
def nst (m : Bytes) (a : Args) : Ssz.Reference.DState :=
  { st0 m a with next := (slotRef m a).p + (nd m a).valueFixed }

/-- A nested state at `p`: `Core`, the registers of the slot, the cursor at `nst`. -/
structure AtN (e : Env) (m : Bytes) (a : Args) (u : State) (evs : List Event) (p : Nat) : Prop where
  core : Core e m a u evs
  pc : u.pc = e.base + BitVec.ofNat 64 p
  regs : PartRegs m a u (slotRef m a).p (slotRef m a).b
  cur : CurAt m a u (nst m a)

theorem AtN.step {p : Nat} {L₁ : List Event} (d : AtN e m a u (evs ++ L₁) p) {v : State} {L : List Event}
    (sg : Seg e.base e.sha (ret e) u v L) (c : Ctx e.base e.sha (T0 e) F18 (WS e m a) v)
    (g : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a) L)
    (hr : ∀ j, v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) (hm : v.mem = u.mem) {q : Nat}
    (hq : v.pc = e.base + BitVec.ofNat 64 q) : AtN e m a v (evs ++ (L₁ ++ L)) q := by
  have h := d.core.ext sg c g (fun j _ => hr j) (fun p _ => by rw [hm])
  rw [List.append_assoc] at h
  exact ⟨h, hq,
    ⟨by rw [hr]; exact d.regs.x22, by rw [hr]; exact d.regs.x23, by rw [hr]; exact d.regs.x24,
      by rw [hr]; exact d.regs.x25⟩, d.cur.mem_eq hm⟩

/-- The events of the nested dispatch: 6524, `value_fixed` (6528), 6532, `cursor.next := ..` (6536). -/
def lN4 (b S N C : BitVec 64) : List Event :=
  [pev b 6524 S, aev b 6528 S false (N + BitVec.ofNat 64 48), pev b 6532 S, aev b 6536 S true (C + 8#64)]

def lN6 (b S N C : BitVec 64) : List Event :=
  [pev b 6524 S, aev b 6528 S false (N + BitVec.ofNat 64 48), pev b 6532 S, aev b 6536 S true (C + 8#64),
    pev b 6540 S, pev b 6544 S]

def lN10 (b S N C : BitVec 64) : List Event :=
  [pev b 6524 S, aev b 6528 S false (N + BitVec.ofNat 64 48), pev b 6532 S, aev b 6536 S true (C + 8#64),
    pev b 6540 S, pev b 6544 S, pev b 6548 S, pev b 6552 S, pev b 6556 S]

/-- 6524 with a nested slot to 5292. -/
theorem dn_pre (he : entry m a) (A : Adm e m a) (core : Core e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 6524) (pr : PartRegs m a u (slotRef m a).p (slotRef m a).b)
    (r9 : u.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (slotRef m a).form)
    (cur : CurAt m a u (st0 m a)) (hpl : (slotRef m a).form ≠ Ssz.Layout.formPlace) :
    ∃ v, Seg e.base e.sha (ret e) u v (lN4 e.base (T0 e).sp (BitVec.ofNat 64 a.node) (BitVec.ofNat 64 a.cursor)) ∧
      AtN e m a v (evs ++ lN4 e.base (T0 e).sp (BitVec.ofNat 64 a.node) (BitVec.ofNat 64 a.cursor)) 6540 := by
  have hc : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  have flt : (slotRef m a).form < 2 ^ 64 := u64_lt m _
  obtain ⟨u1, s1, c1, j1⟩ := step_cbz_next (ret := ret e) core.ctx pc (by decide) i6524
    (by rw [r9]; intro h; exact hpl ((ofNat_eq_iff flt (by decide)).mp h))
  obtain ⟨ok, val, g2⟩ := node_word he A (c := 48) (by omega) 6528
  obtain ⟨u2, s2, c2, r2⟩ := step_ld (ret := ret e) c1 j1.pc (by decide) i6528 rfl (by decide)
    (by rw [j1.regs]; exact core.x20) ok
  have hv : u2.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (nd m a).valueFixed := by
    rw [r2.val, val, nd, (node_of he).2.2]; rfl
  obtain ⟨u3, s3, c3, r3⟩ := step_addr (ret := ret e) c2 r2.pc (by decide) i6532 rfl (by decide)
  have x22 : u2.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (slotRef m a).p := by
    rw [r2.other _ (by decide), j1.regs]; exact pr.x22
  have x21 : u3.readReg64 (.gpr 21#5) = BitVec.ofNat 64 a.cursor := by
    rw [r3.other _ (by decide), r2.other _ (by decide), j1.regs]; exact core.x21
  have v3 : u3.readReg64 (.gpr 10#5) = BitVec.ofNat 64 ((slotRef m a).p + (nd m a).valueFixed) := by
    rw [r3.val, x22, hv, ofNat_add]
  have cw : ∀ k, k < 16 → u3.mem.canWrite (BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 k) 1 = true :=
    fun k hk => cur_wr_u A hc c3 hk
  obtain ⟨u4, s4, c4, pc4, m4, g4, _⟩ := step_str (ret := ret e) c3 r3.pc (by decide) i6536
    (by rw [x21]; exact canWrite_range _ _ 16 8 8 (by omega) cw)
    (by rw [x21]; intro p hp; refine Or.inl (Or.inl ?_)
        rw [ofNat_add, within_nat_iff (by omega)] at hp; unfold Ssz.Layout.Within at hp ⊢; omega)
  rw [x21, v3] at m4
  rw [x21] at s4
  have k4 : ∀ j, j ≠ 10#5 → u4.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
    rw [g4, r3.other _ hj, r2.other _ hj, j1.regs]
  have cur4 : CurAt m a u4 (nst m a) := cur_next he cur (by rw [m4, r3.mem, r2.mem, j1.mem]) rfl
  have fr4 : ∀ p, Within (S0 e.state + 128#64) 32 p → u4.mem.read8 p = u.mem.read8 p := by
    intro p hp
    rw [m4, r3.mem, r2.mem, j1.mem]
    apply read8_write64_out
    intro hw
    apply cur_not_fr A (p := p) _ (by rw [sp_T0]; exact hp)
    rw [ofNat_add, within_nat_iff (by omega)] at hw; unfold Ssz.Layout.Within at hw ⊢; omega
  have g' := (good_pev1 A 6524).append (g2.append ((good_pev1 A 6532).append
    (good_cur he A (c := 8) (by omega) 6536 true)))
  have core4 := core.ext (s1.trans (s2.trans (s3.trans s4))) c4 g' (keep_regs k4) fr4
  exact ⟨u4, s1.trans (s2.trans (s3.trans s4)), core4, pc4, partRegs_keep k4 pr, cur4⟩

/-- A nested container: label 40. -/
theorem dn_40 (he : entry m a) (A : Adm e m a) (core : Core e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 6524) (pr : PartRegs m a u (slotRef m a).p (slotRef m a).b)
    (r9 : u.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (slotRef m a).form)
    (cur : CurAt m a u (st0 m a)) (hpl : (slotRef m a).form ≠ Ssz.Layout.formPlace)
    (hk9 : (nd m a).kind = Ssz.Layout.kindContainer) :
    ∃ v, Seg e.base e.sha (ret e) u v
        (lN6 e.base (T0 e).sp (BitVec.ofNat 64 a.node) (BitVec.ofNat 64 a.cursor)) ∧
      At40 e m a v (evs ++ lN6 e.base (T0 e).sp (BitVec.ofNat 64 a.node) (BitVec.ofNat 64 a.cursor))
        (slotRef m a).p (nst m a) := by
  obtain ⟨u4, s4, d⟩ := dn_pre he A core pc pr r9 cur hpl
  obtain ⟨u5, s5, c5, f5⟩ := step_cmpi (ret := ret e) d.core.ctx d.pc (by decide) i6540
  have d5 := d.step s5 c5 (good_pev1 A 6540) f5.regs f5.mem f5.pc
  obtain ⟨u6, s6, c6, j6⟩ := step_bcond_taken (ret := ret e) (d := 7276) d5.core.ctx d5.pc (by decide) i6544
    (by decide) (by rw [f5.pstate, eq_iff', d.regs.x24, hk9]; rfl)
  have d6 := d5.step s6 c6 (good_pev1 A 6544) j6.regs j6.mem j6.pc
  exact ⟨u6, s4.trans (s5.trans s6), d6.core, d6.pc, d6.regs.x22, d6.regs.x24, d6.regs.x25, d6.cur⟩

/-- A nested part that is not a container: label 30. -/
theorem dn_30 (he : entry m a) (A : Adm e m a) (core : Core e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 6524) (pr : PartRegs m a u (slotRef m a).p (slotRef m a).b)
    (r9 : u.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (slotRef m a).form)
    (cur : CurAt m a u (st0 m a)) (hpl : (slotRef m a).form ≠ Ssz.Layout.formPlace)
    (hk9 : (nd m a).kind ≠ Ssz.Layout.kindContainer) :
    ∃ v, Seg e.base e.sha (ret e) u v
        (lN10 e.base (T0 e).sp (BitVec.ofNat 64 a.node) (BitVec.ofNat 64 a.cursor)) ∧
      AtPart e m a v (evs ++ lN10 e.base (T0 e).sp (BitVec.ofNat 64 a.node) (BitVec.ofNat 64 a.cursor)) 6820
        ((slotRef m a).p + 8) (slotRef m a).p (nst m a) := by
  have klt := kind_lt he
  obtain ⟨u4, s4, d⟩ := dn_pre he A core pc pr r9 cur hpl
  obtain ⟨u5, s5, c5, f5⟩ := step_cmpi (ret := ret e) d.core.ctx d.pc (by decide) i6540
  have d5 := d.step s5 c5 (good_pev1 A 6540) f5.regs f5.mem f5.pc
  obtain ⟨u6, s6, c6, j6⟩ := step_bcond_next (ret := ret e) d5.core.ctx d5.pc (by decide) i6544
    (by rw [f5.pstate, eq_iff', d.regs.x24]; simp only [decide_eq_false_iff_not]; intro h
        exact hk9 ((ofNat_eq_iff klt (by decide)).mp h))
  have d6 := d5.step s6 c6 (good_pev1 A 6544) j6.regs j6.mem j6.pc
  obtain ⟨u7, s7, c7, r7⟩ := step_mov (ret := ret e) d6.core.ctx d6.pc (by decide) i6548 rfl (by decide)
  obtain ⟨u8, s8, c8, r8⟩ := step_addi (ret := ret e) c7 r7.pc (by decide) i6552 rfl (by decide)
  obtain ⟨u9, s9, c9, j9⟩ := step_b (ret := ret e) (d := 6820) c8 r8.pc (by decide) i6556 (by decide)
  have x22' : u6.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (slotRef m a).p := d6.regs.x22
  have k9 : ∀ j, j ≠ 22#5 → j ≠ 23#5 → u9.readReg64 (.gpr j) = u6.readReg64 (.gpr j) :=
    fun j h22 h23 => by rw [j9.regs, r8.other _ h22, r7.other _ h23]
  have m9 : u9.mem = u6.mem := by rw [j9.mem, r8.mem, r7.mem]
  have g789 := (good_pev1 A 6548).append ((good_pev1 A 6552).append (good_pev1 A 6556))
  have core9 := d6.core.ext (s7.trans (s8.trans s9)) c9 g789
    (fun j hj => by rcases hj with rfl | rfl | rfl <;> exact k9 _ (by decide) (by decide))
    (fun p _ => by rw [m9])
  rw [List.append_assoc] at core9
  refine ⟨u9, s4.trans (s5.trans (s6.trans (s7.trans (s8.trans s9)))), core9, j9.pc, ⟨?_, ?_, ?_, ?_⟩,
    d6.cur.mem_eq m9⟩
  · rw [j9.regs, r8.val, r7.other _ (by decide), x22', BitVec.ofNat_add]; rfl
  · rw [j9.regs, r8.other _ (by decide), r7.val, x22']
  · rw [k9 _ (by decide) (by decide)]; exact d6.regs.x24
  · rw [k9 _ (by decide) (by decide)]; exact d6.regs.x25

end

end Ssz.ARM64.ssz_decode_value.Pub
