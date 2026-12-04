import SszProofs.ARM64.ssz_value_level.Part

/-!
The whole call of `ssz_value_level` from its entry state `s`: the prologue
(the slot, the node's kind and `chunks`, the depth, the zero fields), then by
the slot's `form`: a container to label 40 or a `PartRef` at `p + 8` to label
20; for `SSZ_FORM_PLACE` label 10: `ssz_size` 0 to label 20 with the
`PartRef` at `p`, a container to label 40, a vector to label 30, any other
kind to label 50.

`vrun` gives the call (`Walk`), its events `trV` and the ten `Level` fields
`GV`, all from the entry values.
-/

namespace Ssz.ARM64.ssz_value_level

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_verify_merkle_proof (Keep RegOut FlagOut JumpOut subFlags)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! ## Values at entry -/

abbrev aC (s : State) : BitVec 64 := s.readReg64 (.gpr 0#5)
abbrev aN (s : State) : BitVec 64 := s.readReg64 (.gpr 1#5)
abbrev aS (s : State) : BitVec 64 := s.readReg64 (.gpr 2#5)

abbrev vP (s : State) : BitVec 64 := s.mem.read64 (aS s + 0#64)
abbrev vB (s : State) : BitVec 64 := s.mem.read64 (aS s + 8#64)
abbrev vForm (s : State) : BitVec 64 := s.mem.read64 (aS s + 16#64)
abbrev vKind (s : State) : BitVec 64 := s.mem.read64 (aN s + 0#64)
abbrev vLen (s : State) : BitVec 64 := s.mem.read64 (aN s + 8#64)
abbrev vSsz (s : State) : BitVec 64 := s.mem.read64 (aN s + 24#64)
abbrev vCh (s : State) : BitVec 64 := s.mem.read64 (aN s + 56#64)
abbrev vEsz (s : State) : BitVec 64 := s.mem.read64 (EA s + 24#64)
abbrev vEkd (s : State) : BitVec 64 := s.mem.read64 (EA s + 0#64)
abbrev vEms (s : State) : BitVec 64 := s.mem.read64 (EA s + 32#64)
/-- The address of the `flags` of the last field record of the node (progressive container). -/
abbrev vFA (s : State) : BitVec 64 :=
  spineFA (s.mem.read64 (aC s + 8#64)) (s.mem.read64 (aN s + 16#64)) (s.mem.read64 (aN s + 8#64))
abbrev vFl (s : State) : BitVec 64 := s.mem.read64 (vFA s)

/-- The depth register: `64 − clz(chunks − 1)`, with 0 for `chunks` 0. -/
def vDep (ch : BitVec 64) : BitVec 64 :=
  (0x40#16).zeroExtend 64 - BitVec.ofNat 64 (countLeadingZeros
    (if (subFlags ch ((0x1#12).zeroExtend 64)).c = false then 0#64 else ch - (0x1#12).zeroExtend 64))

/-- The fields after the prologue. -/
def Gpro (G : Nat → BitVec 64) (d : BitVec 64) : Nat → BitVec 64 :=
  upd (upd (upd (upd (upd (upd G 5 d) 6 0#64) 7 0#64) 4 0#64) 8 0#64) 9 0#64

def trPro (base S L N SL : BitVec 64) : List Event :=
  [aev base 128 S false (SL + 0#64), aev base 132 S false (SL + 8#64), aev base 136 S false (SL + 16#64),
    aev base 140 S false (N + 0#64), aev base 144 S false (N + 56#64), pev base 148 S, pev base 152 S,
    pev base 156 S, pev base 160 S, pev base 164 S, aev base 168 S true (L + 40#64),
    aev base 172 S true (L + 48#64), aev base 176 S true (L + 56#64), aev base 180 S true (L + 32#64),
    aev base 184 S true (L + 64#64), aev base 188 S true (L + 72#64)]

/-- The events of the call, from the entry values. -/
def trV (base S L N C SL p form kind ssz E esz ekd Ch FA : BitVec 64) : List Event :=
  trPro base S L N SL ++ pev base 192 S ::
  (if form ≠ 0#64 then pev base 196 S :: pev base 200 S ::
      (if kind = 9#64 then tr40 base S L N C Ch FA
       else [pev base 204 S, pev base 208 S, pev base 212 S] ++ tr20 base S L N C (p + 8#64) kind E esz ekd Ch FA)
   else aev base 216 S false (N + 24#64) :: pev base 220 S ::
    (if ssz = 0#64 then tr20 base S L N C p kind E esz ekd Ch FA
     else pev base 224 S :: pev base 228 S ::
      (if kind = 9#64 then tr40 base S L N C Ch FA
       else pev base 232 S :: pev base 236 S ::
        (if kind = 7#64 then
          [aev base 240 S false (N + 16#64), aev base 244 S false (C + 0#64), pev base 248 S, pev base 252 S,
            aev base 256 S false (N + 8#64), pev base 260 S] ++ tr30 base S L E esz ekd
         else tr50 base S L))))

def trOf (base : BitVec 64) (s : State) : List Event :=
  trV base s.sp (Lv s) (aN s) (aC s) (aS s) (vP s) (vForm s) (vKind s) (vSsz s) (EA s) (vEsz s) (vEkd s)
    (vCh s) (vFA s)

/-- The fields after the prologue, from the entry state. -/
abbrev Gp (s : State) : Nat → BitVec 64 := Gpro (fld s.mem (Lv s)) (vDep (vCh s))

/-- The ten `Level` fields at return. -/
def GV (s : State) : Nat → BitVec 64 :=
  if vForm s ≠ 0#64 then
    (if vKind s = 9#64 then G40 (Gp s) (vP s) (aN s) (vLen s) (vCh s) (vFl s)
     else G20 (Gp s) (aN s) (vLen s) (vP s + s.mem.read64 (vP s + 8#64 + 0#64)) (s.mem.read64 (vP s + 8#64 + 8#64))
       (vKind s) (EA s) (vEsz s) (vEkd s) (vEms s) (vCh s) (vFl s))
  else if vSsz s = 0#64 then
    G20 (Gp s) (aN s) (vLen s) (vB s + s.mem.read64 (vP s + 0#64)) (s.mem.read64 (vP s + 8#64)) (vKind s) (EA s)
      (vEsz s) (vEkd s) (vEms s) (vCh s) (vFl s)
  else if vKind s = 9#64 then G40 (Gp s) (vP s) (aN s) (vLen s) (vCh s) (vFl s)
  else if vKind s = 7#64 then G30 (Gp s) (vP s) (vLen s) (EA s) (vEsz s) (vEkd s) (vEms s)
  else G50 (Gp s) (vP s) (vSsz s)

/-- The reads of the call. -/
structure Ok (s : State) : Prop where
  sl0 : RdOk s (WL (Lv s)) (aS s + 0#64)
  sl8 : RdOk s (WL (Lv s)) (aS s + 8#64)
  sl16 : RdOk s (WL (Lv s)) (aS s + 16#64)
  n0 : RdOk s (WL (Lv s)) (aN s + 0#64)
  n8 : RdOk s (WL (Lv s)) (aN s + 8#64)
  n16 : RdOk s (WL (Lv s)) (aN s + 16#64)
  n24 : RdOk s (WL (Lv s)) (aN s + 24#64)
  n56 : RdOk s (WL (Lv s)) (aN s + 56#64)
  c0 : RdOk s (WL (Lv s)) (aC s + 0#64)
  c40 : vKind s = 9#64 → Ok40 s
  partN : vForm s ≠ 0#64 → vKind s ≠ 9#64 → RdOk s (WL (Lv s)) (vP s + 8#64 + 0#64) ∧
    RdOk s (WL (Lv s)) (vP s + 8#64 + 8#64)
  partP : vForm s = 0#64 → vSsz s = 0#64 → RdOk s (WL (Lv s)) (vP s + 0#64) ∧ RdOk s (WL (Lv s)) (vP s + 8#64)
  elem : (vForm s = 0#64 → vSsz s ≠ 0#64 → vKind s = 7#64 → Ok30 s (EA s)) ∧
    ((vForm s = 0#64 → vSsz s = 0#64) → vKind s ≠ 9#64 → vKind s ≠ 4#64 → vKind s ≠ 6#64 → Ok30 s (EA s))

variable {base sha : BitVec 64} {s : State}

theorem ok23 (ok : Ok s) (h : Ok30 s (EA s)) : Ok23 s := ⟨ok.n16, ok.c0, h⟩

/-- The prologue, up to the CBZ on `form`. -/
theorem pro (c : VC base sha s s) (pc : s.pc = base + BitVec.ofNat 64 128) (perm : LvPerm s) (ok : Ok s) :
    ∃ t, Seg base sha (s.readReg64 (.gpr 30#5)) s t (trPro base s.sp (Lv s) (aN s) (aS s)) ∧ VC base sha s t ∧
      t.pc = base + BitVec.ofNat 64 192 ∧ LvHolds t.mem (Lv s) (Gpro (fld s.mem (Lv s)) (vDep (vCh s))) ∧
      t.readReg64 (.gpr 9#5) = vP s ∧ t.readReg64 (.gpr 10#5) = vB s ∧ t.readReg64 (.gpr 11#5) = vForm s ∧
      t.readReg64 (.gpr 12#5) = vKind s := by
  obtain ⟨u1, s1, c1, r1⟩ := step_ld (ret := s.readReg64 (.gpr 30#5)) c pc (by decide) i128 rfl (by decide) rfl
    ok.sl0
  obtain ⟨u2, s2, c2, r2⟩ := step_ld c1 r1.pc (by decide) i132 rfl (by decide) (c1.regs 2#5 rfl) ok.sl8
  obtain ⟨u3, s3, c3, r3⟩ := step_ld c2 r2.pc (by decide) i136 rfl (by decide) (c2.regs 2#5 rfl) ok.sl16
  obtain ⟨u4, s4, c4, r4⟩ := step_ld c3 r3.pc (by decide) i140 rfl (by decide) (c3.regs 1#5 rfl) ok.n0
  obtain ⟨u5, s5, c5, r5⟩ := step_ld c4 r4.pc (by decide) i144 rfl (by decide) (c4.regs 1#5 rfl) ok.n56
  obtain ⟨u6, s6, c6, r6⟩ := step_subs c5 r5.pc (by decide) i148 rfl (by decide)
  obtain ⟨u7, s7, c7, r7⟩ := step_csel c6 r6.pc (by decide) i152 rfl (by decide)
  obtain ⟨u8, s8, c8, r8⟩ := step_clz c7 r7.pc (by decide) i156 rfl (by decide)
  obtain ⟨u9, s9, c9, r9⟩ := step_movz c8 r8.pc (by decide) i160 rfl (by decide)
  obtain ⟨u10, s10, c10, r10⟩ := step_subr c9 r9.pc (by decide) i164 rfl (by decide)
  have lv0 : LvHolds u10.mem (Lv s) (fld s.mem (Lv s)) := by
    rw [r10.mem, r9.mem, r8.mem, r7.mem, r6.mem, r5.mem, r4.mem, r3.mem, r2.mem, r1.mem]
    intro k _; rfl
  have d13 : u10.readReg64 (.gpr 13#5) = vDep (vCh s) := by
    rw [r10.val, r9.val, r9.other _ (by decide), r8.val, r7.val, r6.pstate, r6.val, r5.val]
    rfl
  obtain ⟨u11, s11, c11, p11, g11, -, l11⟩ := step_st (k := 5) c10 r10.pc (by decide) i168 (x3_of c10) rfl
    (by decide) perm lv0
  obtain ⟨u12, s12, c12, p12, g12, -, l12⟩ := step_st (k := 6) c11 p11 (by decide) i172 (x3_of c11) rfl
    (by decide) perm l11
  obtain ⟨u13, s13, c13, p13, g13, -, l13⟩ := step_st (k := 7) c12 p12 (by decide) i176 (x3_of c12) rfl
    (by decide) perm l12
  obtain ⟨u14, s14, c14, p14, g14, -, l14⟩ := step_st (k := 4) c13 p13 (by decide) i180 (x3_of c13) rfl
    (by decide) perm l13
  obtain ⟨u15, s15, c15, p15, g15, -, l15⟩ := step_st (k := 8) c14 p14 (by decide) i184 (x3_of c14) rfl
    (by decide) perm l14
  obtain ⟨u16, s16, c16, p16, g16, -, l16⟩ := step_st (k := 9) c15 p15 (by decide) i188 (x3_of c15) rfl
    (by decide) perm l15
  rw [d13, read_xzr, read_xzr, read_xzr, read_xzr, read_xzr] at l16
  have back : ∀ j : BitVec 5, j ≠ 13#5 → j ≠ 14#5 → u16.readReg64 (.gpr j) = u5.readReg64 (.gpr j) := by
    intro j h13 h14
    rw [g16, g15, g14, g13, g12, g11, r10.other _ h13, r9.other _ h14, r8.other _ h13, r7.other _ h13,
      r6.other _ h13]
  refine ⟨u16, s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans (s8.trans (s9.trans
    (s10.trans (s11.trans (s12.trans (s13.trans (s14.trans (s15.trans s16)))))))))))))), c16, p16, l16, ?_, ?_, ?_, ?_⟩
  · rw [back _ (by decide) (by decide), r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide),
      r2.other _ (by decide), r1.val]
  · rw [back _ (by decide) (by decide), r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide),
      r2.val]
  · rw [back _ (by decide) (by decide), r5.other _ (by decide), r4.other _ (by decide), r3.val]
  · rw [back _ (by decide) (by decide), r5.other _ (by decide), r4.val]

end Ssz.ARM64.ssz_value_level
