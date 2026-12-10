import SszProofs.ARM64.ssz_decode_value.PathE4

/-!
Group (e), labels 64 to 66 (8108 to 8160): the offset checks (`checkOffsets`).

- `chkF`: one turn of `checkOffsets`; `chk_succ`, `chk_err`: the fold over `List.range`.
- `pe_tab_fit`: an accepted table lies in the encoding and in the scope.
- `pe_chk_err`: a refusal of `checkOffsets` is the walk's verdict.
- `pe_reg4`: the address `t + (k << 2)` of `ldr w, [x11, xk, lsl #2]`.
- `pe_chk_loop`: from 8112 at turn `k` (the first `k` turns accepted): `OFFSET_UNORDERED`
  (8144), `OFFSET_PAST_SCOPE` (8160), else `PE6916`; by induction on `count − k`.
- `pe_chk : PE6860` from `PE6916`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (subFlags RegOut FlagOut JumpOut)
open Ssz.Layout (u64At)
open Ssz.Reference (DState DecChild decStep decFinish decPart decElems nodeRec partRefWrite u32At checkOffsets)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt varTable)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- One turn of `checkOffsets`. -/
def chkF (m : Bytes) (t scope count : Nat) : Unit → Nat → Except Nat Unit := fun _ k =>
  if k + 1 < count then
    if u32At m (t + 4 * (k + 1)) < u32At m (t + 4 * k) then .error Ssz.Status.OFFSET_UNORDERED else .ok ()
  else if scope < u32At m (t + 4 * k) then .error Ssz.Status.OFFSET_PAST_SCOPE else .ok ()

theorem chk_eq (m : Bytes) (t scope count : Nat) :
    checkOffsets m t scope count = (List.range count).foldlM (chkF m t scope count) () := rfl

theorem chk_succ {F : Unit → Nat → Except Nat Unit} {k : Nat} (h : (List.range k).foldlM F () = .ok ()) :
    (List.range (k + 1)).foldlM F () = F () k := by
  rw [List.range_succ, List.foldlM_append, h]
  show List.foldlM F () [k] = F () k
  cases h : F () k with
  | error c => simp only [List.foldlM_cons, h] <;> rfl
  | ok x => simp only [List.foldlM_cons, h] <;> rfl

theorem chk_err {F : Unit → Nat → Except Nat Unit} {k n c : Nat} (hk : k < n)
    (h : (List.range k).foldlM F () = .ok ()) (hf : F () k = .error c) : (List.range n).foldlM F () = .error c := by
  obtain ⟨rest, hr⟩ := Ssz.Proofs.Reference.CallSite.DecodeRel.range_split k n hk
  rw [hr, List.foldlM_append, h]
  show List.foldlM F () (k :: rest) = _
  rw [List.foldlM_cons, hf]; rfl

theorem pe_tab_fit {m : Bytes} {n : Ssz.Layout.TypeNode} {scope e t count : Nat}
    (h : varTable m n scope e t = .ok count) : t + 4 * count ≤ e ∧ 4 * count ≤ scope := by
  unfold varTable at h; dsimp only at h
  by_cases hk : n.kind = Ssz.Layout.kindVector
  · rw [if_pos hk] at h
    by_cases h1 : scope < 4 * n.length
    · rw [if_pos h1] at h; cases h
    rw [if_neg h1] at h
    by_cases h2 : e < t + 4 * n.length
    · rw [if_pos h2] at h; cases h
    rw [if_neg h2] at h
    by_cases h3 : u32At m t ≠ 4 * n.length
    · rw [if_pos h3] at h; cases h
    rw [if_neg h3] at h
    cases h; omega
  · rw [if_neg hk] at h
    by_cases h1 : scope < 4
    · rw [if_pos h1] at h; cases h
    rw [if_neg h1] at h
    by_cases h2 : e < t + 4
    · rw [if_pos h2] at h; cases h
    rw [if_neg h2] at h
    by_cases h3 : u32At m t < 4
    · rw [if_pos h3] at h; cases h
    rw [if_neg h3] at h
    by_cases h4 : u32At m t % 4 ≠ 0
    · rw [if_pos h4] at h; cases h
    rw [if_neg h4] at h
    by_cases h5 : scope < u32At m t
    · rw [if_pos h5] at h; cases h
    rw [if_neg h5] at h
    by_cases h6 : n.length < u32At m t / 4
    · rw [if_pos h6] at h; cases h
    rw [if_neg h6] at h
    by_cases h7 : e < t + u32At m t
    · rw [if_pos h7] at h; cases h
    rw [if_neg h7] at h
    cases h; omega

theorem pe_reg4 {t k : Nat} (h : t + 4 * k < 2 ^ 64) :
    BitVec.ofNat 64 t + BitVec.ofNat 64 k <<< 2 = BitVec.ofNat 64 (t + 4 * k) := by
  rw [pe_shl2 (by omega), ofNat_add]

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

theorem pe_chk_err {u : State} {r b : Nat} {stp : DState} (pe : PEAt m a u r b stp) (hes : (en m a).sszSize = 0)
    (hne : ¬((nd m a).kind ≠ Ssz.Layout.kindVector ∧ scope m a = 0)) {count c : Nat}
    (htab : varTable m (nd m a) (scope m a) (endAddr m a) (pos m a) = .ok count)
    (h : checkOffsets m (pos m a) (scope m a) count = .error c) : wv m a = .error c := by
  rw [wv_eq, pe.walk]; unfold decElems; dsimp only
  rw [if_neg (show ¬((nodeRec (D m a) (nd m a).element).sszSize ≠ 0) from fun h => h hes), if_neg hne,
    Ssz.Proofs.Reference.CallSite.DecodeRel.varEntries_eq, pe_pos pe.part, htab]
  dsimp only
  rw [h]; rfl

/-- The continuation at 8112 for turn `k`. -/
def ChkAt (stB : Bytes → Args → Nat) (e : Env) (m : Bytes) (a : Args) (r b : Nat) (stp : DState) (count k : Nat) :
    Prop :=
  ∀ u evs, Core e m a u evs → evs.length ≤ 300 + 11 * k → u.pc = e.base + BitVec.ofNat 64 8112 →
    PEAt m a u r b stp → u.readReg64 (.gpr 10#5) = BitVec.ofNat 64 k →
    u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 count → u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a) →
    (List.range k).foldlM (chkF m (pos m a) (scope m a) count) () = .ok () → Done e m a stB

/-- 8112 with `k = count`: to 6916. -/
theorem pe_chk_exit (A : Adm e m a) (j6916 : PE6916 stB e m a) {r b : Nat} {stp : DState} {count : Nat}
    (hes : (en m a).sszSize = 0) (hne : ¬((nd m a).kind ≠ Ssz.Layout.kindVector ∧ scope m a = 0))
    (htab : varTable m (nd m a) (scope m a) (endAddr m a) (pos m a) = .ok count) (hc : count < 2 ^ 64) :
    ChkAt stB e m a r b stp count count := by
  intro u evs core hl pc pe x10 x27 x11 hpre
  obtain ⟨u1, s1, c1, f1⟩ := step_cmp (ret := ret e) core.ctx pc (by decide) i8112
  have core1 := core.flag s1 c1 (good_pev1 A 8112) f1
  have cs1 : ConditionHolds .CS u1.pstate = true := by
    rw [f1.pstate, cs_iff', x10, x27]; exact decide_eq_true (le_refl _)
  obtain ⟨u2, s2, c2, j2⟩ := step_bcond_taken (ret := ret e) (d := 8164) c1 f1.pc (by decide) i8116 (by decide) cs1
  have core2 := core1.jump s2 c2 (good_pev1 A 8116) j2
  exact j6916 u2 _ r b stp count core2
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j2.pc
    ((pe.keep (fun j _ => f1.regs j) f1.mem).keep (fun j _ => j2.regs j) j2.mem) hes hne htab
    (by rw [chk_eq]; exact hpre) (by rw [j2.regs, f1.regs, x27]) (by rw [j2.regs, f1.regs, x11])

/-- One turn of the loop of label 65 (`k < count`). -/
theorem pe_chk_turn (hB : ∀ m a, 2 ^ 72 ≤ stB m a) (he : entry m a) (A : Adm e m a) (j6916 : PE6916 stB e m a)
    {r b : Nat} {stp : DState} {count k : Nat} (hes : (en m a).sszSize = 0)
    (hne : ¬((nd m a).kind ≠ Ssz.Layout.kindVector ∧ scope m a = 0))
    (htab : varTable m (nd m a) (scope m a) (endAddr m a) (pos m a) = .ok count) (hk : k < count)
    (next : ChkAt stB e m a r b stp count (k + 1)) : ChkAt stB e m a r b stp count k := by
  intro u evs core hl pc pe x10 x27 x11 hpre
  have hB := hB m a
  obtain ⟨fit, fsc⟩ := pe_tab_fit htab
  have scl := pe_scope_lt he pe.part
  have e63 := pe_e63 he
  have ppe : pos m a ≤ endAddr m a := he.2.2.2.2.2.2.1
  have k64 : k + 1 < 2 ^ 64 := by omega
  have c64 : count < 2 ^ 64 := by omega
  have s64 : scope m a < 2 ^ 64 := by omega
  -- 8112, 8116
  obtain ⟨u1, s1, c1, f1⟩ := step_cmp (ret := ret e) core.ctx pc (by decide) i8112
  have core1 := core.flag s1 c1 (good_pev1 A 8112) f1
  have cs1 : ConditionHolds .CS u1.pstate = false := by
    rw [f1.pstate, cs_iff', x10, x27, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : k < 2 ^ 64),
      Nat.mod_eq_of_lt c64]
    exact decide_eq_false (by omega)
  obtain ⟨u2, s2, c2, j2⟩ := step_bcond_next (ret := ret e) c1 f1.pc (by decide) i8116 cs1
  have core2 := core1.jump s2 c2 (good_pev1 A 8116) j2
  have pe2 := (pe.keep (fun j _ => f1.regs j) f1.mem).keep (fun j _ => j2.regs j) j2.mem
  have x10b : u2.readReg64 (.gpr 10#5) = BitVec.ofNat 64 k := by rw [j2.regs, f1.regs, x10]
  have x11b : u2.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a) := by rw [j2.regs, f1.regs, x11]
  have x27b : u2.readReg64 (.gpr 27#5) = BitVec.ofNat 64 count := by rw [j2.regs, f1.regs, x27]
  -- 8120: X12 = the offset of entry k
  obtain ⟨rd3, vw3, g3⟩ := pe_word he A c2 (x := pos m a + 4 * k) (by omega) (by omega) 8120
  have ad3 : u2.readReg64 (.gpr 11#5) + u2.readReg64 (.gpr 10#5) <<< 2 = BitVec.ofNat 64 (pos m a + 4 * k) := by
    rw [x11b, x10b]; exact pe_reg4 (by omega)
  obtain ⟨u3, s3, c3, r3⟩ := step_ldrw_reg (ret := ret e) c2 j2.pc (by decide) i8120 rfl (by decide)
    (by rw [ad3]; exact rd3)
  rw [ad3] at s3 r3
  have core3 := core2.reg s3 c3 g3 r3
  have pe3 := pe2.keep (fun j hj => r3.other _ (pe_free hj (by decide))) r3.mem
  have v12 : u3.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (u32At m (pos m a + 4 * k)) := by rw [r3.val]; exact vw3
  have ul := Ssz.Proofs.Reference.DecodeEntry2.u32_lt m (pos m a + 4 * k)
  have ul64 : u32At m (pos m a + 4 * k) < 2 ^ 64 := by omega
  -- 8124: X13 = k + 1
  obtain ⟨u4, s4, c4, r4⟩ := step_addi (ret := ret e) c3 r3.pc (by decide) i8124 rfl (by decide)
  have core4 := core3.reg s4 c4 (good_pev1 A 8124) r4
  have pe4 := pe3.keep (fun j hj => r4.other _ (pe_free hj (by decide))) r4.mem
  have v13 : u4.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (k + 1) := by
    rw [r4.val, r3.other 10#5 (by decide), x10b, show ((1#12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 1 from rfl,
      ofNat_add]
  -- 8128, 8132
  obtain ⟨u5, s5, c5, f5⟩ := step_cmp (ret := ret e) c4 r4.pc (by decide) i8128
  have core5 := core4.flag s5 c5 (good_pev1 A 8128) f5
  have pe5 := pe4.keep (fun j _ => f5.regs j) f5.mem
  have cs5 : ConditionHolds .CS u5.pstate = decide (count ≤ k + 1) := by
    rw [f5.pstate, cs_iff', v13, r4.other 27#5 (by decide), r3.other 27#5 (by decide), x27b, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt k64, Nat.mod_eq_of_lt c64]
  have x12c : u5.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (u32At m (pos m a + 4 * k)) := by
    rw [f5.regs, r4.other 12#5 (by decide), v12]
  by_cases hlast : count ≤ k + 1
  · -- 8156, 8160: the last offset against the scope
    obtain ⟨u6, s6, c6, j6⟩ := step_bcond_taken (ret := ret e) (d := 8156) c5 f5.pc (by decide) i8132 (by decide)
      (by rw [cs5]; exact decide_eq_true hlast)
    have core6 := core5.jump s6 c6 (good_pev1 A 8132) j6
    have pe6 := pe5.keep (fun j _ => j6.regs j) j6.mem
    obtain ⟨u7, s7, c7, f7⟩ := step_cmp (ret := ret e) c6 j6.pc (by decide) i8156
    have core7 := core6.flag s7 c7 (good_pev1 A 8156) f7
    have cc7 : ConditionHolds .CC u7.pstate = decide (scope m a < u32At m (pos m a + 4 * k)) := by
      rw [f7.pstate, cc_iff', pe6.regs.x25, j6.regs, x12c, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt s64, Nat.mod_eq_of_lt ul64]
    have hf : chkF m (pos m a) (scope m a) count () k =
        if scope m a < u32At m (pos m a + 4 * k) then .error 9 else .ok () := by
      unfold chkF; rw [if_neg (by omega)]; rfl
    by_cases hps : scope m a < u32At m (pos m a + 4 * k)
    · obtain ⟨u8, s8, c8, j8⟩ := step_bcond_taken (ret := ret e) (d := 8448) c7 f7.pc (by decide) i8160
        (by decide) (by rw [cc7]; exact decide_eq_true hps)
      have core8 := core7.jump s8 c8 (good_pev1 A 8160) j8
      refine done_err A core8 j8.pc (c := 9) (by simp [refusals]) (pe_chk_err pe hes hne htab ?_)
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      rw [chk_eq]; exact chk_err hk hpre (by rw [hf, if_pos hps])
    · obtain ⟨u8, s8, c8, j8⟩ := step_bcond_next (ret := ret e) c7 f7.pc (by decide) i8160
        (by rw [cc7]; exact decide_eq_false hps)
      have core8 := core7.jump s8 c8 (good_pev1 A 8160) j8
      have hcnt : count = k + 1 := by omega
      exact j6916 u8 _ r b stp count core8
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j8.pc
        ((pe6.keep (fun j _ => f7.regs j) f7.mem).keep (fun j _ => j8.regs j) j8.mem) hes hne htab
        (by
          have hr : List.range count = List.range (k + 1) := by rw [hcnt]
          rw [chk_eq, hr, chk_succ hpre, hf, if_neg hps])
        (by rw [j8.regs, f7.regs, j6.regs, f5.regs, r4.other 27#5 (by decide), r3.other 27#5 (by decide), x27b])
        (by rw [j8.regs, f7.regs, j6.regs, f5.regs, r4.other 11#5 (by decide), r3.other 11#5 (by decide), x11b])
  -- 8136: X14 = the offset of entry k + 1
  obtain ⟨u6, s6, c6, j6⟩ := step_bcond_next (ret := ret e) c5 f5.pc (by decide) i8132
    (by rw [cs5]; exact decide_eq_false hlast)
  have core6 := core5.jump s6 c6 (good_pev1 A 8132) j6
  have pe6 := pe5.keep (fun j _ => j6.regs j) j6.mem
  obtain ⟨rd7, vw7, g7⟩ := pe_word he A c6 (x := pos m a + 4 * (k + 1)) (by omega) (by omega) 8136
  have ad7 : u6.readReg64 (.gpr 11#5) + u6.readReg64 (.gpr 13#5) <<< 2 =
      BitVec.ofNat 64 (pos m a + 4 * (k + 1)) := by
    have x11c : u6.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a) := by
      rw [j6.regs, f5.regs, r4.other 11#5 (by decide), r3.other 11#5 (by decide), x11b]
    have x13c : u6.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (k + 1) := by rw [j6.regs, f5.regs, v13]
    rw [x11c, x13c]
    exact pe_reg4 (by omega)
  obtain ⟨u7, s7, c7, r7⟩ := step_ldrw_reg (ret := ret e) c6 j6.pc (by decide) i8136 rfl (by decide)
    (by rw [ad7]; exact rd7)
  rw [ad7] at s7 r7
  have core7 := core6.reg s7 c7 g7 r7
  have pe7 := pe6.keep (fun j hj => r7.other _ (pe_free hj (by decide))) r7.mem
  have ul' := Ssz.Proofs.Reference.DecodeEntry2.u32_lt m (pos m a + 4 * (k + 1))
  -- 8140, 8144: OFFSET_UNORDERED
  obtain ⟨u8, s8, c8, f8⟩ := step_cmp (ret := ret e) c7 r7.pc (by decide) i8140
  have core8 := core7.flag s8 c8 (good_pev1 A 8140) f8
  have cc8 : ConditionHolds .CC u8.pstate =
      decide (u32At m (pos m a + 4 * (k + 1)) < u32At m (pos m a + 4 * k)) := by
    rw [f8.pstate, cc_iff', r7.val, vw7, r7.other 12#5 (by decide), j6.regs, x12c, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : u32At m (pos m a + 4 * (k + 1)) < 2 ^ 64),
      Nat.mod_eq_of_lt ul64]
  have hf : chkF m (pos m a) (scope m a) count () k =
      if u32At m (pos m a + 4 * (k + 1)) < u32At m (pos m a + 4 * k) then .error 8 else .ok () := by
    unfold chkF; rw [if_pos (by omega)]; rfl
  by_cases hun : u32At m (pos m a + 4 * (k + 1)) < u32At m (pos m a + 4 * k)
  · obtain ⟨u9, s9, c9, j9⟩ := step_bcond_taken (ret := ret e) (d := 8456) c8 f8.pc (by decide) i8144
      (by decide) (by rw [cc8]; exact decide_eq_true hun)
    have core9 := core8.jump s9 c9 (good_pev1 A 8144) j9
    refine done_unordered A core9 j9.pc (pe_chk_err pe hes hne htab ?_)
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    rw [chk_eq]; exact chk_err hk hpre (by rw [hf, if_pos hun])
  obtain ⟨u9, s9, c9, j9⟩ := step_bcond_next (ret := ret e) c8 f8.pc (by decide) i8144
    (by rw [cc8]; exact decide_eq_false hun)
  have core9 := core8.jump s9 c9 (good_pev1 A 8144) j9
  -- 8148: X10 = k + 1; 8152: back to 8112
  obtain ⟨u10, s10, c10, r10⟩ := step_mov (ret := ret e) c9 j9.pc (by decide) i8148 rfl (by decide)
  have core10 := core9.reg s10 c10 (good_pev1 A 8148) r10
  obtain ⟨u11, s11, c11, j11⟩ := step_b (ret := ret e) (d := 8112) c10 r10.pc (by decide) i8152 (by decide)
  have core11 := core10.jump s11 c11 (good_pev1 A 8152) j11
  exact next u11 _ core11 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j11.pc
    (((pe7.keep (fun j _ => f8.regs j) f8.mem).keep (fun j _ => j9.regs j) j9.mem).keep
      (fun j hj => r10.other _ (pe_free hj (by decide))) r10.mem |>.keep (fun j _ => j11.regs j) j11.mem)
    (by rw [j11.regs, r10.val, j9.regs, f8.regs, r7.other 13#5 (by decide), j6.regs, f5.regs, v13])
    (by rw [j11.regs, r10.other 27#5 (by decide), j9.regs, f8.regs, r7.other 27#5 (by decide), j6.regs, f5.regs,
      r4.other 27#5 (by decide), r3.other 27#5 (by decide), x27b])
    (by rw [j11.regs, r10.other 11#5 (by decide), j9.regs, f8.regs, r7.other 11#5 (by decide), j6.regs, f5.regs,
      r4.other 11#5 (by decide), r3.other 11#5 (by decide), x11b])
    (by rw [chk_succ hpre, hf, if_neg hun])

/-- The loop of label 65 from turn `k`. -/
theorem pe_chk_loop (hB : ∀ m a, 2 ^ 72 ≤ stB m a) (he : entry m a) (A : Adm e m a) (j6916 : PE6916 stB e m a)
    {r b : Nat} {stp : DState} {count : Nat} (hes : (en m a).sszSize = 0)
    (hne : ¬((nd m a).kind ≠ Ssz.Layout.kindVector ∧ scope m a = 0))
    (htab : varTable m (nd m a) (scope m a) (endAddr m a) (pos m a) = .ok count) (hc : count < 2 ^ 64) :
    ∀ n k, count - k = n → k ≤ count → ChkAt stB e m a r b stp count k := by
  intro n
  induction n with
  | zero =>
    intro k h1 h2
    have : k = count := by omega
    subst this
    exact pe_chk_exit A j6916 hes hne htab hc
  | succ n ih =>
    intro k h1 h2
    exact pe_chk_turn hB he A j6916 hes hne htab (by omega) (ih (k + 1) (by omega) (by omega))

/-- 8108: X10 = 0, then the loop of label 65. -/
theorem pe_chk (hB : ∀ m a, 2 ^ 72 ≤ stB m a) (he : entry m a) (A : Adm e m a) (j6916 : PE6916 stB e m a) :
    PE6860 stB e m a := by
  intro u evs r b stp count core hl pc pe hes hne htab x27 x11
  have scl := pe_scope_lt he pe.part
  have hc : count < 2 ^ 64 := by have := (pe_tab_fit htab).2; omega
  obtain ⟨u1, s1, c1, r1⟩ := step_movz (ret := ret e) core.ctx pc (by decide) i8108 rfl (by decide)
  have core1 := core.reg s1 c1 (good_pev1 A 8108) r1
  exact pe_chk_loop hB he A j6916 hes hne htab hc _ 0 rfl (by omega) u1 _ core1
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) r1.pc
    (pe.keep (fun j hj => r1.other _ (pe_free hj (by decide))) r1.mem) (by rw [r1.val]; rfl)
    (by rw [r1.other 27#5 (by decide)]; exact x27) (by rw [r1.other 11#5 (by decide)]; exact x11) rfl

end

end Ssz.ARM64.ssz_decode_value
