import SszProofs.ARM64.ssz_decode_value.PathE2

/-!
Group (e), label 60 for a `Vector` (3012 to 3060), and the tools of the offset table.

- `cc_iff'`, `cs_iff'`, `ne_tst`: the flag tests `lo`, `hs` and `tst`.
- `pe_u32`: a 32-bit load is the `u32At` of the same bytes; `pe_word`: a u32 of the
  encoding at any state of the body (read permission, value, guarantee).
- `pe_var_err`: a refusal of `varTable` is the walk's verdict.
- `pe_cur`, `pe_end`: the loads of `cursor.pos` and `ctx.end`.
- `pe_vec`: from 3012 for a `Vector` of variable size elements: `SCOPE_TOO_SMALL` (3024),
  `TRUNCATED` (3044), `FIRST_OFFSET` (3056), else `PE3152` with `count = length`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (subFlags RegOut FlagOut JumpOut flags_c flags_z)
open Ssz.Layout (u64At)
open Ssz.Reference (DState DecChild decStep decFinish decPart decElems nodeRec partRefWrite u32At)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt varTable)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem cc_iff' (a b : BitVec 64) : ConditionHolds .CC (subFlags a b) = decide (a.toNat < b.toNat) := by
  simp only [ConditionHolds, flags_c]
  by_cases h : b.toNat ≤ a.toNat
  · rw [decide_eq_true h, decide_eq_false (by omega)]; rfl
  · rw [decide_eq_false h, decide_eq_true (by omega)]; rfl

theorem cs_iff' (a b : BitVec 64) : ConditionHolds .CS (subFlags a b) = decide (b.toNat ≤ a.toNat) := by
  simp only [ConditionHolds, flags_c]

theorem ne_tst (v : BitVec 64) : ConditionHolds .NE (tstFlags v) = !(v == 0#64) := rfl

theorem pe_u32 (m : Bytes) (mem : Arm64.Memory) (x : Nat)
    (h : ∀ i, i < 4 → mem.read8 (BitVec.ofNat 64 x + BitVec.ofNat 64 i) = m (Ssz.Layout.addr (x + i))) :
    (mem.read32 (BitVec.ofNat 64 x)).zeroExtend 64 = BitVec.ofNat 64 (u32At m x) := by
  have b0 := h 0 (by decide); have b1 := h 1 (by decide); have b2 := h 2 (by decide); have b3 := h 3 (by decide)
  simp only [BitVec.ofNat_eq_ofNat, Nat.add_zero, BitVec.add_zero] at b0 b1 b2 b3
  have hu : u32At m x = (mem.read32 (BitVec.ofNat 64 x)).toNat := by
    unfold u32At Ssz.Layout.readLE Ssz.Layout.byteAt Arm64.Memory.read32
    simp only [append_value, BitVec.ofNat_eq_ofNat, BitVec.add_zero, b0, b1, b2, b3, UInt8.toNat, Nat.add_assoc]
    simp only [Ssz.Layout.readLE, Ssz.Layout.byteAt, UInt8.toNat, Ssz.Layout.addr, Nat.add_zero, Nat.add_assoc]
    generalize (m (BitVec.ofNat 64 x)).toNat = x0
    generalize (m (BitVec.ofNat 64 (x + 1))).toNat = x1
    generalize (m (BitVec.ofNat 64 (x + 2))).toNat = x2
    generalize (m (BitVec.ofNat 64 (x + 3))).toNat = x3
    ring
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, hu, Nat.mod_eq_of_lt (by have := (mem.read32 (BitVec.ofNat 64 x)).isLt; omega)]

theorem pe_addr4 {w : Bool} {a p : BitVec 64} (hp : p ∈ DataAccess.addresses ⟨w, a, 4⟩) : Within a 4 p := by
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  exact within_offset a i 4 hi (by omega)

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

theorem pe_e63 (he : entry m a) : endAddr m a ≤ 2 ^ 63 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he; exact h

/-- A u32 of the encoding, at any state of the body. -/
theorem pe_word (he : entry m a) (A : Adm e m a) {u : State} (c : Ctx e.base e.sha (T0 e) F18 (WS e m a) u)
    {x : Nat} (hx : pos m a ≤ x) (hx4 : x + 4 ≤ endAddr m a) (o : Nat) :
    u.mem.canRead (BitVec.ofNat 64 x) 4 = true ∧
      (u.mem.read32 (BitVec.ofNat 64 x)).zeroExtend 64 = BitVec.ofNat 64 (u32At m x) ∧
      Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
        [bev e.base o (T0 e).sp false (BitVec.ofNat 64 x) 4] := by
  have e63 := pe_e63 he
  have rv : ∀ i, i < 4 → RdV m a (BitVec.ofNat 64 (x + i)) := fun i hi => Or.inr (Or.inr (by
    unfold Ssz.Layout.Within; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show x + i < 2 ^ 64 by omega)]; omega))
  have byte : ∀ i, i < 4 → u.mem.read8 (BitVec.ofNat 64 (x + i)) = m (BitVec.ofNat 64 (x + i)) := fun i hi => by
    rw [c.same _ (rdv_not_w he A (rv i hi)), read8_T0' A (rdv_not_stack A (rv i hi))]
  refine ⟨?_, pe_u32 m u.mem x fun i hi => by rw [ofNat_add]; exact byte i hi, ?_⟩
  · have h := canRead_range u.mem (BitVec.ofNat 64 x) 4 0 4 (by omega) fun k hk => by
      rw [ofNat_add]
      apply (c.keep _).1
      rw [(enter_regs e.state 192).2.2.2.2.2]
      exact enter_canRead _ _ _ _ 1 (A.readPerm _ (rdv_readable (rv k hk)))
    simpa using h
  · apply good_of_own
    rw [sp_T0]
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    unfold OwnOk
    refine ⟨rfl, low0 A, fun acc h p hpa => ?_⟩
    simp only [bev, List.mem_singleton] at h
    subst h
    have hw := pe_addr4 hpa
    rw [within_nat_iff (by omega)] at hw
    refine Or.inr (Or.inr ⟨fun c => by simp at c, fun _ => Or.inl (rdv_readable ?_)⟩)
    exact Or.inr (Or.inr (by unfold Ssz.Layout.Within at hw ⊢; omega))

theorem pe_var_err {u : State} {r b : Nat} {stp : DState} (pe : PEAt m a u r b stp) (hes : (en m a).sszSize = 0)
    (hne : ¬((nd m a).kind ≠ Ssz.Layout.kindVector ∧ scope m a = 0)) {c : Nat}
    (h : varTable m (nd m a) (scope m a) (endAddr m a) (pos m a) = .error c) : wv m a = .error c := by
  rw [wv_eq, pe.walk]; unfold decElems; dsimp only
  rw [if_neg (show ¬((nodeRec (D m a) (nd m a).element).sszSize ≠ 0) from fun h => h hes), if_neg hne,
    Ssz.Proofs.Reference.CallSite.DecodeRel.varEntries_eq, pe_pos pe.part, h]
  rfl

/-- The load of `cursor.pos`. -/
theorem pe_cur (he : entry m a) (A : Adm e m a) {u : State} {evs : List Event} {o : Nat} {rd : BitVec 5}
    {r b : Nat} {stp : DState} (core : Core e m a u evs) (pe : PEAt m a u r b stp)
    (pc : u.pc = e.base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.ldr .W64 .X64 false (.gpr rd) (.Offset (.gpr 21#5) 0#64)))
    (hF : F18 rd.toNat = false) (h31 : rd ≠ 31#5) :
    ∃ v, Seg e.base e.sha (ret e) u v [aev e.base o (T0 e).sp false (BitVec.ofNat 64 a.cursor + 0#64)] ∧
      Ctx e.base e.sha (T0 e) F18 (WS e m a) v ∧ RegOut e.base o u v rd (BitVec.ofNat 64 (pos m a)) ∧
      Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
        [aev e.base o (T0 e).sp false (BitVec.ofNat 64 a.cursor + 0#64)] := by
  obtain ⟨v, s, c, r⟩ := step_ldr (ret := ret e) core.ctx pc ho code hF h31
    (by rw [core.x21]; exact cur_rd he A core.ctx)
  rw [core.x21] at s r
  refine ⟨v, s, c, ⟨r.pc, r.mem, ?_, r.other, r.pstate⟩, good_cur he A (c := 0) (by omega) o false⟩
  rw [r.val, cur_pos_val pe.cur, pe_pos pe.part]

/-- The load of `ctx.end`. -/
theorem pe_end (he : entry m a) (A : Adm e m a) {u : State} {evs : List Event} {o : Nat} {rd : BitVec 5}
    (core : Core e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.ldr .W64 .X64 false (.gpr rd) (.Offset (.gpr 19#5) 24#64)))
    (hF : F18 rd.toNat = false) (h31 : rd ≠ 31#5) :
    ∃ v, Seg e.base e.sha (ret e) u v [aev e.base o (T0 e).sp false (BitVec.ofNat 64 a.ctx + 24#64)] ∧
      Ctx e.base e.sha (T0 e) F18 (WS e m a) v ∧ RegOut e.base o u v rd (BitVec.ofNat 64 (endAddr m a)) ∧
      Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
        [aev e.base o (T0 e).sp false (BitVec.ofNat 64 a.ctx + 24#64)] := by
  have cf : a.ctx + 64 ≤ 2 ^ 64 := he.1.2.2.1
  have rc : ∀ q, Ssz.Layout.Within (a.ctx + 24) 8 q → RdV m a q := fun q hq =>
    Or.inl (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hq ⊢; omega)))
  have okE := rdok he A (x := a.ctx + 24) (by omega) rc
  have vE := rd_val0 A (x := a.ctx + 24) (by omega) rc
  have gE := good_rd A (x := a.ctx + 24) (by omega) rc o
  rw [← ofNat_add] at okE vE gE
  obtain ⟨v, s, c, r⟩ := step_ld (ret := ret e) core.ctx pc ho code hF h31 core.x19 okE
  exact ⟨v, s, c, ⟨r.pc, r.mem, by rw [r.val, vE]; rfl, r.other, r.pstate⟩, gE⟩

theorem pe_shl2 {x : Nat} (h : 4 * x < 2 ^ 64) : BitVec.ofNat 64 x <<< 2 = BitVec.ofNat 64 (4 * x) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : x < 2 ^ 64 := by omega
  have h2 : x * 2 ^ 2 = 4 * x := by omega
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_eq_of_lt h1, h2]

theorem pe_vlen (he : entry m a) (hk7 : (nd m a).kind = Ssz.Layout.kindVector) :
    (nd m a).length < 2 ^ 62 ∧ (nd m a).length ≠ 0 := by
  have hi := (node_of he).1
  have hn := Ssz.Proofs.Reference.DecodeEntry2.node_of_lt hi
  obtain ⟨_, _, hE, _⟩ := Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry m a he []
  refine ⟨?_, hE _ hi _ hn hk7⟩
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, nb, _⟩ := he
  exact ((nodeBounds_iff m a).mp nb).2.1 _ _ hn hk7

theorem pe_vec (hB : ∀ m a, 2 ^ 72 ≤ stB m a) (he : entry m a) (A : Adm e m a) (j3152 : PE3152 stB e m a)
    {u : State} {evs : List Event} {r b : Nat} {stp : DState} (core : Core e m a u evs) (hl : evs.length ≤ 100)
    (pc : u.pc = e.base + BitVec.ofNat 64 3012) (pe : PEAt m a u r b stp) (hes : (en m a).sszSize = 0)
    (hk7 : (nd m a).kind = Ssz.Layout.kindVector) : Done e m a stB := by
  have hB := hB m a
  have hne : ¬((nd m a).kind ≠ Ssz.Layout.kindVector ∧ scope m a = 0) := fun h => h.1 hk7
  have scl := pe_scope_lt he pe.part
  obtain ⟨lnl, ln0⟩ := pe_vlen he hk7
  have e63 := pe_e63 he
  have ppe : pos m a ≤ endAddr m a := he.2.2.2.2.2.2.1
  -- 3012: X27 = length
  obtain ⟨ok1, val1, g1⟩ := node_word he A (c := 8) (by omega) 3012
  obtain ⟨u1, s1, c1, r1⟩ := step_ld (ret := ret e) core.ctx pc (by decide) i3012 rfl (by decide) core.x20 ok1
  have core1 := core.reg s1 c1 g1 r1
  have v27 : u1.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (nd m a).length := by
    rw [r1.val, val1, nd, (node_of he).2.2]; rfl
  have pe1 := pe.keep (fun j hj => r1.other _ (pe_free hj (by decide))) r1.mem
  -- 3016: X10 = 4 length
  obtain ⟨u2, s2, c2, r2⟩ := step_lslb (ret := ret e) (k := 2) c1 r1.pc (by decide) i3016 (by decide) (by decide)
    rfl (by decide)
  have core2 := core1.reg s2 c2 (good_pev1 A 3016) r2
  have v10 : u2.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (4 * (nd m a).length) := by
    rw [r2.val, v27]; exact pe_shl2 (by omega)
  have pe2 := pe1.keep (fun j hj => r2.other _ (pe_free hj (by decide))) r2.mem
  -- 3020, 3024: SCOPE_TOO_SMALL
  obtain ⟨u3, s3, c3, f3⟩ := step_cmp (ret := ret e) c2 r2.pc (by decide) i3020
  have core3 := core2.flag s3 c3 (good_pev1 A 3020) f3
  have pe3 := pe2.keep (fun j _ => f3.regs j) f3.mem
  have cc3 : ConditionHolds .CC u3.pstate = decide (scope m a < 4 * (nd m a).length) := by
    have s64 : scope m a < 2 ^ 64 := by omega
    have l64 : 4 * (nd m a).length < 2 ^ 64 := by omega
    rw [f3.pstate, cc_iff', pe2.regs.x25, v10, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt s64,
      Nat.mod_eq_of_lt l64]
  by_cases hsm : scope m a < 4 * (nd m a).length
  · obtain ⟨u4, s4, c4, j4⟩ := step_bcond_taken (ret := ret e) (d := 3460) c3 f3.pc (by decide) i3024
      (by decide) (by rw [cc3]; simp [hsm])
    have core4 := core3.jump s4 c4 (good_pev1 A 3024) j4
    exact done_err A core4 j4.pc (c := 3) (by simp [refusals]) (pe_var_err pe hes hne
      (by unfold varTable; dsimp only; rw [if_pos hk7, if_pos hsm]; try rfl))
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  obtain ⟨u4, s4, c4, j4⟩ := step_bcond_next (ret := ret e) c3 f3.pc (by decide) i3024 (by rw [cc3]; simp [hsm])
  have core4 := core3.jump s4 c4 (good_pev1 A 3024) j4
  have pe4 := pe3.keep (fun j _ => j4.regs j) j4.mem
  -- 3028: X11 = pos
  obtain ⟨u5, s5, c5, r5, g5⟩ := pe_cur he A core4 pe4 j4.pc (by decide) i3028 rfl (by decide)
  have core5 := core4.reg s5 c5 g5 r5
  have pe5 := pe4.keep (fun j hj => r5.other _ (pe_free hj (by decide))) r5.mem
  -- 3032: X12 = pos + 4 length
  obtain ⟨u6, s6, c6, r6⟩ := step_addr (ret := ret e) c5 r5.pc (by decide) i3032 rfl (by decide)
  have core6 := core5.reg s6 c6 (good_pev1 A 3032) r6
  have nw : pos m a + 4 * (nd m a).length < 2 ^ 64 := by omega
  have v12 : u6.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (pos m a + 4 * (nd m a).length) := by
    rw [r6.val, r5.val, r5.other 10#5 (by decide), j4.regs, f3.regs, v10, ofNat_add]
  have pe6 := pe5.keep (fun j hj => r6.other _ (pe_free hj (by decide))) r6.mem
  -- 3036: X13 = end
  obtain ⟨u7, s7, c7, r7, g7⟩ := pe_end he A core6 r6.pc (by decide) i3036 rfl (by decide)
  have core7 := core6.reg s7 c7 g7 r7
  have pe7 := pe6.keep (fun j hj => r7.other _ (pe_free hj (by decide))) r7.mem
  -- 3040, 3044: TRUNCATED
  obtain ⟨u8, s8, c8, f8⟩ := step_cmp (ret := ret e) c7 r7.pc (by decide) i3040
  have core8 := core7.flag s8 c8 (good_pev1 A 3040) f8
  have pe8 := pe7.keep (fun j _ => f8.regs j) f8.mem
  have hi8 : ConditionHolds .HI u8.pstate = decide (endAddr m a < pos m a + 4 * (nd m a).length) := by
    have e64 : endAddr m a < 2 ^ 64 := by omega
    rw [f8.pstate, hi_iff', r7.other 12#5 (by decide), v12, r7.val, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt nw, Nat.mod_eq_of_lt e64]
  by_cases htr : endAddr m a < pos m a + 4 * (nd m a).length
  · obtain ⟨u9, s9, c9, j9⟩ := step_bcond_taken (ret := ret e) (d := 3396) c8 f8.pc (by decide) i3044
      (by decide) (by rw [hi8]; simp [htr])
    have core9 := core8.jump s9 c9 (good_pev1 A 3044) j9
    exact done_err A core9 j9.pc (c := 5) (by simp [refusals]) (pe_var_err pe hes hne
      (by unfold varTable; dsimp only; rw [if_pos hk7, if_neg hsm, if_pos htr]; try rfl))
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  obtain ⟨u9, s9, c9, j9⟩ := step_bcond_next (ret := ret e) c8 f8.pc (by decide) i3044 (by rw [hi8]; simp [htr])
  have core9 := core8.jump s9 c9 (good_pev1 A 3044) j9
  have pe9 := pe8.keep (fun j _ => j9.regs j) j9.mem
  -- 3048: X14 = the first offset
  have x11 : u9.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a) := by
    rw [j9.regs, f8.regs, r7.other 11#5 (by decide), r6.other 11#5 (by decide), r5.val]
  obtain ⟨rd10, vw10, g10⟩ := pe_word he A c9 (x := pos m a) (le_refl _) (by omega) 3048
  obtain ⟨u10, s10, c10, r10⟩ := step_ldrw_off (ret := ret e) c9 j9.pc (by decide) i3048 rfl (by decide)
    (by rw [x11, BitVec.add_zero]; exact rd10)
  rw [x11, BitVec.add_zero] at s10 r10
  have core10 := core9.reg s10 c10 g10 r10
  have pe10 := pe9.keep (fun j hj => r10.other _ (pe_free hj (by decide))) r10.mem
  have v14 : u10.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (u32At m (pos m a)) := by
    rw [r10.val]; exact vw10
  have ul := Ssz.Proofs.Reference.DecodeEntry2.u32_lt m (pos m a)
  -- 3052, 3056: FIRST_OFFSET
  obtain ⟨u11, s11, c11, f11⟩ := step_cmp (ret := ret e) c10 r10.pc (by decide) i3052
  have core11 := core10.flag s11 c11 (good_pev1 A 3052) f11
  have pe11 := pe10.keep (fun j _ => f11.regs j) f11.mem
  have x10' : u10.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (4 * (nd m a).length) := by
    rw [r10.other 10#5 (by decide), j9.regs, f8.regs, r7.other 10#5 (by decide), r6.other 10#5 (by decide),
      r5.other 10#5 (by decide), j4.regs, f3.regs, v10]
  have ne11 : ConditionHolds .NE u11.pstate = !decide (u32At m (pos m a) = 4 * (nd m a).length) := by
    rw [f11.pstate, ne_iff', v14, x10']
    congr 1
    exact decide_eq_decide.mpr (ofNat_eq_iff (by omega) (by omega))
  by_cases hfo : u32At m (pos m a) ≠ 4 * (nd m a).length
  · obtain ⟨u12, s12, c12, j12⟩ := step_bcond_taken (ret := ret e) (d := 3468) c11 f11.pc (by decide) i3056
      (by decide) (by rw [ne11]; simp [hfo])
    have core12 := core11.jump s12 c12 (good_pev1 A 3056) j12
    exact done_err A core12 j12.pc (c := 7) (by simp [refusals]) (pe_var_err pe hes hne
      (by unfold varTable; dsimp only; rw [if_pos hk7, if_neg hsm, if_neg htr, if_pos hfo]; try rfl))
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  obtain ⟨u12, s12, c12, j12⟩ := step_bcond_next (ret := ret e) c11 f11.pc (by decide) i3056
    (by rw [ne11]; simp only [Classical.not_not] at hfo; simp [hfo])
  have core12 := core11.jump s12 c12 (good_pev1 A 3056) j12
  have pe12 := pe11.keep (fun j _ => j12.regs j) j12.mem
  -- 3060: to label 64
  obtain ⟨u13, s13, c13, j13⟩ := step_b (ret := ret e) (d := 3152) c12 j12.pc (by decide) i3060 (by decide)
  have core13 := core12.jump s13 c13 (good_pev1 A 3060) j13
  exact j3152 u13 _ r b stp (nd m a).length core13
    (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j13.pc
    (pe12.keep (fun j _ => j13.regs j) j13.mem) hes hne
    (by unfold varTable; dsimp only; rw [if_pos hk7, if_neg hsm, if_neg htr, if_neg hfo])
    (by rw [j13.regs, j12.regs, f11.regs, r10.other 27#5 (by decide), j9.regs, f8.regs, r7.other 27#5 (by decide),
      r6.other 27#5 (by decide), r5.other 27#5 (by decide), j4.regs, f3.regs, r2.other 27#5 (by decide), v27])
    (by rw [j13.regs, j12.regs, f11.regs, r10.other 11#5 (by decide), x11])

end

end Ssz.ARM64.ssz_decode_value
