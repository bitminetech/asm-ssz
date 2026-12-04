import SszProofs.ARM64.ssz_decode_value.PathD2

/-! Group (d): `d_after` (1924 to 1952), `d_cont` (1880 to 1924), `path_d_of`. -/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.ARM64.ssz_verify_merkle_proof (subFlags)
open Ssz.Layout (u64At ctxWrite u64Bytes byteAt SlotRef)
open Ssz.Reference (DState decStep decFinish decPart partRefWrite DecChild)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

/-- After the self call (1924 to 1952): a refusal to 280, else the `PartRef` and `J288`. -/
theorem d_after (bl : BaseLe) (he : entry m a) (A : Adm e m a) (j288 : J288 stB e m a)
    (hpl : (slotRef m a).form = Ssz.Layout.formPlace) (hs0 : (nd m a).sszSize = 0)
    (hk : (nd m a).kind = Ssz.Layout.kindContainer)
    {g : State} {evs : List Event} (core : Core e m a g evs) (hl : evs.length + 48 ≤ stB m a)
    (pc : g.pc = e.base + BitVec.ofNat 64 1924)
    (x22 : g.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (slotRef m a).p)
    (x23 : g.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (slotRef m a).b)
    (x26 : g.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (next m a))
    (res : match kid m a (nodeIndex m a) ⟨next m a, next m a, Ssz.Layout.formNested⟩ (scope m a) (st0 m a) with
      | .error c => (g.readReg64 (x 0)).toNat = c ∧ c ≠ 0
      | .ok st'' => g.readReg64 (x 0) = 0#64 ∧ CurAt m a g st'' ∧ StoresIn m a st'') : Done e m a stB := by
  have hstep := d_step he hpl hs0 hk
  revert res hstep
  cases hk' : kid m a (nodeIndex m a) ⟨next m a, next m a, Ssz.Layout.formNested⟩ (scope m a) (st0 m a) with
  | error c =>
    intro res hstep
    obtain ⟨h0, hc⟩ := res
    obtain ⟨u1, q1, c1, j1⟩ := step_cbnz_taken (ret := ret e) (d := 3504) core.ctx pc (by decide) i1924 (by decide)
      (by rw [d_rr]; intro hz; apply hc; rw [← h0]; show (g.readReg64 (.gpr 0#5)).toNat = 0; rw [hz]; rfl)
    have core1 := core.ext q1 c1 (good_pev1 A 1924) (fun j _ => j1.regs j) (fun p _ => by rw [j1.mem])
    exact done_here (c := c) core1 j1.pc (by rw [x, j1.regs]; exact h0) (by rw [wv_eq, hstep]; rfl)
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  | ok st1 =>
    intro res hstep
    obtain ⟨h0, cur, si⟩ := res
    obtain ⟨u1, q1, c1, j1⟩ := step_cbnz_next (ret := ret e) core.ctx pc (by decide) i1924 (by rw [d_rr]; exact h0)
    have core1 := core.ext q1 c1 (good_pev1 A 1924) (fun j _ => j1.regs j) (fun p _ => by rw [j1.mem])
    obtain ⟨u2, q2, c2, r2⟩ := step_movz (ret := ret e) c1 j1.pc (by decide) i1928 (by decide) (by decide)
    have core2 := core1.ext q2 c2 (good_pev1 A 1928)
      (fun j hj => r2.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r2.mem])
    obtain ⟨ok, v, h01, gw⟩ := ctx_word he A 1932
    obtain ⟨u3, q3, c3, r3⟩ := step_ld (ret := ret e) c2 r2.pc (by decide) i1932 (by decide) (by decide)
      core2.x19 ok
    have core3 := core2.ext q3 c3 gw (fun j hj => r3.other j (by rcases hj with rfl | rfl | rfl <;> decide))
      (fun p _ => by rw [r3.mem])
    have x16 : u3.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (ctxWrite m a.ctx) := by rw [r3.val, v]
    have kk : ∀ j : BitVec 5, j ≠ 16#5 → j ≠ 27#5 → u3.readReg64 (.gpr j) = g.readReg64 (.gpr j) := by
      intro j h16 h27
      rw [r3.other _ h16, r2.other _ h27, j1.regs]
    have m3 : u3.mem = g.mem := by rw [r3.mem, r2.mem, j1.mem]
    have y27 : u3.readReg64 (.gpr 27#5) = BitVec.ofNat 64 1 := by rw [r3.other _ (by decide), r2.val]; rfl
    by_cases hw : writes m a = true
    · have hw1 : ctxWrite m a.ctx = 1 := (g_wr_iff he).mp hw
      obtain ⟨u4, q4, c4, j4⟩ := step_cbz_next (ret := ret e) c3 r3.pc (by decide) i1936 (by rw [x16, hw1]; decide)
      have core4 := core3.ext q4 c4 (good_pev1 A 1936) (fun j _ => j4.regs j) (fun p _ => by rw [j4.mem])
      exact d_write bl he A hw hpl hs0 j288 core4
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j4.pc
        (by rw [j4.regs, kk _ (by decide) (by decide), x22]) (by rw [j4.regs, kk _ (by decide) (by decide), x23])
        (by rw [j4.regs, kk _ (by decide) (by decide), x26]) (by rw [j4.regs, y27]) hstep
        (g_cur cur (by rw [j4.mem, m3])) si
    · have hw0 : ctxWrite m a.ctx = 0 := by
        rcases h01 with h | h
        · exact h
        · exact absurd ((g_wr_iff he).mpr h) hw
      obtain ⟨u4, q4, c4, j4⟩ := step_cbz_taken (ret := ret e) (d := 1952) c3 r3.pc (by decide) i1936 (by decide)
        (by rw [x16, hw0])
      have core4 := core3.ext q4 c4 (good_pev1 A 1936) (fun j _ => j4.regs j) (fun p _ => by rw [j4.mem])
      obtain ⟨u5, q5, c5, j5⟩ := step_b (ret := ret e) (d := 3344) c4 j4.pc (by decide) i1952 (by decide)
      have core5 := core4.ext q5 c5 (good_pev1 A 1952) (fun j _ => j5.regs j) (fun p _ => by rw [j5.mem])
      have m5 : u5.mem = g.mem := by rw [j5.mem, j4.mem, m3]
      refine j288 u5 _ _ core5 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
        j5.pc hstep ⟨?_, ?_, fun h => absurd h hw⟩
      · rw [m5]; exact cur.pos
      · rw [m5]; exact cur.next

/-- The DE_CHILD words of label 30. -/
theorem dc1884 : DeCode 1884 26#5 26#5 1#16 25#5 20#5 :=
  ⟨i1884, i1888, i1892, i1896, i1900, i1904, i1908, i1912, i1916⟩

/-- A variable-size container in place (1880 to 1952). -/
theorem d_cont (en : ErrNZ) (cs : CallStores) (bl : BaseLe) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a)
    (j288 : J288 stB e m a) (hpl : (slotRef m a).form = Ssz.Layout.formPlace) (hs0 : (nd m a).sszSize = 0)
    (hk : (nd m a).kind = Ssz.Layout.kindContainer)
    {u : State} {evs : List Event} (core : Core e m a u evs) (hl : evs.length ≤ 70)
    (pc : u.pc = e.base + BitVec.ofNat 64 1880) (pr : PartRegs m a u (slotRef m a).p (slotRef m a).b)
    (cur : CurAt m a u (st0 m a)) : Done e m a stB := by
  have hn64 := Ssz.Proofs.Reference.DecodeEntry3.next_lt m a
  have hcf : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  -- 1880: x26 = cursor.next
  have crd : ∀ k, k < 16 → u.mem.canRead (BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 k) 1 = true := fun k hk => by
    have := (core.ctx.keep _).1 (cur_rd_T0 he A hk); rwa [BitVec.add_zero] at this
  obtain ⟨u1, q1, c1, r1⟩ := step_ldr (ret := ret e) core.ctx pc (by decide) i1880 (by decide) (by decide)
    (by rw [core.x21]; exact canRead_range _ _ 16 8 8 (by omega) crd)
  have nx : u.mem.read64 (BitVec.ofNat 64 a.cursor + 0x8#64) = BitVec.ofNat 64 (next m a) := by
    have h := cur.next
    rw [u64At_read64 _ u.mem (fun _ => rfl)] at h
    rw [show BitVec.ofNat 64 a.cursor + 0x8#64 = BitVec.ofNat 64 (a.cursor + 8) from (ofNat_add _ _)]
    apply BitVec.eq_of_toNat_eq
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]; rfl
  have x26 : u1.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (next m a) := by rw [r1.val, core.x21, nx]
  rw [core.x21] at q1
  have core1 := core.ext q1 c1 (good_cur he A (c := 8) (by omega) 1880 false)
    (fun j hj => r1.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r1.mem])
  have k1 : ∀ j : BitVec 5, j ≠ 26#5 → u1.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => r1.other j hj
  -- 1884 to 1924: DE_CHILD and the call
  have hsc : scope m a < 2 ^ 64 := u64_lt m _
  have hpos : pos m a < 2 ^ 64 := u64_lt m _
  obtain ⟨g, evs', core2, pc2, len2, kept2, _, res2⟩ :=
    de_call (j := nodeIndex m a) (t := ⟨next m a, next m a, Ssz.Layout.formNested⟩) (sc := scope m a)
      (st' := st0 m a) en cs he A ih core1 dc1884 r1.pc (by decide) (by decide) i1920 (by decide)
      (by decide) (by decide) (by decide) x26 x26 (by show (1#16 : BitVec 16).zeroExtend 64 = BitVec.ofNat 64 Ssz.Layout.formNested; decide)
      (by rw [k1 _ (by decide)]; exact pr.x25)
      (by rw [k1 _ (by decide), core.x20, (node_of he).2.1])
      hn64 hn64 (show Ssz.Layout.formNested < 2 ^ 64 by decide) hsc (g_cur cur r1.mem) (storesIn_nil m a _ _) hpos hn64
      (DecCall.contPart hpl hs0 hk)
  have hX : 1 ≤ 2 ^ (72 * rank m a) := Nat.one_le_two_pow
  have hst := stB_ge m a
  exact d_after bl he A j288 hpl hs0 hk core2
    (by simp only [List.length_append, List.length_cons, List.length_nil] at hl ⊢; omega) pc2
    (by rw [kept2 _ (by decide) (by decide), k1 _ (by decide)]; exact pr.x22)
    (by rw [kept2 _ (by decide) (by decide), k1 _ (by decide)]; exact pr.x23)
    (by rw [kept2 _ (by decide) (by decide), x26]) res2

end

/-- `J30` with the bound the dispatch gives (at most 32 events; Paths.lean change request:
`J30` as stated has 64, and label 30 adds 2 events before `J31`, which also takes 64). -/
def J30n (stB : Bytes → Args → Nat) (e : Env) (m : Bytes) (a : Args) : Prop :=
  ∀ u evs r b stp, Core e m a u evs → evs.length ≤ 32 → u.pc = e.base + BitVec.ofNat 64 1872 →
    PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp →
    PartRegs m a u r b → CurAt m a u stp → Done e m a stB

/-- `PathD` with `J30n` (the proposed statement). -/
def PathDn (stB : Bytes → Args → Nat) : Prop :=
  ∀ e m a, entry m a → bmachine.admissible e m a → IHyp stB m a → J31 stB e m a → J288 stB e m a →
    J30n stB e m a

/-- Group (d): `PathDn stB` from the reference facts `ErrNZ`, `CallStores` and finding D1 (`BaseLe`). -/
theorem path_d_of (en : ErrNZ) (cs : CallStores) (bl : BaseLe) : PathDn stB := by
  intro e m a he adm ih j31 j288 u evs r b stp core hl pc hP pr cur
  have A : Adm e m a := adm
  have klt : (nd m a).kind < 2 ^ 64 := by rw [nd, (node_of he).2.2]; exact u64_lt m _
  obtain ⟨u1, q1, c1, f1⟩ := step_cmpi (ret := ret e) core.ctx pc (by decide) i1872
  have core1 := core.ext q1 c1 (good_pev1 A 1872) (fun j _ => f1.regs j) (fun p _ => by rw [f1.mem])
  by_cases hk : (nd m a).kind = Ssz.Layout.kindContainer
  · obtain ⟨u2, q2, c2, j2⟩ := step_bcond_next (ret := ret e) c1 f1.pc (by decide) i1876
      (by rw [f1.pstate, ne_iff', pr.x24, hk]; decide)
    have core2 := core1.ext q2 c2 (good_pev1 A 1876) (fun j _ => j2.regs j) (fun p _ => by rw [j2.mem])
    have kk : ∀ j, u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j => by rw [j2.regs, f1.regs]
    rcases hP with ⟨_, hk', _⟩ | ⟨hpl, hs0, rfl, rfl, rfl⟩
    · exact absurd hk hk'
    · exact d_cont en cs bl he A ih j288 hpl hs0 hk core2
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j2.pc
        ⟨by rw [kk]; exact pr.x22, by rw [kk]; exact pr.x23, by rw [kk]; exact pr.x24, by rw [kk]; exact pr.x25⟩
        (g_cur cur (by rw [j2.mem, f1.mem]))
  · obtain ⟨u2, q2, c2, j2⟩ := step_bcond_taken (ret := ret e) (d := 1956) c1 f1.pc (by decide) i1876 (by decide)
      (by rw [f1.pstate, ne_iff', pr.x24]
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]
          intro h
          exact hk ((ofNat_eq_iff klt (by decide)).mp h))
    have core2 := core1.ext q2 c2 (good_pev1 A 1876) (fun j _ => j2.regs j) (fun p _ => by rw [j2.mem])
    have kk : ∀ j, u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j => by rw [j2.regs, f1.regs]
    exact j31 u2 _ r b stp core2 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      j2.pc hP hk ⟨by rw [kk]; exact pr.x22, by rw [kk]; exact pr.x23, by rw [kk]; exact pr.x24,
        by rw [kk]; exact pr.x25⟩ (g_cur cur (by rw [j2.mem, f1.mem]))

end Ssz.ARM64.ssz_decode_value
