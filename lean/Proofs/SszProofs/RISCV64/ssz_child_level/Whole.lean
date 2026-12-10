import SszProofs.RISCV64.ssz_child_level.Call

/-! The whole run of `ssz_child_level` from an entry with public values `P`: one access
list and step count for every such entry, the footprint check of every access, and the
state at the return. -/

namespace Ssz.RISCV64.ssz_child_level

open Crypto.RISCV64
open Ssz.Contract.ChildLevel
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (Op localAt routineBase)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.VL (St)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites leaveAcc)
open Ssz.RISCV64.SailRun (Placed imageSpan)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

/-- The state at the return. -/
structure Ends (e : Env) (m : Bytes) (a : Args) (P : Pub) (t : CPU) : Prop where
  pc : t.pc = e.cpu.reg 1
  sp : t.reg 2 = e.cpu.reg 2
  saved : ∀ r ∈ Machine.calleeSaved, t.reg r = e.cpu.reg r
  a0 : t.reg 10 = 0
  child : HoldsLevel (fun p => t.mem.read8 p) a.child (childLevel (D m a) m (L m a) (idx m a)).1
  rest : ∀ p, ¬Within a.child levelSize p → t.mem.read8 p = mcOf e a P m p

/-- The accesses after the call are fetches and reads of the frame. -/
theorem finQ {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) :
    ∀ x ∈ finAcc base P.sp, Q e m a x := by
  have F := facts g.ent g.adm
  have V := pubv g
  have big := F.sp
  intro x hx
  simp only [finAcc, leaveAcc, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range'_1,
    List.not_mem_nil, or_false] at hx
  rcases hx with (rfl | rfl) | ⟨k, hk, hx⟩ | rfl | rfl
  · exact Footprint.ok_fetch _ _
  · exact Footprint.ok_fetch _ _
  · rcases hx with rfl | rfl
    · exact Footprint.ok_fetch _ _
    · apply Footprint.ok_read
      intro i hi hs
      have hi' : i < 8 := hi
      exact absurd (by
        unfold Machine.stack bound slot; rw [V.1]
        generalize e.cpu.reg 2 = sp at big
        bv_omega) hs
  · exact Footprint.ok_fetch _ _
  · exact Footprint.ok_fetch _ _

/-- The frame slots at the call hold the entry's saved registers. -/
theorem frame_slot {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) {k : Nat}
    (hk : k < 11) : (writes e.cpu.mem (Wmid a P e m)).read64 (slot P.sp k) = e.cpu.reg (savedReg k) := by
  have F := facts g.ent g.adm
  have V := pubv g
  have big := F.sp
  unfold Wmid
  rw [List.append_assoc, Ssz.RISCV64.Mem.writes_append, Ssz.RISCV64.Mem.writes_read64_outside, V.1,
    Ssz.RISCV64.FrameMacros.enter_read64 _ _ (by omega) hk]
  intro w hw i hi
  by_contra hc
  obtain ⟨j, hj, he⟩ := near (Nat.lt_of_not_le hc)
  rcases List.mem_append.mp hw with hw | hw
  · have hst : Machine.stack bound e (slot P.sp k + ofN i) := by
      unfold Machine.stack bound slot; rw [V.1]
      generalize e.cpu.reg 2 = sp at big
      bv_omega
    have lF := F.lF
    have hwb : Ssz.Contract.L0.walkBytes a.level (w.1 + ofN j) := by
      unfold walkW at hw
      split at hw
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        unfold Ssz.Contract.L0.walkBytes Within
        rcases hw with rfl | rfl
        · dsimp only; rw [show (0x40 : Addr) = ofN 64 from rfl, ofN_add, ofN_add, toNat_of (by omega)]; omega
        · dsimp only; rw [show (0x48 : Addr) = ofN 72 from rfl, ofN_add, ofN_add, toNat_of (by omega)]; omega
      · simp at hw
    rw [← he] at hwb
    exact (g.adm.stackApart _ hst).2.2 (Or.inr hwb)
  · simp only [slotW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rw [V.1] at hw he
    generalize e.cpu.reg 2 = sp at big hw he
    unfold slot at he
    rcases hw with rfl | rfl | rfl <;> bv_omega

theorem aligned_return (addr : Addr) (even : addr.toNat % 2 = 0) : addr &&& ~~~(1 : Addr) = addr := by
  have bit0 : addr &&& (1 : Addr) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change addr.toNat &&& (2^1-1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact even
  have ones : (1 : Addr) ||| ~~~(1 : Addr) = BitVec.allOnes 64 := by decide
  calc
    addr &&& ~~~(1 : Addr) = (addr &&& (1 : Addr)) ||| (addr &&& ~~~(1 : Addr)) := by
      rw [bit0]
      exact BitVec.zero_or.symm
    _ = addr &&& ((1 : Addr) ||| ~~~(1 : Addr)) := BitVec.and_or_distrib_left.symm
    _ = addr := by rw [ones, BitVec.and_allOnes]

/-- The callee's footprint check is the caller's: the callee writes `child`, and reads
the caller's readable bytes or the slot (a stack byte). -/
theorem calleeQ {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) (ng : ¬IsGap m a) {e' : Env}
    (he' : e'.base = base) {x : Access}
    (h : ssz_value_level.Q e' (mcOf e a P m) (calleeB a P) x) : Q e m a x := by
  obtain ⟨-, -, CR⟩ := callee_frame g ng
  intro p hp hs hi
  have hi' : ¬Machine.image e' p := by
    unfold Machine.image at hi ⊢; rw [he', ← g.base]; exact hi
  obtain ⟨hw, hr⟩ := h p hp (by unfold Machine.stack ssz_value_level.bound; omega) hi'
  refine ⟨fun h1 => Or.inl (hw h1), fun h1 => ?_⟩
  rcases hr h1 with h2 | h2
  · rcases CR p h2 with h3 | h3
    · exact Or.inl h3
    · exact absurd (slot_stack g h3) hs
  · exact Or.inr (Or.inl h2)

/-- The whole run. -/
theorem whole (base : Addr) (a : Args) (P : Pub) (hok : P.mode ≠ modePositions ∨ P.hit < P.len) :
    ∃ A n, n ≤ preSteps P + 1 + 320 + 15 ∧ ∀ e m, Good base e m a P →
      (∀ x ∈ A, Q e m a x) ∧ ∃ t, Done base e.cpu t A n ["ssz_value_level"] ∧ Ends e m a P t := by
  obtain ⟨A1, n1, hn1, H1⟩ := toCall base a P hok
  obtain ⟨Wc, -, ⟨Ac, nc, hnc, Hc⟩, -⟩ := ssz_value_level.res base (calleeB a P) P.vp
  refine ⟨A1 ++ (.fetch (base + ofN 0x310) 4 :: Ac) ++ finAcc base P.sp, n1 + (1 + nc) + 15, by omega,
    fun e m g => ?_⟩
  have hb := g.base
  have F := facts g.ent g.adm
  have V := pubv g
  have adm := g.adm
  have placed : Placed base e.cpu.mem := hb ▸ adm.placed
  obtain ⟨R1, Q1⟩ := H1 e m g
  have st0 : St Tr base e.cpu 0x220 [] (view0 a e.cpu) e.cpu :=
    ⟨by rw [adm.pc, hb]; rfl, rfl, Ssz.RISCV64.Bytes.Auth.refl _, fun _ _ => rfl, known0 F⟩
  obtain ⟨s, segA, stJ⟩ := R1 placed e.cpu st0
  have listed : localAt (s.pc - base).toNat = some jalOp := stJ.listed (by decide) Listed.at_f0
  have perms : (jalOp.accesses s).all (Access.permitted e.cpu.mem) = true := by
    show [Access.fetch s.pc 4].all _ = true
    rw [stJ.pc]
    simp [Ssz.RISCV64.Ops.fetch_ok placed (N := 0x310) (w := 4) (by have := span_ge; omega) (by decide)]
  have CF := callee_frame g (not_gap g hok)
  have eqC : MachineL.EqualAt Ssz.Contract.ValueLevel.spec .riscv64 ssz_value_level.stepBound
      (MachineL.machine Image.ssz_value_level ssz_value_level.args ssz_value_level.bound
        Ssz.Contract.ValueLevel.spec.readable Ssz.Contract.ValueLevel.spec.writable) (mcOf e a P m) (calleeB a P) :=
    (MachineL.equal_iff _ _ _ _).mp ssz_value_level.equal _ _ CF.1
  obtain ⟨e', out, trace, he'c, he'b, adm', hrun, segC, G, opc, osp, osaved, -⟩ :=
    LocalCallL.call eqC adm.view.ram 0 stJ.auth listed perms rfl (fun sail bd vw => callee_adm g (not_gap g hok) stJ sail bd vw)
  have gC : ssz_value_level.Good base e' (mcOf e a P m) (calleeB a P) P.vp :=
    ⟨he'b, CF.1, adm', vp_eq g (not_gap g hok), by rw [← vp_eq g (not_gap g hok)]; exact ssz_value_level.safe CF.1⟩
  obtain ⟨qc, outc, ⟨evs, rc, accc, lenc, callc⟩, -⟩ := Hc e' (mcOf e a P m) gC
  rw [he'c] at rc
  have hu := Ssz.RISCV64.runWith_unique hrun rc
  simp only [Prod.mk.injEq] at hu
  obtain ⟨rfl, rfl⟩ := hu
  have hjpc : (jalOp.step s).pc = base + ofN 0x90 := by rw [jal_pc, stJ.pc, BitVec.add_assoc, pcv]
  have segC' : Seg base e.cpu.mem s 0 out 0 (.fetch (base + ofN 0x310) 4 :: Ac) (1 + nc) ["ssz_value_level"] := by
    refine segC.cast ?_ (by rw [lenc]) ?_
    · show [Access.fetch s.pc 4] ++ trace.flatMap (·.1) = _
      rw [stJ.pc, accc]; rfl
    · rw [hjpc, callee_name]
      have : Machine.calls base trace = [] := callc
      rw [this]
  have hpc30 : out.pc = base + ofN 0x314 := by
    rw [opc, jal_reg, if_neg (by decide), if_pos rfl, stJ.pc, show (4#64 : Addr) = ofN 4 from rfl,
      Ssz.RISCV64.Ops.pc_add]
  have k2 : s.reg 2 = P.sp + -(ofN 128) := stJ.known 2 (P.sp + -(ofN 128)) rfl
  have hsp2 : out.reg 2 = P.sp + -(ofN 128) := by
    rw [osp, jal_reg' s (by decide) (by decide), k2]
  have big : 128 ≤ P.sp.toNat := by rw [V.1]; have := F.sp; omega
  have spA : P.sp.toNat % 16 = 0 := by rw [V.1]; exact F.spA
  have canR : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canRead (P.sp - BitVec.ofNat 64 j) 1 = true := by
    intro j h0 hj
    refine (adm.stackPerm _ ?_).1
    unfold Machine.stack bound; rw [← V.1]
    generalize P.sp = sp at big
    bv_omega
  obtain ⟨t, dT, tpc, t2, tk, t10, tx, tm⟩ := fin placed segC'.auth hpc30 P.sp hsp2 big spA canR
  refine ⟨?_, t, ((segA.trans segC').done dT).cast rfl rfl rfl, ?_⟩
  · intro x hx
    simp only [List.mem_append, List.mem_cons] at hx
    rcases hx with (hx | hx | hx) | hx
    · exact Q1 x hx
    · subst hx; exact Footprint.ok_fetch _ _
    · exact calleeQ g (not_gap g hok) he'b (qc x hx)
    · exact finQ g x hx
  · -- The memory after the call.
    have mcEq : ∀ p, ¬Within a.child levelSize p → out.mem.read8 p = mcOf e a P m p := by
      intro p hp
      exact G.unchanged p hp (by unfold Machine.stack ssz_value_level.bound; omega)
    have slotK : ∀ k, k < 11 → out.mem.read64 (slot P.sp k) = e.cpu.reg (savedReg k) := by
      intro k hk
      rw [← frame_slot g hk]
      apply Ssz.RISCV64.Bytes.read64_eq
      intro i hi
      rw [mcEq _ fun hw => (adm.stackApart _ (by
        unfold Machine.stack bound slot; rw [← V.1]
        generalize P.sp = sp at big
        bv_omega)).2.2 (Or.inl hw)]
      rfl
    refine ⟨?_, by rw [t2, V.1], ?_, t10, ?_, ?_⟩
    · rw [tpc, slotK 0 (by omega)]
      exact aligned_return _ adm.raEven
    · intro r hr
      simp only [Machine.calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
      have via : ∀ x, x ≠ 2 → x ≠ 10 → (∀ k, k < 11 → x ≠ savedReg k) → x ∈ Machine.calleeSaved → Tr x = false →
          x ≠ 0 → x ≠ 1 → t.reg x = e.cpu.reg x := by
        intro x h2 h10 hs hc htr h0 h1
        rw [tx x h2 h10 hs, osaved x hc, jal_reg' s h0 h1, stJ.frame x htr]
      rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact via 8 (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide)
      · rw [show (9 : Reg) = savedReg 1 from rfl, tk 1 (by omega), slotK 1 (by omega)]
      · rw [show (18 : Reg) = savedReg 2 from rfl, tk 2 (by omega), slotK 2 (by omega)]
      · rw [show (19 : Reg) = savedReg 3 from rfl, tk 3 (by omega), slotK 3 (by omega)]
      · rw [show (20 : Reg) = savedReg 4 from rfl, tk 4 (by omega), slotK 4 (by omega)]
      · rw [show (21 : Reg) = savedReg 5 from rfl, tk 5 (by omega), slotK 5 (by omega)]
      · rw [show (22 : Reg) = savedReg 6 from rfl, tk 6 (by omega), slotK 6 (by omega)]
      · rw [show (23 : Reg) = savedReg 7 from rfl, tk 7 (by omega), slotK 7 (by omega)]
      · rw [show (24 : Reg) = savedReg 8 from rfl, tk 8 (by omega), slotK 8 (by omega)]
      · rw [show (25 : Reg) = savedReg 9 from rfl, tk 9 (by omega), slotK 9 (by omega)]
      · rw [show (26 : Reg) = savedReg 10 from rfl, tk 10 (by omega), slotK 10 (by omega)]
      · exact via 27 (by decide) (by decide) (by decide) (by decide) rfl (by decide) (by decide)
    · have hr := G.result
      have hr2 : HoldsLevel (fun p => out.mem.read8 p) (calleeB a P).level
          (valueLevel (Ssz.Contract.ValueLevel.D (mcOf e a P m) (calleeB a P)) (mcOf e a P m)
            (Ssz.Contract.ValueLevel.nodeIndex (mcOf e a P m) (calleeB a P))
            (Ssz.Contract.ValueLevel.slotRef (mcOf e a P m) (calleeB a P))) := hr.2
      rw [CF.2.1] at hr2
      rw [tm]; exact hr2
    · intro p hp; rw [tm]; exact mcEq p hp

/-- The state at the gap return: only ENTER's stores changed memory. -/
structure EndsGap (e : Env) (t : CPU) : Prop where
  pc : t.pc = e.cpu.reg 1
  sp : t.reg 2 = e.cpu.reg 2
  saved : ∀ r ∈ Machine.calleeSaved, t.reg r = e.cpu.reg r
  a0 : t.reg 10 = 0x1b
  mem : t.mem = writes e.cpu.mem (enterWrites e.cpu)

/-- The accesses after the gap exit are fetches and reads of the frame. -/
theorem finGapQ {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) :
    ∀ x ∈ finGapAcc base P.sp, Q e m a x := by
  have F := facts g.ent g.adm
  have V := pubv g
  have big := F.sp
  intro x hx
  simp only [finGapAcc, leaveAcc, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range'_1,
    List.not_mem_nil, or_false] at hx
  rcases hx with rfl | ⟨k, hk, hx⟩ | hx | hx
  · exact Footprint.ok_fetch _ _
  · rcases hx with rfl | rfl
    · exact Footprint.ok_fetch _ _
    · apply Footprint.ok_read
      intro i hi hs
      have hi' : i < 8 := hi
      exact absurd (by
        unfold Machine.stack bound slot; rw [V.1]
        generalize e.cpu.reg 2 = sp at big
        bv_omega) hs
  · subst hx; exact Footprint.ok_fetch _ _
  · subst hx; exact Footprint.ok_fetch _ _

/-- The whole run when the position has no field: the code runs to the gap exit and returns
`SSZ_PATH_INTO_GAP`; nothing but ENTER's stack stores is written. -/
theorem wholeGap (base : Addr) (a : Args) (P : Pub) (hm : P.mode = modePositions) (hg : P.hit = P.len) :
    ∃ A n, n ≤ 18 + (13 + (6 * P.len + 1)) + 14 ∧ ∀ e m, Good base e m a P →
      (∀ x ∈ A, Q e m a x) ∧ ∃ t, Done base e.cpu t A n [] ∧ EndsGap e t := by
  obtain ⟨A1, n1, hn1, H1⟩ := toGap base a P hm hg
  refine ⟨A1 ++ finGapAcc base P.sp, n1 + 14, by omega, fun e m g => ?_⟩
  have hb := g.base
  have F := facts g.ent g.adm
  have V := pubv g
  have adm := g.adm
  have placed : Placed base e.cpu.mem := hb ▸ adm.placed
  obtain ⟨R1, Q1⟩ := H1 e m g
  have st0 : St Tr base e.cpu 0x220 [] (view0 a e.cpu) e.cpu :=
    ⟨by rw [adm.pc, hb]; rfl, rfl, Ssz.RISCV64.Bytes.Auth.refl _, fun _ _ => rfl, known0 F⟩
  obtain ⟨s, segA, stJ⟩ := R1 placed e.cpu st0
  have k2 : s.reg 2 = P.sp + -(ofN 128) := stJ.known 2 (P.sp + -(ofN 128)) rfl
  have big : 128 ≤ P.sp.toNat := by rw [V.1]; have := F.sp; omega
  have spA : P.sp.toNat % 16 = 0 := by rw [V.1]; exact F.spA
  have canR : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canRead (P.sp - BitVec.ofNat 64 j) 1 = true := by
    intro j h0 hj
    refine (adm.stackPerm _ ?_).1
    unfold Machine.stack bound; rw [← V.1]
    generalize P.sp = sp at big
    bv_omega
  have hmem : s.mem = writes e.cpu.mem (enterWrites e.cpu) := stJ.mem
  obtain ⟨t, dT, tpc, t2, tk, t10, tx, tm⟩ := finGap placed stJ.auth stJ.pc P.sp k2 big spA canR
  have slotK : ∀ k, k < 11 → s.mem.read64 (slot P.sp k) = e.cpu.reg (savedReg k) := by
    intro k hk
    rw [hmem, V.1]
    exact Ssz.RISCV64.FrameMacros.enter_read64 _ _ (by have := F.sp; omega) hk
  refine ⟨?_, t, ((segA.done dT).cast rfl rfl rfl), ?_, ?_, ?_, t10, ?_⟩
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact Q1 x hx
    · exact finGapQ g x hx
  · rw [tpc, slotK 0 (by omega)]
    exact aligned_return _ adm.raEven
  · rw [t2, V.1]
  · intro r hr
    simp only [Machine.calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    have via : ∀ x, x ≠ 2 → x ≠ 10 → (∀ k, k < 11 → x ≠ savedReg k) → Tr x = false → t.reg x = e.cpu.reg x := by
      intro x h2 h10 hs htr
      rw [tx x h2 h10 hs, stJ.frame x htr]
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact via 8 (by decide) (by decide) (by decide) rfl
    · rw [show (9 : Reg) = savedReg 1 from rfl, tk 1 (by omega), slotK 1 (by omega)]
    · rw [show (18 : Reg) = savedReg 2 from rfl, tk 2 (by omega), slotK 2 (by omega)]
    · rw [show (19 : Reg) = savedReg 3 from rfl, tk 3 (by omega), slotK 3 (by omega)]
    · rw [show (20 : Reg) = savedReg 4 from rfl, tk 4 (by omega), slotK 4 (by omega)]
    · rw [show (21 : Reg) = savedReg 5 from rfl, tk 5 (by omega), slotK 5 (by omega)]
    · rw [show (22 : Reg) = savedReg 6 from rfl, tk 6 (by omega), slotK 6 (by omega)]
    · rw [show (23 : Reg) = savedReg 7 from rfl, tk 7 (by omega), slotK 7 (by omega)]
    · rw [show (24 : Reg) = savedReg 8 from rfl, tk 8 (by omega), slotK 8 (by omega)]
    · rw [show (25 : Reg) = savedReg 9 from rfl, tk 9 (by omega), slotK 9 (by omega)]
    · rw [show (26 : Reg) = savedReg 10 from rfl, tk 10 (by omega), slotK 10 (by omega)]
    · exact via 27 (by decide) (by decide) (by decide) rfl
  · rw [tm, hmem]

end Ssz.RISCV64.ssz_child_level
