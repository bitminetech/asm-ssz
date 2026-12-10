import SszProofs.X86_64.ssz_build_proof.SpineBlocks

/-! **The head of a spine turn** (label 60, offsets 967 to 1040). `SpIn`: the state at 967 with the first leaf
`lo` of the spine level at `SP + 128` and its depth `d` at `SP + 88`; `lw` is the word in the frame: `lo`, or
`2 ^ 64 - 1` after a right turn at depth 64 (then the reference's `lo` is past the count). `spine_head`: no bits
left ends the pass (895); `count ≤ lw` is `SSZ_PATH_PAST_SPINE` (1286); else the turn takes its bit, and `Sp`
holds at 1142 (bit 1) or 1042 (bit 0). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved rip_add plain_of)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)

/-- The first leaf of the spine level, in the frame and in the reference. -/
def SpRel (count lw lo d : Nat) : Prop :=
  (lw = lo ∧ ∃ k, k ≤ 32 ∧ d = 2 * k ∧ lo = spineLo k) ∨ (lw = 2 ^ 64 - 1 ∧ count ≤ lo)

/-- The state at label 60 (967). -/
structure SpIn (e : Env) (m : Bytes) (a : Args) (P lv w i : Nat) (s : SlotRef) (used : Nat)
    (acc : List ByteArray) (lw lo d : Nat) (u : Cpu) : Prop where
  cr : Cr e m a P lv w i s used acc u
  rip : u.rip = pcAt e.link 967
  loW : u.mem.readSize .q (SP e + BitVec.ofNat 64 128) = nv lw
  dW : u.mem.readSize .q (SP e + BitVec.ofNat 64 88) = nv d
  hd : (refL m a i s).depth = depthSpine
  lf : lw < 2 ^ 64
  df : d < 2 ^ 64
  rel : SpRel (refL m a i s).count lw lo d

/-- The state of a spine turn after its head (offsets 1038 to 1142): `r14 = used + 1`, `rcx = d`,
`rdx = 2 ^ d` (`1` for `d = 64`), `r8` the node address of turn `used`. -/
structure Sp (e : Env) (m : Bytes) (a : Args) (P lv w i : Nat) (s : SlotRef) (used : Nat)
    (acc : List ByteArray) (lw lo d : Nat) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rsp : u.regs.get .rsp = SP e
  rbx : u.regs.get .rbx = nv (a.scratch + 96)
  rbp : u.regs.get .rbp = nv (dOf m a)
  r15 : u.regs.get .r15 = nv (index m a)
  r12 : u.regs.get .r12 = nv lv
  r13 : u.regs.get .r13 = nv w
  r14 : u.regs.get .r14 = nv (used + 1)
  rcx : u.regs.get .rcx = nv d
  rdx : u.regs.get .rdx = 1#64 <<< (d % 64)
  r8 : u.regs.get .r8 = nv (nodeAt m a used)
  inv : Inv e m a u.mem
  pass : u.mem.readSize .q (SP e + 0x38) = nv P
  head : P = 1 → u.mem.readSize .q (nv (a.branch + 8)) = nv 24 ∧
    u.mem.readSize .q (nv (a.branch + 16)) = nv (dOf m a)
  st : LevelState m (fun p => u.mem.read p) a lv w i s
  usedLt : used < dOf m a
  len : P = 1 → acc.length = used
  nodes : P = 1 → Written m a u.mem acc
  loW : u.mem.readSize .q (SP e + BitVec.ofNat 64 128) = nv lw
  dW : u.mem.readSize .q (SP e + BitVec.ofNat 64 88) = nv d
  hd : (refL m a i s).depth = depthSpine
  lf : lw < 2 ^ 64
  df' : d < 2 ^ 64
  rel : SpRel (refL m a i s).count lw lo d

theorem Sp.same {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {lw lo d : Nat} {u v : Cpu}
    (c : Sp e m a P lv w i s used acc lw lo d u) (l : v.ms = none) (df : v.flags.df = false) (rg : v.regs = u.regs)
    (mm : v.mem = u.mem) : Sp e m a P lv w i s used acc lw lo d v :=
  ⟨l, df, by rw [rg]; exact c.rsp, by rw [rg]; exact c.rbx, by rw [rg]; exact c.rbp, by rw [rg]; exact c.r15,
    by rw [rg]; exact c.r12, by rw [rg]; exact c.r13, by rw [rg]; exact c.r14, by rw [rg]; exact c.rcx,
    by rw [rg]; exact c.rdx, by rw [rg]; exact c.r8, by rw [mm]; exact c.inv, by rw [mm]; exact c.pass,
    by rw [mm]; exact c.head, by rw [mm]; exact c.st, c.usedLt, c.len, by rw [mm]; exact c.nodes,
    by rw [mm]; exact c.loW, by rw [mm]; exact c.dW, c.hd, c.lf, c.df', c.rel⟩

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- `mov 0x80(%rsp), %rax` (8 bytes). -/
theorem ld8_piece {j : Nat} (l : listed bp j [⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 0x80}), 8⟩] = true)
    {u : Cpu} (hu : At e j u)
    (safe : ∀ k < 8, stack e (u.regs.get .rsp + 0x80 + BitVec.ofNat 64 k) ∨ code e.link (u.regs.get .rsp + 0x80 + BitVec.ofNat 64 k) ∨
      Allowed e m a false (u.regs.get .rsp + 0x80 + BitVec.ofNat 64 k)) :
    ∃ tr g, BPiece e m a u g tr 1 ∧ g.ms = none ∧ g.rip = pcAt e.link (j + 8) ∧ g.mem = u.mem ∧
      g.flags = u.flags ∧ g.regs = u.regs.set .rax (u.mem.readSize .q (u.regs.get .rsp + 0x80)) := by
  have p := one_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member j _ l u hu.rip hu.live hu.text
    rfl rfl (by
      rw [accessOf_load]
      intro acc hacc k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      exact safe k hk) (by rw [hu.rsp]; exact h.dsp)
  rw [movLoad_step u hu.live] at p
  exact ⟨_, _, p, hu.live, by show u.rip + _ = _; rw [hu.rip, pcOf_next], rfl, rfl, rfl⟩

/-- `cmpq $imm, %r` at `j`. -/
theorem cmpRI_piece {j len : Nat} {r : GPR} {imm : Val}
    (l : listed bp j [⟨.bin .cmp .q (.reg r) (.imm imm), len⟩] = true) {u : Cpu} (hu : At e j u) :
    ∃ tr g, BPiece e m a u g tr 1 ∧ g.ms = none ∧ g.rip = pcAt e.link (j + len) ∧ g.mem = u.mem ∧
      g.regs = u.regs ∧ g.flags = Flags.sub .q (u.regs.get r) imm u.flags := by
  have p := one_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member j _ l u hu.rip hu.live hu.text
    rfl rfl (by simp [accessOf_binRegImm, safeAcc_nil]) (by rw [hu.rsp]; exact h.dsp)
  rw [ssz_progressive_root.cmpRI_step u hu.live] at p
  exact ⟨_, _, p, hu.live, by show u.rip + _ = _; rw [hu.rip, pcOf_next], rfl, rfl, rfl⟩

theorem Sp_at {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {lw lo d : Nat} {u : Cpu}
    (c : Sp e m a P lv w i s used acc lw lo d u) {j : Nat} (rip : u.rip = pcAt e.link j) : At e j u :=
  ⟨c.live, h.inv_text c.inv, c.df, rip, c.rsp, c.inv.saved⟩

/-- The head of a spine turn, offsets 967 to 1040. -/
theorem spine_head {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {lw lo d : Nat} {u : Cpu}
    (c : SpIn e m a P lv w i s used acc lw lo d u) :
    ∃ tr v n, BPiece e m a u v tr n ∧ n ≤ 20 ∧
      ((used = dOf m a ∧ Cr e m a P lv w i s used acc v ∧ v.rip = pcAt e.link 895) ∨
       (used < dOf m a ∧ (refL m a i s).count ≤ lw ∧ Cr e m a P lv w i s used acc v ∧ v.rip = pcAt e.link 1286) ∨
       (used < dOf m a ∧ lw < (refL m a i s).count ∧ Sp e m a P lv w i s used acc lw lo d v ∧
         ((idxBit (index m a) (dOf m a - used - 1) = 1 ∧ v.rip = pcAt e.link 1142) ∨
          (idxBit (index m a) (dOf m a - used - 1) = 0 ∧ v.rip = pcAt e.link 1042)))) := by
  have dl := h.d_lt
  have il := h.index_lt
  have cr := c.cr
  have ul := cr.usedLe
  have text := h.inv_text cr.inv
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  obtain ⟨lo', wq, we⟩ := st_fit cr.st
  have wg := LevelState.work_ge h.entry cr.st
  have rr := h.room
  -- 967: rcx := D - used
  obtain ⟨t1, p1⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 967 b967 l_b967 u c.rip
    (sp967_straight u cr.live e.link text) (plain_of _ (by decide)) (by
      rw [sp967_access u cr.live]; intro acc' hacc j hj; simp at hacc)
    (fun x hx => by rw [sp967_rsp u cr.live x hx, cr.rsp]; exact h.dsp)
  obtain ⟨l1, rip1, mem1, fl1, rcx1, rest1⟩ := sp967_facts u cr.live
  generalize hs1 : runBlock b967 u = v1 at p1 l1 rip1 mem1 fl1 rcx1 rest1
  have tv : u.regs.get .rbp - u.regs.get .r14 = nv (dOf m a - used) := by
    rw [cr.rbp, cr.r14]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    omega
  have c1 : Cr e m a P lv w i s used acc v1 := cr.same l1 (by rw [fl1, df_sub]; exact cr.df)
    (fun g hg => rest1 g (by unfold CrReg at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) mem1
  have pc1 : v1.rip = pcAt e.link 973 := by rw [rip1, c.rip, pcOf_next]
  have z1 : Cc.e.eval v1.flags = decide (used = dOf m a) := by
    rw [fl1, ssz_get_generalized_index.e_sub, cr.rbp, cr.r14]
    exact decide_eq_decide.mpr (by rw [h.nv_eq_iff (by omega) (by omega)]; omega)
  obtain ⟨t2, g2, p2, l2, pc2, rg2, mm2, fl2⟩ := h.jcc_piece l_j973 (j973_target e.link) (by decide) (h.Cr_at c1 pc1)
  have c2 : Cr e m a P lv w i s used acc g2 := c1.same l2 (by rw [fl2]; exact c1.df) (fun g _ => by rw [rg2]) mm2
  rw [z1] at pc2
  by_cases q0 : used = dOf m a
  · rw [decide_eq_true q0, if_pos rfl] at pc2
    exact ⟨_, _, _, p1.append p2, by show b967.length + 1 ≤ 20; decide, Or.inl ⟨q0, c2, pc2⟩⟩
  rw [decide_eq_false q0, if_neg (by decide)] at pc2
  have ult : used < dOf m a := by omega
  -- 975: rax := lo; 983: cmp rax, count
  obtain ⟨t3, g3, p3, l3, pc3, mm3, fl3, rg3⟩ := h.ld8_piece l_cmp975 (h.Cr_at c2 pc2) (fun k hk => by
    left; rw [c2.rsp]; exact h.stk 128 k (by omega) hk)
  have c3 : Cr e m a P lv w i s used acc g3 := c2.same l3 (by rw [fl3]; exact c2.df)
    (fun g hg => by
      rw [rg3, Regs.get_set_ne _ _ _ _ (by unfold CrReg at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)])
    mm3
  have rax3 : g3.regs.get .rax = nv lw := by
    rw [rg3, Regs.get_set_same, mm2, mem1, c2.rsp]; exact c.loW
  obtain ⟨t4, g4, p4, l4, pc4, mm4, rg4, fl4⟩ := h.cmpR_piece l_cmp983 (h.Cr_at c3 pc3) (fun k hk => by
    rw [c3.r12, show (8 : Val) = BitVec.ofNat 64 8 from rfl, nv_add, toNat_ofNat_lt (by omega), ← BitVec.ofNat_add]
    exact safe_r (Or.inr (h.scr_w (lv + 8 + k) (by omega) (by omega))))
  have c4 : Cr e m a P lv w i s used acc g4 := c3.same l4 (by rw [fl4, df_sub]; exact c3.df) (fun g _ => by rw [rg4]) mm4
  have cnt : g3.mem.readSize .q (g3.regs.get .r12 + 8) = nv (refL m a i s).count := by
    rw [c3.r12, show (8 : Val) = BitVec.ofNat 64 8 from rfl, nv_add, toNat_ofNat_lt (by omega), lv_word,
      (lv_fields c3.st).2.1]
  have clt : (refL m a i s).count < 2 ^ 64 := by
    rw [← (lv_fields cr.st).2.1]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have ae4 : Cc.ae.eval g4.flags = decide ((refL m a i s).count ≤ lw) := by
    rw [fl4, ssz_get_generalized_index.ae_sub, rax3, cnt, toNat_ofNat_lt c.lf, toNat_ofNat_lt clt]
  obtain ⟨t5, g5, p5, l5, pc5, rg5, mm5, fl5⟩ := h.jcc_piece l_j988 (j988_target e.link) (by decide) (h.Cr_at c4 pc4)
  have c5 : Cr e m a P lv w i s used acc g5 := c4.same l5 (by rw [fl5]; exact c4.df) (fun g _ => by rw [rg5]) mm5
  rw [ae4] at pc5
  have pp5 := (((p1.append p2).append p3).append p4).append p5
  by_cases q1 : (refL m a i s).count ≤ lw
  · rw [decide_eq_true q1, if_pos rfl] at pc5
    exact ⟨_, _, _, pp5, by show b967.length + 1 + 1 + 1 + 1 ≤ 20; decide, Or.inr (Or.inl ⟨ult, q1, c5, pc5⟩)⟩
  rw [decide_eq_false q1, if_neg (by decide)] at pc5
  have lt1 : lw < (refL m a i s).count := by omega
  -- 994: the bit, the node, `d`, `2 ^ d`
  obtain ⟨t6, p6⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 994 spA l_spA g5 pc5
    (spA_straight g5 c5.live e.link (h.inv_text c5.inv)) (plain_of _ (by decide)) (by
      rw [spA_access g5 c5.live]
      intro acc' hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> simp only at hj ⊢
      · left; rw [c5.rsp]; exact h.stk 104 j (by omega) hj
      · left; rw [c5.rsp]; exact h.stk 88 j (by omega) hj)
    (fun x hx => by rw [spA_rsp g5 c5.live x hx, c5.rsp]; exact h.dsp)
  obtain ⟨l6, rip6, mem6, df6, rcx6, rax6, r146, r86, rdx6, rest6⟩ := spA_facts g5 c5.live
  generalize hs6 : runBlock spA g5 = v6 at p6 l6 rip6 mem6 df6 rcx6 rax6 r146 r86 rdx6 rest6
  have rc : nv (dOf m a - used) - 1#64 = nv (dOf m a - used - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, toNat_ofNat_lt (x := dOf m a - used) (by omega),
      toNat_ofNat_lt (x := dOf m a - used - 1) (by omega)]
    show (2 ^ 64 - 1 + (dOf m a - used)) % 2 ^ 64 = _
    omega
  have g6 (r : GPR) (n1 : r ≠ .rax) (n2 : r ≠ .rcx) (n3 : r ≠ .rdx) (n4 : r ≠ .r14) (n5 : r ≠ .r8) :
      v6.regs.get r = g5.regs.get r := rest6 r n1 n2 n3 n4 n5
  have ra5 : g5.regs.get .rcx = nv (dOf m a - used) := by rw [rg5, rg4, rg3, Regs.get_set_ne _ _ _ _ (by decide), rg2, rcx1, tv]
  have raxv : v6.regs.get .rax = nv (index m a) >>> (dOf m a - used - 1) := by
    rw [rax6, ra5, rc, rg5, rg4, rg3, Regs.get_set_ne _ _ _ _ (by decide), rg2, rest1 _ (by decide), cr.r15, toNat_ofNat_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have m5 : g5.mem = u.mem := by rw [mm5, mm4, mm3, mm2, mem1]
  have dW5 : g5.mem.readSize .q (g5.regs.get .rsp + 0x58) = nv d := by rw [c5.rsp, m5]; exact c.dW
  have sp : Sp e m a P lv w i s used acc lw lo d v6 := by
    refine ⟨l6, by rw [df6]; exact c5.df,
      by rw [g6 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c5.rsp,
      by rw [g6 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c5.rbx,
      by rw [g6 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c5.rbp,
      by rw [g6 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c5.r15,
      by rw [g6 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c5.r12,
      by rw [g6 _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c5.r13,
      by rw [r146, c5.r14]; exact (BitVec.ofNat_add used 1).symm,
      by rw [rcx6, dW5],
      by rw [rdx6, dW5, toNat_ofNat_lt c.df],
      ?_, by rw [mem6]; exact c5.inv, by rw [mem6]; exact c5.pass, by rw [mem6]; exact c5.head,
      by rw [mem6]; exact c5.st, ult, c5.len, by rw [mem6]; exact c5.nodes,
      by rw [mem6, m5]; exact c.loW, by rw [mem6, m5]; exact c.dW, c.hd, c.lf, c.df, c.rel⟩
    rw [r86, c5.rbp, c5.r14, c5.rsp, c5.inv.slots.branch]
    exact node_val _ _ _ ult dl (by omega)
  have pc6 : v6.rip = pcAt e.link 1038 := by rw [rip6, pc5, pcOf_next]
  have text6 := h.inv_text sp.inv
  have p7 := one_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 1038 _ l_spT v6 pc6 sp.live text6
    rfl rfl (by simp [accessOf_binRegImm, safeAcc_nil]) (by rw [sp.rsp]; exact h.dsp)
  rw [ssz_subtree_root.testAl_step v6 sp.live] at p7
  generalize hs7 : ({v6 with
      rip := v6.rip + BitVec.ofNat 64 2,
      flags := Flags.logic .b (v6.regs.get .rax &&& Size.b.mask &&& (1#64 &&& Size.b.mask) &&& Size.b.mask)
        (v6.oracle.bits v6.oracle.cursor) v6.flags,
      oracle := v6.oracle.draw.2} : Cpu) = s7 at p7
  have l7 : s7.ms = none := by rw [← hs7]; exact sp.live
  have pc7 : s7.rip = pcAt e.link 1040 := by rw [← hs7]; show v6.rip + _ = _; rw [pc6, pcOf_next]
  have rg7 : s7.regs = v6.regs := by rw [← hs7]
  have mm7 : s7.mem = v6.mem := by rw [← hs7]
  have fl7 : s7.flags = Flags.logic .b (v6.regs.get .rax &&& Size.b.mask &&& (1#64 &&& Size.b.mask) &&& Size.b.mask)
      (v6.oracle.bits v6.oracle.cursor) v6.flags := by rw [← hs7]
  have d7 : s7.flags.df = false := by rw [fl7, ssz_subtree_root.df_testAl]; exact sp.df
  have sp7 := sp.same l7 d7 rg7 mm7
  obtain ⟨t8, s8, p8, l8, pc8, rg8, mm8, fl8⟩ := h.jcc_piece l_j1040 (j1040_target e.link) (by decide)
    (h.Sp_at sp7 pc7)
  have sp8 := sp7.same l8 (by rw [fl8]; exact d7) rg8 mm8
  have bit : Cc.ne.eval s7.flags = !decide (idxBit (index m a) (dOf m a - used - 1) = 0) := by
    rw [ne_e, fl7, ssz_subtree_root.testAl_e, raxv, BitVec.toNat_ushiftRight, toNat_ofNat_lt il]
    rfl
  have b2 : idxBit (index m a) (dOf m a - used - 1) < 2 := Nat.mod_lt _ (by decide)
  rw [bit] at pc8
  have pp8 := (((pp5.append p6).append p7).append p8)
  have nn : b967.length + 1 + 1 + 1 + 1 + spA.length + 1 + 1 ≤ 20 := by decide
  by_cases q2 : idxBit (index m a) (dOf m a - used - 1) = 0
  · rw [decide_eq_true q2] at pc8
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at pc8
    exact ⟨_, _, _, pp8, nn, Or.inr (Or.inr ⟨ult, lt1, sp8, Or.inr ⟨q2, pc8⟩⟩)⟩
  · rw [decide_eq_false q2] at pc8
    simp only [Bool.not_false, ↓reduceIte] at pc8
    exact ⟨_, _, _, pp8, nn, Or.inr (Or.inr ⟨ult, lt1, sp8, Or.inl ⟨by omega, pc8⟩⟩)⟩

end Setup

end Ssz.X86_64.ssz_build_proof
