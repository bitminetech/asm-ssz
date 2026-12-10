import SszProofs.X86_64.ssz_build_proof.SpineTurn
import SszProofs.X86_64.ssz_build_proof.Tree5

/-! **The right turn of a spine and the step to the next level** (offsets 1142 to 1240). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved rip_add plain_of mixMem)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)

theorem movStoreImm_step (s : Cpu) (live : s.ms = none) (base : GPR) (disp imm : Val) (len : Nat) :
    X86.step ⟨.mov .q (.mem {base := some base, disp := disp}) (.imm imm), len⟩ s = {s with
      mem := s.mem.writeSize .q (s.regs.get base + disp) imm,
      rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, Cpu.readMem, wellFormed2,
    Operand.isMem, Ea.addr, Ea.offset, Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Value.trunc,
    Op.lockIllegal, and_mask_q]

theorem accessOf_storeImm (s : Cpu) (base : GPR) (disp imm : Val) (len : Nat) :
    accessOf ⟨.mov .q (.mem {base := some base, disp := disp}) (.imm imm), len⟩ s =
      [⟨true, s.regs.get base + disp, 8⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes]

/-- `SpRel` for a live bit at the machine word. -/
theorem Sp.toNat_d {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc : List ByteArray} {lw lo d : Nat} {u : Cpu} (c : Sp e m a P lv w i s used acc lw lo d u) :
    (u.regs.get .rcx).toNat = d := by
  rw [c.rcx, toNat_ofNat_lt c.df']

/-- The state at 1200: a spine turn is done (`Cr` with `used + 1`), and the next level is computed. -/
structure Sn (e : Env) (m : Bytes) (a : Args) (P lv w i : Nat) (s : SlotRef) (k : Nat)
    (acc : List ByteArray) (lw lo d : Nat) (u : Cpu) : Prop where
  cr : Cr e m a P lv w i s k acc u
  rcx : u.regs.get .rcx = nv d
  rdx : u.regs.get .rdx = 1#64 <<< (d % 64)
  loW : u.mem.readSize .q (SP e + BitVec.ofNat 64 128) = nv lw
  dW : u.mem.readSize .q (SP e + BitVec.ofNat 64 88) = nv d
  hd : (refL m a i s).depth = depthSpine
  lf : lw < 2 ^ 64
  df : d < 2 ^ 64
  rel1 : lw = lo ∧ ∃ k, k ≤ 32 ∧ d = 2 * k ∧ lo = spineLo k

theorem Sp.toSn {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc : List ByteArray} {lw lo d : Nat} {u : Cpu} (c : Sp e m a P lv w i s used acc lw lo d u)
    (hlt : lw < (refL m a i s).count) (acc' : List ByteArray) (hl : P = 1 → acc'.length = used + 1)
    (hn : P = 1 → Written m a u.mem acc') : Sn e m a P lv w i s (used + 1) acc' lw lo d u :=
  ⟨c.cr acc' hl hn, c.rcx, c.rdx, c.loW, c.dW, c.hd, c.lf, c.df', c.rel1 hlt⟩

theorem l_b1187a : listed bp 1187 [⟨.mov .q (.reg .rcx) (.mem {base := some .rsp, disp := 0x58}), 5⟩] = true := by
  decide +kernel

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- A store of a word to the frame: what it keeps. -/
theorem fstore (hb : Big m a) {M : Mem} (inv : Inv e m a M) (o : Nat) (ho : o + 8 ≤ 96 ∨ (128 ≤ o ∧ o + 8 ≤ 152))
    (v : Val) :
    Inv e m a (M.writeSize .q (SP e + BitVec.ofNat 64 o) v) ∧
    (∀ p, writable m a p → (M.writeSize .q (SP e + BitVec.ofNat 64 o) v).read p = M.read p) ∧
    (∀ k, k + 8 ≤ 200 → (k + 8 ≤ o ∨ o + 8 ≤ k) →
      (M.writeSize .q (SP e + BitVec.ofNat 64 o) v).readSize .q (SP e + BitVec.ofNat 64 k) =
        M.readSize .q (SP e + BitVec.ofNat 64 k)) ∧
    (∀ y, a.branch ≤ y → y + 8 ≤ a.branch + 24 →
      (M.writeSize .q (SP e + BitVec.ofNat 64 o) v).readSize .q (nv y) = M.readSize .q (nv y)) ∧
    (M.writeSize .q (SP e + BitVec.ofNat 64 o) v).readSize .q (SP e + BitVec.ofNat 64 o) = v := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  have rr := h.room
  refine ⟨h.inv_store inv hb o ho v, fun p wp => ?_, fun k hk hh => h.frame_store o k (by omega) hk hh.symm v, fun y h1 h2 => ?_,
    load_store _ _ _⟩
  · have ns := (h.stack_iff p).not.mp (h.writable_not_stack wp)
    rw [h.sp_add o (by omega), store_nat_outside _ _ (by omega) _ _ (by omega)]
  · exact h.off_store o (by omega) v y (by omega) (fun j hj =>
      h.writable_not_stack (Or.inl (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega)))

/-- A store of an immediate to the frame at `rsp + o`. -/
theorem stI_piece {j len : Nat} {disp imm : Val} {o : Nat} (hd : disp = BitVec.ofNat 64 o) (ho : o + 8 ≤ 200)
    (l : listed bp j [⟨.mov .q (.mem {base := some .rsp, disp := disp}) (.imm imm), len⟩] = true)
    {u : Cpu} (hu : At e j u) :
    ∃ tr g, BPiece e m a u g tr 1 ∧ g.ms = none ∧ g.rip = pcAt e.link (j + len) ∧
      g.mem = u.mem.writeSize .q (SP e + BitVec.ofNat 64 o) imm ∧ g.flags = u.flags ∧ g.regs = u.regs := by
  have p := one_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member j _ l u hu.rip hu.live hu.text
    rfl rfl (by
      rw [accessOf_storeImm]
      intro acc hacc k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left; rw [hu.rsp, hd]; exact h.stk o k ho hk) (by rw [hu.rsp]; exact h.dsp)
  rw [movStoreImm_step u hu.live] at p
  exact ⟨_, _, p, hu.live, by show u.rip + _ = _; rw [hu.rip, pcOf_next], by rw [hu.rsp, hd], rfl, rfl⟩

/-- `Cr` after a store to the frame (not the pass word). -/
theorem cr_fstore (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u v : Cpu}
    (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Cr e m a P lv w i s used acc u) (live : v.ms = none) (df : v.flags.df = false)
    (rg : ∀ g, CrReg g → v.regs.get g = u.regs.get g) (o : Nat) (ho : o + 8 ≤ 96 ∨ (128 ≤ o ∧ o + 8 ≤ 152))
    (hp : 64 ≤ o ∨ o + 8 ≤ 56) (x : Val) (hm : v.mem = u.mem.writeSize .q (SP e + BitVec.ofNat 64 o) x) :
    Cr e m a P lv w i s used acc v := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  have rr := h.room
  obtain ⟨lo', wq, we⟩ := st_fit c.st
  have wg := LevelState.work_ge h.entry c.st
  obtain ⟨i1, o1, f1, b1, e1⟩ := h.fstore hb c.inv o ho x
  have outW : ∀ p, writable m a p → v.mem.read p = u.mem.read p := fun p wp => by rw [hm]; exact o1 p wp
  refine ⟨live, df, by rw [rg _ (by unfold CrReg; simp)]; exact c.rsp, by rw [rg _ (by unfold CrReg; simp)]; exact c.rbx,
    by rw [rg _ (by unfold CrReg; simp)]; exact c.rbp, by rw [rg _ (by unfold CrReg; simp)]; exact c.r15,
    by rw [rg _ (by unfold CrReg; simp)]; exact c.r12, by rw [rg _ (by unfold CrReg; simp)]; exact c.r13,
    by rw [rg _ (by unfold CrReg; simp)]; exact c.r14, by rw [hm]; exact i1,
    by rw [hm, show (0x38 : Val) = BitVec.ofNat 64 56 from rfl, f1 56 (by omega) (by omega)]; exact c.pass,
    fun h1 => ⟨by rw [hm, b1 _ (by omega) (by omega)]; exact (c.head h1).1,
      by rw [hm, b1 _ (by omega) (by omega)]; exact (c.head h1).2⟩,
    state_same c.st (fun j hj => outW _ (h.scr_w _ (by omega) (by omega)))
      (fun j hj => outW _ (h.scr_w _ (by omega) (by omega))),
    c.usedLe, c.len, fun h1 => h.written_same (hbig h1) (fun p wp => outW p (Or.inl wp))
      (by rw [c.len h1]; exact c.usedLe) (c.nodes h1)⟩

/-- Offsets 1150 to 1182 (pass 1): the range `(lo, d)` and the arguments of the call of `ssz_subtree_root`. -/
theorem sright_args (hb : Big m a) {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {lw lo d : Nat}
    {u : Cpu} (hbig : 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Sp e m a 1 lv w i s used acc lw lo d u) (rip : u.rip = pcAt e.link 1150)
    (hlo : lw = lo) (hk : ∃ k, k ≤ 32 ∧ d = 2 * k ∧ lo = spineLo k) :
    ∃ tr v, BPiece e m a u v tr 7 ∧ AtS e m a lv w i s used acc lo d 1182 v ∧
      ∀ k, k + 8 ≤ 200 → 48 ≤ k → v.mem.readSize .q (SP e + BitVec.ofNat 64 k) = u.mem.readSize .q (SP e + BitVec.ofNat 64 k) := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  obtain ⟨k, hk32, hdk, hlok⟩ := hk
  have rr := h.room
  have text := h.inv_text c.inv
  obtain ⟨lo', wq, we⟩ := st_fit c.st
  have wg := LevelState.work_ge h.entry c.st
  have a20 : u.regs.get .rsp + 0x20 = SP e + BitVec.ofNat 64 32 := by rw [c.rsp]; rfl
  have a28 : u.regs.get .rsp + 0x28 = SP e + BitVec.ofNat 64 40 := by rw [c.rsp]; rfl
  have a80 : u.regs.get .rsp + 0x80 = SP e + BitVec.ofNat 64 128 := by rw [c.rsp]; rfl
  obtain ⟨t1, p1⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 1150 b1150 l_b1150 u rip
    (rightB2_straight u c.live e.link text (by rw [a20, h.sp_add 32 (by omega)]; exact h.textApart_stack _ (by omega) (by omega))
      (by rw [a28, h.sp_add 40 (by omega)]; exact h.textApart_stack _ (by omega) (by omega)))
    (plain_of _ (by decide)) (by
      rw [rightB2_access u c.live, a20, a28, a80]
      intro acc' hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl | rfl <;> simp only at hj ⊢
      · left; exact h.stk 128 j (by omega) hj
      · left; exact h.stk 32 j (by omega) hj
      · left; exact h.stk 40 j (by omega) hj)
    (fun x hx => by rw [rightB2_rsp u c.live x hx, c.rsp]; exact h.dsp)
  obtain ⟨l1, rip1, mem1, fl1, rdi', rsi', rdx', rcx', rest⟩ := rightB2_facts u c.live
  generalize hs1 : runBlock b1150 u = v at p1 l1 rip1 mem1 fl1 rdi' rsi' rdx' rcx' rest
  have g (r : GPR) (n0 : r ≠ .rax) (n1 : r ≠ .rdi) (n2 : r ≠ .rsi) (n3 : r ≠ .rdx) (n4 : r ≠ .rcx) :
      v.regs.get r = u.regs.get r := rest r n0 n1 n2 n3 n4
  have dle : d ≤ 64 := by omega
  have sp1 : spineLo (k + 1) = lo + 2 ^ d := by
    rw [spineLo_succ, ← hlok, hdk, pow_two_mul]
  have lo1 : lo < 2 ^ 64 := by rw [hlok]; exact spineLo_lt64 k hk32
  have valX : u.mem.readSize .q (u.regs.get .rsp + 0x80) = nv lo := by rw [a80, c.loW, hlo]
  generalize hM1 : u.mem.writeSize .q (SP e + BitVec.ofNat 64 32) (nv lo) = M1
  have mv : v.mem = M1.writeSize .q (SP e + BitVec.ofNat 64 40) (nv d) := by
    rw [mem1, a20, a28, valX, c.rcx, hM1]
  have outW : ∀ p, writable m a p → v.mem.read p = u.mem.read p := fun p wp => by
    have ns := (h.stack_iff p).not.mp (h.writable_not_stack wp)
    rw [mv, h.sp_add 40 (by omega), store_nat_outside _ _ (by omega) _ _ (by omega), ← hM1, h.sp_add 32 (by omega),
      store_nat_outside _ _ (by omega) _ _ (by omega)]
  have inv1 : Inv e m a v.mem := by
    rw [mv, ← hM1]; exact h.inv_store (h.inv_store c.inv hb 32 (by omega) _) hb 40 (by omega) _
  have fw (k : Nat) (hk : k + 8 ≤ 200) (h1 : k + 8 ≤ 32 ∨ 48 ≤ k) :
      v.mem.readSize .q (SP e + BitVec.ofNat 64 k) = u.mem.readSize .q (SP e + BitVec.ofNat 64 k) := by
    rw [mv, h.frame_store 40 k (by omega) hk (by omega), ← hM1, h.frame_store 32 k (by omega) hk (by omega)]
  have bns (y : Nat) (hy : a.branch ≤ y ∧ y + 8 ≤ a.branch + 24) : ∀ j < 8, ¬stack e (nv (y + j)) := fun j hj =>
    h.writable_not_stack (Or.inl (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega))
  have hw (y : Nat) (hy : a.branch ≤ y ∧ y + 8 ≤ a.branch + 24) : v.mem.readSize .q (nv y) = u.mem.readSize .q (nv y) := by
    rw [mv, h.off_store 40 (by omega) _ _ (by omega) (bns y hy), ← hM1, h.off_store 32 (by omega) _ _ (by omega) (bns y hy)]
  have rg32 : nv (rgN e) = SP e + BitVec.ofNat 64 32 := (h.sp_add 32 (by omega)).symm
  have rg40 : nv (rgN e + 8) = SP e + BitVec.ofNat 64 40 := by
    rw [h.sp_add 40 (by omega)]
  have hdp := c.hd
  have ge (r : GPR) (n0 : r ≠ .rax) (n1 : r ≠ .rdi) (n2 : r ≠ .rsi) (n3 : r ≠ .rdx) (n4 : r ≠ .rcx) :
      v.regs.get r = u.regs.get r := g r n0 n1 n2 n3 n4
  refine ⟨_, v, p1, ⟨l1, by rw [fl1]; exact c.df, by rw [rip1, rip, pcOf_next],
    by rw [ge _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.rsp,
    by rw [ge _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.rbx,
    by rw [ge _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.rbp,
    by rw [ge _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.r15,
    by rw [ge _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.r12,
    by rw [ge _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.r13,
    by rw [ge _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.r14,
    inv1, by rw [show (0x38 : Val) = BitVec.ofNat 64 56 from rfl, fw 56 (by omega) (by omega)]; exact c.pass,
    ⟨(hw _ ⟨by omega, by omega⟩).trans (c.head rfl).1, (hw _ ⟨by omega, by omega⟩).trans (c.head rfl).2⟩,
    state_same c.st (fun j hj => outW _ (h.scr_w _ (by omega) (by omega)))
      (fun j hj => outW _ (h.scr_w _ (by omega) (by omega))),
    c.usedLt, c.len rfl,
    h.written_same hbig (fun p wp => outW p (Or.inl wp)) (by rw [c.len rfl]; have := c.usedLt; omega) (c.nodes rfl),
    hbig, by rw [rdi', c.rbx], by rw [rsi', c.r12], by rw [rdx', a20, rg32], by rw [rcx', c.r13],
    by rw [ge _ (by decide) (by decide) (by decide) (by decide) (by decide), c.r8], ?_, ?_, lo1,
    by rw [hdp]; unfold depthSpine; exact dle,
    Or.inr ⟨hdp, k, hk32, by omega, by omega, by omega, by rw [← hlok]; simp⟩⟩,
    fun k hk h1 => fw k hk (Or.inr h1)⟩
  · rw [rg32, mv, h.frame_store 40 32 (by omega) (by omega) (by omega), ← hM1, load_store]
  · rw [rg40, mv, load_store]

/-- **The right turn of a spine**, offsets 1142 to 1200: node `used` is `subtreeRoot lo d` (pass 1). -/
theorem spine_right (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {lw lo d : Nat}
    {u : Cpu} (hP : P ≤ 1) (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Sp e m a P lv w i s used acc lw lo d u) (rip : u.rip = pcAt e.link 1142)
    (hlt : lw < (refL m a i s).count) :
    ∃ tr v n, BPiece e m a u v tr n ∧ n ≤ 14 + subS (levelsOf (descriptorAt m a.type) i) ∧
      Sn e m a P lv w i s (used + 1) (acc ++ [sibRoot m a i s lo d]) lw lo d v ∧
      v.rip = pcAt e.link 1200 := by
  obtain ⟨hlo, k, hk32, hdk, hlok⟩ := c.rel1 hlt
  obtain ⟨t1, g1, p1, a1, rg1, mm1, fl1e, fl1n⟩ := h.pass_cmp hP l_b1142 (h.Sp_at c rip) c.pass
  obtain ⟨t2, g2, p2, l2, pc2, rg2, mm2, fl2⟩ := h.jcc_piece l_j1148 (j1148_target e.link) (by decide) a1
  have c2 : Sp e m a P lv w i s used acc lw lo d g2 :=
    c.same l2 (by rw [fl2]; exact a1.df) (by rw [rg2, rg1]) (by rw [mm2, mm1])
  rw [fl1e] at pc2
  by_cases hP0 : P = 0
  · rw [decide_eq_true hP0, if_pos rfl] at pc2
    exact ⟨_, _, _, p1.append p2, by show 1 + 1 ≤ _; omega,
      c2.toSn hlt _ (fun h1 => absurd (hP0.symm.trans h1) (by decide))
        (fun h1 => absurd (hP0.symm.trans h1) (by decide)), pc2⟩
  have hP1 : P = 1 := by omega
  subst hP1
  rw [decide_eq_false hP0, if_neg (by decide)] at pc2
  have hbg := hbig rfl
  obtain ⟨t5, v5, p5, ap, fw5⟩ := h.sright_args hb hbg c2 pc2 hlo ⟨k, hk32, hdk, hlok⟩
  obtain ⟨t6, f, kk, kle, p6, cr6, rip6, tl6, sm6, -⟩ := h.call_sub hb (d := 0xfffffffffffff40d) l_c1182
    (c1182_target e.link) ⟨_, l_b1187a, rfl⟩ (by decide) v5 ap
  have ul := c.usedLt
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  have hn : nodeAt m a used = a.branch + 24 + 32 * (dOf m a - 1 - used) := rfl
  have oLo : a.branch + 24 ≤ nodeAt m a used := by omega
  have oHi : nodeAt m a used + 32 ≤ a.branch + branchSize m a.branch := by
    rw [hn]
    have : 32 * (dOf m a - 1 - used) + 32 ≤ 32 * dOf m a := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have fwf (k : Nat) (hk : k + 8 ≤ 200) (h1 : 48 ≤ k) :
      f.mem.readSize .q (SP e + BitVec.ofNat 64 k) = g2.mem.readSize .q (SP e + BitVec.ofNat 64 k) := by
    rw [h.sub_word hb _ oLo oHi sm6 k hk, fw5 k hk h1]
  obtain ⟨t7, p7⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 1187 b1187 l_b1187 f
    (by rw [rip6]) (redoB_straight f cr6.live e.link tl6) (plain_of _ (by decide)) (by
      rw [redoB_access f cr6.live, cr6.rsp]
      intro acc' hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      simp only at hj ⊢
      left; exact h.stk 88 j (by omega) hj)
    (fun x hx => by rw [redoB_rsp f cr6.live x hx, cr6.rsp]; exact h.dsp)
  obtain ⟨l7, rip7, mem7, fl7, rcx7, rdx7, rest7⟩ := redoB_facts f cr6.live
  generalize hs7 : runBlock b1187 f = v at p7 l7 rip7 mem7 fl7 rcx7 rdx7 rest7
  have r88 : f.mem.readSize .q (f.regs.get .rsp + 0x58) = nv d := by
    rw [cr6.rsp, show (0x58 : Val) = BitVec.ofNat 64 88 from rfl, fwf 88 (by omega) (by omega)]
    exact c2.dW
  have dlt := c.df'
  refine ⟨_, v, _, ((p1.append p2).append p5).append (p6.append p7),
    by show 1 + 1 + 7 + (1 + kk) + 3 ≤ _; omega, ⟨cr6.same l7 (by rw [fl7]; exact cr6.df)
      (fun g' hg => rest7 g' (by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
        (by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) mem7,
    by rw [rcx7, r88], by rw [rdx7, r88, toNat_ofNat_lt dlt], ?_, ?_, c.hd, c.lf, c.df', hlo, k, hk32, hdk, hlok⟩, by rw [rip7, rip6, pcOf_next]⟩
  · rw [mem7, show (128 : Nat) = 128 from rfl, fwf 128 (by omega) (by omega)]; exact c2.loW
  · rw [mem7, fwf 88 (by omega) (by omega)]; exact c2.dW

/-- Offsets 1226 to 1240: `d := d + 2`, back to the head (967). -/
theorem spine_tail (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {k : Nat} {acc : List ByteArray} {lw' lo' d : Nat}
    {u : Cpu} (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Cr e m a P lv w i s k acc u) (rip : u.rip = pcAt e.link 1226)
    (hcx : u.regs.get .rcx = nv d) (hd : d + 2 < 2 ^ 64)
    (loW : u.mem.readSize .q (SP e + BitVec.ofNat 64 128) = nv lw')
    (hd' : (refL m a i s).depth = depthSpine) (lf : lw' < 2 ^ 64)
    (rel : SpRel (refL m a i s).count lw' lo' (d + 2)) :
    ∃ tr v n, BPiece e m a u v tr n ∧ n ≤ 3 ∧ SpIn e m a P lv w i s k acc lw' lo' (d + 2) v := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  have rr := h.room
  have text := h.inv_text c.inv
  have a58 : u.regs.get .rsp + 0x58 = SP e + BitVec.ofNat 64 88 := by rw [c.rsp]; rfl
  obtain ⟨t1, p1⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 1226 b1226 l_b1226 u rip
    (spNext_straight u c.live e.link text (by rw [a58, h.sp_add 88 (by omega)]; exact h.textApart_stack _ (by omega) (by omega)))
    (plain_of _ (by decide)) (by
      rw [spNext_access u c.live, a58]
      intro acc' hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      simp only at hj ⊢
      left; exact h.stk 88 j (by omega) hj)
    (fun x hx => by rw [spNext_rsp u c.live x hx, c.rsp]; exact h.dsp)
  obtain ⟨l1, rip1, mem1, fl1, rcx1, rest1⟩ := spNext_facts u c.live
  generalize hs1 : runBlock b1226 u = v at p1 l1 rip1 mem1 fl1 rcx1 rest1
  have hm : v.mem = u.mem.writeSize .q (SP e + BitVec.ofNat 64 88) (nv (d + 2)) := by
    rw [mem1, a58, hcx]; congr 1; exact (BitVec.ofNat_add d 2).symm
  have crv : Cr e m a P lv w i s k acc v :=
    h.cr_fstore hb hbig c l1 (by rw [fl1]; exact c.df)
      (fun g hg => rest1 g (by rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) 88 (Or.inl (by omega))
      (Or.inl (by omega)) _ hm
  obtain ⟨i1, o1, f1, b1, e1⟩ := h.fstore hb c.inv 88 (Or.inl (by omega)) (nv (d + 2))
  obtain ⟨t2, g2, p2, a2, rg2, mm2, -⟩ := h.jmp_piece l_j1235 (j1235_target e.link) (by decide)
    (h.Cr_at crv (by rw [rip1, rip, pcOf_next]))
  have w128 : v.mem.readSize .q (SP e + BitVec.ofNat 64 128) = nv lw' := by
    rw [hm, f1 128 (by omega) (by omega)]; exact loW
  have w88 : v.mem.readSize .q (SP e + BitVec.ofNat 64 88) = nv (d + 2) := by rw [hm]; exact e1
  exact ⟨_, g2, _, p1.append p2, by have h1 : b1226.length = 2 := rfl; omega,
    ⟨crv.same a2.live a2.df (fun g' _ => by rw [rg2]) mm2, a2.rip, by rw [mm2]; exact w128, by rw [mm2]; exact w88,
      hd', lf, hd, rel⟩⟩

/-- **The step to the next level**, offsets 1200 to 967: `lo := lo + 2 ^ d`, `d := d + 2`; at `d = 64` the machine
`lo` becomes `2 ^ 64 - 1` (the reference `lo` is `lo + 2 ^ 64`, past every count). -/
theorem spine_next (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {k : Nat} {acc : List ByteArray} {lw lo d : Nat}
    {u : Cpu} (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Sn e m a P lv w i s k acc lw lo d u) (rip : u.rip = pcAt e.link 1200) :
    ∃ tr v n, BPiece e m a u v tr n ∧ n ≤ 7 ∧
      SpIn e m a P lv w i s k acc (if d < 64 then lo + 2 ^ d else 2 ^ 64 - 1) (lo + 2 ^ d) (d + 2) v := by
  obtain ⟨hlo, kk, hk32, hdk, hlok⟩ := c.rel1
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  have rr := h.room
  have cl := count_lt64 c.cr.st
  have text := h.inv_text c.cr.inv
  have a80 : u.regs.get .rsp + 0x80 = SP e + BitVec.ofNat 64 128 := by rw [c.cr.rsp]; rfl
  obtain ⟨t1, p1⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 1200 b1200 l_b1200 u rip
    (spAdd_straight u c.cr.live e.link text (by rw [a80, h.sp_add 128 (by omega)]; exact h.textApart_stack _ (by omega) (by omega)))
    (plain_of _ (by decide)) (by
      rw [spAdd_access u c.cr.live, a80]
      intro acc' hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> simp only at hj ⊢ <;> (left; exact h.stk 128 j (by omega) hj))
    (fun x hx => by rw [spAdd_rsp u c.cr.live x hx, c.cr.rsp]; exact h.dsp)
  obtain ⟨l1, rip1, mem1, fl1, rg1⟩ := spAdd_facts u c.cr.live
  generalize hs1 : runBlock b1200 u = g1 at p1 l1 rip1 mem1 fl1 rg1
  have hm : g1.mem = u.mem.writeSize .q (SP e + BitVec.ofNat 64 128)
      (u.mem.readSize .q (SP e + BitVec.ofNat 64 128) + u.regs.get .rdx) := by rw [mem1, a80]
  have cr1 : Cr e m a P lv w i s k acc g1 :=
    h.cr_fstore hb hbig c.cr l1 (by rw [fl1, df_sub, df_add]; exact c.cr.df) (fun g _ => by rw [rg1]) 128
      (Or.inr ⟨by omega, by omega⟩) (Or.inl (by omega)) _ hm
  obtain ⟨i1, o1, f1, b1, e1⟩ := h.fstore hb c.cr.inv 128 (Or.inr ⟨by omega, by omega⟩)
    (u.mem.readSize .q (SP e + BitVec.ofNat 64 128) + u.regs.get .rdx)
  have w1 : g1.mem.readSize .q (SP e + BitVec.ofNat 64 128) =
      nv lw + (1#64 <<< (d % 64)) := by rw [hm, e1, c.loW, c.rdx]
  have f88 : g1.mem.readSize .q (SP e + BitVec.ofNat 64 88) = nv d := by
    rw [hm, f1 88 (by omega) (by omega)]; exact c.dW
  have bz : Cc.b.eval g1.flags = decide (d < 64) := by
    rw [fl1, ssz_get_generalized_index.b_sub, c.rcx, toNat_ofNat_lt c.df]; rfl
  have a1 : At e (1200 + 12) g1 := h.Cr_at cr1 (by rw [rip1, rip, pcOf_next])
  obtain ⟨t2, g2, p2, l2, pc2, rg2, mm2, fl2⟩ := h.jcc_piece l_j1212 (j1212_target e.link) (by decide) a1
  have cr2 : Cr e m a P lv w i s k acc g2 := cr1.same l2 (by rw [fl2]; exact cr1.df) (fun g _ => by rw [rg2]) mm2
  rw [bz] at pc2
  have rcx2 : g2.regs.get .rcx = nv d := by rw [rg2, rg1]; exact c.rcx
  have w2 : g2.mem.readSize .q (SP e + BitVec.ofNat 64 128) = nv lw + (1#64 <<< (d % 64)) := by rw [mm2]; exact w1
  have hdl : d ≤ 64 := by omega
  by_cases hd : d < 64
  · rw [decide_eq_true hd, if_pos rfl] at pc2
    have sp1 : spineLo (kk + 1) = lo + 2 ^ d := by
      rw [spineLo_succ, ← hlok, hdk, pow_two_mul]
    have lo1 : lo + 2 ^ d < 2 ^ 64 := by rw [← sp1]; exact spineLo_lt64 _ (by omega)
    obtain ⟨t3, v, n, p3, n3, sp⟩ := h.spine_tail hb hbig cr2 pc2 rcx2 (by omega) (lw' := lo + 2 ^ d) (lo' := lo + 2 ^ d)
      (by rw [w2, one_shl_val d hd, hlo, ← BitVec.ofNat_add, Nat.add_comm]) c.hd lo1
      (Or.inl ⟨rfl, kk + 1, by omega, by omega, sp1.symm⟩)
    refine ⟨_, v, _, (p1.append p2).append p3, by have h1 : b1200.length = 2 := rfl; omega, ?_⟩
    rw [if_pos hd]; exact sp
  · rw [decide_eq_false hd, if_neg (by decide)] at pc2
    have d64 : d = 64 := by omega
    have a2 : At e 1214 g2 := h.Cr_at cr2 (by rw [pc2])
    obtain ⟨t3, g3, p3, l3, pc3, mem3, fl3, rg3⟩ := h.stI_piece (disp := 0x80) (imm := 0xffffffffffffffff) (o := 128) rfl
      (by omega) l_b1214' a2
    have cr3 : Cr e m a P lv w i s k acc g3 :=
      h.cr_fstore hb hbig cr2 l3 (by rw [fl3]; exact cr2.df) (fun g _ => by rw [rg3]) 128
        (Or.inr ⟨by omega, by omega⟩) (Or.inl (by omega)) _ mem3
    obtain ⟨i3, o3, f3, b3, e3⟩ := h.fstore hb cr2.inv 128 (Or.inr ⟨by omega, by omega⟩) 0xffffffffffffffff
    obtain ⟨t4, v, n, p4, n4, sp⟩ := h.spine_tail hb hbig cr3 (by rw [pc3]) (by rw [rg3]; exact rcx2) (by omega)
      (lw' := 2 ^ 64 - 1) (lo' := lo + 2 ^ d)
      (by rw [mem3, e3]; rfl) c.hd (by omega)
      (Or.inr ⟨rfl, by rw [d64]; omega⟩)
    refine ⟨_, v, _, ((p1.append p2).append p3).append p4, by have h1 : b1200.length = 2 := rfl; omega, ?_⟩
    rw [if_neg hd]; exact sp

/-- Label 59 (offset 958): `d := 0`, to the head. -/
theorem spine_init (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : At59 e m a P lv w i s used acc u) (hd : (refL m a i s).depth = depthSpine) :
    ∃ tr v n, BPiece e m a u v tr n ∧ n ≤ 1 ∧ SpIn e m a P lv w i s used acc 0 0 0 v := by
  obtain ⟨t1, g, p1, l1, pc1, mem1, fl1, rg1⟩ := h.stI_piece (disp := 0x58) (imm := 0) (o := 88) rfl (by omega) l_b958'
    (h.Cr_at c.cr c.rip)
  have cr1 : Cr e m a P lv w i s used acc g :=
    h.cr_fstore hb hbig c.cr l1 (by rw [fl1]; exact c.cr.df) (fun g' _ => by rw [rg1]) 88 (Or.inl (by omega))
      (Or.inl (by omega)) _ mem1
  obtain ⟨i1, o1, f1, b1, e1⟩ := h.fstore hb c.cr.inv 88 (Or.inl (by omega)) 0
  exact ⟨_, g, _, p1, le_refl _, cr1, pc1, by rw [mem1, f1 128 (by omega) (by omega)]; exact c.bW,
    by rw [mem1, e1]; rfl, hd, by decide, by decide, Or.inl ⟨rfl, 0, by omega, rfl, by simp [spineLo]⟩⟩

end Setup

end Ssz.X86_64.ssz_build_proof
