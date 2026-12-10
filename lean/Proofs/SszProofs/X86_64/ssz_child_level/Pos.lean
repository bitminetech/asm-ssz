import SszProofs.X86_64.ssz_child_level.PosBlocks
import SszProofs.X86_64.ssz_child_level.PA
import SszProofs.X86_64.ssz_child_level.Fields

/-! The positions mode path of `ssz_child_level` (labels 5 and 51): the dispatch to offset 0xa0,
the head, the scan of the field records, one turn at a time, and the state at the hit. -/
namespace Ssz.X86_64.ssz_child_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ChildLevel Ssz.Contract.L0 Ssz.Reference
  Ssz.Proofs.Reference
open Crypto.ARM64.Imported (DataAccess)

theorem nv_shr8 (x : Nat) (hx : x < 2 ^ 64) : nv x >>> 8 = nv (x / 256) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, toNat_ofNat_lt hx, toNat_ofNat_lt (by omega), Nat.shiftRight_eq_div_pow]

/-- The scan state at offset 0xb5 with `t` records passed. -/
structure Scan (e : Env) (m : Bytes) (a : Args) (n : TypeNode) (w : Cpu) (t : Nat) : Prop where
  head : Head e m a w
  mem : w.mem = M1 e
  rip : w.rip = pcAt e.link 0xb5
  rax : w.regs.get .rax = nv ((D m a).fieldAddr (n.element + t))
  rdx : w.regs.get .rdx = nv (n.length - t)

/-- The accesses of the head. -/
def accPosHead (a : Args) (na : Nat) : List DataAccess :=
  [⟨false, nv a.level + 0x10, 8⟩, ⟨false, nv na + 8, 8⟩, ⟨false, nv na + 0x10, 8⟩, ⟨false, nv a.ctx + 8, 8⟩]

/-- The accesses of the scan over `k` records from record `t`. -/
def accScan (m : Bytes) (a : Args) (n : TypeNode) : Nat → Nat → List DataAccess
  | _, 0 => []
  | t, k + 1 => ⟨false, nv ((D m a).fieldAddr (n.element + t)) + 0x18, 8⟩ :: accScan m a n (t + 1) k

theorem accScan_add (m : Bytes) (a : Args) (n : TypeNode) : ∀ k k' t,
    accScan m a n t (k + k') = accScan m a n t k ++ accScan m a n (t + k) k'
  | 0, k', t => by simp [accScan]
  | k + 1, k', t => by
    rw [show k + 1 + k' = (k + k') + 1 by omega]
    simp only [accScan, List.cons_append]
    rw [accScan_add m a n k k' (t + 1), show t + 1 + k = t + (k + 1) by omega]

/-- The accesses of the found tail; `S` the frame base, `fa` the record address. -/
def accFound (S : Val) (a : Args) (fa : Nat) : List DataAccess :=
  [⟨false, nv a.level + 0x18, 8⟩, ⟨false, nv fa + 8, 8⟩, ⟨true, S + 0, 8⟩, ⟨true, S + 8, 8⟩, ⟨true, S + 0x10, 8⟩,
    ⟨false, nv fa + 0, 8⟩, ⟨false, nv a.ctx + 0, 8⟩]

/-- The layout position of record `j` of the container node `n`. -/
def posOf (m : Bytes) (a : Args) (n : TypeNode) (j : Nat) : Nat :=
  (((D m a).field? (n.element + j)).getD default).position

theorem pos_movImmD_step (s : Cpu) (live : s.ms = none) (r : GPR) (v : Val) (len : Nat) :
    X86.step ⟨.mov .d (.reg r) (.imm v), len⟩ s = {s with
      regs := s.regs.set r (v &&& Size.d.mask &&& Size.d.mask), rip := s.rip + BitVec.ofNat 64 len} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Value.writeView,
    Cpu.setRip, Op.lockIllegal, Value.trunc, wellFormed2, Operand.isMem]

theorem pos_accessOf_movImmD (s : Cpu) (len : Nat) (r : GPR) (v : Val) :
    accessOf ⟨.mov .d (.reg r) (.imm v), len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem posCtx (hm : (L m a).mode = modePositions) :
    ∃ n, (D m a).node? a.node = some n ∧ n.kind = kindContainer ∧ n.chunks = chunksSpine ∧
      a.node < (D m a).nodesCount ∧ (L m a).a = (D m a).nodeAddr a.node ∧
      n = nodeAt m ((D m a).nodeAddr a.node) ∧ (L m a).count = (D m a).lastPosition n + 1 ∧
      0 < n.length ∧ n.element + n.length ≤ (D m a).fieldsCount :=
  ChildPositions.pos_facts h.entry hm

/-- The `flags` word of record `t` shifted by 8, as the scan loads it. -/
theorem pos_load (n : TypeNode) (hf : n.element + n.length ≤ (D m a).fieldsCount) {w : Cpu} {t : Nat}
    (S : Scan e m a n w t) (ht : t < n.length) :
    w.mem.readSize .q (w.regs.get .rax + 0x18) >>> 8 = nv (posOf m a n t) := by
  have lay := h.layout
  have hk : n.element + t < (D m a).fieldsCount := by omega
  have fin := h.fieldAddr_in _ hk
  have ks : Keep0 e w.mem := by rw [S.mem]; exact h.keep0_M1
  rw [S.rax, h.desc_u64 ks _ 0x18 fin.1 (by simp; omega)]
  have fp := ChildPositions.flags_pos (m := m) (a := a) n hf t ht
  have hadd : a.desc + (D m a).fieldsOffset + 32 * n.element + 32 * t + 24 = (D m a).fieldAddr (n.element + t) + 24 := by
    unfold Descriptor.fieldAddr fieldStride
    show _ = a.desc + (D m a).fieldsOffset + 32 * (n.element + t) + 24
    omega
  rw [hadd] at fp
  unfold posOf
  rw [← fp, show (0x18 : Val).toNat = 24 from rfl, nv_shr8 _ (u64_lt _ _)]

theorem pos_lt (n : TypeNode) (t : Nat) : posOf m a n t < 2 ^ 64 := by
  unfold posOf Descriptor.field?
  split
  · simp only [Option.getD_some, TypeField.position, fieldAt]
    exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (u64_lt m _)
  · exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (by decide)

/-- The head of a scan turn: the test of RDX and the first jump, for records left. -/
theorem scan_test (n : TypeNode) (hl : n.length < 2 ^ 64)
    {w : Cpu} {t : Nat} (S : Scan e m a n w t) (ht : t < n.length) :
    ∃ tr w2, PA e m a w w2 tr 2 [] ∧ w2.ms = none ∧ w2.mem = w.mem ∧ w2.regs = w.regs ∧
      w2.rip = pcAt e.link 0xba ∧ w2.flags.df = w.flags.df := by
  have r := h.room
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ 104 := by rw [h.depth_sp]; omega
  have hd := S.head
  have t0 : TextLoaded e.link w.mem := by rw [S.mem]; exact h.keep_text (keep_of0 h.keep0_M1)
  have p1 := one_pa e m a 0xb5 (testR .rdx) l181 w S.rip hd.live t0 rfl rfl
    (by simp [testR, accessOf_binRegReg, safeAcc_nil]) (by show _ ≤ _; rw [hd.rsp]; exact dsp)
  have st1 := pos_testRR_step w hd.live .rdx 3
  rw [show testR .rdx = ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩ from rfl, st1] at p1
  generalize hw1 : ({ w with rip := w.rip + BitVec.ofNat 64 3, flags := Flags.logic .q (w.regs.get .rdx) (w.oracle.bits w.oracle.cursor) w.flags, oracle := w.oracle.draw.2 } : Cpu) = w1 at p1
  have l1 : w1.ms = none := by rw [← hw1]; exact hd.live
  have m1 : w1.mem = w.mem := by rw [← hw1]
  have g1 : w1.regs = w.regs := by rw [← hw1]
  have r1 : w1.rip = pcAt e.link 0xb8 := by rw [← hw1]; show w.rip + _ = _; rw [S.rip, pc_next]
  have d1 : w1.flags.df = w.flags.df := by rw [← hw1]; exact df_logic _ _ _ _
  have ne1 : Cc.e.eval w1.flags = false := by
    rw [← hw1]
    show Cc.e.eval (Flags.logic .q (w.regs.get .rdx) _ w.flags) = false
    rw [ssz_value_level.e_logic, S.rdx]
    simp only [decide_eq_false_iff_not]
    intro c
    have := congrArg BitVec.toNat c
    rw [toNat_ofNat_lt (by omega)] at this
    simp at this; omega
  have p2 := jcc_pa_fall e m a 0xb8 .e 0x16 2 l184 w1 r1 l1 (by rw [m1]; exact t0) ne1
    (by show _ ≤ _; rw [g1, hd.rsp]; exact dsp)
  generalize hw2 : ({ w1 with rip := pcAt e.link (0xb8 + 2) } : Cpu) = w2 at p2
  refine ⟨_, w2, (p1.append p2).congr rfl rfl (by simp [testR, accessOf_binRegReg]), ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hw2]; exact l1
  · rw [← hw2]; exact m1
  · rw [← hw2]; exact g1
  · rw [← hw2]
  · rw [← hw2]; exact d1

/-- The load, the compare and the jump of a scan turn. -/
theorem scan_load (n : TypeNode) (hf : n.element + n.length ≤ (D m a).fieldsCount)
    {w : Cpu} {t : Nat} (S : Scan e m a n w t) (ht : t < n.length)
    {w2 : Cpu} (l2 : w2.ms = none) (m2 : w2.mem = w.mem) (g2 : w2.regs = w.regs)
    (r2 : w2.rip = pcAt e.link 0xba) :
    ∃ tr w3, PA e m a w2 w3 tr 3 [⟨false, nv ((D m a).fieldAddr (n.element + t)) + 0x18, 8⟩] ∧ w3.ms = none ∧ w3.mem = w.mem ∧ w3.rip = pcAt e.link 0xc5 ∧
      w3.regs = w.regs.set .rcx (nv (posOf m a n t)) ∧ Cc.e.eval w3.flags = decide (posOf m a n t = idx m a) ∧
      (w3.flags.df = w2.flags.df) := by
  have r := h.room
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ 104 := by rw [h.depth_sp]; omega
  have hd := S.head
  have lay := h.layout
  have hk : n.element + t < (D m a).fieldsCount := by omega
  have fin := h.fieldAddr_in _ hk
  have t0 : TextLoaded e.link w2.mem := by rw [m2, S.mem]; exact h.keep_text (keep_of0 h.keep0_M1)
  have ra : w2.regs.get .rax = nv ((D m a).fieldAddr (n.element + t)) := by rw [g2]; exact S.rax
  have safe : SafeAcc e m a (accessList (observe w2 posLoad)) := by
    rw [posLoad_access w2 l2, ra]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    subst hacc
    simp only
    exact Or.inr (Or.inr (h.desc_safe _ _ fin.1 (by simp; omega) j hj))
  obtain ⟨tr3, p3⟩ := block_pa e m a 0xba posLoad l_posLoad w2 r2
    (posLoad_straight w2 l2 e.link t0)
    (plain_of posLoad (by decide)) safe (fun x hx => by rw [posLoad_rsp w2 l2 x hx, g2]; rw [hd.rsp]; exact dsp)
  obtain ⟨l3, rip3, regs3, mem3, df3, f3, hf3⟩ := posLoad_facts w2 l2
  have ld : plC w2 = nv (posOf m a n t) := by
    have := h.pos_load n hf S ht
    unfold plC
    rw [m2, g2]; exact this
  refine ⟨_, _, p3.congr rfl rfl (by rw [posLoad_access w2 l2, ra]), l3, by rw [mem3, m2], by rw [rip3, r2, pc_next], ?_, ?_, df3⟩
  · rw [regs3, ld, g2]
  · rw [hf3, ssz_value_level.e_sub, ld, g2, hd.r13]
    by_cases c : posOf m a n t = idx m a
    · simp [c]
    · have : nv (posOf m a n t) ≠ nv (idx m a) := fun c' => c (nv_inj (h.pos_lt n t) (u64_lt m a.index) c')
      simp [c, this]

/-- One scan turn at a record whose position is not the index: 9 instructions. -/
theorem scan_turn (n : TypeNode) (hf : n.element + n.length ≤ (D m a).fieldsCount) (hl : n.length < 2 ^ 64)
    {w : Cpu} {t : Nat} (S : Scan e m a n w t) (ht : t < n.length) (hne : posOf m a n t ≠ idx m a) :
    ∃ tr w', PA e m a w w' tr 9 [⟨false, nv ((D m a).fieldAddr (n.element + t)) + 0x18, 8⟩] ∧ Scan e m a n w' (t + 1) := by
  have r := h.room
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ 104 := by rw [h.depth_sp]; omega
  have hd := S.head
  obtain ⟨tr2, w2, p2, l2, m2, g2, r2, d2⟩ := h.scan_test n hl S ht
  obtain ⟨tr3, w3, p3, l3, m3, r3, g3, e3, d3⟩ := h.scan_load n hf S ht l2 m2 g2 r2
  have ne3 : Cc.e.eval w3.flags = false := by rw [e3]; simpa using hne
  have t3 : TextLoaded e.link w3.mem := by rw [m3, S.mem]; exact h.keep_text (keep_of0 h.keep0_M1)
  have rsp3 : w3.regs.get .rsp = SP e := by rw [g3]; simpa using hd.rsp
  have p4 := jcc_pa_fall e m a 0xc5 .e 0x24 2 l197 w3 r3 l3 t3 ne3 (by show _ ≤ _; rw [rsp3]; exact dsp)
  generalize hw4 : ({ w3 with rip := pcAt e.link (0xc5 + 2) } : Cpu) = w4 at p4
  have l4 : w4.ms = none := by rw [← hw4]; exact l3
  have s4 : w4.regs = w3.regs := by rw [← hw4]
  have m4 : w4.mem = w3.mem := by rw [← hw4]
  have r4 : w4.rip = pcAt e.link 0xc7 := by rw [← hw4]
  have d4 : w4.flags.df = w3.flags.df := by rw [← hw4]
  have safe5 : SafeAcc e m a (accessList (observe w4 posAdv)) := by rw [posAdv_access w4 l4]; exact safeAcc_nil e m a
  have rsp4 : w4.regs.get .rsp = SP e := by rw [s4]; exact rsp3
  obtain ⟨tr5, p5⟩ := block_pa e m a 0xc7 posAdv l_posAdv w4 r4
    (posAdv_straight w4 l4 e.link (by rw [m4]; exact t3))
    (plain_of posAdv (by decide)) safe5 (fun x hx => by rw [posAdv_rsp w4 l4 x hx, rsp4]; exact dsp)
  obtain ⟨l5, rip5, regs5, mem5, df5⟩ := posAdv_facts w4 l4
  generalize hw5 : runBlock posAdv w4 = w5 at p5 l5 rip5 regs5 mem5 df5
  have rsp5 : w5.regs.get .rsp = SP e := by
    rw [regs5]; simp [Regs.get_set_ne]; exact rsp4
  have t5 : TextLoaded e.link w5.mem := by rw [mem5, m4]; exact t3
  have p6 := jmp_pa e m a 0xce 0xffffffffffffffe5 2 l206 0xb5 (by decide) (by decide +kernel)
    w5 (by rw [rip5, r4, pc_next]) l5 t5 (by show _ ≤ _; rw [rsp5]; exact dsp) h.adm.valid
  generalize hw6 : ({ w5 with rip := pcAt e.link 0xb5 } : Cpu) = w6 at p6
  have e1 : (nv ((D m a).fieldAddr (n.element + t)) + 0x20 : Val) = nv ((D m a).fieldAddr (n.element + (t + 1))) := by
    rw [show (0x20 : Val) = nv 32 from rfl, nv_add_nat]
    apply congrArg nv
    unfold Descriptor.fieldAddr fieldStride; omega
  have e2 : (nv (n.length - t) - 1 : Val) = nv (n.length - (t + 1)) := by
    have : nv (n.length - t) = nv (n.length - (t + 1)) + 1 := by
      rw [show (1 : Val) = nv 1 from rfl, nv_add_nat]; congr 1; omega
    rw [this, BitVec.add_sub_cancel]
  have G (g : GPR) (n1 : g ≠ .rax) (n2 : g ≠ .rdx) (n3 : g ≠ .rcx) : w6.regs.get g = w.regs.get g := by
    rw [← hw6]
    show w5.regs.get g = _
    rw [regs5, Regs.get_set_ne _ _ _ _ (Ne.symm n2), Regs.get_set_ne _ _ _ _ (Ne.symm n1), s4, g3,
      Regs.get_set_ne _ _ _ _ (Ne.symm n3)]
  have hm6 : w6.mem = M1 e := by rw [← hw6]; show w5.mem = _; rw [mem5, m4, m3]; exact S.mem
  refine ⟨_, w6, ((((p2.append p3).append p4).append p5).append p6).congr rfl rfl (by simp [posAdv_access w4 l4]), ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, hm6, ?_, ?_, ?_⟩⟩
  · rw [← hw6]; exact l5
  · rw [← hw6]; show w5.flags.df = false; rw [df5, d4, d3, d2]; exact hd.df
  · rw [G _ (by decide) (by decide) (by decide)]; exact hd.rsp
  · rw [G _ (by decide) (by decide) (by decide)]; exact hd.rbx
  · rw [G _ (by decide) (by decide) (by decide)]; exact hd.r12
  · rw [G _ (by decide) (by decide) (by decide)]; exact hd.r13
  · rw [G _ (by decide) (by decide) (by decide)]; exact hd.r14
  · rw [G _ (by decide) (by decide) (by decide)]; exact hd.rbp
  · rw [G _ (by decide) (by decide) (by decide)]; exact hd.r15
  · rw [← hw6]
  · rw [← hw6]
    show w5.regs.get .rax = _
    rw [regs5, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_same, s4, g3, Regs.get_set_ne _ _ _ _ (by decide), S.rax, e1]
  · rw [← hw6]
    show w5.regs.get .rdx = _
    rw [regs5, Regs.get_set_same, s4, g3, Regs.get_set_ne _ _ _ _ (by decide), S.rdx, e2]

theorem scan_run (n : TypeNode) (hf : n.element + n.length ≤ (D m a).fieldsCount) (hl : n.length < 2 ^ 64) :
    ∀ k {w : Cpu} {t : Nat}, Scan e m a n w t → t + k ≤ n.length →
      (∀ j, t ≤ j → j < t + k → posOf m a n j ≠ idx m a) →
      ∃ tr w', PA e m a w w' tr (9 * k) (accScan m a n t k) ∧ Scan e m a n w' (t + k)
  | 0, w, t, S, _, _ => ⟨[], w, (PA.nil e m a w).congr rfl rfl rfl, S⟩
  | k + 1, w, t, S, hk, hb => by
    obtain ⟨tr, w', p, S'⟩ := h.scan_turn n hf hl S (by omega) (hb t (Nat.le_refl _) (by omega))
    obtain ⟨tr', w'', p', S''⟩ := scan_run n hf hl k S' (by omega) (fun j h1 h2 => hb j (by omega) (by omega))
    exact ⟨_, w'', (p.append p').congr rfl (by omega) rfl, by rw [show t + (k + 1) = t + 1 + k by omega]; exact S''⟩

/-- The scan turn at the record with the index as position: 6 instructions to label 7. -/
theorem scan_hit (n : TypeNode) (hf : n.element + n.length ≤ (D m a).fieldsCount) (hl : n.length < 2 ^ 64)
    {w : Cpu} {t : Nat} (S : Scan e m a n w t) (ht : t < n.length) (heq : posOf m a n t = idx m a) :
    ∃ tr w', PA e m a w w' tr 6 [⟨false, nv ((D m a).fieldAddr (n.element + t)) + 0x18, 8⟩] ∧ Head e m a w' ∧ w'.mem = M1 e ∧ w'.rip = pcAt e.link 0xeb ∧
      w'.regs.get .rax = nv ((D m a).fieldAddr (n.element + t)) := by
  have r := h.room
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ 104 := by rw [h.depth_sp]; omega
  have hd := S.head
  obtain ⟨tr2, w2, p2, l2, m2, g2, r2, d2⟩ := h.scan_test n hl S ht
  obtain ⟨tr3, w3, p3, l3, m3, r3, g3, e3, d3⟩ := h.scan_load n hf S ht l2 m2 g2 r2
  have eq3 : Cc.e.eval w3.flags = true := by rw [e3]; simpa using heq
  have t3 : TextLoaded e.link w3.mem := by rw [m3, S.mem]; exact h.keep_text (keep_of0 h.keep0_M1)
  have rsp3 : w3.regs.get .rsp = SP e := by rw [g3]; simpa using hd.rsp
  have p4 := jcc_pa_taken e m a 0xc5 .e 0x24 2 l197 0xeb (by decide) (by decide +kernel) w3 r3 l3 t3 eq3
    (by show _ ≤ _; rw [rsp3]; exact dsp) h.adm.valid
  generalize hw4 : ({ w3 with rip := pcAt e.link 0xeb } : Cpu) = w4 at p4
  have G (g : GPR) (n3 : g ≠ .rcx) : w4.regs.get g = w.regs.get g := by
    rw [← hw4]; show w3.regs.get g = _; rw [g3, Regs.get_set_ne _ _ _ _ (Ne.symm n3)]
  refine ⟨_, w4, ((p2.append p3).append p4).congr rfl rfl (by simp), ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [← hw4]; exact l3
  · rw [← hw4]; show w3.flags.df = false; rw [d3, d2]; exact hd.df
  · rw [G _ (by decide)]; exact hd.rsp
  · rw [G _ (by decide)]; exact hd.rbx
  · rw [G _ (by decide)]; exact hd.r12
  · rw [G _ (by decide)]; exact hd.r13
  · rw [G _ (by decide)]; exact hd.r14
  · rw [G _ (by decide)]; exact hd.rbp
  · rw [G _ (by decide)]; exact hd.r15
  · rw [← hw4]; show w3.mem = _; rw [m3]; exact S.mem
  · rw [← hw4]
  · rw [G _ (by decide)]; exact S.rax

/-- The scan past the last record (a gap): the test, the jump, `PATH_INTO_GAP` and the jump to LEAVE. -/
theorem scan_end (n : TypeNode) {w : Cpu} (S : Scan e m a n w n.length) (hl : n.length < 2 ^ 64) :
    ∃ tr w', PA e m a w w' tr 4 [] ∧ w'.ms = none ∧ w'.mem = M1 e ∧ w'.rip = pcAt e.link 0x123 ∧
      w'.regs.get .rsp = SP e ∧ w'.regs.get .rax = nv Status.PATH_INTO_GAP := by
  have r := h.room
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ 104 := by rw [h.depth_sp]; omega
  have hd := S.head
  have t0 : TextLoaded e.link w.mem := by rw [S.mem]; exact h.keep_text (keep_of0 h.keep0_M1)
  have p1 := one_pa e m a 0xb5 (testR .rdx) l181 w S.rip hd.live t0 rfl rfl
    (by simp [testR, accessOf_binRegReg, safeAcc_nil]) (by show _ ≤ _; rw [hd.rsp]; exact dsp)
  have st1 := pos_testRR_step w hd.live .rdx 3
  rw [show testR .rdx = ⟨.bin .test .q (.reg .rdx) (.reg .rdx), 3⟩ from rfl, st1] at p1
  generalize hw1 : ({ w with rip := w.rip + BitVec.ofNat 64 3, flags := Flags.logic .q (w.regs.get .rdx) (w.oracle.bits w.oracle.cursor) w.flags, oracle := w.oracle.draw.2 } : Cpu) = w1 at p1
  have l1 : w1.ms = none := by rw [← hw1]; exact hd.live
  have m1 : w1.mem = w.mem := by rw [← hw1]
  have g1 : w1.regs = w.regs := by rw [← hw1]
  have r1 : w1.rip = pcAt e.link 0xb8 := by rw [← hw1]; show w.rip + _ = _; rw [S.rip, pc_next]
  have eq1 : Cc.e.eval w1.flags = true := by
    rw [← hw1]
    show Cc.e.eval (Flags.logic .q (w.regs.get .rdx) _ w.flags) = true
    rw [ssz_value_level.e_logic, S.rdx, Nat.sub_self]
    decide
  have p2 := jcc_pa_taken e m a 0xb8 .e 0x16 2 l184 0xd0 (by decide) (by decide +kernel) w1 r1 l1 (by rw [m1]; exact t0) eq1
    (by show _ ≤ _; rw [g1, hd.rsp]; exact dsp) h.adm.valid
  generalize hw2 : ({ w1 with rip := pcAt e.link 0xd0 } : Cpu) = w2 at p2
  have l2 : w2.ms = none := by rw [← hw2]; exact l1
  have t2 : TextLoaded e.link w2.mem := by rw [← hw2]; show TextLoaded e.link w1.mem; rw [m1]; exact t0
  have rs2 : w2.regs.get .rsp = SP e := by rw [← hw2]; show w1.regs.get .rsp = _; rw [g1]; exact hd.rsp
  have p3 := one_pa e m a 0xd0 (movImmD .rax 0x1b) l208 w2 (by rw [← hw2]) l2 t2 rfl rfl
    (by simp [movImmD, pos_accessOf_movImmD, safeAcc_nil]) (by show _ ≤ _; rw [rs2]; exact dsp)
  have st3 := pos_movImmD_step w2 l2 .rax 0x1b 5
  rw [show movImmD .rax 0x1b = ⟨.mov .d (.reg .rax) (.imm 0x1b), 5⟩ from rfl, st3] at p3
  generalize hw3 : ({ w2 with regs := w2.regs.set .rax (0x1b &&& Size.d.mask &&& Size.d.mask), rip := w2.rip + BitVec.ofNat 64 5 } : Cpu) = w3 at p3
  have l3 : w3.ms = none := by rw [← hw3]; exact l2
  have t3 : TextLoaded e.link w3.mem := by rw [← hw3]; exact t2
  have rs3 : w3.regs.get .rsp = SP e := by
    rw [← hw3]; show (w2.regs.set .rax _).get .rsp = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact rs2
  have r3 : w3.rip = pcAt e.link 0xd5 := by rw [← hw3]; show w2.rip + _ = _; rw [← hw2]; show pcAt e.link 0xd0 + _ = _; rw [pc_next]
  have p4 := jmp_pa e m a 0xd5 0x4c 2 l213 0x123 (by decide) (by decide +kernel) w3 r3 l3 t3
    (by show _ ≤ _; rw [rs3]; exact dsp) h.adm.valid
  generalize hw4 : ({ w3 with rip := pcAt e.link 0x123 } : Cpu) = w4 at p4
  refine ⟨_, w4, (((p1.append p2).append p3).append p4).congr rfl rfl (by simp [testR, accessOf_binRegReg, pos_accessOf_movImmD, movImmD]), ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hw4]; exact l3
  · rw [← hw4]; show w3.mem = _; rw [← hw3]; show w2.mem = _; rw [← hw2]; show w1.mem = _; rw [m1]; exact S.mem
  · rw [← hw4]
  · rw [← hw4]; exact rs3
  · rw [← hw4]; show w3.regs.get .rax = _; rw [← hw3]; show (w2.regs.set .rax _).get .rax = _
    rw [Regs.get_set_same]; decide

/-- `dispatch2` with its access list. -/
theorem dispatch2A (hm : (L m a).mode ≠ modeFixed) {u0 : Cpu} (hd : Head e m a u0) (mem0 : u0.mem = M1 e)
    (pc0 : u0.rip = pcAt e.link 0x22) (rax0 : u0.regs.get .rax = nv (L m a).mode)
    (ne0 : Cc.ne.eval u0.flags = !decide (nv (L m a).mode = 1)) :
    ∃ tr, PA e m a u0 {u0 with rip := pcAt e.link 0x52, flags := Flags.sub .q (nv (L m a).mode) 2 u0.flags} tr 2 [] := by
  have r := h.room
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ 104 := by rw [h.depth_sp]; omega
  have k0 : Keep0 e u0.mem := by rw [mem0]; exact h.keep0_M1
  have t0 : TextLoaded e.link u0.mem := h.keep_text (keep_of0 k0)
  have hne : Cc.ne.eval u0.flags = true := by
    rw [ne0]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro c; exact hm ((h.mode_eq 1 (by decide)).mp c)
  have p1 := jcc_pa_taken e m a 0x22 .ne 0x2a 2 l34 0x4e (by decide) (by decide +kernel) u0 pc0 hd.live t0 hne
    (by rw [hd.rsp]; exact dsp) h.adm.valid
  set u1 : Cpu := {u0 with rip := pcAt e.link 0x4e}
  have p2 := one_pa e m a 0x4e (cmpI .rax 2) l78 u1 rfl hd.live t0 rfl rfl
    (by simp [cmpI, accessOf_cmpRI, safeAcc_nil]) (by show _ ≤ _; rw [show u1.regs.get .rsp = SP e from hd.rsp]; exact dsp)
  have st : X86.step (cmpI .rax 2) u1 = {u0 with rip := pcAt e.link 0x52, flags := Flags.sub .q (nv (L m a).mode) 2 u0.flags} := by
    rw [cmpI, cmpRegImm_step u1 hd.live]
    show ({u1 with rip := pcAt e.link 0x4e + BitVec.ofNat 64 4, flags := Flags.sub .q (u0.regs.get .rax) 2 u0.flags} : Cpu) = _
    rw [pc_next, rax0]
  rw [st] at p2
  exact ⟨_, (p1.append p2).congr rfl rfl (by simp [cmpI, accessOf_cmpRI])⟩

/-- Offsets 0x22 to 0xb4: the three mode compares and the head; the scan starts at record 0. -/
theorem posStart (n : TypeNode) (hm : (L m a).mode = modePositions) (hi0 : a.node < (D m a).nodesCount)
    (hLa : (L m a).a = (D m a).nodeAddr a.node) (hnode : n = nodeAt m ((D m a).nodeAddr a.node))
    (hfc : n.element + n.length ≤ (D m a).fieldsCount) {u0 : Cpu} (hd : Head e m a u0) (mem0 : u0.mem = M1 e)
    (pc0 : u0.rip = pcAt e.link 0x22) (rax0 : u0.regs.get .rax = nv (L m a).mode)
    (ne0 : Cc.ne.eval u0.flags = !decide (nv (L m a).mode = 1)) :
    ∃ tr s, PA e m a u0 s tr 10 (accPosHead a ((D m a).nodeAddr a.node)) ∧ Scan e m a n s 0 := by
  have r := h.room
  have lf := h.levelFits
  have lay := h.layout
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ 104 := by rw [h.depth_sp]; omega
  have k0 : Keep0 e u0.mem := by rw [mem0]; exact h.keep0_M1
  have t0 : TextLoaded e.link u0.mem := h.keep_text (keep_of0 k0)
  obtain ⟨tr12, p12⟩ := h.dispatch2A (by rw [hm]; decide) hd mem0 pc0 rax0 ne0
  set u2 : Cpu := {u0 with rip := pcAt e.link 0x52, flags := Flags.sub .q (nv (L m a).mode) 2 u0.flags}
  have hne : Cc.ne.eval u2.flags = true := by
    show Cc.ne.eval (Flags.sub .q (nv (L m a).mode) 2 u0.flags) = true
    rw [ne_sub]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro c; have := (h.mode_eq 2 (by decide)).mp c; rw [hm] at this; exact absurd this (by decide)
  have p3 := jcc_pa_taken e m a 0x52 .ne 0x46 2 l82 0x9a (by decide) (by decide +kernel) u2 rfl hd.live t0 hne
    (by show _ ≤ _; rw [show u2.regs.get .rsp = SP e from hd.rsp]; exact dsp) h.adm.valid
  set s2 : Cpu := {u2 with rip := pcAt e.link 0x9a}
  have p4a := one_pa e m a 0x9a (cmpI .rax 4) l154 s2 rfl hd.live t0 rfl rfl
    (by simp [cmpI, accessOf_cmpRI, safeAcc_nil]) (by show _ ≤ _; rw [show s2.regs.get .rsp = SP e from hd.rsp]; exact dsp)
  have st4 : X86.step (cmpI .rax 4) s2 = {s2 with rip := pcAt e.link 0x9e, flags := Flags.sub .q (nv (L m a).mode) 4 s2.flags} := by
    rw [cmpI, cmpRegImm_step s2 hd.live]
    show ({s2 with rip := pcAt e.link 0x9a + BitVec.ofNat 64 4, flags := Flags.sub .q (u0.regs.get .rax) 4 s2.flags} : Cpu) = _
    rw [pc_next, rax0]
  rw [st4] at p4a
  set s3 : Cpu := {s2 with rip := pcAt e.link 0x9e, flags := Flags.sub .q (nv (L m a).mode) 4 s2.flags}
  have hne3 : Cc.ne.eval s3.flags = false := by
    show Cc.ne.eval (Flags.sub .q (nv (L m a).mode) 4 s2.flags) = false
    rw [ne_sub, (h.mode_eq 4 (by decide)).mpr hm]; simp
  have p4b := jcc_pa_fall e m a 0x9e .ne 0x37 2 l158 s3 rfl hd.live t0 hne3
    (by show _ ≤ _; rw [show s3.regs.get .rsp = SP e from hd.rsp]; exact dsp)
  set s : Cpu := {s3 with rip := pcAt e.link (0x9e + 2)}
  have ls : s.ms = none := hd.live
  have rsp : s.regs.get .rsp = SP e := hd.rsp
  have r12 : s.regs.get .r12 = nv a.level := hd.r12
  have rbx : s.regs.get .rbx = nv a.ctx := hd.rbx
  have ks : Keep0 e s.mem := k0
  have nin := h.nodeAddr_in a.node hi0
  have A1 : s.mem.readSize .q (s.regs.get .r12 + 0x10) = nv ((D m a).nodeAddr a.node) := by
    rw [r12, h.level_u64 ks 0x10 (by decide)]; exact congrArg nv hLa
  have hN : phN s = nv ((D m a).nodeAddr a.node) := A1
  have A2 : s.mem.readSize .q (nv ((D m a).nodeAddr a.node) + 0x10) = nv n.element := by
    rw [h.desc_u64 ks _ 0x10 nin.1 (by simp; omega), hnode]; rfl
  have A3 : s.mem.readSize .q (nv ((D m a).nodeAddr a.node) + 8) = nv n.length := by
    rw [h.desc_u64 ks _ 8 nin.1 (by simp; omega), hnode]; rfl
  have A4 : s.mem.readSize .q (s.regs.get .rbx + 8) = nv (a.desc + (D m a).fieldsOffset) := by
    rw [rbx, h.ctx_u64 ks 8 (by decide)]; exact congrArg nv h.ctx_fields
  have hk0 : n.element * 32 < 2 ^ 64 := by
    obtain ⟨l1, l2, l3, l4⟩ := lay
    omega
  have hA : phA s = nv ((D m a).fieldAddr (n.element + 0)) := by
    unfold phA
    rw [hN, A2, A4, shl5 _ hk0, nv_add_nat]
    apply congrArg nv
    unfold Descriptor.fieldAddr fieldStride
    show n.element * 32 + (a.desc + (D m a).fieldsOffset) = (D m a).base + (D m a).fieldsOffset + 32 * (n.element + 0)
    rw [show (D m a).base = a.desc from rfl]; omega
  have safe : SafeAcc e m a (accessList (observe s posHead)) := by
    rw [posHead_access s ls, hN, r12, rbx]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl | rfl | rfl <;> simp only at hj ⊢
    · exact Or.inr (Or.inr (h.level_safe _ (by decide) j hj))
    · exact Or.inr (Or.inr (h.desc_safe _ _ nin.1 (by simp; omega) j hj))
    · exact Or.inr (Or.inr (h.desc_safe _ _ nin.1 (by simp; omega) j hj))
    · exact Or.inr (Or.inr (h.ctx_safe _ (by decide) j hj))
  obtain ⟨l4, rip4, regs4, mem4, df4⟩ := posHead_facts s ls
  obtain ⟨tr4, p4⟩ := block_pa e m a 0xa0 posHead l_posHead s rfl
    (posHead_straight s ls e.link t0) (plain_of posHead (by decide)) safe
    (fun x hx => by rw [posHead_rsp s ls x hx, rsp]; exact dsp)
  set u := runBlock posHead s
  have G (g : GPR) (n1 : g ≠ .rax) (n2 : g ≠ .rcx) (n3 : g ≠ .rdx) : u.regs.get g = u0.regs.get g := by
    show (runBlock posHead s).regs.get g = _
    rw [regs4, Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n3),
      Regs.get_set_ne _ _ _ _ (Ne.symm n2)]
  refine ⟨_, u, ((((p12.append p3).append p4a).append p4b).append p4).congr rfl rfl (by simp [cmpI, accessOf_cmpRI, posHead_access s ls, hN, r12, rbx, accPosHead]), ⟨⟨l4, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · rw [df4]; show (Flags.sub .q _ 4 (Flags.sub .q _ 2 u0.flags)).df = false
    rw [df_sub, df_sub]; exact hd.df
  · rw [G _ (by decide) (by decide) (by decide)]; exact hd.rsp
  · rw [G _ (by decide) (by decide) (by decide)]; exact hd.rbx
  · rw [G _ (by decide) (by decide) (by decide)]; exact hd.r12
  · rw [G _ (by decide) (by decide) (by decide)]; exact hd.r13
  · rw [G _ (by decide) (by decide) (by decide)]; exact hd.r14
  · rw [G _ (by decide) (by decide) (by decide)]; exact hd.rbp
  · rw [G _ (by decide) (by decide) (by decide)]; exact hd.r15
  · rw [mem4]; exact mem0
  · rw [rip4, show s.rip = pcAt e.link 0xa0 from rfl, pc_next]
  · show (runBlock posHead s).regs.get .rax = _
    rw [regs4, Regs.get_set_same, hA]
  · show (runBlock posHead s).regs.get .rdx = _
    rw [regs4, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_same, hN, A3, Nat.sub_zero]

/-- Positions mode at a leaf that is not a gap: the run to label 9. -/
theorem positions (hm : (L m a).mode = modePositions) (hgap : childGap (D m a) (L m a) (idx m a) = false)
    {u0 : Cpu} (hd : Head e m a u0) (mem0 : u0.mem = M1 e)
    (pc0 : u0.rip = pcAt e.link 0x22) (rax0 : u0.regs.get .rax = nv (L m a).mode)
    (ne0 : Cc.ne.eval u0.flags = !decide (nv (L m a).mode = 1)) :
    ∃ n r k tr u, (D m a).node? a.node = some n ∧ n.length = u64At m ((L m a).a + 8) ∧ r < n.length ∧
      posOf m a n r = idx m a ∧ (∀ j, j < r → posOf m a n j ≠ idx m a) ∧ k = 25 + 9 * r ∧
      PA e m a u0 u tr k (accPosHead a ((D m a).nodeAddr a.node) ++ accScan m a n 0 (r + 1) ++
        accFound (SP e) a ((D m a).fieldAddr (n.element + r))) ∧ Ready e m a u := by
  have r := h.room
  have lf := h.levelFits
  have lay := h.layout
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ 104 := by rw [h.depth_sp]; omega
  obtain ⟨n, hn, -, -, hi0, hLa, hnode, -, -, hfc⟩ := h.posCtx hm
  have hlen : n.length = u64At m ((L m a).a + 8) := by rw [hLa, hnode]; rfl
  have hl : n.length < 2 ^ 64 := by rw [hlen]; exact u64_lt m _
  obtain ⟨tr0, s0, p0, S0⟩ := h.posStart n hm hi0 hLa hnode hfc hd mem0 pc0 rax0 ne0
  have nidx : (D m a).nodeIndex (L m a).a = a.node := by rw [hLa]; exact MerkleLevels.nodeIndex_nodeAddr _ _
  obtain ⟨f, hf⟩ := ChildSlot.positionField_of_not_gap (D m a) (L m a) (idx m a) hm hgap
  rw [nidx, hn, Option.getD_some] at hf
  obtain ⟨rr, hrr, hfr, hfp, hbefore⟩ := ChildPositions.positionField_record (D m a) n (idx m a) f hf
  obtain ⟨tr1, w1, p1, S1⟩ := h.scan_run n hfc hl rr S0 (by omega) (fun j _ hj => hbefore j (by omega))
  rw [Nat.zero_add] at S1
  have hpos : posOf m a n rr = idx m a := by unfold posOf; rw [← hfr]; exact hfp
  obtain ⟨tr2, w, p2, hdw, memw, ripw, raxw⟩ := h.scan_hit n hfc hl S1 hrr hpos
  have k0 : Keep0 e w.mem := by rw [memw]; exact h.keep0_M1
  have t0 : TextLoaded e.link w.mem := h.keep_text (keep_of0 k0)
  have kk : n.element + rr < (D m a).fieldsCount := by omega
  have hfield : (D m a).field? (n.element + rr) = some f := by
    unfold Descriptor.field?; rw [if_pos kk]
    have : ((D m a).field? (n.element + rr)).getD default = f := hfr.symm
    unfold Descriptor.field? at this; rw [if_pos kk] at this; simp at this; rw [this]
  have hfa : f = fieldAt m ((D m a).fieldAddr (n.element + rr)) := by
    have := hfield; unfold Descriptor.field? at this; rw [if_pos kk] at this; cases this; rfl
  have cs_eq : cs m a = (f.node, ⟨(L m a).b + f.memOffset, (L m a).b, formPlace⟩) := by
    show ChildSlot.childSlot (D m a) m (L m a) (idx m a) = _
    rw [ChildSlot.childSlot_pos _ m _ _ hm f (by rw [nidx, hn, Option.getD_some]; exact hf)]
  have cw_eq : cw m a = ((L m a).walkI, (L m a).walkV) := by
    show (childLevel (D m a) m (L m a) (idx m a)).2 = _
    rw [ChildSlot.childLevel_pos_walk _ m _ _ hm]
  have isn := ChildShape.child_isNodeAddr_any m a.desc a.node a.slot (L m a) (idx m a) h.hv h.hL h.hmode h.hk hgap
  have fnode : f.node < (D m a).nodesCount := by
    obtain ⟨⟨i, hi, he⟩, _⟩ := isn
    have c1 : (cs m a).1 = f.node := by rw [cs_eq]
    have := congrArg (descriptorAt m a.desc).nodeIndex he
    rw [MerkleLevels.nodeIndex_nodeAddr, MerkleLevels.nodeIndex_nodeAddr] at this
    show f.node < _; rw [← c1]; exact this ▸ hi
  have nw := MerkleWalkBounds.ChildLevel.child_nowrap_pos m a h.entry hm hgap
  rw [show ChildSlot.childSlot (D m a) m (L m a) (idx m a) = cs m a from rfl, cs_eq] at nw
  simp only at nw
  have fin := h.fieldAddr_in _ kk
  have nfin := h.nodeAddr_in f.node fnode
  have rsp : w.regs.get .rsp = SP e := hdw.rsp
  have rbx : w.regs.get .rbx = nv a.ctx := hdw.rbx
  have r12 : w.regs.get .r12 = nv a.level := hdw.r12
  have lw : w.ms = none := hdw.live
  have hC : pfC w = nv (L m a).b := by unfold pfC; rw [r12, h.level_u64 k0 0x18 (by decide)]; rfl
  have F8 : w.mem.readSize .q (w.regs.get .rax + 8) = nv f.memOffset := by
    rw [raxw, h.desc_u64 k0 _ 8 fin.1 (by simp; omega), hfa]; rfl
  have rdxv : w.mem.readSize .q (w.regs.get .rax + 8) + pfC w = nv ((L m a).b + f.memOffset) := by
    rw [F8, hC, nv_add_nat, Nat.add_comm]
  have safe : SafeAcc e m a (accessList (observe w posFound)) := by
    rw [posFound_access w lw, raxw, r12, rbx, rsp]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hj ⊢
    · exact Or.inr (Or.inr (h.level_safe _ (by decide) j hj))
    · exact Or.inr (Or.inr (h.desc_safe _ _ fin.1 (by simp; omega) j hj))
    · exact Or.inl (h.stack_sp _ (by decide) j hj)
    · exact Or.inl (h.stack_sp _ (by decide) j hj)
    · exact Or.inl (h.stack_sp _ (by decide) j hj)
    · exact Or.inr (Or.inr (h.desc_safe _ _ fin.1 (by simp; omega) j hj))
    · exact Or.inr (Or.inr (h.ctx_safe _ (by decide) j hj))
  obtain ⟨l4, rip4, regs4, mem4, df4⟩ := posFound_facts w lw
  obtain ⟨tr4, p4⟩ := block_pa e m a 0xeb posFound l_posFound w ripw
    (posFound_straight w lw e.link t0 (fun d hdm => by
      rw [rsp]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
      rcases hdm with rfl | rfl | rfl <;> exact h.text_sp _ (by decide)))
    (plain_of posFound (by decide)) safe (fun x hx => by rw [posFound_rsp w lw x hx, rsp]; exact dsp)
  have sv : Saved e w.mem := by rw [memw]; exact h.saved_M1
  obtain ⟨k5, s5, sP, sB, sF, other⟩ := h.slot_stores w.mem k0 sv
    (w.mem.readSize .q (w.regs.get .rax + 8) + pfC w) (pfC w) 0
  have mem4' : (runBlock posFound w).mem = ((w.mem.writeSize .q (SP e + 0) (w.mem.readSize .q (w.regs.get .rax + 8) + pfC w)).writeSize .q
      (SP e + 8) (pfC w)).writeSize .q (SP e + 0x10) 0 := by rw [mem4, pfM, rsp]
  rw [← mem4'] at k5 s5 sP sB sF other
  have rsiv : pfN w = nv ((D m a).nodeAddr f.node) := by
    unfold pfN
    rw [show pfM w = (runBlock posFound w).mem from mem4.symm, raxw, h.desc_u64 k5 _ 0 fin.1 (by simp; omega),
      rbx, h.ctx_u64 k5 0 (by decide), show (0 : Val).toNat = 0 from rfl, Nat.add_zero, Nat.add_zero,
      h.ctx_nodes]
    rw [show (0x48 : Val) = nv 72 from rfl, nv_mul_nat, nv_add_nat]
    apply congrArg nv
    rw [hfa]
    show u64At m ((D m a).fieldAddr (n.element + rr)) * 72 + (a.desc + (D m a).nodesOffset) =
      (D m a).base + (D m a).nodesOffset + nodeStride * u64At m ((D m a).fieldAddr (n.element + rr))
    unfold nodeStride; rw [show (D m a).base = a.desc from rfl]; omega
  set u := runBlock posFound w
  have G (g : GPR) (n1 : g ≠ .rcx) (n2 : g ≠ .rdx) (n3 : g ≠ .rsi) : u.regs.get g = w.regs.get g := by
    show (runBlock posFound w).regs.get g = _
    rw [regs4, Regs.get_set_ne _ _ _ _ (Ne.symm n3), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
      Regs.get_set_ne _ _ _ _ (Ne.symm n1)]
  have hpb : (∀ j, j < rr → posOf m a n j ≠ idx m a) := fun j hj => hbefore j hj
  refine ⟨n, rr, 10 + 9 * rr + 6 + 9, _, u, hn, hlen, hrr, hpos, hpb, by omega,
    (((p0.append p1).append p2).append p4).congr rfl (by simp [posFound]) (by
      rw [posFound_access w lw, raxw, r12, rbx, rsp]
      rw [accScan_add m a n rr 1 0]
      simp [accScan, accFound]), ⟨l4, ?_, ?_, hgap, ?_, ?_, ?_, ?_, ?_, ?_, keep_of0 k5, s5,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [df4]; exact hdw.df
  · rw [rip4, ripw, pc_next]
  · rw [G _ (by decide) (by decide) (by decide)]; exact hdw.rsp
  · rw [G _ (by decide) (by decide) (by decide)]; exact hdw.rbx
  · rw [G _ (by decide) (by decide) (by decide)]; exact hdw.r14
  · rw [G _ (by decide) (by decide) (by decide)]; exact hdw.rbp
  · rw [G _ (by decide) (by decide) (by decide)]; exact hdw.r15
  · show (runBlock posFound w).regs.get .rsi = _
    rw [regs4, Regs.get_set_same, rsiv, cs_eq]
  · rw [sP, rdxv, cs_eq, toNat_ofNat_lt nw]
  · rw [sB, hC, cs_eq]; exact toNat_ofNat_lt (u64_lt m (a.level + 24))
  · rw [sF, cs_eq]; rfl
  · rw [other _ (by omega) (h.level_out 64 (by omega)), memw, h.walk_keep0 h.keep0_M1 64 (by omega), cw_eq]; rfl
  · rw [other _ (by omega) (h.level_out 72 (by omega)), memw, h.walk_keep0 h.keep0_M1 72 (by omega), cw_eq]; rfl

end Setup

end Ssz.X86_64.ssz_child_level
