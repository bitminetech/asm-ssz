import SszProofs.X86_64.ssz_build_proof.PubNext
import SszProofs.X86_64.ssz_build_proof.Mix2
import SszProofs.Reference.FrameProof

/-! The mixin turn of `ssz_build_proof` (offsets 299 to 497) for both runs, the parts before the
`ssz_subtree_root` call: `mix_head_pt`, `mix_test_pt` (exact pieces) and their pairs
`Pr.mix_head`, `Pr.mix_test`. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_level_root (rip_add plain_of)
open Crypto.ARM64.Imported (DataAccess)
open Ssz.X86_64.ssz_child_level (PT)
open EthLib.Serialization.Ssz (lengthWord)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- Offsets 299 to 330 as an exact piece: one read of the branch pointer at `SP + 0x68`. -/
theorem mix_head_pt {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (c : Cr e m a P lv w i s used acc u) (rip : u.rip = pcAt e.link 299)
    (rcx : u.regs.get .rcx = nv (dOf m a - used)) (ul : used < dOf m a) (hmx : (refL m a i s).mixin ≠ 0) :
    ∃ tr v, BPiece e m a u v tr 9 ∧ Mx e m a P lv w i s used acc v ∧ v.rip = pcAt e.link 330 ∧
      v.regs.get .rax = nv (index m a) >>> (dOf m a - used - 1) ∧
      PT e u v tr 9 [⟨false, SP e + 0x68, 8⟩] [] ∧ LvK lv u v := by
  obtain ⟨tr, v, p, mx, rp, rax⟩ := h.mix_head c rip rcx ul hmx
  obtain ⟨t, X⟩ := pt_block e 299 mixB l_mixB u rip (mixB_straight u c.live e.link (h.inv_text c.inv))
    (plain_of _ (by decide))
  have hn : mixB.length = 9 := rfl
  have q := p.pt (X.congr rfl hn rfl rfl)
  have ev := p.pt_end (X.congr rfl hn rfl rfl)
  exact ⟨tr, v, p, mx, rp, rax, q.congr rfl rfl (by rw [mixB_access u c.live, c.rsp]) rfl,
    LvK.of_mem (by rw [ev]; exact (mixB_facts u c.live).2.2.1)⟩

/-- One listed instruction with a `PT`: a piece of one instruction from the `equal` proof with its
access list. -/
theorem pt1 {j : Nat} {i : Instr} (ok : listed bp j [i] = true) {u g : Cpu} {tr : List (Val × Instr)}
    (p : BPiece e m a u g tr 1) (pc : u.rip = pcAt e.link j) (live : u.ms = none)
    (text : TextLoaded e.link u.mem) (r : Crypto.X86_64.isReturn i = false) (c : isCall i = false)
    {A : List DataAccess} (hA : accessOf i u = A) : PT e u g tr 1 A [] :=
  (p.pt (pt_one e j i ok u pc live text r c)).congr rfl rfl hA rfl

/-- `cmp $0, 0x38(%rsp)` with its access list. -/
theorem pass_pt {j : Nat} (l : listed bp j [⟨.bin .cmp .q (.mem {base := some .rsp, disp := 0x38}) (.imm 0x0), 6⟩] = true)
    {u g : Cpu} {tr : List (Val × Instr)} (hu : At e j u) (p : BPiece e m a u g tr 1) :
    PT e u g tr 1 [⟨false, SP e + 0x38, 8⟩] [] :=
  h.pt1 l p hu.rip hu.live hu.text rfl rfl (by simp only [accessOf_cmpMem]; rw [hu.rsp])

/-- A conditional jump with an empty access list. -/
theorem jcc_pt {j len : Nat} {c : Cc} {d : Val} (l : listed bp j [⟨.jcc c d, len⟩] = true)
    {u g : Cpu} {tr : List (Val × Instr)} (hu : At e j u) (p : BPiece e m a u g tr 1) :
    PT e u g tr 1 [] [] :=
  h.pt1 l p hu.rip hu.live hu.text rfl rfl (by simp [accessOf_jcc])

/-- Offsets 330 to 334/403 as an exact piece. -/
theorem mix_test_pt {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (c : Mx e m a P lv w i s used acc u) (rip : u.rip = pcAt e.link 330)
    (rax : u.regs.get .rax = nv (index m a) >>> (dOf m a - used - 1)) :
    ∃ tr v, BPiece e m a u v tr 2 ∧ Mx e m a P lv w i s used acc v ∧
      ((idxBit (index m a) (dOf m a - used - 1) = 0 ∧ v.rip = pcAt e.link 334) ∨
       (idxBit (index m a) (dOf m a - used - 1) = 1 ∧ v.rip = pcAt e.link 403)) ∧ PT e u v tr 2 [] [] ∧
      LvK lv u v := by
  have text := h.inv_text c.inv
  obtain ⟨tr, v, p, mx, hb⟩ := h.mix_test c rip rax
  have q1 := pt_one e 330 testA l_testA u rip c.live text rfl rfl
  have e1 : X86.step testA u = {u with
      rip := u.rip + BitVec.ofNat 64 2,
      flags := Flags.logic .b (u.regs.get .rax &&& Size.b.mask &&& (1#64 &&& Size.b.mask) &&& Size.b.mask)
        (u.oracle.bits u.oracle.cursor) u.flags,
      oracle := u.oracle.draw.2} := ssz_subtree_root.testAl_step u c.live 2
  have l2 : (X86.step testA u).ms = none := by rw [e1]; exact c.live
  have pc2 : (X86.step testA u).rip = pcAt e.link 332 := by rw [e1]; show u.rip + _ = _; rw [rip, pcOf_next]
  have m2 : (X86.step testA u).mem = u.mem := by rw [e1]
  have q3 := pt_one e 332 j332 l_j332 (X86.step testA u) pc2 l2 (by rw [m2]; exact text) rfl rfl
  have qq : PT e u _ _ 2 [] [] := (q1.append q3).congr rfl rfl (by simp [testA, j332, accessOf_binRegImm, accessOf_jcc]) (by simp)
  have ev := p.pt_end qq
  exact ⟨tr, v, p, mx, hb, p.pt qq, LvK.of_mem (by rw [ev]; exact (step_jcc_mem' Cc.ne 0x45 2 _ l2).trans m2)⟩

/-- The accesses of the length-word block `b354` into node `used`. -/
def lenAcc (e : Env) (m : Bytes) (a : Args) (lv used : Nat) : List DataAccess :=
  [⟨false, nv lv + 0x38, 8⟩, ⟨true, nv (nodeAt m a used) + 0, 8⟩, ⟨true, nv (nodeAt m a used) + 8, 8⟩,
    ⟨true, nv (nodeAt m a used) + 0x10, 8⟩, ⟨true, nv (nodeAt m a used) + 0x18, 8⟩]

/-- Pass 1, offsets 354 to 386 as an exact piece. -/
theorem len_store_pt (hb : Big m a) {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (hbig : 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Mx e m a 1 lv w i s used acc u) (rip : u.rip = pcAt e.link 354) :
    ∃ tr v, BPiece e m a u v tr 5 ∧ v.rip = pcAt e.link 386 ∧
      Cr e m a 1 lv w i s (used + 1) (acc ++ [lengthWord (refL m a i s).length]) v ∧
      PT e u v tr 5 (lenAcc e m a lv used) [] ∧ LvK lv u v := by
  obtain ⟨tr, v, p, kb, rp, cv⟩ := h.len_store hb hbig c rip
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, apBS, _⟩ := h.entry
  unfold Fits at bF
  have text := h.inv_text c.inv
  have ul := c.usedLt
  obtain ⟨lo', wq, we⟩ := st_fit c.st
  have wg := LevelState.work_ge h.entry c.st
  have rdxN : u.regs.get .rdx = nv (nodeAt m a used) := c.rdx
  generalize hA : nodeAt m a used = A at rdxN
  have hn : A = a.branch + 24 + 32 * (dOf m a - 1 - used) := by rw [← hA]
  have oLo : a.branch + 24 ≤ A := by omega
  have oHi : A + 32 ≤ a.branch + branchSize m a.branch := by
    rw [hn]
    have : 32 * (dOf m a - 1 - used) + 32 ≤ 32 * dOf m a := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have wB : ∀ t < 32, writable m a (nv (A + t)) := fun t ht =>
    Or.inl (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega)
  have ta (o : Nat) (ho : o + 8 ≤ 32) : TextApart e.link (nv A + BitVec.ofNat 64 o) := by
    rw [← BitVec.ofNat_add]
    exact h.textApart_writable _ (by omega) (fun t ht => by rw [Nat.add_assoc]; exact wB _ (by omega))
  obtain ⟨t, X⟩ := pt_block e 354 b354 l_b354 u rip
    (lenB_straight u c.live e.link text (by rw [rdxN]; exact ta 0 (by omega)) (by rw [rdxN]; exact ta 8 (by omega))
      (by rw [rdxN]; exact ta 16 (by omega)) (by rw [rdxN]; exact ta 24 (by omega)))
    (plain_of _ (by decide))
  have q := p.pt (X.congr rfl (rfl : b354.length = 5) rfl rfl)
  refine ⟨tr, v, p, rp, cv, q.congr rfl rfl ?_ rfl, LvK.of_sb kb⟩
  rw [lenB_access u c.live, rdxN, c.r12, ← hA]
  rfl

/-- A listed straight block with a piece of the same length: an exact piece. -/
theorem blk_pt {j : Nat} {blk : List Instr} (ok : listed bp j blk = true) {u v : Cpu} {tr : List (Val × Instr)}
    (p : BPiece e m a u v tr blk.length) (pc : u.rip = pcAt e.link j) (st : Straight e.link blk u)
    (plain : ∀ i ∈ blk, Crypto.X86_64.isReturn i = false ∧ isCall i = false) {A : List DataAccess}
    (hA : accessList (observe u blk) = A) : PT e u v tr blk.length A [] := by
  obtain ⟨t, X⟩ := pt_block e j blk ok u pc st plain
  exact (p.pt X).congr rfl rfl hA rfl

/-- `mov d(%b), %rax` with its access list. -/
theorem ld_pt {j : Nat} {b : GPR} {d : Val}
    (l : listed bp j [⟨.mov .q (.reg .rax) (.mem {base := some b, disp := d}), 5⟩] = true) {u g : Cpu}
    {tr : List (Val × Instr)} (hu : At e j u) (p : BPiece e m a u g tr 1) {B : Val} (hB : u.regs.get b = B) :
    PT e u g tr 1 [⟨false, B + d, 8⟩] [] :=
  h.pt1 l p hu.rip hu.live hu.text rfl rfl (by rw [accessOf_load, hB])

/-- `cmp d(%b), %rax` with its access list. -/
theorem cmpR_pt {j : Nat} {b : GPR} {d : Val}
    (l : listed bp j [⟨.bin .cmp .q (.reg .rax) (.mem {base := some b, disp := d}), 5⟩] = true) {u g : Cpu}
    {tr : List (Val × Instr)} (hu : At e j u) (p : BPiece e m a u g tr 1) {B : Val} (hB : u.regs.get b = B) :
    PT e u g tr 1 [⟨false, B + d, 8⟩] [] :=
  h.pt1 l p hu.rip hu.live hu.text rfl rfl (by rw [ssz_subtree_root.accessOf_cmpRM, hB])

/-- `cmpq $imm, d(%b)` with its access list. -/
theorem cmpM_pt {j len : Nat} {b : GPR} {d imm : Val}
    (l : listed bp j [⟨.bin .cmp .q (.mem {base := some b, disp := d}) (.imm imm), len⟩] = true) {u g : Cpu}
    {tr : List (Val × Instr)} (hu : At e j u) (p : BPiece e m a u g tr 1) {B : Val} (hB : u.regs.get b = B) :
    PT e u g tr 1 [⟨false, B + d, 8⟩] [] :=
  h.pt1 l p hu.rip hu.live hu.text rfl rfl (by rw [accessOf_cmpMem, hB])

/-- An unconditional jump with an empty access list. -/
theorem jmp_pt {j len : Nat} {d : Val} (l : listed bp j [⟨.jmp (.rel d), len⟩] = true)
    {u g : Cpu} {tr : List (Val × Instr)} (hu : At e j u) (p : BPiece e m a u g tr 1) :
    PT e u g tr 1 [] [] :=
  h.pt1 l p hu.rip hu.live hu.text rfl rfl (by simp [accessOf_jmp])

/-- Offsets 334 to 340/346: the pass check. -/
theorem ml_pre_pt {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (hP : P ≤ 1) (c : Mx e m a P lv w i s used acc u) (rip : u.rip = pcAt e.link 334) :
    ∃ tr v, BPiece e m a u v tr 2 ∧ PT e u v tr 2 [⟨false, SP e + 0x38, 8⟩] [] ∧ LvK lv u v ∧
      ((P = 0 ∧ v.rip = pcAt e.link 497 ∧
          Cr e m a P lv w i s (used + 1) (acc ++ [walkMixinWord (descriptorAt m a.type) (refL m a i s)]) v) ∨
       (P = 1 ∧ v.rip = pcAt e.link 346 ∧ Mx e m a 1 lv w i s used acc v)) := by
  obtain ⟨t1, g1, p1, a1, rg1, mm1, e1, _⟩ := h.pass_cmp hP l_b334 (h.Mx_at c rip) c.pass
  have q1 := h.pass_pt l_b334 (h.Mx_at c rip) p1
  have c1 := c.same a1.live a1.df rg1 mm1
  obtain ⟨t2, g2, p2, l2, pc2, rg2, mm2, fl2⟩ := h.jcc_piece l_j340 (j340_target e.link) (by decide) a1
  have q2 := h.jcc_pt l_j340 a1 p2
  have c2 := c1.same l2 (by rw [fl2]; exact a1.df) rg2 mm2
  rw [e1] at pc2
  have km : LvK lv u g2 := LvK.of_mem (by rw [mm2, mm1])
  by_cases q : P = 0
  · rw [decide_eq_true q, if_pos rfl] at pc2
    exact ⟨_, _, p1.append p2, (q1.append q2).congr rfl rfl (by simp) rfl, km, Or.inl ⟨q, pc2, c2.cr0 q _⟩⟩
  · rw [decide_eq_false q, if_neg (by decide)] at pc2
    have q' : P = 1 := by omega
    subst q'
    exact ⟨_, _, p1.append p2, (q1.append q2).congr rfl rfl (by simp) rfl, km, Or.inr ⟨rfl, pc2, c2⟩⟩

/-- Offsets 346 to 354/388: the mixin value against 1. -/
theorem ml_dis_pt {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (c : Mx e m a 1 lv w i s used acc u) (rip : u.rip = pcAt e.link 346) :
    ∃ tr v, BPiece e m a u v tr 2 ∧ PT e u v tr 2 [⟨false, nv lv + 0x30, 8⟩] [] ∧ LvK lv u v ∧
      (((refL m a i s).mixin = 1 ∧ v.rip = pcAt e.link 354 ∧ Mx e m a 1 lv w i s used acc v) ∨
       ((refL m a i s).mixin = 2 ∧ v.rip = pcAt e.link 388 ∧ Mx e m a 1 lv w i s used acc v)) := by
  obtain ⟨lo', wq, we⟩ := st_fit c.st
  have a0 := h.Mx_at c rip
  obtain ⟨t3, g3, p3, l3, pc3, rg3, mm3, fl3⟩ := h.cmpM_piece l_b346 a0 (fun k hk => by
    rw [c.r12, nv_add, show (0x30 : Val).toNat = 48 from rfl, ← BitVec.ofNat_add]
    exact safe_r (Or.inr (by rw [Nat.add_assoc]; exact h.scr_w _ (by omega) (by omega))))
  have q3 := h.cmpM_pt l_b346 a0 p3 (B := nv lv) c.r12
  have c3 := c.same l3 (by rw [fl3, df_sub]; exact c.df) rg3 mm3
  have a3 := h.Mx_at c3 pc3
  obtain ⟨t4, g4, p4, l4, pc4, rg4, mm4, fl4⟩ := h.jcc_piece l_j352 (j352_target e.link) (by decide) a3
  have q4 := h.jcc_pt l_j352 a3 p4
  have c4 := c3.same l4 (by rw [fl4]; exact c3.df) rg4 mm4
  have ml : (refL m a i s).mixin < 2 ^ 64 := by
    rw [← (lv_fields c.st).2.2.2.1]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have mx : g3.mem.readSize .q (g3.regs.get .r12 + 0x30) = nv (refL m a i s).mixin := by
    rw [rg3, mm3, c.r12, nv_add, show (0x30 : Val).toNat = 48 from rfl, lv_word, (lv_fields c.st).2.2.2.1]
  have z : Cc.ne.eval g3.flags = !decide ((refL m a i s).mixin = 1) := by
    rw [fl3, ssz_get_generalized_index.ne_sub, ← mm3, ← rg3, mx]
    by_cases q2 : (refL m a i s).mixin = 1
    · rw [q2]; simp
    · have : nv (refL m a i s).mixin ≠ 1 := fun e' => q2 (by
        have := congrArg BitVec.toNat e'; rw [toNat_ofNat_lt ml] at this; simpa using this)
      rw [decide_eq_false q2]; simpa using this
  rw [z] at pc4
  have km : LvK lv u g4 := LvK.of_mem (by rw [mm4, mm3])
  have q34 : PT e u g4 _ 2 [⟨false, nv lv + 0x30, 8⟩] [] := (q3.append q4).congr rfl rfl (by simp) rfl
  by_cases q2 : (refL m a i s).mixin = 1
  · rw [decide_eq_true q2, Bool.not_true, if_neg (by decide)] at pc4
    exact ⟨_, _, p3.append p4, q34, km, Or.inl ⟨q2, pc4, c4⟩⟩
  · rw [decide_eq_false q2, Bool.not_false, if_pos rfl] at pc4
    have m2 : (refL m a i s).mixin = 2 := by
      have hle : (refL m a i s).mixin ≤ 2 := (LevelWalk.valueLevel_mixin (descriptorAt m a.type) m i s).1
      have hne : (refL m a i s).mixin ≠ 0 := c.mx0
      omega
    exact ⟨_, _, p3.append p4, q34, km, Or.inr ⟨m2, pc4, c4⟩⟩

/-- Offsets 354 to 497: the length word into node `used` and the jump. -/
theorem ml_len_pt (hb : Big m a) {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (hbig : 24 + 32 * dOf m a ≤ branchSize m a.branch) (hm1 : (refL m a i s).mixin = 1)
    (c : Mx e m a 1 lv w i s used acc u) (rip : u.rip = pcAt e.link 354) :
    ∃ tr v, BPiece e m a u v tr 6 ∧ v.rip = pcAt e.link 497 ∧
      Cr e m a 1 lv w i s (used + 1) (acc ++ [walkMixinWord (descriptorAt m a.type) (refL m a i s)]) v ∧
      PT e u v tr 6 (lenAcc e m a lv used) [] ∧ LvK lv u v := by
  obtain ⟨t3, g3, p3, pc3, c3, q3, k3⟩ := h.len_store_pt hb hbig c rip
  have a3 := h.Cr_at c3 pc3
  obtain ⟨t4, g4, p4, a4, rg4, mm4, fl4⟩ := h.jmp_piece l_j386 (j386_target e.link) (by decide) a3
  have q4 := h.jmp_pt l_j386 a3 p4
  have wm : walkMixinWord (descriptorAt m a.type) (refL m a i s) = lengthWord (refL m a i s).length := by
    unfold walkMixinWord; rw [if_pos (by rw [hm1]; rfl)]
  rw [wm]
  exact ⟨_, _, p3.append p4, a4.rip, c3.same a4.live a4.df (fun g _ => by rw [rg4]) mm4,
    (q3.append q4).congr rfl rfl (by simp) rfl, k3.trans (LvK.of_mem mm4)⟩

/-- Offsets 388 to 396: the arguments of `ssz_active_fields_word`. -/
theorem af_args_pt (hb : Big m a) {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (c : Mx e m a 1 lv w i s used acc u) (hm2 : (refL m a i s).mixin = 2) (rip : u.rip = pcAt e.link 388) :
    ∃ tr v, BPiece e m a u v tr 2 ∧ AtF e m a lv w i s used acc v ∧ PT e u v tr 2 [⟨false, nv lv + 0x10, 8⟩] [] ∧
      LvK lv u v := by
  obtain ⟨tr, v, p, af, mm⟩ := h.af_args hb c hm2 rip
  have text := h.inv_text c.inv
  have q := h.blk_pt l_b388 (blk := b388) p rip (afB_straight u c.live e.link text) (plain_of _ (by decide))
    (A := [⟨false, nv lv + 0x10, 8⟩]) (by rw [afB_access u c.live, c.r12])
  exact ⟨tr, v, p, af, q, LvK.of_mem mm⟩

/-- The accesses of the range block `rightB`. -/
def rightAcc (e : Env) (lv : Nat) : List DataAccess :=
  [⟨true, SP e + 0x20, 8⟩, ⟨false, nv lv + 0x28, 8⟩, ⟨true, SP e + 0x28, 8⟩]

/-- Pass 1, offsets 424 to 460 as an exact piece. -/
theorem right_args_pt (hb : Big m a) {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (hbig : 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Mx e m a 1 lv w i s used acc u) (rip : u.rip = pcAt e.link 424) :
    ∃ tr v, BPiece e m a u v tr 8 ∧ AtS e m a lv w i s used acc 0 (refL m a i s).depth 460 v ∧
      PT e u v tr 8 (rightAcc e lv) [] ∧ LvK lv u v := by
  obtain ⟨tr, v, p, kb, as⟩ := h.right_args hb hbig c rip
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  have rr := h.room
  have text := h.inv_text c.inv
  obtain ⟨lo', wq, we⟩ := st_fit c.st
  have wg := LevelState.work_ge h.entry c.st
  have a20 : u.regs.get .rsp + 0x20 = SP e + BitVec.ofNat 64 32 := by rw [c.rsp]; rfl
  have a28 : u.regs.get .rsp + 0x28 = SP e + BitVec.ofNat 64 40 := by rw [c.rsp]; rfl
  have q := h.blk_pt l_rightB (blk := rightB) p rip
    (rightB_straight u c.live e.link text (by rw [a20, h.sp_add 32 (by omega)]; exact h.textApart_stack _ (by omega) (by omega))
      (by rw [a28, h.sp_add 40 (by omega)]; exact h.textApart_stack _ (by omega) (by omega)))
    (plain_of _ (by decide)) (A := rightAcc e lv) (by rw [rightB_access u c.live, c.rsp, c.r12]; rfl)
  exact ⟨tr, v, p, as, q, LvK.of_sb kb⟩

/-- Offsets 460 to 468/478: the level depth against 64, as an exact piece. -/
theorem right_cmp_pt {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (c : AtS e m a lv w i s used acc 0 (refL m a i s).depth 460 u) :
    ∃ tr v, BPiece e m a u v tr 2 ∧ PT e u v tr 2 [⟨false, nv lv + 0x28, 8⟩] [] ∧ LvK lv u v ∧
      (((refL m a i s).depth ≠ 64 ∧ AtS e m a lv w i s used acc 0 (refL m a i s).depth 468 v) ∨
       ((refL m a i s).depth = 64 ∧ AtS e m a lv w i s used acc 0 (refL m a i s).depth 478 v)) := by
  have text := h.inv_text c.inv
  obtain ⟨lo', wq, we⟩ := st_fit c.st
  have hu : At e 460 u := ⟨c.live, text, c.df, c.rip, c.rsp, c.inv.saved⟩
  obtain ⟨t1, g1, p1, l1, pc1, rg1, mm1, fl1⟩ := h.cmpM_piece l_cmpS hu (by
    intro k hk
    rw [c.r12, show (0x28 : Val) = BitVec.ofNat 64 40 from rfl, nv_add, toNat_ofNat_lt (by omega),
      ← BitVec.ofNat_add]
    exact safe_r (Or.inr (h.scr_w _ (by omega) (by omega))))
  have q1 := h.cmpM_pt l_cmpS hu p1 (B := nv lv) c.r12
  have dl : (refL m a i s).depth < 2 ^ 64 := by
    rw [← (lv_fields c.st).2.2.1]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have z : Cc.e.eval g1.flags = decide ((refL m a i s).depth = 64) := by
    rw [fl1, ssz_get_generalized_index.e_sub, c.r12, nv_add, show (0x28 : Val).toNat = 40 from rfl, lv_word,
      (lv_fields c.st).2.2.1]
    exact decide_eq_decide.mpr (h.nv_eq_iff dl (by decide))
  have d1 : g1.flags.df = false := by rw [fl1, df_sub]; exact c.df
  have hu1 : At e 466 g1 := ⟨l1, by rw [mm1]; exact text, d1, by rw [pc1], by rw [rg1]; exact c.rsp,
    by rw [mm1]; exact c.inv.saved⟩
  obtain ⟨t2, g2, p2, l2, pc2, rg2, mm2, fl2⟩ := h.jcc_piece l_j466 (j466_target e.link) (by decide) hu1
  have q2 := h.jcc_pt l_j466 hu1 p2
  have c2 := c.mv (j' := if Cc.e.eval g1.flags = true then 478 else 466 + 2) l2 (by rw [fl2]; exact d1) pc2
    (by rw [rg2, rg1]) (by rw [mm2, mm1])
  rw [z] at c2
  have km : LvK lv u g2 := LvK.of_mem (by rw [mm2, mm1])
  have q12 : PT e u g2 _ 2 [⟨false, nv lv + 0x28, 8⟩] [] := (q1.append q2).congr rfl rfl (by simp) rfl
  by_cases q : (refL m a i s).depth = 64
  · rw [decide_eq_true q] at c2
    exact ⟨_, _, p1.append p2, q12, km, Or.inr ⟨q, c2⟩⟩
  · rw [decide_eq_false q] at c2
    exact ⟨_, _, p1.append p2, q12, km, Or.inl ⟨q, c2⟩⟩

/-- Offsets 478 to 487: the range depth 0 of the spine from level 0, as an exact piece. -/
theorem zero_depth_pt (hb : Big m a) {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (hbig : 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : AtS e m a lv w i s used acc 0 (refL m a i s).depth 478 u) (hd : (refL m a i s).depth = depthSpine) :
    ∃ tr v, BPiece e m a u v tr 1 ∧ AtP e m a lv w i s used acc 0 0 487 v ∧
      PT e u v tr 1 [⟨true, SP e + 0x28, 8⟩] [] ∧ LvK lv u v := by
  obtain ⟨tr, v, p, cp, kb⟩ := h.zero_depth hb hbig c hd
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  have rr := h.room
  have text := h.inv_text c.inv
  have a28 : u.regs.get .rsp + 0x28 = SP e + BitVec.ofNat 64 40 := by rw [c.rsp]; rfl
  have q := h.blk_pt l_b478 (blk := [b478]) p c.rip
    (zdB_straight u c.live e.link text (by rw [a28, h.sp_add 40 (by omega)]; exact h.textApart_stack _ (by omega) (by omega)))
    (plain_of _ (by decide)) (A := [⟨true, SP e + 0x28, 8⟩]) (by rw [zdB_access u c.live, c.rsp])
  exact ⟨tr, v, p, cp, q, LvK.of_sb kb⟩

/-- A right mixin turn, offsets 403 to 468/478/1265, as exact pieces. -/
theorem mix_right_pt (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (hP : P ≤ 1) (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Mx e m a P lv w i s used acc u) (rip : u.rip = pcAt e.link 403) :
    ∃ tr v,
      (dOf m a - used - 1 ≠ 0 ∧ At e 1265 v ∧ Inv e m a v.mem ∧ BPiece e m a u v tr 2 ∧ PT e u v tr 2 [] [] ∧
        LvK lv u v) ∨
      (dOf m a - used - 1 = 0 ∧ P = 0 ∧ At70 e m a 0 acc v ∧ BPiece e m a u v tr 4 ∧
        PT e u v tr 4 [⟨false, SP e + 0x38, 8⟩] [] ∧ LvK lv u v) ∨
      (dOf m a - used - 1 = 0 ∧ P = 1 ∧ (refL m a i s).depth ≠ 64 ∧
        AtS e m a lv w i s used acc 0 (refL m a i s).depth 468 v ∧
        BPiece e m a u v tr 14 ∧ PT e u v tr 14 (⟨false, SP e + 0x38, 8⟩ :: (rightAcc e lv ++ [⟨false, nv lv + 0x28, 8⟩])) [] ∧
        LvK lv u v) ∨
      (dOf m a - used - 1 = 0 ∧ P = 1 ∧ (refL m a i s).depth = 64 ∧
        AtS e m a lv w i s used acc 0 (refL m a i s).depth 478 v ∧
        BPiece e m a u v tr 14 ∧ PT e u v tr 14 (⟨false, SP e + 0x38, 8⟩ :: (rightAcc e lv ++ [⟨false, nv lv + 0x28, 8⟩])) [] ∧
        LvK lv u v) := by
  have dl := h.d_lt
  have text := h.inv_text c.inv
  have p1 := one_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 403 _ l_b403 u rip c.live text
    rfl rfl (by simp [b403, accessOf_binRegReg, safeAcc_nil]) (by rw [c.rsp]; exact h.dsp)
  have r1 := pt_one e 403 b403 l_b403 u rip c.live text rfl rfl
  have tc : X86.step b403 u = X86.step ⟨.bin .test .q (.reg .rcx) (.reg .rcx), 3⟩ u := rfl
  have e1 := testRR_step u c.live .rcx 3
  generalize hs2 : X86.step b403 u = s2 at p1 r1
  have l2 : s2.ms = none := by rw [← hs2, tc, e1]; exact c.live
  have pc2 : s2.rip = pcAt e.link 406 := by rw [← hs2, tc, e1]; show u.rip + _ = _; rw [rip, pcOf_next]
  have rg2 : s2.regs = u.regs := by rw [← hs2, tc, e1]
  have mm2 : s2.mem = u.mem := by rw [← hs2, tc, e1]
  have d2 : s2.flags.df = false := by
    rw [← hs2, tc, e1]; show (Flags.logic .q _ _ _).df = _; rw [df_logic]; exact c.df
  have ne2 : Cc.ne.eval s2.flags = !decide (dOf m a - used - 1 = 0) := by
    rw [← hs2, tc, e1]; show Cc.ne.eval (Flags.logic .q _ _ _) = _
    rw [ne_e, ssz_value_level.e_logic, c.rcx, show (0 : Val) = nv 0 from rfl]
    exact congrArg (fun b => !b) (decide_eq_decide.mpr (h.nv_eq_iff (by omega) (by omega)))
  have c2 := c.same l2 d2 rg2 mm2
  obtain ⟨t3, s3, p3, l3, pc3, rg3, mm3, fl3⟩ := h.jcc_piece l_j406 (j406_target e.link) (by decide)
    (h.Mx_at c2 pc2)
  have q3 := h.jcc_pt l_j406 (h.Mx_at c2 pc2) p3
  have c3 := c2.same l3 (by rw [fl3]; exact d2) rg3 mm3
  have q13 : PT e u s3 _ 2 [] [] := (r1.append q3).congr rfl rfl (by simp [b403, accessOf_binRegReg]) (by simp)
  rw [ne2] at pc3
  by_cases q : dOf m a - used - 1 = 0
  case neg =>
    rw [decide_eq_false q, Bool.not_false, if_pos rfl] at pc3
    exact ⟨_, _, Or.inl ⟨q, h.Mx_at c3 pc3, c3.inv, p1.append p3, q13, LvK.of_mem (by rw [mm3, mm2])⟩⟩
  rw [decide_eq_true q, Bool.not_true, if_neg (by decide)] at pc3
  obtain ⟨t4, g4, p4, a4, rg4, mm4, e4, _⟩ := h.pass_cmp hP l_b412 (h.Mx_at c3 pc3) c3.pass
  have q4 := h.pass_pt l_b412 (h.Mx_at c3 pc3) p4
  have c4 := c3.same a4.live a4.df rg4 mm4
  obtain ⟨t5, g5, p5, l5, pc5, rg5, mm5, fl5⟩ := h.jcc_piece l_j418 (j418_target e.link) (by decide) a4
  have q5 := h.jcc_pt l_j418 a4 p5
  have c5 := c4.same l5 (by rw [fl5]; exact a4.df) rg5 mm5
  rw [e4] at pc5
  have q1345 : PT e u g5 _ 4 [⟨false, SP e + 0x38, 8⟩] [] :=
    ((q13.append q4).append q5).congr rfl rfl (by simp) (by simp)
  by_cases qP : P = 0
  · rw [decide_eq_true qP, if_pos rfl] at pc5
    subst qP
    exact ⟨_, _, Or.inr (Or.inl ⟨q, rfl,
      ⟨c5.live, c5.df, pc5, c5.rsp, c5.rbx, c5.rbp, c5.r15, c5.inv, c5.pass, c5.head, c5.nodes⟩,
      ((p1.append p3).append p4).append p5, q1345, LvK.of_mem (by rw [mm5, mm4, mm3, mm2])⟩)⟩
  rw [decide_eq_false qP, if_neg (by decide)] at pc5
  have qq : P = 1 := by omega
  subst qq
  obtain ⟨t6, g6, p6, c6, q6, k6⟩ := h.right_args_pt hb (hbig rfl) c5 pc5
  obtain ⟨t7, g7, p7, q7, k7, hc⟩ := h.right_cmp_pt c6
  have pp := ((((p1.append p3).append p4).append p5).append p6).append p7
  have qq' : PT e u g7 _ 14 (⟨false, SP e + 0x38, 8⟩ :: (rightAcc e lv ++ [⟨false, nv lv + 0x28, 8⟩])) [] :=
    ((q1345.append q6).append q7).congr rfl rfl (by simp) (by simp)
  have kk : LvK lv u g7 := ((LvK.of_mem (by rw [mm5, mm4, mm3, mm2])).trans k6).trans k7
  rcases hc with ⟨d7, c7⟩ | ⟨d7, c7⟩
  · exact ⟨_, _, Or.inr (Or.inr (Or.inl ⟨q, rfl, d7, c7, pp, qq', kk⟩))⟩
  · exact ⟨_, _, Or.inr (Or.inr (Or.inr ⟨q, rfl, d7, c7, pp, qq', kk⟩))⟩

end Setup

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

/-- Offsets 299 to 330 in both runs. -/
theorem Pr.mix_head {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc₁ acc₂ : List ByteArray} {u₁ u₂ : Cpu}
    (c₁ : Cr e₁ m₁ a P lv w i s used acc₁ u₁) (c₂ : Cr e₂ m₂ a P lv w i s used acc₂ u₂)
    (lvb : LvB lv u₁ u₂) (rip₁ : u₁.rip = pcAt e₁.link 299) (rip₂ : u₂.rip = pcAt e₂.link 299)
    (rcx₁ : u₁.regs.get .rcx = nv (dOf m₁ a - used)) (rcx₂ : u₂.regs.get .rcx = nv (dOf m₁ a - used))
    (ul : used < dOf m₁ a) (hmx₁ : (refL m₁ a i s).mixin ≠ 0) (hmx₂ : (refL m₂ a i s).mixin ≠ 0) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ Mx e₁ m₁ a P lv w i s used acc₁ v₁ ∧
      Mx e₂ m₂ a P lv w i s used acc₂ v₂ ∧ v₁.rip = pcAt e₁.link 330 ∧ v₂.rip = pcAt e₂.link 330 ∧
      v₁.regs.get .rax = nv (index m₁ a) >>> (dOf m₁ a - used - 1) ∧
      v₂.regs.get .rax = nv (index m₁ a) >>> (dOf m₁ a - used - 1) ∧ LvB lv v₁ v₂ := by
  have dd := pr.dOf_same
  have ii := pr.index_same
  have ul₂ : used < dOf m₂ a := by rw [dd]; exact ul
  have rc₂ : u₂.regs.get .rcx = nv (dOf m₂ a - used) := by rw [dd]; exact rcx₂
  obtain ⟨t₁, v₁, p₁, m₁', r₁, x₁, X₁, k₁⟩ := pr.h₁.mix_head_pt c₁ rip₁ rcx₁ ul hmx₁
  obtain ⟨t₂, v₂, p₂, m₂', r₂, x₂, X₂, k₂⟩ := pr.h₂.mix_head_pt c₂ rip₂ rc₂ ul₂ hmx₂
  rw [dd, ii] at x₂
  refine ⟨v₁, v₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl ?_ rfl), m₁', m₂', r₁, r₂, x₁, x₂, lvb.keep k₁ k₂⟩
  rw [pr.sp_eq]

theorem Pr.nodeAt_same (k : Nat) : nodeAt m₂ a k = nodeAt m₁ a k := by
  show a.branch + 24 + 32 * (dOf m₂ a - 1 - k) = a.branch + 24 + 32 * (dOf m₁ a - 1 - k)
  rw [pr.dOf_same]

/-- Offsets 330 to 334/403 in both runs. -/
theorem Pr.mix_test {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc₁ acc₂ : List ByteArray} {u₁ u₂ : Cpu}
    (c₁ : Mx e₁ m₁ a P lv w i s used acc₁ u₁) (c₂ : Mx e₂ m₂ a P lv w i s used acc₂ u₂)
    (lvb : LvB lv u₁ u₂) (rip₁ : u₁.rip = pcAt e₁.link 330) (rip₂ : u₂.rip = pcAt e₂.link 330)
    (rax₁ : u₁.regs.get .rax = nv (index m₁ a) >>> (dOf m₁ a - used - 1))
    (rax₂ : u₂.regs.get .rax = nv (index m₁ a) >>> (dOf m₁ a - used - 1)) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ Mx e₁ m₁ a P lv w i s used acc₁ v₁ ∧
      Mx e₂ m₂ a P lv w i s used acc₂ v₂ ∧
      ((idxBit (index m₁ a) (dOf m₁ a - used - 1) = 0 ∧ v₁.rip = pcAt e₁.link 334 ∧ v₂.rip = pcAt e₂.link 334) ∨
       (idxBit (index m₁ a) (dOf m₁ a - used - 1) = 1 ∧ v₁.rip = pcAt e₁.link 403 ∧ v₂.rip = pcAt e₂.link 403)) ∧
      LvB lv v₁ v₂ := by
  have dd := pr.dOf_same
  have ii := pr.index_same
  have rx₂ : u₂.regs.get .rax = nv (index m₂ a) >>> (dOf m₂ a - used - 1) := by rw [dd, ii]; exact rax₂
  obtain ⟨t₁, v₁, p₁, x₁, k₁, X₁, K₁⟩ := pr.h₁.mix_test_pt c₁ rip₁ rax₁
  obtain ⟨t₂, v₂, p₂, x₂, k₂, X₂, K₂⟩ := pr.h₂.mix_test_pt c₂ rip₂ rx₂
  rw [dd, ii] at k₂
  refine ⟨v₁, v₂, BTwo.of_pt pr.E X₁ X₂, x₁, x₂, ?_, lvb.keep K₁ K₂⟩
  rcases k₁ with ⟨b₁, r₁⟩ | ⟨b₁, r₁⟩ <;> rcases k₂ with ⟨b₂, r₂⟩ | ⟨b₂, r₂⟩
  · exact Or.inl ⟨b₁, r₁, r₂⟩
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr ⟨b₁, r₁, r₂⟩

theorem Pr.wmw_same {i : Nat} {s : SlotRef} (sa : Frame.SlotAgree m₁ m₂ a.type i s) :
    walkMixinWord (descriptorAt m₂ a.type) (refL m₂ a i s) =
      walkMixinWord (descriptorAt m₁ a.type) (refL m₁ a i s) := by
  rw [pr.refL_same sa]; exact Frame.walkMixinWord_frame sa _

/-- Offsets 334 to 340: the pass check, in both runs. -/
theorem Pr.ml_pre {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc₁ acc₂ : List ByteArray} {u₁ u₂ : Cpu}
    (hP : P ≤ 1) (sa : Frame.SlotAgree m₁ m₂ a.type i s)
    (c₁ : Mx e₁ m₁ a P lv w i s used acc₁ u₁) (c₂ : Mx e₂ m₂ a P lv w i s used acc₂ u₂)
    (lvb : LvB lv u₁ u₂) (rip₁ : u₁.rip = pcAt e₁.link 334) (rip₂ : u₂.rip = pcAt e₂.link 334) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ LvB lv v₁ v₂ ∧
      ((P = 0 ∧ v₁.rip = pcAt e₁.link 497 ∧ v₂.rip = pcAt e₂.link 497 ∧
          Cr e₁ m₁ a P lv w i s (used + 1) (acc₁ ++ [walkMixinWord (descriptorAt m₁ a.type) (refL m₁ a i s)]) v₁ ∧
          Cr e₂ m₂ a P lv w i s (used + 1) (acc₂ ++ [walkMixinWord (descriptorAt m₁ a.type) (refL m₁ a i s)]) v₂) ∨
       (P = 1 ∧ v₁.rip = pcAt e₁.link 346 ∧ v₂.rip = pcAt e₂.link 346 ∧
          Mx e₁ m₁ a 1 lv w i s used acc₁ v₁ ∧ Mx e₂ m₂ a 1 lv w i s used acc₂ v₂)) := by
  obtain ⟨t₁, v₁, p₁, X₁, K₁, k₁⟩ := pr.h₁.ml_pre_pt hP c₁ rip₁
  obtain ⟨t₂, v₂, p₂, X₂, K₂, k₂⟩ := pr.h₂.ml_pre_pt hP c₂ rip₂
  refine ⟨v₁, v₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl (by rw [pr.sp_eq]) rfl), lvb.keep K₁ K₂, ?_⟩
  rcases k₁ with ⟨q₁, r₁, d₁⟩ | ⟨q₁, r₁, d₁⟩ <;> rcases k₂ with ⟨q₂, r₂, d₂⟩ | ⟨q₂, r₂, d₂⟩
  · rw [pr.wmw_same sa] at d₂
    exact Or.inl ⟨q₁, r₁, r₂, d₁, d₂⟩
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr ⟨q₁, r₁, r₂, d₁, d₂⟩

/-- Offsets 346 to 352: the mixin value against 1, in both runs. -/
theorem Pr.ml_dis {lv w i : Nat} {s : SlotRef} {used : Nat} {acc₁ acc₂ : List ByteArray} {u₁ u₂ : Cpu}
    (sa : Frame.SlotAgree m₁ m₂ a.type i s)
    (c₁ : Mx e₁ m₁ a 1 lv w i s used acc₁ u₁) (c₂ : Mx e₂ m₂ a 1 lv w i s used acc₂ u₂)
    (lvb : LvB lv u₁ u₂) (rip₁ : u₁.rip = pcAt e₁.link 346) (rip₂ : u₂.rip = pcAt e₂.link 346) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ LvB lv v₁ v₂ ∧
      (((refL m₁ a i s).mixin = 1 ∧ v₁.rip = pcAt e₁.link 354 ∧ v₂.rip = pcAt e₂.link 354 ∧
          Mx e₁ m₁ a 1 lv w i s used acc₁ v₁ ∧ Mx e₂ m₂ a 1 lv w i s used acc₂ v₂) ∨
       ((refL m₁ a i s).mixin = 2 ∧ v₁.rip = pcAt e₁.link 388 ∧ v₂.rip = pcAt e₂.link 388 ∧
          Mx e₁ m₁ a 1 lv w i s used acc₁ v₁ ∧ Mx e₂ m₂ a 1 lv w i s used acc₂ v₂)) := by
  have rl := pr.refL_same sa
  obtain ⟨t₁, v₁, p₁, X₁, K₁, k₁⟩ := pr.h₁.ml_dis_pt c₁ rip₁
  obtain ⟨t₂, v₂, p₂, X₂, K₂, k₂⟩ := pr.h₂.ml_dis_pt c₂ rip₂
  rw [rl] at k₂
  refine ⟨v₁, v₂, BTwo.of_pt pr.E X₁ X₂, lvb.keep K₁ K₂, ?_⟩
  rcases k₁ with ⟨q₁, r₁, d₁⟩ | ⟨q₁, r₁, d₁⟩ <;> rcases k₂ with ⟨q₂, r₂, d₂⟩ | ⟨q₂, r₂, d₂⟩
  · exact Or.inl ⟨q₁, r₁, r₂, d₁, d₂⟩
  · exfalso; omega
  · exfalso; omega
  · exact Or.inr ⟨q₁, r₁, r₂, d₁, d₂⟩

/-- Offsets 354 to 497: the length word and the jump, in both runs. -/
theorem Pr.ml_len (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc₁ acc₂ : List ByteArray} {u₁ u₂ : Cpu} (sa : Frame.SlotAgree m₁ m₂ a.type i s)
    (hbig₁ : 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch) (hbig₂ : 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch)
    (hm1 : (refL m₁ a i s).mixin = 1)
    (c₁ : Mx e₁ m₁ a 1 lv w i s used acc₁ u₁) (c₂ : Mx e₂ m₂ a 1 lv w i s used acc₂ u₂)
    (lvb : LvB lv u₁ u₂) (rip₁ : u₁.rip = pcAt e₁.link 354) (rip₂ : u₂.rip = pcAt e₂.link 354) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ v₁.rip = pcAt e₁.link 497 ∧ v₂.rip = pcAt e₂.link 497 ∧
      Cr e₁ m₁ a 1 lv w i s (used + 1) (acc₁ ++ [walkMixinWord (descriptorAt m₁ a.type) (refL m₁ a i s)]) v₁ ∧
      Cr e₂ m₂ a 1 lv w i s (used + 1) (acc₂ ++ [walkMixinWord (descriptorAt m₁ a.type) (refL m₁ a i s)]) v₂ ∧
      LvB lv v₁ v₂ := by
  have rl := pr.refL_same sa
  obtain ⟨t₁, v₁, p₁, r₁, d₁, X₁, K₁⟩ := pr.h₁.ml_len_pt hb₁ hbig₁ hm1 c₁ rip₁
  obtain ⟨t₂, v₂, p₂, r₂, d₂, X₂, K₂⟩ := pr.h₂.ml_len_pt hb₂ hbig₂ (by rw [rl]; exact hm1) c₂ rip₂
  rw [pr.wmw_same sa] at d₂
  refine ⟨v₁, v₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl ?_ rfl), r₁, r₂, d₁, d₂, lvb.keep K₁ K₂⟩
  unfold Setup.lenAcc
  rw [pr.nodeAt_same]

/-- Offsets 388 to 396: the arguments of `ssz_active_fields_word`, in both runs. -/
theorem Pr.af_args (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc₁ acc₂ : List ByteArray} {u₁ u₂ : Cpu} (sa : Frame.SlotAgree m₁ m₂ a.type i s)
    (hm2 : (refL m₁ a i s).mixin = 2)
    (c₁ : Mx e₁ m₁ a 1 lv w i s used acc₁ u₁) (c₂ : Mx e₂ m₂ a 1 lv w i s used acc₂ u₂)
    (lvb : LvB lv u₁ u₂) (rip₁ : u₁.rip = pcAt e₁.link 388) (rip₂ : u₂.rip = pcAt e₂.link 388) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ AtF e₁ m₁ a lv w i s used acc₁ v₁ ∧
      AtF e₂ m₂ a lv w i s used acc₂ v₂ ∧ LvB lv v₁ v₂ := by
  have rl := pr.refL_same sa
  obtain ⟨t₁, v₁, p₁, f₁, X₁, K₁⟩ := pr.h₁.af_args_pt hb₁ c₁ hm2 rip₁
  obtain ⟨t₂, v₂, p₂, f₂, X₂, K₂⟩ := pr.h₂.af_args_pt hb₂ c₂ (by rw [rl]; exact hm2) rip₂
  exact ⟨v₁, v₂, BTwo.of_pt pr.E X₁ X₂, f₁, f₂, lvb.keep K₁ K₂⟩

/-- A right mixin turn in both runs (up to the call at 468 or the range store at 478). -/
theorem Pr.mix_right (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc₁ acc₂ : List ByteArray} {u₁ u₂ : Cpu} (hP : P ≤ 1)
    (hbig₁ : P = 1 → 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch)
    (hbig₂ : P = 1 → 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch)
    (sa : Frame.SlotAgree m₁ m₂ a.type i s)
    (c₁ : Mx e₁ m₁ a P lv w i s used acc₁ u₁) (c₂ : Mx e₂ m₂ a P lv w i s used acc₂ u₂)
    (lvb : LvB lv u₁ u₂) (rip₁ : u₁.rip = pcAt e₁.link 403) (rip₂ : u₂.rip = pcAt e₂.link 403) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ LvB lv v₁ v₂ ∧
      ((dOf m₁ a - used - 1 ≠ 0 ∧ At e₁ 1265 v₁ ∧ Inv e₁ m₁ a v₁.mem ∧ At e₂ 1265 v₂ ∧ Inv e₂ m₂ a v₂.mem) ∨
       (dOf m₁ a - used - 1 = 0 ∧ P = 0 ∧ At70 e₁ m₁ a 0 acc₁ v₁ ∧ At70 e₂ m₂ a 0 acc₂ v₂) ∨
       (dOf m₁ a - used - 1 = 0 ∧ P = 1 ∧ (refL m₁ a i s).depth ≠ 64 ∧
         AtS e₁ m₁ a lv w i s used acc₁ 0 (refL m₁ a i s).depth 468 v₁ ∧
         AtS e₂ m₂ a lv w i s used acc₂ 0 (refL m₁ a i s).depth 468 v₂) ∨
       (dOf m₁ a - used - 1 = 0 ∧ P = 1 ∧ (refL m₁ a i s).depth = 64 ∧
         AtS e₁ m₁ a lv w i s used acc₁ 0 (refL m₁ a i s).depth 478 v₁ ∧
         AtS e₂ m₂ a lv w i s used acc₂ 0 (refL m₁ a i s).depth 478 v₂)) := by
  have dd := pr.dOf_same
  have rl := pr.refL_same sa
  obtain ⟨t₁, v₁, k₁⟩ := pr.h₁.mix_right_pt hb₁ hP hbig₁ c₁ rip₁
  obtain ⟨t₂, v₂, k₂⟩ := pr.h₂.mix_right_pt hb₂ hP hbig₂ c₂ rip₂
  rw [dd, rl] at k₂
  rcases k₁ with ⟨q₁, x₁, i₁, -, X₁, K₁⟩ | ⟨q₁, z₁, x₁, -, X₁, K₁⟩ | ⟨q₁, z₁, d₁, x₁, -, X₁, K₁⟩ |
      ⟨q₁, z₁, d₁, x₁, -, X₁, K₁⟩ <;>
    rcases k₂ with ⟨q₂, x₂, i₂, -, X₂, K₂⟩ | ⟨q₂, z₂, x₂, -, X₂, K₂⟩ | ⟨q₂, z₂, d₂, x₂, -, X₂, K₂⟩ |
      ⟨q₂, z₂, d₂, x₂, -, X₂, K₂⟩
  all_goals first | (exfalso; omega) | skip
  · exact ⟨v₁, v₂, BTwo.of_pt pr.E X₁ X₂, lvb.keep K₁ K₂, Or.inl ⟨q₁, x₁, i₁, x₂, i₂⟩⟩
  · exact ⟨v₁, v₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl (by rw [pr.sp_eq]) rfl), lvb.keep K₁ K₂,
      Or.inr (Or.inl ⟨q₁, z₁, x₁, x₂⟩)⟩
  · exact ⟨v₁, v₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl (by unfold Setup.rightAcc; rw [pr.sp_eq]) rfl),
      lvb.keep K₁ K₂, Or.inr (Or.inr (Or.inl ⟨q₁, z₁, d₁, x₁, x₂⟩))⟩
  · exact ⟨v₁, v₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl (by unfold Setup.rightAcc; rw [pr.sp_eq]) rfl),
      lvb.keep K₁ K₂, Or.inr (Or.inr (Or.inr ⟨q₁, z₁, d₁, x₁, x₂⟩))⟩

/-- Offsets 478 to 487: the range depth 0 of the spine, in both runs. -/
theorem Pr.zero_depth (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc₁ acc₂ : List ByteArray} {u₁ u₂ : Cpu} (sa : Frame.SlotAgree m₁ m₂ a.type i s)
    (hbig₁ : 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch) (hbig₂ : 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch)
    (hd : (refL m₁ a i s).depth = depthSpine) (lvb : LvB lv u₁ u₂)
    (c₁ : AtS e₁ m₁ a lv w i s used acc₁ 0 (refL m₁ a i s).depth 478 u₁)
    (c₂ : AtS e₂ m₂ a lv w i s used acc₂ 0 (refL m₁ a i s).depth 478 u₂) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ AtP e₁ m₁ a lv w i s used acc₁ 0 0 487 v₁ ∧
      AtP e₂ m₂ a lv w i s used acc₂ 0 0 487 v₂ ∧ LvB lv v₁ v₂ := by
  have rl := pr.refL_same sa
  obtain ⟨t₁, v₁, p₁, a₁, X₁, K₁⟩ := pr.h₁.zero_depth_pt hb₁ hbig₁ c₁ hd
  obtain ⟨t₂, v₂, p₂, a₂, X₂, K₂⟩ := pr.h₂.zero_depth_pt hb₂ hbig₂ (by rw [rl]; exact c₂) (by rw [rl]; exact hd)
  exact ⟨v₁, v₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl (by rw [pr.sp_eq]) rfl), a₁, a₂,
    lvb.keep K₁ K₂⟩

end

end Ssz.X86_64.ssz_build_proof
