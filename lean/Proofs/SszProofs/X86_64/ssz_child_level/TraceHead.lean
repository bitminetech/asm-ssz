import SszProofs.X86_64.ssz_child_level.Trace

/-! Exact access lists of the head (ENTER, the arguments, the mode compare), the fixed and
the fields mode paths, and the argument block of the call. -/
namespace Ssz.X86_64.ssz_child_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ChildLevel Ssz.Contract.L0 Ssz.Reference
  Ssz.Proofs.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- The accesses of ENTER and the argument block; `R` is the entry RSP. -/
def accHead (R : Val) (a : Args) : List DataAccess :=
  [⟨true, R - 8, 8⟩, ⟨true, R - 16, 8⟩, ⟨true, R - 24, 8⟩, ⟨true, R - 32, 8⟩, ⟨true, R - 40, 8⟩, ⟨true, R - 48, 8⟩,
   ⟨false, nv a.index + 0, 8⟩, ⟨false, nv a.level + 0, 8⟩]

/-- The accesses of the fixed mode path; `S` is the frame base. -/
def accFix (S : Val) (a : Args) : List DataAccess :=
  [⟨false, nv a.level + 0x20, 8⟩, ⟨false, nv a.level + 0x18, 8⟩,
    ⟨true, S + 0, 8⟩, ⟨true, S + 8, 8⟩, ⟨true, S + 0x10, 8⟩, ⟨false, nv a.level + 0x10, 8⟩]

/-- The accesses of the fields mode path: `na` the container node's address, `fa` the
field record's address. -/
def accFld (S : Val) (a : Args) (na fa : Nat) : List DataAccess :=
  [⟨false, nv a.level + 0x10, 8⟩, ⟨false, nv na + 0x10, 8⟩, ⟨false, nv a.ctx + 8, 8⟩,
    ⟨false, nv a.level + 0x18, 8⟩, ⟨false, nv fa + 8, 8⟩,
    ⟨true, S + 0, 8⟩, ⟨true, S + 8, 8⟩, ⟨true, S + 0x10, 8⟩, ⟨false, nv fa + 0, 8⟩, ⟨false, nv a.ctx + 0, 8⟩]

/-- The field index of the child in fields mode. -/
def fieldK (m : Bytes) (a : Args) : Nat := (((D m a).node? a.node).getD default).element + idx m a

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem headT : ∃ tr u, PT e e.cpu u tr 13 (accHead (e.cpu.regs.get .rsp) a) [] ∧ Head e m a u ∧ u.mem = M1 e ∧
    u.rip = pcAt e.link 0x22 ∧ u.regs.get .rax = nv (L m a).mode ∧
    Cc.ne.eval u.flags = !decide (nv (L m a).mode = 1) := by
  obtain ⟨tr, u, p, hd, mem, pc, rax, ne⟩ := h.head
  have r := h.room
  have live := h.adm.live
  obtain ⟨tr1, q1⟩ := block_pt e 0 (enterCode 0x28 4) l_enter e.cpu (by rw [h.adm.pc]; rfl)
    (enter_straight e.cpu live 0x28 4 e.link h.adm.loaded.text (fun d d8 d48 => by
      have : e.cpu.regs.get .rsp - d = nv ((e.cpu.regs.get .rsp).toNat - d.toNat) := by
        rw [← h.rsp_sub d.toNat (by omega)]; simp
      rw [this]; exact h.textApart_stack _ (by omega) (by omega)))
    (enter_plain _ _)
  obtain ⟨l1, rip1, rsp1, g1, mem1⟩ := enter_final e.cpu live 0x28 4
  have k1 : Keep0 e (runBlock (enterCode 0x28 4) e.cpu).mem := by rw [mem1]; exact h.keep0_M1
  have t1 : TextLoaded e.link (runBlock (enterCode 0x28 4) e.cpu).mem := h.keep_text (keep_of0 k1)
  have pc1 : (runBlock (enterCode 0x28 4) e.cpu).rip = pcAt e.link 0x0e := by
    rw [rip1, h.adm.pc]; exact pc_next e.link 0 14
  obtain ⟨tr2, q2⟩ := block_pt e 0x0e pre l_pre _ pc1 (pre_straight _ l1 e.link t1) (plain_of pre (by decide))
  have q := q1.append q2
  rw [enter_access e.cpu live, pre_access _ l1, g1 .rdx (by decide), g1 .rsi (by decide), h.rdx, h.rsi] at q
  exact ⟨tr, u, PT.same p (q.congr rfl rfl rfl rfl), hd, mem, pc, rax, ne⟩

theorem fixedT (hm : (L m a).mode = modeFixed) {u0 : Cpu} (hd : Head e m a u0) (mem0 : u0.mem = M1 e)
    (pc0 : u0.rip = pcAt e.link 0x22) (ne0 : Cc.ne.eval u0.flags = !decide (nv (L m a).mode = 1)) :
    ∃ tr u, PT e u0 u tr 9 (accFix (SP e) a) [] ∧ Ready e m a u := by
  obtain ⟨tr, u, p, rdy⟩ := h.fixed hm hd mem0 pc0 ne0
  have r := h.room
  have k0 : Keep0 e u0.mem := by rw [mem0]; exact h.keep0_M1
  have t0 : TextLoaded e.link u0.mem := h.keep_text (keep_of0 k0)
  have hne : Cc.ne.eval u0.flags = false := by rw [ne0, hm]; rfl
  have q1 := jcc_pt_fall e 0x22 .ne 0x2a 2 l34 u0 pc0 hd.live t0 hne
  set u1 : Cpu := {u0 with rip := pcAt e.link (0x22 + 2)} with hu1
  have l1 : u1.ms = none := hd.live
  obtain ⟨tr2, q2⟩ := block_pt e 0x24 fixB l_fix u1 rfl
    (fix_straight u1 l1 e.link t0 (fun d hdm => by
      rw [show u1.regs.get .rsp = SP e from hd.rsp]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
      rcases hdm with rfl | rfl | rfl <;> exact h.text_sp _ (by decide)))
    (plain_of fixB (by decide))
  obtain ⟨l2, rip2, regs2, mem2, df2⟩ := fix_facts u1 l1
  have sv1 : Saved e u1.mem := by rw [show u1.mem = M1 e from mem0]; exact h.saved_M1
  obtain ⟨k2, -⟩ := h.slot_stores u1.mem k0 sv1 (fixP u1) (fixP u1) 0
  have mem2' : (runBlock fixB u1).mem = ((u1.mem.writeSize .q (SP e + 0) (fixP u1)).writeSize .q (SP e + 8)
      (fixP u1)).writeSize .q (SP e + 0x10) 0 := by rw [mem2, fixM, show u1.regs.get .rsp = SP e from hd.rsp]
  rw [← mem2'] at k2
  have q3 := jmp_pt e 0x49 0xc5 5 l73 0x113 (by decide) (by decide +kernel)
    {runBlock fixB u1 with rip := pcAt e.link 0x49} rfl l2 (h.keep_text (keep_of0 k2)) h.adm.valid
  have e2 : runBlock fixB u1 = {runBlock fixB u1 with rip := pcAt e.link 0x49} := by
    rw [show pcAt e.link 0x49 = (runBlock fixB u1).rip by rw [rip2, show u1.rip = pcAt e.link 0x24 from rfl, pc_next]]
  rw [← e2] at q3
  have q := (q1.append q2).append q3
  rw [fix_access u1 l1, show u1.regs.get .r12 = nv a.level from hd.r12, show u1.regs.get .rsp = SP e from hd.rsp] at q
  exact ⟨tr, u, PT.same p (q.congr rfl rfl rfl rfl), rdy⟩

theorem dispatch2T (hm : (L m a).mode ≠ modeFixed) {u0 : Cpu} (hd : Head e m a u0) (mem0 : u0.mem = M1 e)
    (pc0 : u0.rip = pcAt e.link 0x22) (rax0 : u0.regs.get .rax = nv (L m a).mode)
    (ne0 : Cc.ne.eval u0.flags = !decide (nv (L m a).mode = 1)) :
    ∃ tr, PT e u0 {u0 with rip := pcAt e.link 0x52, flags := Flags.sub .q (nv (L m a).mode) 2 u0.flags} tr 2 [] [] := by
  have k0 : Keep0 e u0.mem := by rw [mem0]; exact h.keep0_M1
  have t0 : TextLoaded e.link u0.mem := h.keep_text (keep_of0 k0)
  have hne : Cc.ne.eval u0.flags = true := by
    rw [ne0]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro c; exact hm ((h.mode_eq 1 (by decide)).mp c)
  have q1 := jcc_pt_taken e 0x22 .ne 0x2a 2 l34 0x4e (by decide) (by decide +kernel) u0 pc0 hd.live t0 hne h.adm.valid
  set u1 : Cpu := {u0 with rip := pcAt e.link 0x4e}
  have q2 := one_pt e 0x4e (cmpI .rax 2) l78 u1 rfl hd.live t0 rfl rfl
  have st : X86.step (cmpI .rax 2) u1 = {u0 with rip := pcAt e.link 0x52, flags := Flags.sub .q (nv (L m a).mode) 2 u0.flags} := by
    rw [cmpI, cmpRegImm_step u1 hd.live]
    show ({u1 with rip := pcAt e.link 0x4e + BitVec.ofNat 64 4, flags := Flags.sub .q (u0.regs.get .rax) 2 u0.flags} : Cpu) = _
    rw [pc_next, rax0]
  rw [st] at q2
  exact ⟨_, (q1.append q2).congr rfl rfl (by simp [cmpI, accessOf_cmpRI]) rfl⟩

theorem fieldsT (hm : (L m a).mode = modeFields) {u0 : Cpu} (hd : Head e m a u0) (mem0 : u0.mem = M1 e)
    (pc0 : u0.rip = pcAt e.link 0x22) (rax0 : u0.regs.get .rax = nv (L m a).mode)
    (ne0 : Cc.ne.eval u0.flags = !decide (nv (L m a).mode = 1)) :
    ∃ tr u, PT e u0 u tr 19 (accFld (SP e) a ((D m a).nodeAddr a.node) ((D m a).fieldAddr (fieldK m a))) [] ∧
      Ready e m a u := by
  obtain ⟨tr, u, p, rdy⟩ := h.fields hm hd mem0 pc0 rax0 ne0
  have r := h.room
  have lay := h.layout
  have k0 : Keep0 e u0.mem := by rw [mem0]; exact h.keep0_M1
  have t0 : TextLoaded e.link u0.mem := h.keep_text (keep_of0 k0)
  obtain ⟨tr12, q12⟩ := h.dispatch2T (by rw [hm]; decide) hd mem0 pc0 rax0 ne0
  set u2 : Cpu := {u0 with rip := pcAt e.link 0x52, flags := Flags.sub .q (nv (L m a).mode) 2 u0.flags}
  have hne : Cc.ne.eval u2.flags = true := by
    show Cc.ne.eval (Flags.sub .q (nv (L m a).mode) 2 u0.flags) = true
    rw [ne_sub]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro c; have := (h.mode_eq 2 (by decide)).mp c; rw [hm] at this; exact absurd this (by decide)
  have q3 := jcc_pt_taken e 0x52 .ne 0x46 2 l82 0x9a (by decide) (by decide +kernel) u2 rfl hd.live t0 hne h.adm.valid
  set s2 : Cpu := {u2 with rip := pcAt e.link 0x9a}
  have q4a := one_pt e 0x9a (cmpI .rax 4) l154 s2 rfl hd.live t0 rfl rfl
  have st4 : X86.step (cmpI .rax 4) s2 = {s2 with rip := pcAt e.link 0x9e, flags := Flags.sub .q (nv (L m a).mode) 4 s2.flags} := by
    rw [cmpI, cmpRegImm_step s2 hd.live]
    show ({s2 with rip := pcAt e.link 0x9a + BitVec.ofNat 64 4, flags := Flags.sub .q (u0.regs.get .rax) 4 s2.flags} : Cpu) = _
    rw [pc_next, rax0]
  rw [st4] at q4a
  set s3 : Cpu := {s2 with rip := pcAt e.link 0x9e, flags := Flags.sub .q (nv (L m a).mode) 4 s2.flags}
  have hne3 : Cc.ne.eval s3.flags = true := by
    show Cc.ne.eval (Flags.sub .q (nv (L m a).mode) 4 s2.flags) = true
    rw [ne_sub]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro c; have := (h.mode_eq 4 (by decide)).mp c; rw [hm] at this; exact absurd this (by decide)
  have q4b := jcc_pt_taken e 0x9e .ne 0x37 2 l158 0xd7 (by decide) (by decide +kernel) s3 rfl hd.live t0 hne3 h.adm.valid
  set s : Cpu := {s3 with rip := pcAt e.link 0xd7}
  have ls : s.ms = none := hd.live
  have rsp : s.regs.get .rsp = SP e := hd.rsp
  have r12 : s.regs.get .r12 = nv a.level := hd.r12
  have r13 : s.regs.get .r13 = nv (idx m a) := hd.r13
  have rbx : s.regs.get .rbx = nv a.ctx := hd.rbx
  have ks : Keep0 e s.mem := k0
  obtain ⟨n, hn, hi0, hLa, hcount, hfc⟩ := h.fields_shape hm
  obtain ⟨-, hnode⟩ := h.node_read a.node n hn
  have hkidx := h.hk
  have hkdef : fieldK m a = n.element + idx m a := by unfold fieldK; rw [hn]; rfl
  have hk : fieldK m a < (D m a).fieldsCount := by rw [hcount] at hkidx; omega
  have fin := h.fieldAddr_in _ hk
  have nin := h.nodeAddr_in a.node hi0
  have A1 : s.mem.readSize .q (s.regs.get .r12 + 0x10) = nv ((D m a).nodeAddr a.node) := by
    rw [r12, h.level_u64 ks 0x10 (by decide)]; exact congrArg nv hLa
  have A2 : s.mem.readSize .q (nv ((D m a).nodeAddr a.node) + 0x10) = nv n.element := by
    rw [h.desc_u64 ks _ 0x10 nin.1 (by simp; omega), hnode]; rfl
  have A3 : s.mem.readSize .q (s.regs.get .rbx + 8) = nv (a.desc + (D m a).fieldsOffset) := by
    rw [rbx, h.ctx_u64 ks 8 (by decide)]; exact congrArg nv h.ctx_fields
  have hA : fldA s = nv ((D m a).fieldAddr (fieldK m a)) := by
    unfold fldA
    rw [A1, A2, A3, r13, nv_add_nat, ← hkdef, shl5 (fieldK m a) (by unfold Descriptor.fieldAddr fieldStride at fin; omega),
      nv_add_nat]
    apply congrArg nv
    show fieldK m a * 32 + (a.desc + (D m a).fieldsOffset) =
      (D m a).base + (D m a).fieldsOffset + fieldStride * fieldK m a
    unfold fieldStride; rw [show (D m a).base = a.desc from rfl]; omega
  obtain ⟨tr4, q4⟩ := block_pt e 0xd7 fldB l_fld s rfl
    (fld_straight s ls e.link t0 (fun d hdm => by
      rw [rsp]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
      rcases hdm with rfl | rfl | rfl <;> exact h.text_sp _ (by decide)))
    (plain_of fldB (by decide))
  have q := (((q12.append q3).append q4a).append q4b).append q4
  rw [fld_access s ls, A1, hA, r12, rbx, rsp] at q
  exact ⟨tr, u, PT.same p (q.congr rfl rfl (by simp [cmpI, accessOf_cmpRI, accFld]) rfl), rdy⟩

theorem toCallT {u : Cpu} (hr : Ready e m a u) : ∃ tr s, PT e u s tr 3 [] [] ∧ AtCall e m a s := by
  obtain ⟨tr, s, p, c⟩ := h.to_call hr
  obtain ⟨tr', q⟩ := block_pt e 0x113 argB l_arg u hr.rip (arg_straight u hr.live e.link (h.keep_text hr.keep))
    (plain_of argB (by decide))
  rw [arg_access u hr.live] at q
  exact ⟨tr, s, PT.same p (q.congr rfl rfl rfl rfl), c⟩

end Setup

end Ssz.X86_64.ssz_child_level
