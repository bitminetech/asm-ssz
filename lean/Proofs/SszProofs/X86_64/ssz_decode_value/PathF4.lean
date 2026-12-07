import SszProofs.X86_64.ssz_decode_value.PathF3
import SszProofs.X86_64.ssz_child_level.Trace

/-! Group (f) on x86-64: the head of label 40 (offsets 842 to 894), 11 instructions.

842 `mov 0x10(%r12), %rax` (the node's `element`), 847 `shl $5`, 851 `add 0x8(%rbx), %rax`
(`ctx.fields`), 855 `mov %rax, 0x48(%rsp)` (the first record), 860 to 869 the same for `length`
(RCX = the end of the records), 872 `mov %rcx, 0x68(%rsp)`, 877 `mov (%r13), %rax` and 881
`mov %rax, 0x58(%rsp)` (the start of the encoding), 886 `movq $0, 0x60(%rsp)` (no variable
field yet).

- `PF.fa_eq`: a record address as the context's `fields` word plus 32 times the index.
- `Setup.pf_r12Word`, `pf_rbxWord`, `pf_r13Word`: the node, context and cursor words as reads
  through R12, RBX, R13.
- `Setup.pf_head`: the 11 steps to 895. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_decode_value.PF
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt)
open Crypto.ARM64.Imported (DataAccess)

set_option maxRecDepth 100000

theorem PF.nv_addl (x k : Nat) : nv x + BitVec.ofNat 64 k = nv (x + k) := by rw [← BitVec.ofNat_add]

theorem PF.fa_eq {m : Bytes} {a : Args} (he : entry m a) (k : Nat) :
    PF.fa m a k = ctxFields m a.ctx + 32 * ((nd m a).element + k) := by
  have h2 : ctxFields m a.ctx = a.desc + (descriptorAt m a.desc).fieldsOffset := he.1.2.2.2.2.1
  unfold PF.fa Descriptor.fieldAddr
  have hb : (D m a).base = a.desc := rfl
  have hf : (D m a).fieldsOffset = (descriptorAt m a.desc).fieldsOffset := rfl
  rw [h2, hb, hf]
  simp only [fieldStride]
  try omega

theorem PF.nd_element {m : Bytes} {a : Args} (he : Ssz.Contract.DecodeValue.entry m a) : u64At m (a.node + 16) = (nd m a).element := by
  rw [← node_self he]; rfl

theorem PF.nd_length {m : Bytes} {a : Args} (he : Ssz.Contract.DecodeValue.entry m a) : u64At m (a.node + 8) = (nd m a).length := by
  rw [← node_self he]; rfl

theorem PF.mapped_piece {e : Env} {m : Bytes} {a : Args} {u v : Cpu} {t : List (Val × Instr)}
    (P : DPiece e m a u v t 1) (C : Core e m a u) {j : Nat} {i : Instr}
    (pc : u.rip = pcOf dv e.link j) (code : listed dv j [i] = true) : t.map Prod.snd = [i] := by
  have run := one_run dv member e.link j i code u pc C.fr.live C.fr.text
  obtain rfl := (ssz_child_level.run_unique P.run run P.len).1
  rfl

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem pf_r12Word {u : Cpu} {st : DState} (hc : Core e m a u) (c : CurAt e m a u st) (k : Nat) (hk : k + 8 ≤ 72) :
    u.mem.readSize .q (u.regs.get .r12 + BitVec.ofNat 64 k) = nv (u64At m (a.node + k)) ∧
      ∀ i < 8, Allowed m a false (u.regs.get .r12 + BitVec.ofNat 64 k + BitVec.ofNat 64 i) := by
  have hj := Ssz.Proofs.Reference.DecodeEntry3.nodeIndex_lt_of_entry m a h.entry
  have w := h.pf_nodeWord c hj k hk
  rw [node_self h.entry] at w
  rw [hc.r12, PF.nv_addl]
  refine ⟨w.1, fun i hi => ?_⟩
  have := w.2 i hi
  rwa [PF.nv_addl] at this ⊢

theorem pf_rbxWord {u : Cpu} {st : DState} (hc : Core e m a u) (c : CurAt e m a u st) (k : Nat)
    (hk : k = 0 ∨ k = 8 ∨ k = 0x18) :
    u.mem.readSize .q (u.regs.get .rbx + BitVec.ofNat 64 k) = nv (u64At m (a.ctx + k)) ∧
      ∀ i < 8, Allowed m a false (u.regs.get .rbx + BitVec.ofNat 64 k + BitVec.ofNat 64 i) := by
  have w := h.pf_ctxWord c k hk
  rw [hc.rbx, PF.nv_addl]
  refine ⟨w.1, fun i hi => ?_⟩
  have := w.2 i hi
  rwa [PF.nv_addl] at this ⊢

theorem pf_r13Word {u : Cpu} {st : DState} (hc : Core e m a u) (c : CurAt e m a u st) :
    u.mem.readSize .q (u.regs.get .r13 + 0x0#64) = nv st.pos ∧
      (∀ i < 8, Allowed m a false (u.regs.get .r13 + 0x0#64 + BitVec.ofNat 64 i)) ∧
      u.mem.readSize .q (u.regs.get .r13 + 0x8#64) = nv st.next ∧
      (∀ i < 8, Allowed m a false (u.regs.get .r13 + 0x8#64 + BitVec.ofNat 64 i)) := by
  have w := h.pf_curWord c
  rw [hc.fr.r13, BitVec.add_zero, show (0x8#64 : Val) = BitVec.ofNat 64 8 from rfl, PF.nv_addl]
  exact ⟨w.1, w.2.2.1, w.2.1, w.2.2.2⟩

/-- The initial state of the passes: the frame words as they are. -/
theorem pf_init {u : Cpu} {st : DState} (hc : Core e m a u) (c : CurAt e m a u st) :
    FSt e m a u (fun d => u.mem.readSize .q (nv (rE e - 168 + d))) st :=
  ⟨hc, c, fun _ _ => rfl⟩

set_option maxHeartbeats 8000000 in
/-- 842 to 894: the head of label 40, to label 41 (895) with no field done. -/
theorem pf_head_observed (rs : RegionOffStack e m a) (hk : (nd m a).kind = kindContainer) {u : Cpu} {stf : DState}
    (hc : Core e m a u) (cur : CurAt e m a u stf) (pc : u.rip = pcOf dv e.link 842) :
    ∃ tr s V, DPiece e m a u s tr 11 ∧ FSt e m a s V stf ∧ s.rip = pcOf dv e.link 895 ∧
      V 0x48 = nv (PF.fa m a 0) ∧ V 0x68 = nv (PF.fa m a (nd m a).length) ∧ V 0x58 = nv stf.pos ∧ V 0x60 = 0 ∧
      (∀ g, g ≠ .rax → g ≠ .rcx → s.regs.get g = u.regs.get g) ∧
      tr.map Prod.snd = [i842, i847, i851, i855, i860, i865, i869, i872, i877, i881, i886] ∧
      accessList (observe u (tr.map Prod.snd)) =
        [⟨false, nv a.node + 0x10#64, 8⟩,
          ⟨false, nv a.ctx + 0x8#64, 8⟩,
          ⟨true, SP e + 0x48#64, 8⟩,
          ⟨false, nv a.node + 0x8#64, 8⟩,
          ⟨true, SP e + 0x68#64, 8⟩,
          ⟨false, nv a.cursor + 0#64, 8⟩,
          ⟨true, SP e + 0x58#64, 8⟩,
          ⟨true, SP e + 0x60#64, 8⟩] := by
  have he := h.entry
  obtain ⟨fe1, fe2, fe3, fe4⟩ := PF.fend he hk
  have fa0 : PF.fa m a 0 = ctxFields m a.ctx + 32 * (nd m a).element := by rw [PF.fa_eq he]; simp
  have faL : PF.fa m a (nd m a).length = ctxFields m a.ctx + 32 * ((nd m a).element + (nd m a).length) :=
    PF.fa_eq he _
  have hel : (nd m a).element + (nd m a).length < 2 ^ 59 := fe2
  have hs0 := h.pf_init hc cur
  have live := hc.fr.live
  -- 842: rax := [r12 + 0x10]
  have w1 := h.pf_r12Word hc cur 0x10 (by omega)
  obtain ⟨tr1, s1, p1, F1, rp1, rg1, fl1, mm1⟩ := h.pf_op hs0 (j := 842) i842_l pc rfl rfl
    (h.pf_safe_of (accessOf_load u 5 .rax .r12 0x10#64) (fun k hk => Or.inr (w1.2 k hk)))
    (movLoad_step u live .rax .r12 0x10#64 5) (rk (R := u.regs) (by decide))
  have x1 : s1.regs.get .rax = nv (nd m a).element := by
    rw [rg1, Regs.get_set_same, w1.1, PF.nd_element he]
  have o1 : ∀ g, g ≠ .rax → s1.regs.get g = u.regs.get g := fun g hg => by rw [rg1]; exact rk_other hg
  -- 847: shl $5, rax
  obtain ⟨tr2, s2, p2, F2, rp2, rg2, fl2, mm2⟩ := h.pf_op F1 (j := 847) i847_l rp1 rfl rfl
    (PF.safe_nil (accessOf_shl s1 4 .rax 5#8))
    (shlRI_step s1 F1.core.fr.live .rax 5#8 4 (by decide)) (rk (R := s1.regs) (by decide))
  have x2 : s2.regs.get .rax = nv (32 * (nd m a).element) := by
    rw [rg2, Regs.get_set_same, x1]; exact PF.shl5 _ (by omega)
  have o2 : ∀ g, g ≠ .rax → s2.regs.get g = u.regs.get g := fun g hg => by rw [rg2, rk_other hg, o1 g hg]
  -- 851: rax += [rbx + 8]
  have w3 := h.pf_rbxWord F2.core F2.cur 8 (Or.inr (Or.inl rfl))
  obtain ⟨tr3, s3, p3, F3, rp3, rg3, fl3, mm3⟩ := h.pf_op F2 (j := 851) i851_l rp2 rfl rfl
    (h.pf_safe_of (accessOf_addRMd s2 4 .rax .rbx 0x8#64) (fun k hk => Or.inr (w3.2 k hk)))
    (addRMd_step s2 F2.core.fr.live .rax .rbx 0x8#64 4) (rk (R := s2.regs) (by decide))
  have x3 : s3.regs.get .rax = nv (PF.fa m a 0) := by
    rw [rg3, Regs.get_set_same, x2, w3.1, fa0, ← BitVec.ofNat_add]
    show nv (32 * (nd m a).element + u64At m (a.ctx + 8)) = nv (u64At m (a.ctx + 8) + 32 * (nd m a).element)
    rw [Nat.add_comm]
  have o3 : ∀ g, g ≠ .rax → s3.regs.get g = u.regs.get g := fun g hg => by rw [rg3, rk_other hg, o2 g hg]
  -- 855: [SP + 0x48] := rax
  obtain ⟨tr4, s4, p4, F4, rp4, rg4, fl4, mm4⟩ := h.pf_stR rs F3 (j := 855) (len := 5) (d := 0x48) (by decide) i855_l rp3
  have o4 : ∀ g, g ≠ .rax → s4.regs.get g = u.regs.get g := fun g hg => by rw [rg4, o3 g hg]
  have x4 : s4.regs.get .rax = nv (PF.fa m a 0) := by rw [rg4, x3]
  -- 860: rcx := [r12 + 8]
  have w5 := h.pf_r12Word F4.core F4.cur 8 (by omega)
  obtain ⟨tr5, s5, p5, F5, rp5, rg5, fl5, mm5⟩ := h.pf_op F4 (j := 860) i860_l rp4 rfl rfl
    (h.pf_safe_of (accessOf_load s4 5 .rcx .r12 0x8#64) (fun k hk => Or.inr (w5.2 k hk)))
    (movLoad_step s4 F4.core.fr.live .rcx .r12 0x8#64 5) (rk (R := s4.regs) (by decide))
  have x5 : s5.regs.get .rcx = nv (nd m a).length := by
    rw [rg5, Regs.get_set_same, w5.1, PF.nd_length he]
  have o5 : ∀ g, g ≠ .rax → g ≠ .rcx → s5.regs.get g = u.regs.get g := fun g hg hg' => by
    rw [rg5, rk_other hg', o4 g hg]
  have y5 : s5.regs.get .rax = nv (PF.fa m a 0) := by rw [rg5, rk_other (by decide), x4]
  -- 865: shl $5, rcx
  obtain ⟨tr6, s6, p6, F6, rp6, rg6, fl6, mm6⟩ := h.pf_op F5 (j := 865) i865_l rp5 rfl rfl
    (PF.safe_nil (accessOf_shl s5 4 .rcx 5#8))
    (shlRI_step s5 F5.core.fr.live .rcx 5#8 4 (by decide)) (rk (R := s5.regs) (by decide))
  have x6 : s6.regs.get .rcx = nv (32 * (nd m a).length) := by
    rw [rg6, Regs.get_set_same, x5]; exact PF.shl5 _ (by omega)
  have y6 : s6.regs.get .rax = nv (PF.fa m a 0) := by rw [rg6, rk_other (by decide), y5]
  have o6 : ∀ g, g ≠ .rax → g ≠ .rcx → s6.regs.get g = u.regs.get g := fun g hg hg' => by
    rw [rg6, rk_other hg', o5 g hg hg']
  -- 869: rcx += rax
  obtain ⟨tr7, s7, p7, F7, rp7, rg7, fl7, mm7⟩ := h.pf_op F6 (j := 869) i869_l rp6 rfl rfl
    (PF.safe_nil (accessOf_binRegReg s6 3 .add .q .rcx .rax))
    (addRR_step s6 F6.core.fr.live .rcx .rax 3) (rk (R := s6.regs) (by decide))
  have x7 : s7.regs.get .rcx = nv (PF.fa m a (nd m a).length) := by
    rw [rg7, Regs.get_set_same, x6, y6, ← BitVec.ofNat_add, faL, fa0]
    have e1 : 32 * (nd m a).length + (ctxFields m a.ctx + 32 * (nd m a).element) =
        ctxFields m a.ctx + 32 * ((nd m a).element + (nd m a).length) := by omega
    rw [e1]
  have y7 : s7.regs.get .rax = nv (PF.fa m a 0) := by rw [rg7, rk_other (by decide), y6]
  have o7 : ∀ g, g ≠ .rax → g ≠ .rcx → s7.regs.get g = u.regs.get g := fun g hg hg' => by
    rw [rg7, rk_other hg', o6 g hg hg']
  -- 872: [SP + 0x68] := rcx
  obtain ⟨tr8, s8, p8, F8, rp8, rg8, fl8, mm8⟩ := h.pf_stR rs F7 (j := 872) (len := 5) (d := 0x68) (by decide) i872_l rp7
  have x8 : s8.regs.get .rcx = nv (PF.fa m a (nd m a).length) := by rw [rg8, x7]
  have o8 : ∀ g, g ≠ .rax → g ≠ .rcx → s8.regs.get g = u.regs.get g := fun g hg hg' => by rw [rg8, o7 g hg hg']
  -- 877: rax := [r13]
  have w9 := h.pf_r13Word F8.core F8.cur
  obtain ⟨tr9, s9, p9, F9, rp9, rg9, fl9, mm9⟩ := h.pf_op F8 (j := 877) i877_l rp8 rfl rfl
    (h.pf_safe_of (accessOf_load s8 4 .rax .r13 0x0#64) (fun k hk => Or.inr (w9.2.1 k hk)))
    (movLoad_step s8 F8.core.fr.live .rax .r13 0x0#64 4) (rk (R := s8.regs) (by decide))
  have x9 : s9.regs.get .rax = nv stf.pos := by rw [rg9, Regs.get_set_same, w9.1]
  have o9 : ∀ g, g ≠ .rax → g ≠ .rcx → s9.regs.get g = u.regs.get g := fun g hg hg' => by
    rw [rg9, rk_other hg, o8 g hg hg']
  -- 881: [SP + 0x58] := rax
  obtain ⟨tr10, s10, p10, F10, rp10, rg10, fl10, mm10⟩ := h.pf_stR rs F9 (j := 881) (len := 5) (d := 0x58) (by decide)
    i881_l rp9
  have o10 : ∀ g, g ≠ .rax → g ≠ .rcx → s10.regs.get g = u.regs.get g := fun g hg hg' => by
    rw [rg10, o9 g hg hg']
  -- 886: [SP + 0x60] := 0
  obtain ⟨tr11, s11, p11, F11, rp11, rg11, fl11, mm11⟩ := h.pf_stI rs F10 (j := 886) (len := 9) (d := 0x60) (w := 0#64)
    (by decide) i886_l rp10
  have code1 := PF.mapped_piece p1 hc pc i842_l
  have acc1 : accessList (observe u (tr1.map Prod.snd)) = [⟨false, nv a.node + 0x10#64, 8⟩] := by
    simp [code1, observe, accessList, accessOf_load, hc.r12]
  have code2 := PF.mapped_piece p2 F1.core rp1 i847_l
  have acc2 : accessList (observe s1 (tr2.map Prod.snd)) = [] := by
    simp [code2, observe, accessList, accessOf_shl]
  have code3 := PF.mapped_piece p3 F2.core rp2 i851_l
  have acc3 : accessList (observe s2 (tr3.map Prod.snd)) = [⟨false, nv a.ctx + 0x8#64, 8⟩] := by
    simp [code3, observe, accessList, accessOf_addRMd, F2.core.rbx]
  have code4 := PF.mapped_piece p4 F3.core rp3 i855_l
  have acc4 : accessList (observe s3 (tr4.map Prod.snd)) = [⟨true, SP e + 0x48#64, 8⟩] := by
    simp [code4, observe, accessList, accessOf_store, F3.core.fr.rsp]
  have code5 := PF.mapped_piece p5 F4.core rp4 i860_l
  have acc5 : accessList (observe s4 (tr5.map Prod.snd)) = [⟨false, nv a.node + 0x8#64, 8⟩] := by
    simp [code5, observe, accessList, accessOf_load, F4.core.r12]
  have code6 := PF.mapped_piece p6 F5.core rp5 i865_l
  have acc6 : accessList (observe s5 (tr6.map Prod.snd)) = [] := by
    simp [code6, observe, accessList, accessOf_shl]
  have code7 := PF.mapped_piece p7 F6.core rp6 i869_l
  have acc7 : accessList (observe s6 (tr7.map Prod.snd)) = [] := by
    simp [code7, observe, accessList, accessOf_binRegReg]
  have code8 := PF.mapped_piece p8 F7.core rp7 i872_l
  have acc8 : accessList (observe s7 (tr8.map Prod.snd)) = [⟨true, SP e + 0x68#64, 8⟩] := by
    simp [code8, observe, accessList, accessOf_store, F7.core.fr.rsp]
  have code9 := PF.mapped_piece p9 F8.core rp8 i877_l
  have acc9 : accessList (observe s8 (tr9.map Prod.snd)) = [⟨false, nv a.cursor + 0#64, 8⟩] := by
    simp [code9, observe, accessList, accessOf_load, F8.core.fr.r13]
  have code10 := PF.mapped_piece p10 F9.core rp9 i881_l
  have acc10 : accessList (observe s9 (tr10.map Prod.snd)) = [⟨true, SP e + 0x58#64, 8⟩] := by
    simp [code10, observe, accessList, accessOf_store, F9.core.fr.rsp]
  have code11 := PF.mapped_piece p11 F10.core rp10 i886_l
  have acc11 : accessList (observe s10 (tr11.map Prod.snd)) = [⟨true, SP e + 0x60#64, 8⟩] := by
    simp [code11, observe, accessList, accessOf_stImm, F10.core.fr.rsp]
  have observed2 := piece_access_append p1 p2 acc1 acc2
  have front2 := p1.append p2
  have observed3 := piece_access_append front2 p3 observed2 acc3
  have front3 := front2.append p3
  have observed4 := piece_access_append front3 p4 observed3 acc4
  have front4 := front3.append p4
  have observed5 := piece_access_append front4 p5 observed4 acc5
  have front5 := front4.append p5
  have observed6 := piece_access_append front5 p6 observed5 acc6
  have front6 := front5.append p6
  have observed7 := piece_access_append front6 p7 observed6 acc7
  have front7 := front6.append p7
  have observed8 := piece_access_append front7 p8 observed7 acc8
  have front8 := front7.append p8
  have observed9 := piece_access_append front8 p9 observed8 acc9
  have front9 := front8.append p9
  have observed10 := piece_access_append front9 p10 observed9 acc10
  have front10 := front9.append p10
  have observed11 := piece_access_append front10 p11 observed10 acc11
  have front11 := front10.append p11
  refine ⟨_, s11, _, front11, F11, rp11, ?_, ?_, ?_, ?_,
    fun g hg hg' => by rw [rg11, o10 g hg hg'], ?_, ?_⟩
  · simp [upd]; exact x3
  · simp [upd]; exact x7
  · simp [upd]; exact x9
  · exact upd_same _ _ _
  · change ((((((((((tr1 ++ tr2) ++ tr3) ++ tr4) ++ tr5) ++ tr6) ++ tr7) ++ tr8) ++ tr9) ++ tr10) ++ tr11).map Prod.snd = _
    simp only [List.map_append, code1, code2, code3, code4, code5, code6, code7, code8, code9, code10, code11,
      List.cons_append, List.nil_append]
  · simpa only [List.append_nil, List.nil_append, List.cons_append] using observed11

theorem pf_head (rs : RegionOffStack e m a) (hk : (nd m a).kind = kindContainer) {u : Cpu} {stf : DState}
    (hc : Core e m a u) (cur : CurAt e m a u stf) (pc : u.rip = pcOf dv e.link 842) :
    ∃ tr s V, DPiece e m a u s tr 11 ∧ FSt e m a s V stf ∧ s.rip = pcOf dv e.link 895 ∧
      V 0x48 = nv (PF.fa m a 0) ∧ V 0x68 = nv (PF.fa m a (nd m a).length) ∧ V 0x58 = nv stf.pos ∧ V 0x60 = 0 ∧
      (∀ g, g ≠ .rax → g ≠ .rcx → s.regs.get g = u.regs.get g) := by
  obtain ⟨tr, s, V, P, F, ip, a0, aend, apos, zero, regs, _, _⟩ := h.pf_head_observed rs hk hc cur pc
  exact ⟨tr, s, V, P, F, ip, a0, aend, apos, zero, regs⟩

end Setup

end Ssz.X86_64.ssz_decode_value
