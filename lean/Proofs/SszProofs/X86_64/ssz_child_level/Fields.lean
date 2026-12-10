import SszProofs.X86_64.ssz_child_level.Desc

/-! The fields mode path of `ssz_child_level`: offsets 0x22 to 0x113 (labels 2, 5, 6). -/
namespace Ssz.X86_64.ssz_child_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ChildLevel Ssz.Contract.L0 Ssz.Reference
  Ssz.Proofs.Reference
open Crypto.ARM64.Imported (DataAccess)

theorem shl5 (k : Nat) (hk : k * 32 < 2 ^ 64) : nv k <<< 5 = nv (k * 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, toNat_ofNat_lt (by omega), toNat_ofNat_lt hk, Nat.shiftLeft_eq]
  exact Nat.mod_eq_of_lt (by omega)

theorem nv_add_nat (x y : Nat) : nv x + nv y = nv (x + y) := (BitVec.ofNat_add x y).symm

theorem nv_mul_nat (x y : Nat) : nv x * nv y = nv (x * y) := (BitVec.ofNat_mul x y).symm

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem node_read (i : Nat) (n : TypeNode) (hn : (D m a).node? i = some n) :
    i < (D m a).nodesCount ∧ n = nodeAt m ((D m a).nodeAddr i) := by
  unfold Descriptor.node? at hn
  split at hn
  · rename_i hi; cases hn; exact ⟨hi, rfl⟩
  · cases hn

theorem nodeAddr_in (i : Nat) (hi : i < (D m a).nodesCount) :
    a.desc ≤ (D m a).nodeAddr i ∧ (D m a).nodeAddr i + 72 ≤ a.desc + (D m a).size := by
  obtain ⟨l1, l2, l3, l4⟩ := h.layout
  have : (D m a).base = a.desc := rfl
  unfold Descriptor.nodeAddr nodeStride
  constructor
  · omega
  · have : 72 * i + 72 ≤ 72 * (D m a).nodesCount := by omega
    omega

theorem fieldAddr_in (k : Nat) (hk : k < (D m a).fieldsCount) :
    a.desc ≤ (D m a).fieldAddr k ∧ (D m a).fieldAddr k + 32 ≤ a.desc + (D m a).size := by
  obtain ⟨l1, l2, l3, l4⟩ := h.layout
  have : (D m a).base = a.desc := rfl
  unfold Descriptor.fieldAddr fieldStride
  constructor
  · omega
  · have : 32 * k + 32 ≤ 32 * (D m a).fieldsCount := by omega
    omega

theorem fields (hm : (L m a).mode = modeFields) {u0 : Cpu} (hd : Head e m a u0) (mem0 : u0.mem = M1 e)
    (pc0 : u0.rip = pcAt e.link 0x22) (rax0 : u0.regs.get .rax = nv (L m a).mode)
    (ne0 : Cc.ne.eval u0.flags = !decide (nv (L m a).mode = 1)) :
    ∃ tr u, Piece e m a u0 u tr 19 ∧ Ready e m a u := by
  have r := h.room
  have lf := h.levelFits
  have lay := h.layout
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ 104 := by rw [h.depth_sp]; omega
  have k0 : Keep0 e u0.mem := by rw [mem0]; exact h.keep0_M1
  have t0 : TextLoaded e.link u0.mem := h.keep_text (keep_of0 k0)
  obtain ⟨tr12, p12⟩ := h.dispatch2 (by rw [hm]; decide) hd mem0 pc0 rax0 ne0
  set u2 : Cpu := {u0 with rip := pcAt e.link 0x52, flags := Flags.sub .q (nv (L m a).mode) 2 u0.flags}
  have hne : Cc.ne.eval u2.flags = true := by
    show Cc.ne.eval (Flags.sub .q (nv (L m a).mode) 2 u0.flags) = true
    rw [ne_sub]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro c; have := (h.mode_eq 2 (by decide)).mp c; rw [hm] at this; exact absurd this (by decide)
  have p3 := jcc_piece_taken e m a 0x52 .ne 0x46 2 l82 0x9a (by decide) (by decide +kernel) u2 rfl hd.live t0 hne
    (by show _ ≤ _; rw [show u2.regs.get .rsp = SP e from hd.rsp]; exact dsp) h.adm.valid
  set s2 : Cpu := {u2 with rip := pcAt e.link 0x9a}
  have p4a := one_piece e m a 0x9a (cmpI .rax 4) l154 s2 rfl hd.live t0 rfl rfl
    (by simp [cmpI, accessOf_cmpRI, safeAcc_nil]) (by show _ ≤ _; rw [show s2.regs.get .rsp = SP e from hd.rsp]; exact dsp)
  have st4 : X86.step (cmpI .rax 4) s2 = {s2 with rip := pcAt e.link 0x9e, flags := Flags.sub .q (nv (L m a).mode) 4 s2.flags} := by
    rw [cmpI, cmpRegImm_step s2 hd.live]
    show ({s2 with rip := pcAt e.link 0x9a + BitVec.ofNat 64 4, flags := Flags.sub .q (u0.regs.get .rax) 4 s2.flags} : Cpu) = _
    rw [pc_next, rax0]
  rw [st4] at p4a
  set s3 : Cpu := {s2 with rip := pcAt e.link 0x9e, flags := Flags.sub .q (nv (L m a).mode) 4 s2.flags}
  have hne3 : Cc.ne.eval s3.flags = true := by
    show Cc.ne.eval (Flags.sub .q (nv (L m a).mode) 4 s2.flags) = true
    rw [ne_sub]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro c; have := (h.mode_eq 4 (by decide)).mp c; rw [hm] at this; exact absurd this (by decide)
  have p4b := jcc_piece_taken e m a 0x9e .ne 0x37 2 l158 0xd7 (by decide) (by decide +kernel) s3 rfl hd.live t0 hne3
    (by show _ ≤ _; rw [show s3.regs.get .rsp = SP e from hd.rsp]; exact dsp) h.adm.valid
  set s : Cpu := {s3 with rip := pcAt e.link 0xd7}
  have ls : s.ms = none := hd.live
  have rsp : s.regs.get .rsp = SP e := hd.rsp
  have r12 : s.regs.get .r12 = nv a.level := hd.r12
  have r13 : s.regs.get .r13 = nv (idx m a) := hd.r13
  have rbx : s.regs.get .rbx = nv a.ctx := hd.rbx
  have ks : Keep0 e s.mem := k0
  -- the reference
  obtain ⟨n, hn, hi0, hLa, hcount, hfc⟩ := h.fields_shape hm
  obtain ⟨-, hnode⟩ := h.node_read a.node n hn
  have hkidx := h.hk
  obtain ⟨k, hkdef⟩ : ∃ k, k = n.element + idx m a := ⟨_, rfl⟩
  have hk : k < (D m a).fieldsCount := by rw [hcount] at hkidx; omega
  obtain ⟨f, hf⟩ : ∃ f, f = fieldAt m ((D m a).fieldAddr k) := ⟨_, rfl⟩
  have hfield : (D m a).field? k = some f := by unfold Descriptor.field?; rw [if_pos hk, hf]; rfl
  have nidx : (D m a).nodeIndex (L m a).a = a.node := by rw [hLa]; exact MerkleLevels.nodeIndex_nodeAddr _ _
  have cs_eq : cs m a = (f.node, ⟨(L m a).b + f.memOffset, (L m a).b, formPlace⟩) := by
    show ChildSlot.childSlot (D m a) m (L m a) (idx m a) = _
    rw [ChildSlot.childSlot_fields _ _ _ _ hm]
    simp only [nidx, hn, Option.getD_some]
    rw [← hkdef, hfield]; rfl
  have cw_eq : cw m a = ((L m a).walkI, (L m a).walkV) := by
    show (childLevel (D m a) m (L m a) (idx m a)).2 = _
    unfold childLevel; rw [if_neg (by rw [hm]; decide), if_neg (by rw [hm]; decide), if_neg (by rw [hm]; decide)]
  have isn := ChildShape.child_isNodeAddr_any m a.desc a.node a.slot (L m a) (idx m a) h.hv h.hL h.hmode h.hk (h.gap_of_ne (by rw [hm]; decide))
  have fnode : f.node < (D m a).nodesCount := by
    obtain ⟨⟨i, hi, he⟩, _⟩ := isn
    have c1 : (cs m a).1 = f.node := by rw [cs_eq]
    have := congrArg (descriptorAt m a.desc).nodeIndex he
    rw [MerkleLevels.nodeIndex_nodeAddr, MerkleLevels.nodeIndex_nodeAddr] at this
    show f.node < _; rw [← c1]; exact this ▸ hi
  have nw := (MerkleWalkBounds.ChildLevel.child_nowrap m a h.entry).2.1 hm
  rw [show ChildSlot.childSlot (D m a) m (L m a) (idx m a) = cs m a from rfl, cs_eq] at nw
  simp only at nw
  have fin := h.fieldAddr_in k hk
  have nin := h.nodeAddr_in a.node hi0
  have nfin := h.nodeAddr_in f.node fnode
  -- the loads
  have A1 : s.mem.readSize .q (s.regs.get .r12 + 0x10) = nv ((D m a).nodeAddr a.node) := by
    rw [r12, h.level_u64 ks 0x10 (by decide)]; exact congrArg nv hLa
  have A2 : s.mem.readSize .q (nv ((D m a).nodeAddr a.node) + 0x10) = nv n.element := by
    rw [h.desc_u64 ks _ 0x10 nin.1 (by simp; omega), hnode]; rfl
  have A3 : s.mem.readSize .q (s.regs.get .rbx + 8) = nv (a.desc + (D m a).fieldsOffset) := by
    rw [rbx, h.ctx_u64 ks 8 (by decide)]; exact congrArg nv h.ctx_fields
  have hA : fldA s = nv ((D m a).fieldAddr k) := by
    unfold fldA
    rw [A1, A2, A3, r13, nv_add_nat, ← hkdef, shl5 _ (by unfold Descriptor.fieldAddr fieldStride at fin; omega),
      nv_add_nat]
    apply congrArg nv
    show k * 32 + (a.desc + (D m a).fieldsOffset) = (D m a).base + (D m a).fieldsOffset + fieldStride * k
    unfold fieldStride; rw [show (D m a).base = a.desc from rfl]; omega
  have hC : fldC s = nv (L m a).b := by unfold fldC; rw [r12, h.level_u64 ks 0x18 (by decide)]; rfl
  have F8 : s.mem.readSize .q (fldA s + 8) = nv f.memOffset := by
    rw [hA, h.desc_u64 ks _ 8 fin.1 (by simp; omega), hf]; rfl
  have rdxv : s.mem.readSize .q (fldA s + 8) + fldC s = nv ((L m a).b + f.memOffset) := by
    rw [F8, hC, nv_add_nat, Nat.add_comm]
  -- the block
  have safe : SafeAcc e m a (accessList (observe s fldB)) := by
    rw [fld_access s ls, A1, hA]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hj ⊢ <;>
      (try rw [r12]) <;> (try rw [rbx]) <;> (try rw [rsp])
    · exact Or.inr (Or.inr (h.level_safe _ (by decide) j hj))
    · exact Or.inr (Or.inr (h.desc_safe _ _ nin.1 (by simp; omega) j hj))
    · exact Or.inr (Or.inr (h.ctx_safe _ (by decide) j hj))
    · exact Or.inr (Or.inr (h.level_safe _ (by decide) j hj))
    · exact Or.inr (Or.inr (h.desc_safe _ _ fin.1 (by simp; omega) j hj))
    · exact Or.inl (h.stack_sp _ (by decide) j hj)
    · exact Or.inl (h.stack_sp _ (by decide) j hj)
    · exact Or.inl (h.stack_sp _ (by decide) j hj)
    · exact Or.inr (Or.inr (h.desc_safe _ _ fin.1 (by simp; omega) j hj))
    · exact Or.inr (Or.inr (h.ctx_safe _ (by decide) j hj))
  obtain ⟨l4, rip4, regs4, mem4, df4⟩ := fld_facts s ls
  obtain ⟨tr4, p4⟩ := block_piece e m a 0xd7 fldB l_fld s rfl
    (fld_straight s ls e.link t0 (fun d hdm => by
      rw [rsp]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hdm
      rcases hdm with rfl | rfl | rfl <;> exact h.text_sp _ (by decide)))
    (plain_of fldB (by decide)) safe (fun x hx => by rw [fld_rsp s ls x hx, rsp]; exact dsp)
  have sv : Saved e s.mem := by rw [show s.mem = M1 e from mem0]; exact h.saved_M1
  obtain ⟨k5, s5, sP, sB, sF, other⟩ := h.slot_stores s.mem ks sv
    (s.mem.readSize .q (fldA s + 8) + fldC s) (fldC s) 0
  have mem4' : (runBlock fldB s).mem = ((s.mem.writeSize .q (SP e + 0) (s.mem.readSize .q (fldA s + 8) + fldC s)).writeSize .q
      (SP e + 8) (fldC s)).writeSize .q (SP e + 0x10) 0 := by rw [mem4, fldM, rsp]
  rw [← mem4'] at k5 s5 sP sB sF other
  have rsiv : fldN s = nv ((D m a).nodeAddr f.node) := by
    unfold fldN
    rw [show fldM s = (runBlock fldB s).mem from mem4.symm, hA, h.desc_u64 k5 _ 0 fin.1 (by simp; omega),
      rbx, h.ctx_u64 k5 0 (by decide), show (0 : Val).toNat = 0 from rfl, Nat.add_zero, Nat.add_zero,
      h.ctx_nodes]
    rw [show (0x48 : Val) = nv 72 from rfl, nv_mul_nat, nv_add_nat]
    apply congrArg nv
    rw [hf]
    show u64At m ((D m a).fieldAddr k) * 72 + (a.desc + (D m a).nodesOffset) =
      (D m a).base + (D m a).nodesOffset + nodeStride * u64At m ((D m a).fieldAddr k)
    unfold nodeStride; rw [show (D m a).base = a.desc from rfl]; omega
  set u := runBlock fldB s
  have G (g : GPR) (n1 : g ≠ .rax) (n2 : g ≠ .rcx) (n3 : g ≠ .rdx) (n4 : g ≠ .rsi) : u.regs.get g = u0.regs.get g := by
    show (runBlock fldB s).regs.get g = _
    rw [regs4, Regs.get_set_ne _ _ _ _ (Ne.symm n4), Regs.get_set_ne _ _ _ _ (Ne.symm n3),
      Regs.get_set_ne _ _ _ _ (Ne.symm n2), Regs.get_set_ne _ _ _ _ (Ne.symm n1)]
  refine ⟨_ ++ _ ++ _ ++ _ ++ _, u, (((p12.append p3).append p4a).append p4b).append p4, ⟨l4, ?_, ?_, h.gap_of_ne (by rw [hm]; decide), ?_, ?_, ?_, ?_, ?_, ?_, keep_of0 k5, s5,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [df4]; exact hd.df
  · rw [rip4, show s.rip = pcAt e.link 0xd7 from rfl, pc_next]
  · rw [G _ (by decide) (by decide) (by decide) (by decide)]; exact hd.rsp
  · rw [G _ (by decide) (by decide) (by decide) (by decide)]; exact hd.rbx
  · rw [G _ (by decide) (by decide) (by decide) (by decide)]; exact hd.r14
  · rw [G _ (by decide) (by decide) (by decide) (by decide)]; exact hd.rbp
  · rw [G _ (by decide) (by decide) (by decide) (by decide)]; exact hd.r15
  · show (runBlock fldB s).regs.get .rsi = _
    rw [regs4, Regs.get_set_same, rsiv, cs_eq]
  · rw [sP, rdxv, cs_eq, toNat_ofNat_lt nw]
  · rw [sB, hC, cs_eq]; exact toNat_ofNat_lt (u64_lt m (a.level + 24))
  · rw [sF, cs_eq]; rfl
  · rw [other _ (by omega) (h.level_out 64 (by omega)), show s.mem = M1 e from mem0,
      h.walk_keep0 h.keep0_M1 64 (by omega), cw_eq]; rfl
  · rw [other _ (by omega) (h.level_out 72 (by omega)), show s.mem = M1 e from mem0,
      h.walk_keep0 h.keep0_M1 72 (by omega), cw_eq]; rfl

end Setup

end Ssz.X86_64.ssz_child_level
