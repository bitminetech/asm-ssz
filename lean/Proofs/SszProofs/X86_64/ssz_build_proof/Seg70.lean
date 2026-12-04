import SszProofs.X86_64.ssz_build_proof.Loop70

/-! Label 70 of `ssz_build_proof` as pieces: pass 1 jumps to the `SSZ_OK` exit (768); pass 0
refuses a short branch (772) or writes the branch header and starts pass 1 (`At30 1`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_level_root (rip_add plain_of)

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem sizeE_access :
    accessList (observe s sizeE) = [⟨false, s.regs.get .rsp + 0x68, 8⟩,
      ⟨false, s.mem.readSize .q (s.regs.get .rsp + 0x68) + 0, 8⟩] := by
  simp only [observe, sizeE, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) only [movLoad_step, movReg_step, shlRI_step, addRI_step, live]
  simp (config := {decide := true}) [accessOf_load, accessOf_movReg, accessOf_shl, accessOf, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes, Regs.get_set_ne, Regs.get_set_same]

theorem sizeE_rsp : ∀ x ∈ observe s sizeE, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, sizeE]
  simp (config := {decide := true}) [movLoad_step, movReg_step, shlRI_step, addRI_step, live, Regs.get_set_ne]

theorem sizeE_straight (link : Link) (text : TextLoaded link s.mem) : Straight link sizeE s := by
  simp only [Straight, sizeE]
  simp (config := {decide := true}) [movLoad_step, movReg_step, shlRI_step, addRI_step,
    ssz_subtree_root.cmpRM_step', live, text]

end

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem at70_frm {P : Nat} {acc : List ByteArray} {u : Cpu} (hu : At70 e m a P acc u) : At e 713 u :=
  ⟨hu.live, h.inv_text hu.inv, hu.df, hu.rip, hu.rsp, hu.inv.saved⟩

/-- A state with the same registers, memory and DF as a frame state is a frame state. -/
theorem at_of {j k : Nat} {u g : Cpu} (hu : At e j u) (l : g.ms = none) (rip : g.rip = pcAt e.link k)
    (rg : g.regs.get .rsp = u.regs.get .rsp) (mm : g.mem = u.mem) (d : g.flags.df = u.flags.df) : At e k g :=
  ⟨l, by rw [mm]; exact hu.text, by rw [d]; exact hu.df, rip, by rw [rg]; exact hu.rsp, by rw [mm]; exact hu.saved⟩

/-- `cmpq $0, 56(%rsp)` at `j` reads the pass word. -/
theorem pass_cmp {j : Nat} {P : Nat} (hP : P ≤ 1)
    (l : listed bp j [⟨.bin .cmp .q (.mem {base := some .rsp, disp := 0x38}) (.imm 0x0), 6⟩] = true)
    {u : Cpu} (hu : At e j u) (pass : u.mem.readSize .q (SP e + 0x38) = nv P) :
    ∃ tr g, BPiece e m a u g tr 1 ∧ At e (j + 6) g ∧ g.regs = u.regs ∧ g.mem = u.mem ∧
      Cc.e.eval g.flags = decide (P = 0) ∧ Cc.ne.eval g.flags = !decide (P = 0) := by
  obtain ⟨tr, g, p, l1, pc, rg, mm, fl⟩ := h.cmpM_piece l hu (fun k hk => by
    left; rw [hu.rsp, show (0x38 : Val) = BitVec.ofNat 64 56 from rfl]; exact h.stk 56 k (by omega) hk)
  have v : u.mem.readSize .q (u.regs.get .rsp + 0x38) = nv P := by rw [hu.rsp]; exact pass
  have z : (nv P = 0) ↔ P = 0 := by
    constructor
    · intro c; have := congrArg BitVec.toNat c; rw [toNat_ofNat_lt (by omega)] at this; simpa using this
    · intro c; rw [c]; rfl
  refine ⟨tr, g, p, h.at_of hu l1 pc (by rw [rg]) mm (by rw [fl, df_sub]), rg, mm, ?_, ?_⟩
  · rw [fl, ssz_get_generalized_index.e_sub, v]; exact decide_eq_decide.mpr z
  · rw [fl, ssz_get_generalized_index.ne_sub, v]; rw [decide_eq_decide.mpr z]

/-- Pass 1 at label 70: on to the `SSZ_OK` exit (768). -/
theorem seg70_one {acc : List ByteArray} {u : Cpu} (hu : At70 e m a 1 acc u) :
    ∃ tr v, BPiece e m a u v tr 2 ∧ Ok768 e m a acc v ∧ v.mem = u.mem := by
  obtain ⟨t1, g1, p1, a1, rg1, mm1, _, n1⟩ := h.pass_cmp (le_refl 1) l_endT (h.at70_frm hu) hu.pass
  obtain ⟨t2, g2, p2, l2, pc2, rg2, mm2, fl2⟩ := h.jcc_piece l_jne79 (jne79_target e.link) (by decide) a1
  rw [n1, show decide ((1 : Nat) = 0) = false from rfl, Bool.not_false, if_pos rfl] at pc2
  have a2 : At e 768 g2 := h.at_of a1 l2 pc2 (by rw [rg2]) mm2 (by rw [fl2])
  have mm : g2.mem = u.mem := by rw [mm2, mm1]
  exact ⟨_, _, p1.append p2, ⟨a2, by rw [mm]; exact hu.inv, by rw [mm]; exact hu.head rfl, by rw [mm]; exact hu.nodes rfl⟩,
    mm⟩

/-- The `size` word of `branch`. -/
theorem branch_size_word {M : Mem} (inv : Inv e m a M) : M.readSize .q (nv a.branch) = nv (branchSize m a.branch) := by
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  exact u64_read_local m M _ (fun j hj => inv.rd _ (Or.inr (Or.inr (Or.inr (Or.inr (within_nv (by omega) hj))))))

theorem d_lt : dOf m a < 64 := by
  have il := h.index_lt
  unfold dOf
  rcases Nat.eq_zero_or_pos (index m a) with q | q
  · rw [q]; decide
  · exact (Nat.log2_lt (by omega)).mpr il

/-- Pass 0 at label 70: a short branch jumps to 772; else the header is written and pass 1
starts (`At30 1`). -/
theorem seg70_zero (hb : Big m a) {acc : List ByteArray} {u : Cpu} (hu : At70 e m a 0 acc u) :
    ∃ tr v n, BPiece e m a u v tr n ∧ n ≤ 12 ∧
      ((branchSize m a.branch < 24 + 32 * dOf m a ∧ At e 772 v ∧ Inv e m a v.mem) ∨
       (24 + 32 * dOf m a ≤ branchSize m a.branch ∧ At30 e m a 1 v)) := by
  have dsp := h.dsp
  have r := h.room
  have dl := h.d_lt
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  obtain ⟨t1, g1, p1, a1, rg1, mm1, _, n1⟩ := h.pass_cmp (Nat.zero_le 1) l_endT (h.at70_frm hu) hu.pass
  obtain ⟨t2, g2, p2, l2, pc2, rg2, mm2, fl2⟩ := h.jcc_piece l_jne79 (jne79_target e.link) (by decide) a1
  rw [n1, show decide ((0 : Nat) = 0) = true from rfl, Bool.not_true, if_neg (by decide)] at pc2
  have a2 : At e 721 g2 := h.at_of a1 l2 pc2 (by rw [rg2]) mm2 (by rw [fl2])
  have mm2' : g2.mem = u.mem := by rw [mm2, mm1]
  have rg2' : g2.regs = u.regs := by rw [rg2, rg1]
  have hbr : g2.mem.readSize .q (g2.regs.get .rsp + 0x68) = nv a.branch := by
    rw [a2.rsp, mm2']; exact hu.inv.slots.branch
  obtain ⟨t3, p3⟩ := block_piece (N := 4240) (Al := Allowed e m a) (C := CallOk) bp member 721 sizeE l_sizeE g2 a2.rip
    (sizeE_straight g2 a2.live e.link a2.text) (plain_of _ (by decide)) (by
      rw [sizeE_access g2 a2.live, hbr, add0]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> simp only at hj ⊢
      · left; rw [a2.rsp, show (0x68 : Val) = BitVec.ofNat 64 104 from rfl]; exact h.stk 104 j (by omega) hj
      · rw [← BitVec.ofNat_add]
        exact safe_r (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (within_nv (by omega) hj)))))))
    (fun x hx => by rw [sizeE_rsp g2 a2.live x hx, a2.rsp]; exact dsp)
  obtain ⟨l3, rip3, mem3, df3, rdx3, ca3, rest3⟩ := sizeE_facts g2 a2.live
  generalize hs3 : runBlock sizeE g2 = s3 at p3 l3 rip3 mem3 df3 rdx3 ca3 rest3
  have a3 : At e 740 s3 := h.at_of a2 l3 (by rw [rip3, a2.rip, pcOf_next]) (by rw [rest3 _ (by decide) (by decide)])
    mem3 df3
  have bsz : branchSize m a.branch < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have cond : Cc.a.eval s3.flags = decide (branchSize m a.branch < 24 + 32 * dOf m a) := by
    rw [ca3, hbr, add0, mm2', h.branch_size_word hu.inv, rg2', hu.rbp]
    have : ((nv (dOf m a)) <<< 5 + 0x18 : Val).toNat = 24 + 32 * dOf m a := by
      rw [BitVec.toNat_add, BitVec.toNat_shiftLeft, toNat_ofNat_lt (by omega), Nat.shiftLeft_eq]
      show (dOf m a * 2 ^ 5 % 2 ^ 64 + 24) % 2 ^ 64 = _
      omega
    rw [this, toNat_ofNat_lt bsz]
  obtain ⟨t4, g4, p4, l4, pc4, rg4, mm4, fl4⟩ := h.jcc_piece l_ja80 (ja80_target e.link) (by decide) a3
  have mm4' : g4.mem = u.mem := by rw [mm4, mem3, mm2']
  by_cases q : branchSize m a.branch < 24 + 32 * dOf m a
  · rw [cond, decide_eq_true q, if_pos rfl] at pc4
    exact ⟨_, _, _, ((p1.append p2).append p3).append p4, by simp [sizeE],
      Or.inl ⟨q, h.at_of a3 l4 pc4 (by rw [rg4]) mm4 (by rw [fl4]), by rw [mm4']; exact hu.inv⟩⟩
  rw [cond, decide_eq_false q, if_neg (by decide)] at pc4
  have a4 : At e 742 g4 := h.at_of a3 l4 pc4 (by rw [rg4]) mm4 (by rw [fl4])
  have rdx4 : g4.regs.get .rdx = nv a.branch := by rw [rg4, rdx3, hbr]
  have reg4 (g : GPR) (n1 : g ≠ .rax) (n2 : g ≠ .rdx) : g4.regs.get g = u.regs.get g := by
    rw [rg4, rest3 g n1 n2, rg2']
  have wB (x : Nat) (lo : a.branch + 8 ≤ x) (hi : x + 8 ≤ a.branch + branchSize m a.branch) :
      ∀ k < 8, writable m a (nv (x + k)) := fun k hk =>
    Or.inl (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega)
  have b8 : g4.regs.get .rdx + 8 = nv (a.branch + 8) := by rw [rdx4, ofNat_add_lit]
  have b16 : g4.regs.get .rdx + 0x10 = nv (a.branch + 16) := by rw [rdx4, ofNat_add_lit]
  obtain ⟨t5, p5⟩ := block_piece (N := 4240) (Al := Allowed e m a) (C := CallOk) bp member 742 headB l_headB g4 a4.rip
    (headB_straight g4 l4 e.link a4.text (by rw [b8]; exact h.textApart_writable _ (by omega) (wB _ (by omega) (by omega)))
      (by rw [b16]; exact h.textApart_writable _ (by omega) (wB _ (by omega) (by omega))))
    (plain_of _ (by decide)) (by
      rw [headB_access g4 l4, b8, b16]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl | rfl <;> simp only at hj ⊢
      · rw [← BitVec.ofNat_add]; exact safe_w (wB _ (by omega) (by omega) j hj)
      · rw [← BitVec.ofNat_add]; exact safe_w (wB _ (by omega) (by omega) j hj)
      · left; rw [a4.rsp, show (0x38 : Val) = BitVec.ofNat 64 56 from rfl]; exact h.stk 56 j (by omega) hj)
    (fun x hx => by rw [headB_rsp g4 l4 x hx, a4.rsp]; exact dsp)
  obtain ⟨l5, rip5, mem5, fl5, rg5⟩ := headB_facts g4 l4
  generalize hs5 : runBlock headB g4 = s5 at p5 l5 rip5 mem5 fl5 rg5
  have mem5' : s5.mem = ((u.mem.writeSize .q (nv (a.branch + 8)) 0x18).writeSize .q (nv (a.branch + 16))
      (nv (dOf m a))).writeSize .q (SP e + BitVec.ofNat 64 56) 1 := by
    rw [mem5, b8, b16, mm4', reg4 .rbp (by decide) (by decide), hu.rbp, a4.rsp]; rfl
  have inv5 : Inv e m a s5.mem := by
    rw [mem5']
    exact h.inv_store (h.store_branch hb (h.store_branch hb hu.inv _ (by omega) (by omega) _) _ (by omega) (by omega) _)
      hb 56 (by omega) _
  have a5 : At e 763 s5 := ⟨l5, h.inv_text inv5, by rw [fl5]; exact a4.df, by rw [rip5, a4.rip, pcOf_next],
    by rw [rg5]; exact a4.rsp, inv5.saved⟩
  obtain ⟨t6, g6, p6, a6, rg6, mm6, fl6⟩ := h.jmp_piece l_jmp30 (jmp30_target e.link) (by decide) a5
  have reg6 (g : GPR) (n1 : g ≠ .rax) (n2 : g ≠ .rdx) : g6.regs.get g = u.regs.get g := by
    rw [rg6, rg5, reg4 g n1 n2]
  have bns (x : Nat) (hx : a.branch ≤ x ∧ x + 8 ≤ a.branch + 24) : ∀ j < 8, ¬stack e (nv (x + j)) := fun j hj =>
    h.writable_not_stack (Or.inl (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega))
  refine ⟨_, _, _, ((((p1.append p2).append p3).append p4).append p5).append p6, by simp [sizeE, headB],
    Or.inr ⟨by omega, a6.live, a6.df, a6.rip, a6.rsp, by rw [reg6 _ (by decide) (by decide)]; exact hu.rbx,
      by rw [reg6 _ (by decide) (by decide)]; exact hu.rbp, by rw [reg6 _ (by decide) (by decide)]; exact hu.r15,
      by rw [mm6]; exact inv5, ?_, fun _ => ⟨?_, ?_⟩⟩⟩
  · rw [mm6, mem5', show (0x38 : Val) = BitVec.ofNat 64 56 from rfl, load_store]; rfl
  · rw [mm6, mem5', h.off_store 56 (by omega) _ _ (by omega) (bns _ (by omega)),
      rd_over' _ _ _ _ (by omega) (by omega) (by omega), load_store]; rfl
  · rw [mm6, mem5', h.off_store 56 (by omega) _ _ (by omega) (bns _ (by omega)), load_store]

end Setup

end Ssz.X86_64.ssz_build_proof
