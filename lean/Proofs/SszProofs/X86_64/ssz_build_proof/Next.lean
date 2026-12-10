import SszProofs.X86_64.ssz_build_proof.Leaf

/-! After `ssz_child_level` (offsets 867 to 895): the child `Level` at `w + 8` becomes the
level, the child work at `w + 104` gets its size `workSize w − 104`, and the loop goes back to
label 31 for the child node (`BuildProofCall.nextState`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_level_root (rip_add plain_of)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem nextB_facts :
    (runBlock b867 s).ms = none ∧ (runBlock b867 s).rip = s.rip + BitVec.ofNat 64 23 ∧
    (runBlock b867 s).mem = s.mem.writeSize .q (s.regs.get .r13 + 8 + 0x60 + 0)
      (s.mem.readSize .q (s.regs.get .r13 + 0) - 0x68) ∧
    (runBlock b867 s).flags.df = s.flags.df ∧
    (runBlock b867 s).regs.get .r12 = s.regs.get .r13 + 8 ∧
    (runBlock b867 s).regs.get .r13 = s.regs.get .r13 + 8 + 0x60 ∧
    (∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .r12 → g ≠ .r13 → (runBlock b867 s).regs.get g = s.regs.get g) := by
  simp only [runBlock, b867, List.foldl]
  simp only [lea_step, movLoad_step, subRI_step, movStore_step, movReg_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, by simp [df_sub], ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne]
  intro g n1 n2 n3 n4
  simp only [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
    Regs.get_set_ne _ _ _ _ (Ne.symm n3), Regs.get_set_ne _ _ _ _ (Ne.symm n4)]

theorem nextB_access :
    accessList (observe s b867) = [⟨false, s.regs.get .r13 + 0, 8⟩, ⟨true, s.regs.get .r13 + 8 + 0x60 + 0, 8⟩] := by
  simp only [observe, b867, accessList, List.flatMap_cons, List.flatMap_nil]
  simp only [lea_step, movLoad_step, subRI_step, movStore_step, movReg_step, live]
  simp (config := {decide := true}) [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    Ea.addr, Ea.offset, Size.bytes, Regs.get_set_ne]

theorem nextB_rsp : ∀ x ∈ observe s b867, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, b867]
  simp (config := {decide := true}) [lea_step, movLoad_step, subRI_step, movStore_step, movReg_step, live,
    Regs.get_set_ne]

theorem nextB_straight (link : Link) (text : TextLoaded link s.mem)
    (ta : TextApart link (s.regs.get .r13 + 8 + 0x60)) : Straight link b867 s := by
  have ta' : TextApart link (s.regs.get .r13 + 8#64 + 96#64) := ta
  simp only [Straight, b867]
  simp only [lea_step, movLoad_step, subRI_step, movStore_step, movReg_step, live]
  simp (config := {decide := true}) [text, Regs.get_set_ne, textLoaded_store ta']

end

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- From the return of `ssz_child_level` to label 31 of the child node. -/
theorem seg_next (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {q : Nat}
    {u f : Cpu} (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : AtC e m a P lv w i s used acc q u) (hf : AfterC e m a P lv w i s used acc q 867 u.mem f)
    (hg : childGap (descriptorAt m a.type) (levelAt (fun p => u.mem.read p) lv) q = false) :
    ∃ tr v, BPiece e m a f v tr 7 ∧
      At31 e m a P (w + 8) (w + 104)
        (ChildSlot.childSlot (descriptorAt m a.type) m (levelAt (fun p => u.mem.read p) lv) q).1
        (ChildSlot.childSlot (descriptorAt m a.type) m (levelAt (fun p => u.mem.read p) lv) q).2 used acc v := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have r := h.room
  have cr := c.cr
  obtain ⟨lo, wq, we⟩ := st_fit cr.st
  obtain ⟨m0, c0, _, _, _, _, _⟩ := SubtreeContract.walkOf_same _ _ _ cr.st.level.2
  have hmode : (levelAt (fun p => u.mem.read p) lv).mode ≠ modePacked := by rw [m0]; exact c.mode
  have hq : q < (levelAt (fun p => u.mem.read p) lv).count := by rw [c0]; exact c.qlt
  have wc := CallSite.BuildProofCall.work_child h.entry cr.st hmode hq hg
  obtain ⟨_, hcv, _⟩ := ChildPositions.child_slot_any m a.type i s _ q h.entry.1.1 cr.st.level hmode hq hg
  have cw72 := work_need_ge h.entry.1.1 hcv.1
  have wsl : workSize (fun p => u.mem.read p) w < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have hw0 : f.mem.readSize .q (nv w) = nv (workSize (fun p => u.mem.read p) w) := by
    rw [show f.mem.readSize .q (nv w) = u.mem.readSize .q (nv w) from
      load_congr _ _ _ (fun j hj => hf.same' _
        (by unfold Within levelSize; rw [← BitVec.ofNat_add, toNat_ofNat_lt (by omega)]; omega)
        (by unfold Ssz.Contract.L0.walkBytes Within; rw [← BitVec.ofNat_add, toNat_ofNat_lt (by omega)]; omega)
        (fun q' => h.writable_not_stack (h.scr_w (w + j) (by omega) (by omega)) (by
          rw [← BitVec.ofNat_add] at q'; exact q'.1)))]
    exact lv_word w 0
  have r13 : f.regs.get .r13 = nv w := hf.r13
  have a8 : f.regs.get .r13 + 8 + 0x60 = nv (w + 104) := by rw [r13, ofNat_add_lit, ofNat_add_lit]
  have wW : ∀ k < 8, writable m a (nv (w + 104 + k)) := fun k hk => h.scr_w _ (by omega) (by omega)
  obtain ⟨t1, p1⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 867 b867 l_b867 f hf.rip
    (nextB_straight f hf.live e.link hf.text (by rw [a8]; exact h.textApart_writable _ (by omega) wW))
    (plain_of _ (by decide)) (by
      rw [nextB_access f hf.live, a8, add0, add0, r13]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> simp only at hj ⊢
      · rw [← BitVec.ofNat_add]; exact safe_r (Or.inr (h.scr_w _ (by omega) (by omega)))
      · rw [← BitVec.ofNat_add]; exact safe_w (wW j hj))
    (fun x hx => by rw [nextB_rsp f hf.live x hx, hf.rsp]; exact h.dsp)
  obtain ⟨l1, rip1, mem1, df1, r12', r13', rest⟩ := nextB_facts f hf.live
  generalize hs1 : runBlock b867 f = g1 at p1 l1 rip1 mem1 df1 r12' r13' rest
  have vW : f.mem.readSize .q (f.regs.get .r13 + 0) - 0x68 = nv (workSize (fun p => u.mem.read p) w - 104) := by
    rw [add0, r13, hw0]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, toNat_ofNat_lt wsl, toNat_ofNat_lt (by omega)]
    show (2 ^ 64 - 104 + workSize (fun p => u.mem.read p) w) % 2 ^ 64 = _
    omega
  have M1eq : g1.mem = f.mem.writeSize .q (nv (w + 104)) (nv (workSize (fun p => u.mem.read p) w - 104)) := by
    rw [mem1, add0, a8, vW]
  have modS : SameOff (ScrMod e m a) u.mem g1.mem := by
    rw [M1eq]; exact hf.same.trans (h.store_scr _ (by omega) (by omega) _)
  have hold' : HoldsLevel (fun p => g1.mem.read p) (w + 8)
      (childLevel (descriptorAt m a.type) m (levelAt (fun p => u.mem.read p) lv) q).1 :=
    holds_same (hf.hold hg) (by
      rw [M1eq]; intro j hj
      exact store_nat_outside _ _ (by omega) _ _ (by rw [toNat_ofNat_lt (by omega)]; omega))
  have work' : HoldsU64 (fun p => g1.mem.read p) (w + 104) (workSize (fun p => u.mem.read p) w - 104) := by
    rw [M1eq]
    have := ssz_value_level.holds_read (f.mem.writeSize .q (nv (w + 104)) (nv (workSize (fun p => u.mem.read p) w - 104)))
      (w + 104) 0 (workSize (fun p => u.mem.read p) w - 104) (by simp; omega) (by omega)
      (by rw [add0]; exact load_store _ _ _)
    simpa using this
  have stt := CallSite.BuildProofCall.nextState h.entry cr.st hmode hq hg hold' work'
  have g1r (g : GPR) (n1 : g ≠ .rax) (n2 : g ≠ .rcx) (n3 : g ≠ .r12) (n4 : g ≠ .r13) : g1.regs.get g = f.regs.get g :=
    rest g n1 n2 n3 n4
  have inv1 : Inv e m a g1.mem := h.inv_frame hb cr.inv modS
  have a1 : At e 890 g1 := ⟨l1, h.inv_text inv1, by rw [df1]; exact hf.df, by rw [rip1, hf.rip, pcOf_next],
    by rw [g1r _ (by decide) (by decide) (by decide) (by decide)]; exact hf.rsp, inv1.saved⟩
  obtain ⟨t2, g2, p2, a2, rg2, mm2, fl2⟩ := h.jmp_piece l_j890 (j890_target e.link) (by decide) a1
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  refine ⟨_, _, p1.append p2, ⟨a2.live, a2.df, a2.rip, a2.rsp,
    by rw [rg2, g1r _ (by decide) (by decide) (by decide) (by decide)]; exact hf.rbx,
    by rw [rg2, g1r _ (by decide) (by decide) (by decide) (by decide)]; exact hf.rbp,
    by rw [rg2, g1r _ (by decide) (by decide) (by decide) (by decide)]; exact hf.r15,
    by rw [rg2, r12', r13, ofNat_add_lit],
    by rw [rg2, r13', r13, ofNat_add_lit, ofNat_add_lit],
    by rw [rg2, g1r _ (by decide) (by decide) (by decide) (by decide)]; exact hf.r14,
    by rw [mm2]; exact inv1, ?_, ?_, by rw [mm2]; exact stt, cr.usedLe, cr.len, ?_⟩⟩
  · rw [mm2, show (0x38 : Val) = BitVec.ofNat 64 56 from rfl, h.frame_word modS 56 (by omega)]; exact cr.pass
  · intro hP
    obtain ⟨w8, w16⟩ := cr.head hP
    rw [mm2]
    exact ⟨(h.branch_same modS _ (by omega) (by omega)).trans w8, (h.branch_same modS _ (by omega) (by omega)).trans w16⟩
  · intro hP
    rw [mm2]
    exact h.written_same (hbig hP) (fun p wp => modS p (fun q' => by
      rcases q' with cw | ⟨st', _⟩
      · obtain ⟨_, _, _, _, apBS, _⟩ := h.entry
        unfold Apart at apBS; unfold Within at cw wp; omega
      · exact h.writable_not_stack (Or.inl wp) st')) (by rw [cr.len hP]; exact cr.usedLe) (cr.nodes hP)

/-- From the return of `ssz_child_level` (858): `test %rax, %rax; jne 99`. A gap (status 27)
leaves at label 99 with the status in RAX; else on to 867 with the same state. -/
theorem seg_status (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {q : Nat}
    {u f : Cpu} (c : AtC e m a P lv w i s used acc q u) (hf : AfterC e m a P lv w i s used acc q 858 u.mem f) :
    ∃ tr v, BPiece e m a f v tr 2 ∧
      ((childGap (descriptorAt m a.type) (levelAt (fun p => u.mem.read p) lv) q = true ∧ At e 1291 v ∧
          (v.regs.get .rax).toNat = Status.PATH_INTO_GAP ∧ Inv e m a v.mem) ∨
       (childGap (descriptorAt m a.type) (levelAt (fun p => u.mem.read p) lv) q = false ∧
          AfterC e m a P lv w i s used acc q 867 u.mem v)) := by
  have cr := c.cr
  have inv1 : Inv e m a f.mem := h.inv_frame hb cr.inv hf.same
  have p1 := one_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 858 _ l_next0 f hf.rip hf.live hf.text
    rfl rfl (by simp [accessOf_binRegReg, safeAcc_nil]) (by rw [hf.rsp]; exact h.dsp)
  have e1 := testRR_step f hf.live .rax 3
  generalize hs2 : X86.step ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩ f = s2 at p1
  have l2 : s2.ms = none := by rw [← hs2, e1]; exact hf.live
  have pc2 : s2.rip = pcAt e.link 861 := by rw [← hs2, e1]; show f.rip + _ = _; rw [hf.rip, pcOf_next]
  have rg2 : s2.regs = f.regs := by rw [← hs2, e1]
  have mm2 : s2.mem = f.mem := by rw [← hs2, e1]
  have d2 : s2.flags.df = false := by
    rw [← hs2, e1]; show (Flags.logic .q _ _ _).df = _; rw [df_logic]; exact hf.df
  have ne2 : Cc.ne.eval s2.flags = !decide (f.regs.get .rax = 0) := by
    rw [← hs2, e1]; show Cc.ne.eval (Flags.logic .q _ _ _) = _
    rw [show ∀ g : Flags, Cc.ne.eval g = !Cc.e.eval g from fun g => by simp [Cc.eval], ssz_value_level.e_logic]
  have a2 : At e 861 s2 := ⟨l2, by rw [mm2]; exact hf.text, d2, pc2, by rw [rg2]; exact hf.rsp, by rw [mm2]; exact inv1.saved⟩
  obtain ⟨t3, s3, p3, l3, pc3, rg3, mm3, fl3⟩ := h.jcc_piece l_j861 (j861_target e.link) (by decide) a2
  rw [ne2] at pc3
  have rr (g : GPR) : s3.regs.get g = f.regs.get g := by rw [rg3, rg2]
  have m3 : s3.mem = f.mem := by rw [mm3, mm2]
  cases g : childGap (descriptorAt m a.type) (levelAt (fun p => u.mem.read p) lv) q with
  | true =>
    have rax := hf.gapRax g
    have nz : f.regs.get .rax ≠ 0 := fun z => by rw [z] at rax; simp [Status.PATH_INTO_GAP] at rax
    rw [decide_eq_false nz, Bool.not_false, if_pos rfl] at pc3
    refine ⟨_, _, p1.append p3, Or.inl ⟨rfl, ⟨l3, by rw [m3]; exact hf.text, by rw [fl3]; exact d2, pc3,
      by rw [rr]; exact hf.rsp, by rw [m3]; exact inv1.saved⟩, by rw [rr]; exact rax, by rw [m3]; exact inv1⟩⟩
  | false =>
    have rax := hf.okRax g
    rw [rax, decide_eq_true rfl, Bool.not_true, if_neg (by decide)] at pc3
    refine ⟨_, _, p1.append p3, Or.inr ⟨rfl, ⟨l3, by rw [m3]; exact hf.text, by rw [fl3]; exact d2, pc3,
      by rw [rr]; exact hf.rsp, by rw [rr]; exact hf.rbx, by rw [rr]; exact hf.rbp, by rw [rr]; exact hf.r15,
      by rw [rr]; exact hf.r12, by rw [rr]; exact hf.r13, by rw [rr]; exact hf.r14, hf.st0,
      by rw [m3]; exact hf.same, by rw [m3]; exact hf.same', fun h' => by rw [rr]; exact hf.gapRax h',
      fun h' => by rw [rr]; exact hf.okRax h', fun h' => by rw [m3]; exact hf.hold h'⟩⟩⟩

end Setup

end Ssz.X86_64.ssz_build_proof
