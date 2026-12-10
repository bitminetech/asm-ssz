import SszProofs.X86_64.ssz_build_proof.MixL
import SszProofs.X86_64.ssz_build_proof.CallPRun

/-! A right mixin turn (offsets 403 to 895/1265): bits left after it refuse with
`SSZ_PATH_INTO_MIXIN` (1265); else pass 0 ends (895) and pass 1 sets the range `(0, depth)` at
`SP + 32` (`rightB`), then on a level of depth below 64 calls `ssz_subtree_root` (468) into node
`used`; on a level of depth 64 it sets the range depth to 0 (478) and calls `ssz_progressive_root`
(487) for the spine from level 0. Both end at 895. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved rip_add plain_of)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem rightB_facts :
    let M1 := s.mem.writeSize .q (s.regs.get .rsp + 0x20) 0
    (runBlock rightB s).ms = none ∧ (runBlock rightB s).rip = s.rip + BitVec.ofNat 64 36 ∧
    (runBlock rightB s).mem = M1.writeSize .q (s.regs.get .rsp + 0x28) (M1.readSize .q (s.regs.get .r12 + 0x28)) ∧
    (runBlock rightB s).flags = s.flags ∧
    (runBlock rightB s).regs.get .r8 = s.regs.get .rdx ∧
    (runBlock rightB s).regs.get .rdi = s.regs.get .rbx ∧
    (runBlock rightB s).regs.get .rsi = s.regs.get .r12 ∧
    (runBlock rightB s).regs.get .rdx = s.regs.get .rsp + 0x20 ∧
    (runBlock rightB s).regs.get .rcx = s.regs.get .r13 ∧
    (∀ g, g ≠ .rax → g ≠ .r8 → g ≠ .rdi → g ≠ .rsi → g ≠ .rdx → g ≠ .rcx →
      (runBlock rightB s).regs.get g = s.regs.get g) := by
  intro M1
  simp only [runBlock, rightB, List.foldl]
  simp only [stImm_step, movLoad_step, movStore_step, movReg_step, lea_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne, M1]
  intro g n1 n2 n3 n4 n5 n6
  simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
    Regs.get_set_ne _ _ _ _ (Ne.symm n3), Regs.get_set_ne _ _ _ _ (Ne.symm n4),
    Regs.get_set_ne _ _ _ _ (Ne.symm n5), Regs.get_set_ne _ _ _ _ (Ne.symm n6)]

theorem rightB_access :
    accessList (observe s rightB) = [⟨true, s.regs.get .rsp + 0x20, 8⟩, ⟨false, s.regs.get .r12 + 0x28, 8⟩,
      ⟨true, s.regs.get .rsp + 0x28, 8⟩] := by
  simp only [observe, rightB, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [stImm_step, movLoad_step, movStore_step, movReg_step, lea_step, live,
    accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset,
    Size.bytes, Regs.get_set_ne]

theorem rightB_rsp : ∀ x ∈ observe s rightB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, rightB]
  simp (config := {decide := true}) [stImm_step, movLoad_step, movStore_step, movReg_step, lea_step, live,
    Regs.get_set_ne]

theorem rightB_straight (link : Link) (text : TextLoaded link s.mem) (t1 : TextApart link (s.regs.get .rsp + 0x20))
    (t2 : TextApart link (s.regs.get .rsp + 0x28)) : Straight link rightB s := by
  have t1' : TextApart link (s.regs.get .rsp + 32#64) := t1
  have t2' : TextApart link (s.regs.get .rsp + 40#64) := t2
  simp only [Straight, rightB]
  simp only [stImm_step, movLoad_step, movStore_step, movReg_step, lea_step, live]
  simp (config := {decide := true}) [text, Regs.get_set_ne, textLoaded_store t1', textLoaded_store t2']

end


theorem AtS.mv {e : Env} {m : Bytes} {a : Args} {lv w i : Nat} {s : SlotRef} {k : Nat} {acc : List ByteArray}
    {lo dp j : Nat} {u v : Cpu} (c : AtS e m a lv w i s k acc lo dp j u) {j' : Nat} (l : v.ms = none)
    (d : v.flags.df = false) (rip : v.rip = pcAt e.link j') (rg : v.regs = u.regs) (mm : v.mem = u.mem) :
    AtS e m a lv w i s k acc lo dp j' v :=
  ⟨l, d, rip, by rw [rg]; exact c.rsp, by rw [rg]; exact c.rbx, by rw [rg]; exact c.rbp, by rw [rg]; exact c.r15,
    by rw [rg]; exact c.r12, by rw [rg]; exact c.r13, by rw [rg]; exact c.r14, by rw [mm]; exact c.inv,
    by rw [mm]; exact c.pass, by rw [mm]; exact c.head, by rw [mm]; exact c.st, c.kLt, c.len, by rw [mm]; exact c.nodes,
    c.big, by rw [rg]; exact c.rdi, by rw [rg]; exact c.rsi, by rw [rg]; exact c.rdx, by rw [rg]; exact c.rcx,
    by rw [rg]; exact c.r8, by rw [mm]; exact c.loW, by rw [mm]; exact c.dpW, c.lof, c.dpLe, c.loAl⟩

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem zdB_facts :
    (runBlock [b478] s).ms = none ∧ (runBlock [b478] s).rip = s.rip + BitVec.ofNat 64 9 ∧
    (runBlock [b478] s).mem = s.mem.writeSize .q (s.regs.get .rsp + 0x28) 0 ∧
    (runBlock [b478] s).flags = s.flags ∧ (runBlock [b478] s).regs = s.regs := by
  simp only [runBlock, b478, List.foldl]
  simp only [stImm_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_⟩ <;> first | trivial | rfl

theorem zdB_access :
    accessList (observe s [b478]) = [⟨true, s.regs.get .rsp + 0x28, 8⟩] := by
  simp only [observe, b478, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) [stImm_step, live, accessOf, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset, Size.bytes]

theorem zdB_rsp : ∀ x ∈ observe s [b478], x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, b478]
  simp (config := {decide := true}) [stImm_step, live]

theorem zdB_straight (link : Link) (text : TextLoaded link s.mem) (t1 : TextApart link (s.regs.get .rsp + 0x28)) :
    Straight link [b478] s := by
  have t1' : TextApart link (s.regs.get .rsp + 40#64) := t1
  simp only [Straight, b478]
  simp only [stImm_step, live]
  simp (config := {decide := true}) [text, textLoaded_store t1']

end

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- Pass 1, offsets 424 to 460: the range `(0, depth)` and the arguments of the call. -/
theorem right_args (hb : Big m a) {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (hbig : 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Mx e m a 1 lv w i s used acc u) (rip : u.rip = pcAt e.link 424) :
    ∃ tr v, BPiece e m a u v tr 8 ∧ SameBytes (fun p => u.mem.read p) (fun p => v.mem.read p) lv 80 ∧
      AtS e m a lv w i s used acc 0 (refL m a i s).depth 460 v := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  have rr := h.room
  have text := h.inv_text c.inv
  obtain ⟨lo', wq, we⟩ := st_fit c.st
  have wg := LevelState.work_ge h.entry c.st
  have a20 : u.regs.get .rsp + 0x20 = SP e + BitVec.ofNat 64 32 := by rw [c.rsp]; rfl
  have a28 : u.regs.get .rsp + 0x28 = SP e + BitVec.ofNat 64 40 := by rw [c.rsp]; rfl
  obtain ⟨t1, p1⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 424 rightB l_rightB u rip
    (rightB_straight u c.live e.link text (by rw [a20, h.sp_add 32 (by omega)]; exact h.textApart_stack _ (by omega) (by omega))
      (by rw [a28, h.sp_add 40 (by omega)]; exact h.textApart_stack _ (by omega) (by omega)))
    (plain_of _ (by decide)) (by
      rw [rightB_access u c.live, a20, a28, c.r12]
      intro acc' hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl | rfl <;> simp only at hj ⊢
      · left; exact h.stk 32 j (by omega) hj
      · rw [nv_add, show (0x28 : Val).toNat = 40 from rfl, ← BitVec.ofNat_add]
        exact safe_r (Or.inr (h.scr_w _ (by omega) (by omega)))
      · left; exact h.stk 40 j (by omega) hj)
    (fun x hx => by rw [rightB_rsp u c.live x hx, c.rsp]; exact h.dsp)
  obtain ⟨l1, rip1, mem1, fl1, r8', rdi', rsi', rdx', rcx', rest⟩ := rightB_facts u c.live
  generalize hs1 : runBlock rightB u = v at p1 l1 rip1 mem1 fl1 r8' rdi' rsi' rdx' rcx' rest
  have g (r : GPR) (n1 : r ≠ .rax) (n2 : r ≠ .r8) (n3 : r ≠ .rdi) (n4 : r ≠ .rsi) (n5 : r ≠ .rdx) (n6 : r ≠ .rcx) :
      v.regs.get r = u.regs.get r := rest r n1 n2 n3 n4 n5 n6
  generalize hM1 : u.mem.writeSize .q (SP e + BitVec.ofNat 64 32) 0 = M1
  have dpR : M1.readSize .q (u.regs.get .r12 + 0x28) = nv (refL m a i s).depth := by
    rw [← hM1, c.r12, nv_add, show (0x28 : Val).toNat = 40 from rfl,
      h.off_store 32 (by omega) _ _ (by omega) (fun j hj => h.writable_not_stack (h.scr_w _ (by omega) (by omega))),
      lv_word, (lv_fields c.st).2.2.1]
  have mv : v.mem = M1.writeSize .q (SP e + BitVec.ofNat 64 40) (nv (refL m a i s).depth) := by
    rw [mem1, a20, a28, hM1, dpR]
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
  refine ⟨_, v, p1, fun j hj => outW _ (h.scr_w _ (by omega) (by omega)), ⟨l1, by rw [fl1]; exact c.df, by rw [rip1, rip, pcOf_next],
    by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.rsp,
    by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.rbx,
    by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.rbp,
    by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.r15,
    by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.r12,
    by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.r13,
    by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.r14,
    inv1, by rw [show (0x38 : Val) = BitVec.ofNat 64 56 from rfl, fw 56 (by omega) (by omega)]; exact c.pass,
    ⟨(hw _ ⟨by omega, by omega⟩).trans (c.head rfl).1, (hw _ ⟨by omega, by omega⟩).trans (c.head rfl).2⟩,
    state_same c.st (fun j hj => outW _ (h.scr_w _ (by omega) (by omega)))
      (fun j hj => outW _ (h.scr_w _ (by omega) (by omega))),
    c.usedLt, c.len rfl,
    h.written_same hbig (fun p wp => outW p (Or.inl wp)) (by rw [c.len rfl]; have := c.usedLt; omega) (c.nodes rfl),
    hbig, by rw [rdi', c.rbx], by rw [rsi', c.r12], by rw [rdx', a20, rg32], by rw [rcx', c.r13],
    by rw [r8', c.rdx], ?_, ?_, by decide, Nat.le_refl _, Or.inl (Nat.zero_mod _)⟩⟩
  · rw [rg32, mv, h.frame_store 40 32 (by omega) (by omega) (by omega), ← hM1, load_store]; rfl
  · rw [rg40, mv, load_store]

/-- Offsets 460 to 468/478: the level depth against 64. -/
theorem right_cmp {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (c : AtS e m a lv w i s used acc 0 (refL m a i s).depth 460 u) :
    ∃ tr v n, BPiece e m a u v tr n ∧ n = 2 ∧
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
  have c2 := c.mv (j' := if Cc.e.eval g1.flags = true then 478 else 466 + 2) l2 (by rw [fl2]; exact d1) pc2
    (by rw [rg2, rg1]) (by rw [mm2, mm1])
  rw [z] at c2
  by_cases q : (refL m a i s).depth = 64
  · rw [decide_eq_true q] at c2
    exact ⟨_, _, _, p1.append p2, by omega, Or.inr ⟨q, c2⟩⟩
  · rw [decide_eq_false q] at c2
    exact ⟨_, _, _, p1.append p2, by omega, Or.inl ⟨q, c2⟩⟩

/-- Offsets 478 to 487: the range depth 0 of the spine from level 0. -/
theorem zero_depth (hb : Big m a) {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (hbig : 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : AtS e m a lv w i s used acc 0 (refL m a i s).depth 478 u) (hd : (refL m a i s).depth = depthSpine) :
    ∃ tr v, BPiece e m a u v tr 1 ∧ AtP e m a lv w i s used acc 0 0 487 v ∧
      SameBytes (fun p => u.mem.read p) (fun p => v.mem.read p) lv 80 := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  have text := h.inv_text c.inv
  have rr := h.room
  obtain ⟨lo', wq, we⟩ := st_fit c.st
  have wg := LevelState.work_ge h.entry c.st
  have a28 : u.regs.get .rsp + 0x28 = SP e + BitVec.ofNat 64 40 := by rw [c.rsp]; rfl
  obtain ⟨t1, p1⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 478 [b478] l_b478 u c.rip
    (zdB_straight u c.live e.link text (by rw [a28, h.sp_add 40 (by omega)]; exact h.textApart_stack _ (by omega) (by omega)))
    (plain_of _ (by decide)) (by
      rw [zdB_access u c.live, a28]
      intro acc' hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc; simp only at hj ⊢
      left; exact h.stk 40 j (by omega) hj)
    (fun x hx => by rw [zdB_rsp u c.live x hx, c.rsp]; exact h.dsp)
  obtain ⟨l1, rip1, mem1, fl1, rg1⟩ := zdB_facts u c.live
  generalize hs1 : runBlock [b478] u = v at p1 l1 rip1 mem1 fl1 rg1
  have mv : v.mem = u.mem.writeSize .q (SP e + BitVec.ofNat 64 40) 0 := by rw [mem1, a28]
  have outW : ∀ p, writable m a p → v.mem.read p = u.mem.read p := fun p wp => by
    have ns := (h.stack_iff p).not.mp (h.writable_not_stack wp)
    rw [mv, h.sp_add 40 (by omega), store_nat_outside _ _ (by omega) _ _ (by omega)]
  have inv1 : Inv e m a v.mem := by rw [mv]; exact h.inv_store c.inv hb 40 (by omega) _
  have fw (k : Nat) (hk : k + 8 ≤ 200) (h1 : k + 8 ≤ 40 ∨ 48 ≤ k) :
      v.mem.readSize .q (SP e + BitVec.ofNat 64 k) = u.mem.readSize .q (SP e + BitVec.ofNat 64 k) := by
    rw [mv, h.frame_store 40 k (by omega) hk (by omega)]
  have bns (y : Nat) (hy : a.branch ≤ y ∧ y + 8 ≤ a.branch + 24) : ∀ j < 8, ¬stack e (nv (y + j)) := fun j hj =>
    h.writable_not_stack (Or.inl (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega))
  have hw (y : Nat) (hy : a.branch ≤ y ∧ y + 8 ≤ a.branch + 24) : v.mem.readSize .q (nv y) = u.mem.readSize .q (nv y) := by
    rw [mv, h.off_store 40 (by omega) _ _ (by omega) (bns y hy)]
  have rg32 : nv (rgN e) = SP e + BitVec.ofNat 64 32 := (h.sp_add 32 (by omega)).symm
  have rg40 : nv (rgN e + 8) = SP e + BitVec.ofNat 64 40 := by
    rw [h.sp_add 40 (by omega)]
  have g (r : GPR) : v.regs.get r = u.regs.get r := by rw [rg1]
  refine ⟨_, v, p1, ⟨⟨l1, by rw [fl1]; exact c.df, by rw [rip1, c.rip, pcOf_next],
    by rw [g]; exact c.rsp, by rw [g]; exact c.rbx, by rw [g]; exact c.rbp, by rw [g]; exact c.r15,
    by rw [g]; exact c.r12, by rw [g]; exact c.r13, by rw [g]; exact c.r14, inv1,
    by rw [show (0x38 : Val) = BitVec.ofNat 64 56 from rfl, fw 56 (by omega) (by omega)]; exact c.pass,
    ⟨(hw _ ⟨by omega, by omega⟩).trans c.head.1, (hw _ ⟨by omega, by omega⟩).trans c.head.2⟩,
    state_same c.st (fun j hj => outW _ (h.scr_w _ (by omega) (by omega)))
      (fun j hj => outW _ (h.scr_w _ (by omega) (by omega))),
    c.kLt, c.len,
    h.written_same hbig (fun p wp => outW p (Or.inl wp)) (by rw [c.len]; have := c.kLt; omega) c.nodes,
    c.big, by rw [g]; exact c.rdi, by rw [g]; exact c.rsi, by rw [g]; exact c.rdx, by rw [g]; exact c.rcx,
    by rw [g]; exact c.r8, ?_, ?_, by decide, Nat.zero_le _, Or.inl (by simp)⟩, hd,
    ⟨0, by omega, rfl, by decide⟩⟩, fun j hj => outW _ (h.scr_w _ (by omega) (by omega))⟩
  · rw [rg32, mv, h.frame_store 40 32 (by omega) (by omega) (by omega)]
    have := c.loW
    rwa [rg32] at this
  · rw [rg40, mv, load_store] <;> rfl

end Setup

end Ssz.X86_64.ssz_build_proof
