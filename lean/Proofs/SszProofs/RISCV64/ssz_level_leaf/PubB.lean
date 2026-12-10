import SszProofs.RISCV64.ssz_level_leaf.PubA

/-! `ssz_level_leaf`, not packed, with exact access lists (for `Pub.lean`).

- `toRootX`: `toRoot` written so that `extract_witness` reads its access list (`toRootX_acc`).
- `callChildT`, `callRootT`: the calls of `ssz_child_level` and `ssz_level_root` through
  `callTrace` (copies of `callChild` and of the second call of `pathChild`): the callee entry,
  its admissible entry, its finished run and the caller segment over it. -/

namespace Ssz.RISCV64.ssz_level_leaf

open Crypto.RISCV64
open Ssz.Contract.LevelLeaf
open Ssz.Layout
open Ssz.Reference (leafChildLevelAt leafChildWorkAt leafChildWorkSize)
open Ssz.RISCV64 (localAt routineBase Op Event runCall)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.MachineL (EqualAt Admissible)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_level_leaf.Listed
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.LeafCall (clArgs lrArgs childOf childLevel_call levelRoot_call RootSetup)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {s out : CPU}

/-- `toRoot`, written for `extract_witness`. -/
theorem toRootX (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 96 ≤ b) (hm : (L m a).mode ≠ Ssz.Layout.modePacked) (hg : Ssz.Reference.childGap (D m a) (L m a) (idx m a) = false)
    (h : AfterC b e m a s out) :
    ∃ A, RQ Tr e.base out (Q b e m a) 0x3be [] (view1s a (sp1 e) 0) 0x3ea ([] ++ [(cwA a, cwV (workSize m a.work))])
      (view2 a (sp1 e)) A 9 := by
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun _ _ => Footprint.ok_fetch _ _
  have W := work_ge ent hm hg
  have w8 := W.1
  have hsz := W.2.1
  have wF := W.2.2
  have P := h.post
  have rv : (writes out.mem []).read64 (ofN a.work + 0x0) = ofN (workSize m a.work) := by
    rw [Ssz.RISCV64.Mem.writes_nil, addZ, Ssz.RISCV64.Bytes.read64_eq e.cpu.mem out.mem _ (fun i hi => ?_),
      read64_u64 adm.memory]
    · rfl
    · have hw := work_byte ent hm hg (k := 0) (by omega) hi
      rw [show (ofN 0 : Addr) = 0 from rfl, addZ] at hw
      have hn := work_notW ent hm hg (k := 0) (by omega) hi
      rw [show (ofN 0 : Addr) = 0 from rfl, addZ] at hn
      rw [keepC adm hb h (fun hs => (adm.stackApart _ hs).2.2 hw) hn, adm.memory]
  have crd : out.mem.canRead (ofN a.work + 0x0) 8 = true := by
    apply P.auth.read
    apply Ssz.RISCV64.Mem.canRead_from
    intro i hi
    have hw := work_byte ent hm hg (k := 0) (by omega) hi
    rw [show (ofN 0 : Addr) = 0 from rfl, addZ] at hw
    rw [addZ]; exact (adm.writePerm _ hw).1
  have al0 : (ofN a.work + 0x0 : Addr).toNat % 8 = 0 := by rw [addZ, toNat_of (by omega)]; exact w8
  have qr : Q b e m a (.read (ofN a.work + 0x0) .double) := by
    apply Footprint.ok_read
    intro i hi _ _
    have hw := work_byte ent hm hg (k := 0) (by omega) hi
    rw [show (ofN 0 : Addr) = 0 from rfl, addZ] at hw
    rw [addZ]; exact Or.inr hw
  have hA : ofN a.work + 0x8 + 0x60 + 0x0 = ofN a.work + ofN 104 := by bv_omega
  have alA : (ofN a.work + 0x8 + 0x60 + 0x0 : Addr).toNat % 8 = 0 := by
    rw [hA, ← BitVec.ofNat_add, toNat_of (by omega)]; omega
  have cwr : out.mem.canWrite (ofN a.work + 0x8 + 0x60 + 0x0) 8 = true := by
    rw [Ssz.RISCV64.Bytes.canWrite_of_auth P.auth]
    apply Ssz.RISCV64.Bytes.canWrite_of_bytes
    intro i hi
    rw [hA]; exact (adm.writePerm _ (work_byte ent hm hg (k := 104) (by omega) hi)).2
  have qw : Q b e m a (.write (ofN a.work + 0x8 + 0x60 + 0x0) .double) := by
    apply Footprint.ok_write
    intro i hi _ _
    rw [hA]; exact work_byte ent hm hg (k := 104) (by omega) hi
  have B0 : RQ Tr e.base out (Q b e m a) 0x3be [] (view1s a (sp1 e) 0) 0x3d2 [] (view1s a (sp1 e) 0)
      [.fetch (e.base + ofN 0x3be) 2] 1 :=
    q1 hf (brT (c := .eq) (vx := 0) (vy := 0) at_7e (by imgL) (by decide) rfl rfl (by rfl) (T := 0x3d2) (by decide))
  have B : RQ Tr e.base out (Q b e m a) 0x3d2 [] (view1s a (sp1 e) 0) 0x3d6 []
      (Function.update (view1s a (sp1 e) 0) 23 (some (ofN a.work + 0x8 + 0x60))) [.fetch (e.base + ofN 0x3d2) 4] 1 :=
    q1 hf (addiR at_92 (by imgL) (by decide) rfl (by decide) rfl)
  have C := ((((((B0.trans B).trans
    (q2 hf (load at_96 (by imgL) (by decide) rfl (by decide) rfl al0 crd rv) qr)).trans
    (q1 hf (addiR at_9a (by imgL) (by decide) rfl (by decide) rfl))).trans
    (q2 hf (store at_9e (by imgL) (by decide) rfl rfl alA cwr) qw)).trans
    (q1 hf (mvR at_a2 (by imgL) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_a4 (by imgL) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_a6 (by imgL) (by decide) rfl (by decide) rfl))
  have C2 := C.trans (q1 hf (mvR at_a8 (by imgL) (by decide) rfl (by decide) rfl))
  refine ⟨_, RQ.weaken C2 ?_⟩
  unfold view2; wkr

end

extract_witness toRootX as toRootX_acc

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {s out : CPU}

/-- `toGap`, written for `extract_witness`. -/
theorem toGapX (ent : entry m a) (adm : Adm b e m a) (hm : (L m a).mode ≠ Ssz.Layout.modePacked)
    (h : AfterC b e m a s out) :
    ∃ A, RQ Tr e.base out (Q b e m a) 0x3be [] (view1s a (sp1 e) 27) 0x3ee (zl a.out)
      (view1s a (sp1 e) 27) A 6 := by
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun _ _ => Footprint.ok_fetch _ _
  have P := h.post
  have oF : a.out + 32 ≤ 2 ^ 64 := ent.2.2.2.2.2.2.2.2.1.2
  have oA : a.out % 8 = 0 := ent.2.2.2.2.2.2.2.2.1.1
  have zo : ∀ k, k + 8 ≤ 32 → k % 8 = 0 → (ofN a.out + ofN k).toNat % 8 = 0 ∧
      out.mem.canWrite (ofN a.out + ofN k) 8 = true ∧ Q b e m a (.write (ofN a.out + ofN k) .double) := by
    intro k hk hk8
    have wr : ∀ i, i < 8 → writable m a (ofN a.out + ofN k + ofN i) := fun i hi =>
      Or.inl (by unfold Within; rw [word_toNat hk hi oF]; omega)
    refine ⟨by rw [← BitVec.ofNat_add, toNat_of (by omega)]; omega, ?_,
      Footprint.ok_write _ _ (fun i hi _ _ => wr i hi)⟩
    rw [Ssz.RISCV64.Bytes.canWrite_of_auth P.auth]
    exact Ssz.RISCV64.Bytes.canWrite_of_bytes _ _ _ (fun i hi => (adm.writePerm _ (wr i hi)).2)
  have z0 := zo 0 (by omega) rfl
  have z01 := z0.1
  have z02 := z0.2.1
  have z03 := z0.2.2
  have z8 := zo 8 (by omega) rfl
  have z81 := z8.1
  have z82 := z8.2.1
  have z83 := z8.2.2
  have z16 := zo 16 (by omega) rfl
  have z161 := z16.1
  have z162 := z16.2.1
  have z163 := z16.2.2
  have z24 := zo 24 (by omega) rfl
  have z241 := z24.1
  have z242 := z24.2.1
  have z243 := z24.2.2
  have q0 : ofN a.out + ofN 0 = ofN a.out + 0x0 := rfl
  have q8 : ofN a.out + ofN 8 = ofN a.out + 0x8 := rfl
  have q16 : ofN a.out + ofN 16 = ofN a.out + 0x10 := rfl
  have q24 : ofN a.out + ofN 24 = ofN a.out + 0x18 := rfl
  rw [q0] at z01 z02 z03; rw [q8] at z81 z82 z83; rw [q16] at z161 z162 z163; rw [q24] at z241 z242 z243
  have B : RQ Tr e.base out (Q b e m a) 0x3be [] (view1s a (sp1 e) 27) 0x3c0 [] (view1s a (sp1 e) 27)
      [.fetch (e.base + ofN 0x3be) 2] 1 :=
    q1 hf (brF (c := .eq) (vx := ofN 27) (vy := 0) at_7e (by imgL) (by decide) rfl rfl (by decide))
  have C := (((((B.trans
    (q2 hf (storeZ at_80 (by imgL) (by decide) rfl z01 z02) z03)).trans
    (q2 hf (storeZ at_84 (by imgL) (by decide) rfl z81 z82) z83)).trans
    (q2 hf (storeZ at_88 (by imgL) (by decide) rfl z161 z162) z163)).trans
    (q2 hf (storeZ at_8c (by imgL) (by decide) rfl z241 z242) z243)).trans
    (q1 hf (jumpR at_90 (by imgL) (by decide) (T := 0x3ee) (by decide))))
  refine ⟨_, RQ.congrW C rfl⟩

end

extract_witness toGapX as toGapX_acc

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {s out : CPU}

/-- The call of `ssz_child_level` with its trace. -/
theorem callChildT (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 96 ≤ b) (hm : (L m a).mode ≠ Ssz.Layout.modePacked)
    {s : CPU} (st : St Tr e.base e.cpu 0x3ba (enterWrites e.cpu) (viewC a (sp1 e)) s) :
    ∃ (out : CPU) (ec : Env) (trace : List Event), ec.cpu = (Op.base (.jal 1 0xfffffffffffffe66)).step s ∧
      ec.base = e.base ∧
      Admissible Image.ssz_child_level (ssz_child_level.args (clArgs a)) ssz_child_level.bound
        (Ssz.Contract.ChildLevel.spec.readable (mcOf s) (clArgs a))
        (Ssz.Contract.ChildLevel.spec.writable (mcOf s) (clArgs a)) ec (mcOf s) ∧
      Ssz.Contract.ChildLevel.entry (mcOf s) (clArgs a) ∧
      runCall e.base ec.cpu 0 trace.length = some (out, trace) ∧
      Seg e.base e.cpu.mem s 0 out 0 ([.fetch s.pc 4] ++ Machine.accesses trace) (1 + trace.length)
        (Machine.calleeName e.base (routineBase e.base Image.ssz_child_level) :: Machine.calls e.base trace) ∧
      Post Ssz.Contract.ChildLevel.spec b e (writable m a) m 96 128 (mcOf s) (clArgs a) s out := by
  have hag : AgreeOn (readable m a) m (mcOf s) := fun p hp => keepR adm (by omega) st.mem hp
  obtain ⟨hE, -, hRd, hWr⟩ := childLevel_call ent hm hag
  have eqC : EqualAt Ssz.Contract.ChildLevel.spec .riscv64 ssz_child_level.stepBound
      (MachineL.machine Image.ssz_child_level ssz_child_level.args ssz_child_level.bound
        Ssz.Contract.ChildLevel.spec.readable Ssz.Contract.ChildLevel.spec.writable) (mcOf s) (clArgs a) :=
    (MachineL.equal_iff _ _ _ _).mp ssz_child_level.equal _ _ hE
  have F := facts ent adm
  have cF := ent.1.2.2.1
  unfold Fits at cF
  obtain ⟨c0, e2, c8, w8, wE, wF⟩ := Ssz.Proofs.Reference.CallSite.LeafCall.work_facts ent hm
  have k10 : s.reg 10 = ofN a.ctx := st.known 10 _ rfl
  have k11 : s.reg 11 = ofN a.level := st.known 11 _ rfl
  have k12 : s.reg 12 = ofN a.index := st.known 12 _ rfl
  have k13 : s.reg 13 = ofN a.work + 0x8 := st.known 13 _ rfl
  have k2 : s.reg 2 = sp1 e := st.known 2 _ rfl
  obtain ⟨out, ec, trace, hec, heb, admc, hrun, seg, P⟩ := callTrace eqC adm st.auth st.pc at_7a (by imgL) (by decide)
    (by decide) (fun _ => rfl) (by rw [st.mem]; exact Chg.writes (Chg.entry adm) (enter_stack adm (by omega)))
    (by rw [k2]; unfold sp1; bv_omega) (show ssz_child_level.bound + 96 ≤ b by unfold ssz_child_level.bound; omega)
    (by decide)
    (argRegs4 k10 k11 k12 (by rw [k13]; show _ = ofN (a.work + 8); rw [BitVec.ofNat_add]; rfl))
    (by
      intro y hy
      simp only [ssz_child_level.args, clArgs, List.mem_cons, List.not_mem_nil, or_false] at hy
      have lF := F.lF; have iF := F.iF
      have hcl : leafChildLevelAt a.work = a.work + 8 := rfl
      unfold levelSize at e2
      rcases hy with h' | h' | h' | h' <;> rw [h'] <;> (try rw [hcl]) <;> omega)
    (by simp only [ssz_child_level.args, List.length_cons, List.length_nil]; omega)
    (fun p hp => Or.inl (hRd p hp)) hWr
  exact ⟨out, ec, trace, hec, heb, admc, hE, hrun, seg, P⟩

/-- The status of the first call: 27 at a gap. -/
theorem status_gap (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 96 ≤ b) (hm : (L m a).mode ≠ Ssz.Layout.modePacked)
    (hg : Ssz.Reference.childGap (D m a) (L m a) (idx m a) = true)
    {s : CPU} (st : St Tr e.base e.cpu 0x3ba (enterWrites e.cpu) (viewC a (sp1 e)) s)
    (P : Post Ssz.Contract.ChildLevel.spec b e (writable m a) m 96 128 (mcOf s) (clArgs a) s out) : out.reg 10 = ofN 27 := by
  have hag : AgreeOn (readable m a) m (mcOf s) := fun p hp => keepR adm (by omega) st.mem hp
  have hres := ((childLevel_call ent hm hag).2.1 _ _ P.res).1 hg
  apply BitVec.eq_of_toNat_eq
  rw [toNat_of (by decide)]; exact hres.1

/-- The status of the first call: 0 when the leaf is not a gap. -/
theorem status_ok (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 96 ≤ b) (hm : (L m a).mode ≠ Ssz.Layout.modePacked)
    (hg : Ssz.Reference.childGap (D m a) (L m a) (idx m a) = false)
    {s : CPU} (st : St Tr e.base e.cpu 0x3ba (enterWrites e.cpu) (viewC a (sp1 e)) s)
    (P : Post Ssz.Contract.ChildLevel.spec b e (writable m a) m 96 128 (mcOf s) (clArgs a) s out) : out.reg 10 = ofN 0 := by
  have hag : AgreeOn (readable m a) m (mcOf s) := fun p hp => keepR adm (by omega) st.mem hp
  have hres := ((childLevel_call ent hm hag).2.1 _ _ P.res).2 hg
  apply BitVec.eq_of_toNat_eq
  rw [toNat_of (by decide)]; exact hres.1

/-- The call of `ssz_level_root` with its trace. -/
theorem callRootT (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 96 ≤ b) (hm : (L m a).mode ≠ Ssz.Layout.modePacked) (hg : Ssz.Reference.childGap (D m a) (L m a) (idx m a) = false)
    {sbR : Bytes → Ssz.Contract.LevelRoot.Args → Nat}
    (eqR : ∀ mc, Ssz.Contract.LevelRoot.entry mc (rootArgs m a) → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.LevelRoot.spec .riscv64 sbR (Root.machine (b - 96)) mc (rootArgs m a))
    (h : AfterC b e m a s out) {s2 : CPU}
    (st2 : St Tr e.base out 0x3ea ([] ++ [(cwA a, cwV (workSize m a.work))]) (view2 a (sp1 e)) s2) :
    ∃ (out2 : CPU) (ec : Env) (trace : List Event), ec.cpu = (Op.base (.jal 1 0x26)).step s2 ∧ ec.base = e.base ∧
      Admissible Image.ssz_level_root (Root.args (rootArgs m a)) (b - 96)
        (Ssz.Contract.LevelRoot.spec.readable (mcOf s2) (rootArgs m a))
        (Ssz.Contract.LevelRoot.spec.writable (mcOf s2) (rootArgs m a)) ec (mcOf s2) ∧
      Ssz.Contract.LevelRoot.entry (mcOf s2) (rootArgs m a) ∧ RootSetup m (mcOf s2) a ∧
      runCall e.base ec.cpu 0 trace.length = some (out2, trace) ∧
      Seg e.base e.cpu.mem s2 0 out2 0 ([.fetch s2.pc 4] ++ Machine.accesses trace) (1 + trace.length)
        (Machine.calleeName e.base (routineBase e.base Image.ssz_level_root) :: Machine.calls e.base trace) ∧
      out2.pc = e.base + ofN 0x3ee ∧ out2.reg 2 = sp1 e ∧ Ssz.RISCV64.Bytes.Auth e.cpu.mem out2.mem := by
  have P := h.post
  have RS := rootSetup ent adm hb hm hg h st2.mem
  obtain ⟨hE2, hres2, hRd2, hWr2⟩ := levelRoot_call ent hm hg RS
  have hD2 : AgreeOn (descriptorBytes m a.desc) m (mcOf s2) := RS.agree.desc
  have k10 : s2.reg 10 = ofN a.ctx := st2.known 10 _ rfl
  have k11 : s2.reg 11 = ofN a.work + 0x8 := st2.known 11 _ rfl
  have k12 : s2.reg 12 = ofN a.work + 0x8 + 0x60 := st2.known 12 _ rfl
  have k13 : s2.reg 13 = ofN a.out := st2.known 13 _ rfl
  have k2 : s2.reg 2 = sp1 e := st2.known 2 _ rfl
  have cF := ent.1.2.2.1
  have oF := ent.2.2.2.2.2.2.2.2.1.2
  unfold Fits at cF oF
  have W := work_ge ent hm hg
  have w8 := W.1
  have hsz := W.2.1
  have wF := W.2.2
  obtain ⟨out2, ec, trace, hec, heb, admc, hrun, seg, P2⟩ := callTrace (eqR _ hE2 hD2) adm
    (LocalCallL.Auth.trans P.auth st2.auth) st2.pc at_aa (by imgL) (by decide) (by decide) (fun _ => rfl)
    (by rw [st2.mem]; exact Chg.writesW P.chg (fun w hw i hi => by
      simp only [List.nil_append, List.mem_singleton] at hw; subst hw
      right; rw [cwA_eq a (by omega), ← BitVec.ofNat_add]
      exact Or.inr (Or.inl ⟨hm, by unfold Within; rw [toNat_of (by omega)]; omega⟩)))
    (by rw [k2]; unfold sp1; bv_omega) (show b - 96 + 96 ≤ b by omega) (by decide)
    (argRegs4 k10 (by rw [k11]; show _ = ofN (a.work + 8); rw [BitVec.ofNat_add]; rfl)
      (by rw [k12]; show _ = ofN (a.work + 8 + 96); rw [BitVec.ofNat_add, BitVec.ofNat_add]; rfl) k13)
    (by
      intro y hy
      simp only [Root.args, rootArgs, lrArgs, List.mem_cons, List.not_mem_nil, or_false] at hy
      have r1 : leafChildLevelAt a.work = a.work + 8 := rfl
      have r2 : leafChildWorkAt a.work = a.work + 8 + 96 := rfl
      rcases hy with h' | h' | h' | h' <;> rw [h'] <;> (try rw [r1]) <;> (try rw [r2]) <;> omega)
    (by simp only [Root.args, List.length_cons, List.length_nil]; omega)
    (fun p hp => by
      rcases hRd2 p hp with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h'))
    hWr2
  refine ⟨out2, ec, trace, hec, heb, admc, hE2, RS, hrun, seg, ?_, ?_, P2.auth⟩
  · rw [P2.pc, st2.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  · rw [P2.sp, k2]

end

end Ssz.RISCV64.ssz_level_leaf
