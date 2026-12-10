import SszProofs.RISCV64.ssz_level_leaf.Tail
import SszProofs.RISCV64.ssz_child_level.Main
import SszProofs.Reference.CallSiteLeaf

/-! `ssz_level_leaf` on a level that is not packed: from the mode test to the call of
`ssz_child_level` at 0x3ba, and that call through its `equal`. -/

namespace Ssz.RISCV64.ssz_level_leaf

set_option maxHeartbeats 1600000

open Crypto.RISCV64
open Ssz.Contract.LevelLeaf
open Ssz.Layout
open Ssz.Reference (leafChildLevelAt leafChildWorkAt leafChildWorkSize)
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_level_leaf.Listed
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.LeafCall (clArgs childLevel_call)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

abbrev mcOf (s : CPU) : Bytes := fun p => s.mem.read8 p

/-- The view at the first call. -/
def viewC (a : Args) (sp : Addr) : Regs :=
  regsOf [(0, 0), (2, sp), (9, ofN a.ctx), (18, ofN a.level), (19, ofN a.index), (20, ofN a.work),
    (21, ofN a.out), (22, ofN a.work + 0x8), (10, ofN a.ctx), (11, ofN a.level), (12, ofN a.index),
    (13, ofN a.work + 0x8)]

theorem enter_stack (adm : Adm b e m a) (hb : 96 ≤ b) : ∀ w ∈ enterWrites e.cpu, ∀ i < 8, Machine.stack b e (w.1 + ofN i) := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  intro w hw i hi
  simp only [enterWrites, List.mem_map, List.mem_range'_1] at hw
  obtain ⟨k, hk, rfl⟩ := hw
  apply stack_below (96 - 8 * k - i) (by omega) (by omega) big
  unfold slot; generalize e.cpu.reg 2 = S at big; bv_omega

/-- From the mode test to the first call. -/
theorem toChild (ent : entry m a) (hm : (L m a).mode ≠ Ssz.Layout.modePacked) :
    ∃ A, RQ Tr e.base e.cpu (Q b e m a) 0x366 (enterWrites e.cpu) (viewM a (sp1 e) (L m a).mode) 0x3ba
      (enterWrites e.cpu) (viewC a (sp1 e)) A 6 := by
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun _ _ => Footprint.ok_fetch _ _
  have mx : (ofN (L m a).mode : Addr) ≠ 0 := by
    intro h0
    have := congrArg BitVec.toNat h0
    have hl : (L m a).mode < 2 ^ 64 := u64_lt m _
    rw [toNat_of hl] at this
    exact hm this
  have B : RQ Tr e.base e.cpu (Q b e m a) 0x366 (enterWrites e.cpu) (viewM a (sp1 e) (L m a).mode) 0x3ae
      (enterWrites e.cpu) (viewM a (sp1 e) (L m a).mode) [.fetch (e.base + ofN 0x366) 4] 1 :=
    q1 hf (brT (c := .ne) (vx := ofN (L m a).mode) (vy := 0) at_26 (by imgL) (by decide) rfl rfl
      (by simp [Branch.taken]; exact mx) (T := 0x3ae) (by decide))
  have C := (((B.trans
    (q1 hf (addiR at_6e (by imgL) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_72 (by imgL) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_74 (by imgL) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_76 (by imgL) (by decide) rfl (by decide) rfl))
  have C2 := C.trans (q1 hf (mvR at_78 (by imgL) (by decide) rfl (by decide) rfl))
  refine ⟨_, RQ.weaken C2 ?_⟩
  unfold viewC; wkr

theorem argRegs4 {t : CPU} {x0 x1 x2 x3 : Nat} (h0 : t.reg 10 = ofN x0) (h1 : t.reg 11 = ofN x1)
    (h2 : t.reg 12 = ofN x2) (h3 : t.reg 13 = ofN x3) :
    ∀ i (h : i < [x0, x1, x2, x3].length), t.reg (BitVec.ofNat 5 (10 + i)) = ofN [x0, x1, x2, x3][i] := by
  intro i h
  simp only [List.length_cons, List.length_nil] at h
  match i, h with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

/-- A readable byte keeps its entry value at the first call. -/
theorem keepR (adm : Adm b e m a) (hb : 96 ≤ b) {s : CPU} (hs : s.mem = writes e.cpu.mem (enterWrites e.cpu))
    {p : Address} (hp : readable m a p) : s.mem.read8 p = m p := by
  rw [hs, writes_keep_stack (enter_stack adm hb) (fun h => (adm.stackApart p h).2.1 hp), adm.memory]

theorem keepW (adm : Adm b e m a) (hb : 96 ≤ b) {s : CPU} (hs : s.mem = writes e.cpu.mem (enterWrites e.cpu))
    {p : Address} (hp : writable m a p) : s.mem.read8 p = m p := by
  rw [hs, writes_keep_stack (enter_stack adm hb) (fun h => (adm.stackApart p h).2.2 hp), adm.memory]

/-- The call of `ssz_child_level`. -/
theorem callChild (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 96 ≤ b) (hm : (L m a).mode ≠ Ssz.Layout.modePacked)
    {s : CPU} (st : St Tr e.base e.cpu 0x3ba (enterWrites e.cpu) (viewC a (sp1 e)) s) :
    ∃ out A n cs, Seg e.base e.cpu.mem s 0 out 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      n ≤ 1 + ssz_child_level.stepBound (mcOf s) (clArgs a) ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧
      Post Ssz.Contract.ChildLevel.spec b e (writable m a) m 96 128 (mcOf s) (clArgs a) s out ∧
      AgreeOn (readable m a) m (mcOf s) := by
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
  obtain ⟨out, A, n, cs, seg, ok, hn, hc, P⟩ := callStep eqC adm st.auth st.pc at_7a (by imgL) (by decide)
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
  refine ⟨out, A, n, cs, seg, ok, hn, ?_, P, hag⟩
  intro c hcs
  rcases hc c hcs with h' | h'
  · rw [h', name_child]; exact (by decide : "ssz_child_level" ∈ spec.callees)
  · exact (by decide : ∀ c ∈ Ssz.Contract.ChildLevel.spec.callees, c ∈ spec.callees) c h'

end

end Ssz.RISCV64.ssz_level_leaf
