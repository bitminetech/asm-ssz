import SszProofs.RISCV64.ssz_level_leaf.PubB

/-! One run of `ssz_level_leaf` as a `Done` with exact accesses (for `Pub.lean`).

- `oneRunP` (packed): `pre`, the way to the copy loop (`LoopOK`: one of the two exits of the
  count test), the copy loop (`cpyAcc`) and the end (`finAcc`).
- `oneRunC` (not packed): `pre`, `toChild`, the `ssz_child_level` call, `toRootX`, the
  `ssz_level_root` call and the end, with both callees' entries, admissible entries and runs.

Only the facts the trace needs are kept: the end needs the `pc`, `sp` and memory rights, not the
result. -/

namespace Ssz.RISCV64.ssz_level_leaf

open Crypto.RISCV64
open Ssz.Contract.LevelLeaf
open Ssz.Layout
open Ssz.Reference (packedCopyCount leafChildLevelAt leafChildWorkAt leafChildWorkSize)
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
open Ssz.Proofs.Reference.CallSite.LeafCall (clArgs lrArgs childOf RootSetup)

local notation "ofN" => BitVec.ofNat 64

/-- The way to the copy loop: one of the two exits of the count test. -/
def LoopOK (e : Env) (m : Bytes) (a : Args) (A : List Access) (n : Nat) : Prop :=
  ((L m a).b - 32 * idx m a < 32 ∧ A = toLoopLt_acc_A (e := e) (a := a) ∧ n = 14) ∨
    (¬(L m a).b - 32 * idx m a < 32 ∧ A = toLoopGe_acc_A (e := e) (a := a) ∧ n = 15)

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The entry state (as in `step`). -/
theorem st0L (ent : entry m a) (adm : Adm b e m a) : St Tr e.base e.cpu 0x340 [] (view0 a e.cpu) e.cpu := by
  have F := facts ent adm
  refine ⟨adm.pc, rfl, Ssz.RISCV64.Bytes.Auth.refl _, fun _ _ => rfl, ?_⟩
  intro x v hx
  have := regsOf_weaken (R := fun x => some (e.cpu.reg x)) (l := [(0, 0), (2, e.cpu.reg 2), (9, e.cpu.reg 9),
      (18, e.cpu.reg 18), (19, e.cpu.reg 19), (20, e.cpu.reg 20), (21, e.cpu.reg 21), (22, e.cpu.reg 22),
      (23, e.cpu.reg 23), (10, BitVec.ofNat 64 a.ctx), (11, BitVec.ofNat 64 a.level),
      (12, BitVec.ofNat 64 a.index), (13, BitVec.ofNat 64 a.work), (14, BitVec.ofNat 64 a.out)]) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨⟨by decide, by simp [CPU.reg]⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
      ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
      ⟨by decide, by rw [← F.r10]; rfl⟩, ⟨by decide, by rw [← F.r11]; rfl⟩,
      ⟨by decide, by rw [← F.r12]; rfl⟩, ⟨by decide, by rw [← F.r13]; rfl⟩, ⟨by decide, by rw [← F.r14]; rfl⟩⟩) x v hx
  simpa using this

/-- The way to the copy loop with its exact accesses. -/
theorem toLoopE (ent : entry m a) (adm : Adm b e m a) (hb : 96 ≤ b) (hp : (L m a).mode = Ssz.Layout.modePacked) :
    ∃ A n, LoopOK e m a A n ∧ RQ Tr e.base e.cpu (Q b e m a) 0x366 (enterWrites e.cpu)
      (viewM a (sp1 e) (L m a).mode) 0x39a (Wz e.cpu a.out)
      (viewL a (sp1 e) (packedCopyCount (L m a) (idx m a)) (srcOf m a)) A n := by
  by_cases hc : (L m a).b - 32 * idx m a < 32
  · exact ⟨_, _, Or.inl ⟨hc, rfl, rfl⟩, toLoopLt_acc ent adm hb hp hc⟩
  · exact ⟨_, _, Or.inr ⟨hc, rfl, rfl⟩, toLoopGe_acc ent adm hb hp hc⟩

/-- The end from a state at 0x3ee with the frame's `sp`. -/
theorem finD (adm : Adm b e m a) (hb : 96 ≤ b) {u : CPU} (auth : Ssz.RISCV64.Bytes.Auth e.cpu.mem u.mem)
    (pc : u.pc = e.base + ofN 0x3ee) (sp : u.reg 2 = sp1 e) :
    ∃ t, Done e.base u t (finAcc e.base (e.cpu.reg 2)) 14 [] := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have canR : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canRead (e.cpu.reg 2 - BitVec.ofNat 64 j) 1 = true :=
    fun j h0 hj => (adm.stackPerm _ (stack_below j h0 (by omega) big rfl)).1
  obtain ⟨t, d, -⟩ := fin adm.placed auth pc (e.cpu.reg 2) sp (by omega) adm.spAligned canR
  exact ⟨t, d⟩

/-- **One packed run** with exact accesses. -/
theorem oneRunP (ent : entry m a) (adm : Adm b e m a) (hb : 96 ≤ b) (hp : (L m a).mode = Ssz.Layout.modePacked) :
    ∃ t A n, LoopOK e m a A n ∧
      Done e.base e.cpu t (pre_acc_A (e := e) (a := a) ++
          (A ++ cpyAcc e.base (srcOf m a) (ofN a.out) 0 (packedCopyCount (L m a) (idx m a))) ++
          finAcc e.base (e.cpu.reg 2))
        (18 + (n + (7 * packedCopyCount (L m a) (idx m a) + 1)) + 14) ([] ++ ([] ++ []) ++ []) := by
  have R0 := pre_acc ent adm (by omega)
  obtain ⟨s0, g0, st0⟩ := R0.1 adm.placed e.cpu (st0L ent adm)
  have oF : a.out + 32 ≤ 2 ^ 64 := ent.2.2.2.2.2.2.2.2.1.2
  have hAV : Ssz.Contract.L0.ApartFromValue (D m a) m a.node a.slot a.out 32 := ent.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨p1, pc32, pcb, hd⟩ := packedFacts ent hp
  obtain ⟨A1, n1, ok, R⟩ := toLoopE ent adm hb hp
  obtain ⟨t, g1, stt⟩ := R.1 adm.placed s0 st0
  have hsrc : ∀ i, i < packedCopyCount (L m a) (idx m a) → readable m a (srcOf m a + ofN i) := fun i hi => by
    rw [src_add ent hp hi]; exact Or.inr (Or.inr (Or.inr (hd i hi).2))
  have hdst : ∀ i, i < packedCopyCount (L m a) (idx m a) → writable m a (ofN a.out + ofN i) := fun i hi =>
    Or.inl (out_byte oF (by omega))
  obtain ⟨u, g2, upc, -, ureg⟩ := copyLoop adm.placed (writes e.cpu.mem (Wz e.cpu a.out)) (srcOf m a) (ofN a.out)
    (packedCopyCount (L m a) (idx m a)) pc32
    (fun i hi => adm.readPerm _ (hsrc i hi))
    (fun i hi => (adm.writePerm _ (hdst i hi)).2)
    (fun i hi i' hi' he => by
      have := (hd i hi).2
      rw [← src_add ent hp hi, he] at this
      exact hAV _ this (out_byte oF (by omega)))
    _ 0 t (by omega) stt.pc (stt.known 29 _ rfl) (by rw [stt.known 6 _ rfl]; exact (BitVec.add_zero _).symm)
    (by rw [stt.known 31 _ rfl]; exact (BitVec.add_zero _).symm) stt.mem stt.auth
  obtain ⟨tf, d⟩ := finD adm (by omega) g2.auth upc
    (by rw [ureg 2 (by decide) (by decide) (by decide) (by decide)]; exact stt.known 2 _ rfl)
  exact ⟨tf, A1, n1, ok, (g0.trans (g1.trans g2)).done d⟩

/-- **One run that is not packed** with exact accesses. -/
theorem oneRunC (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 96 ≤ b) (hm : (L m a).mode ≠ Ssz.Layout.modePacked)
    (hg : Ssz.Reference.childGap (D m a) (L m a) (idx m a) = false)
    {sbR : Bytes → Ssz.Contract.LevelRoot.Args → Nat}
    (eqR : ∀ mc, Ssz.Contract.LevelRoot.entry mc (rootArgs m a) → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.LevelRoot.spec .riscv64 sbR (Root.machine (b - 96)) mc (rootArgs m a)) :
    ∃ (s : CPU) (ec : Env) (tr : List Event) (out s2 : CPU) (ec2 : Env) (tr2 : List Event) (out2 t : CPU),
      s.mem = writes e.cpu.mem (enterWrites e.cpu) ∧
      ec.base = e.base ∧ ec.cpu.reg 2 = sp1 e ∧ ssz_child_level.Adm ec (mcOf s) (clArgs a) ∧
      Ssz.Contract.ChildLevel.entry (mcOf s) (clArgs a) ∧ runCall e.base ec.cpu 0 tr.length = some (out, tr) ∧
      ec2.base = e.base ∧ ec2.cpu.reg 2 = sp1 e ∧
      Admissible Image.ssz_level_root (Root.args (rootArgs m a)) (b - 96)
        (Ssz.Contract.LevelRoot.spec.readable (mcOf s2) (rootArgs m a))
        (Ssz.Contract.LevelRoot.spec.writable (mcOf s2) (rootArgs m a)) ec2 (mcOf s2) ∧
      Ssz.Contract.LevelRoot.entry (mcOf s2) (rootArgs m a) ∧ RootSetup m (mcOf s2) a ∧
      runCall e.base ec2.cpu 0 tr2.length = some (out2, tr2) ∧
      Done e.base e.cpu t (pre_acc_A (e := e) (a := a) ++ toChild_acc_A (e := e) ++
          ([.fetch (e.base + ofN 0x3ba) 4] ++ Machine.accesses tr) ++ toRootX_acc_A (e := e) (a := a) ++
          ([.fetch (e.base + ofN 0x3ea) 4] ++ Machine.accesses tr2) ++ finAcc e.base (e.cpu.reg 2))
        (18 + 6 + (1 + tr.length) + 9 + (1 + tr2.length) + 14)
        ([] ++ [] ++ (Machine.calleeName e.base (routineBase e.base Image.ssz_child_level) :: Machine.calls e.base tr) ++
          [] ++ (Machine.calleeName e.base (routineBase e.base Image.ssz_level_root) :: Machine.calls e.base tr2) ++
          []) := by
  have R0 := pre_acc ent adm (by omega)
  obtain ⟨s0, g0, st0⟩ := R0.1 adm.placed e.cpu (st0L ent adm)
  have R1 := toChild_acc (b := b) (e := e) ent hm
  obtain ⟨s, g1, st⟩ := R1.1 adm.placed s0 st0
  obtain ⟨out, ec, tr, hec, heb, admc, hE, hrun, gC, P⟩ := callChildT ent adm hb hm st
  rw [st.pc] at gC
  have h : AfterC b e m a s out := ⟨st, P⟩
  have R3 := toRootX_acc ent adm hb hm hg h
  obtain ⟨s2, g3, st2⟩ := R3.1 P.placed out (stC h (status_ok ent adm hb hm hg st P))
  obtain ⟨out2, ec2, tr2, hec2, heb2, admc2, hE2, RS, hrun2, gR, pc2, sp2, au2⟩ := callRootT ent adm hb hm hg eqR h st2
  rw [st2.pc] at gR
  obtain ⟨t, d⟩ := finD adm (by omega) au2 pc2 sp2
  refine ⟨s, ec, tr, out, s2, ec2, tr2, out2, t, st.mem, heb, ?_, admc, hE, hrun, heb2, ?_, admc2, hE2, RS, hrun2,
    ((((g0.trans g1).trans gC).trans (Seg.lift P.auth g3)).trans gR).done d⟩
  · rw [hec, jal_reg' _ _ (by decide) (by decide)]; exact st.known 2 _ rfl
  · rw [hec2, jal_reg' _ _ (by decide) (by decide)]; exact st2.known 2 _ rfl

/-- **One run that ends at a gap** with exact accesses. -/
theorem oneRunG (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 96 ≤ b) (hm : (L m a).mode ≠ Ssz.Layout.modePacked)
    (hg : Ssz.Reference.childGap (D m a) (L m a) (idx m a) = true) :
    ∃ (s : CPU) (ec : Env) (tr : List Event) (out t : CPU),
      s.mem = writes e.cpu.mem (enterWrites e.cpu) ∧
      ec.base = e.base ∧ ec.cpu.reg 2 = sp1 e ∧ ssz_child_level.Adm ec (mcOf s) (clArgs a) ∧
      Ssz.Contract.ChildLevel.entry (mcOf s) (clArgs a) ∧ runCall e.base ec.cpu 0 tr.length = some (out, tr) ∧
      Done e.base e.cpu t (pre_acc_A (e := e) (a := a) ++ toChild_acc_A (e := e) ++
          ([.fetch (e.base + ofN 0x3ba) 4] ++ Machine.accesses tr) ++ toGapX_acc_A (e := e) (a := a) ++
          finAcc e.base (e.cpu.reg 2))
        (18 + 6 + (1 + tr.length) + 6 + 14)
        ([] ++ [] ++ (Machine.calleeName e.base (routineBase e.base Image.ssz_child_level) :: Machine.calls e.base tr) ++
          [] ++ []) := by
  have R0 := pre_acc ent adm (by omega)
  obtain ⟨s0, g0, st0⟩ := R0.1 adm.placed e.cpu (st0L ent adm)
  have R1 := toChild_acc (b := b) (e := e) ent hm
  obtain ⟨s, g1, st⟩ := R1.1 adm.placed s0 st0
  obtain ⟨out, ec, tr, hec, heb, admc, hE, hrun, gC, P⟩ := callChildT ent adm hb hm st
  rw [st.pc] at gC
  have h : AfterC b e m a s out := ⟨st, P⟩
  have R3 := toGapX_acc ent adm hm h
  obtain ⟨u, g3, st3⟩ := R3.1 P.placed out (stC h (status_gap ent adm hb hm hg st P))
  obtain ⟨t, d⟩ := finD adm (by omega) (LocalCallL.Auth.trans P.auth st3.auth) st3.pc (st3.known 2 _ rfl)
  refine ⟨s, ec, tr, out, t, st.mem, heb, ?_, admc, hE, hrun,
    (((g0.trans g1).trans gC).trans (Seg.lift P.auth g3)).done d⟩
  rw [hec, jal_reg' _ _ (by decide) (by decide)]; exact st.known 2 _ rfl

end

end Ssz.RISCV64.ssz_level_leaf
