import SszProofs.RISCV64.ssz_level_leaf.ChildA

/-! `ssz_level_leaf` on a level that is not packed, after the call of `ssz_child_level`
(offset 0x134e): the child work's size field and the moves to the call of `ssz_level_root`
at 0x1366. -/

namespace Ssz.RISCV64.ssz_level_leaf

open Crypto.RISCV64
open Ssz.Contract.LevelLeaf
open Ssz.Layout
open Ssz.Reference (leafChildLevelAt leafChildWorkAt leafChildWorkSize)
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_level_leaf.Listed
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)
open Ssz.Proofs.Reference.CallSite.LeafCall (clArgs childLevel_call work_facts)

local notation "ofN" => BitVec.ofNat 64

/-- The state right after the call of `ssz_child_level`. -/
structure AfterC (b : Nat) (e : Env) (m : Bytes) (a : Args) (s out : CPU) : Prop where
  st : St Tr e.base e.cpu 0x134a (enterWrites e.cpu) (viewC a (sp1 e)) s
  post : Post Ssz.Contract.ChildLevel.spec b e (writable m a) m 96 128 (mcOf s) (clArgs a) s out

/-- The view after the first call. -/
def view1 (a : Args) (sp : Addr) : Regs :=
  regsOf [(0, 0), (2, sp), (9, ofN a.ctx), (18, ofN a.level), (19, ofN a.index), (20, ofN a.work),
    (21, ofN a.out), (22, ofN a.work + 0x8)]

/-- The store of the child work's size field: its address and value. -/
def cwA (a : Args) : Addr := ofN a.work + 0x8 + 0x60 + 0x0
def cwV (s : Nat) : Addr := ofN s + 0xffffffffffffff98

/-- The view at the second call. -/
def view2 (a : Args) (sp : Addr) : Regs :=
  regsOf [(0, 0), (2, sp), (9, ofN a.ctx), (18, ofN a.level), (19, ofN a.index), (20, ofN a.work),
    (21, ofN a.out), (22, ofN a.work + 0x8), (23, ofN a.work + 0x8 + 0x60),
    (10, ofN a.ctx), (11, ofN a.work + 0x8), (12, ofN a.work + 0x8 + 0x60), (13, ofN a.out)]

theorem cwA_eq (a : Args) (h : a.work + 104 < 2 ^ 64) : cwA a = ofN (a.work + 104) := by
  unfold cwA; bv_omega

theorem cwV_eq {s : Nat} (h1 : 104 ≤ s) (h2 : s < 2 ^ 64) : cwV s = ofN (s - 104) := by
  unfold cwV; bv_omega

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {s out : CPU}

theorem stC (h : AfterC b e m a s out) : St Tr e.base out 0x134e [] (view1 a (sp1 e)) out := by
  have P := h.post
  refine ⟨?_, rfl, Ssz.RISCV64.Bytes.Auth.refl _, fun _ _ => rfl, ?_⟩
  · rw [P.pc, h.st.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  · intro x v hx
    have := regsOf_weaken (R := fun x => some (out.reg x)) (l := [(0, 0), (2, sp1 e), (9, ofN a.ctx),
        (18, ofN a.level), (19, ofN a.index), (20, ofN a.work), (21, ofN a.out), (22, ofN a.work + 0x8)]) (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      refine ⟨⟨by decide, by simp [CPU.reg]⟩, ⟨by decide, congrArg some (P.sp.trans (h.st.known 2 _ rfl))⟩,
        ⟨by decide, congrArg some ((P.saved 9 (by decide)).trans (h.st.known 9 _ rfl))⟩,
        ⟨by decide, congrArg some ((P.saved 18 (by decide)).trans (h.st.known 18 _ rfl))⟩,
        ⟨by decide, congrArg some ((P.saved 19 (by decide)).trans (h.st.known 19 _ rfl))⟩,
        ⟨by decide, congrArg some ((P.saved 20 (by decide)).trans (h.st.known 20 _ rfl))⟩,
        ⟨by decide, congrArg some ((P.saved 21 (by decide)).trans (h.st.known 21 _ rfl))⟩,
        ⟨by decide, congrArg some ((P.saved 22 (by decide)).trans (h.st.known 22 _ rfl))⟩⟩) x v hx
    simpa using this

/-- After the first call, every byte outside the stack and the callee's footprint is as at entry. -/
theorem keepC (adm : Adm b e m a) (hb : 128 + 96 ≤ b) (h : AfterC b e m a s out) {p : Address}
    (hs : ¬Machine.stack b e p) (hw : ¬(Within (a.work + 8) 96 p ∨ Ssz.Contract.L0.walkBytes a.level p)) :
    out.mem.read8 p = m p := by
  rw [h.post.keep p hw (fun hc => hs (cstack_stack (by omega) hc)), mcOf, h.st.mem,
    writes_keep_stack (enter_stack adm (by omega)) hs, adm.memory]

/-- The work bytes in entry terms. -/
theorem work_ge (ent : entry m a) (hm : (L m a).mode ≠ Ssz.Layout.modePacked) :
    a.work % 8 = 0 ∧ 176 ≤ workSize m a.work ∧ a.work + workSize m a.work ≤ 2 ^ 64 := by
  obtain ⟨c0, e2, c8, w8, wE, wF, wN⟩ := work_facts ent hm
  obtain ⟨⟨hv, _⟩, hL, _, _, _, _, hk, hwork, _⟩ := ent
  obtain ⟨⟨hw8, _, _⟩, _⟩ := hwork hm
  have hown := Ssz.Proofs.Reference.SubtreeContract.own_le_need m a.desc
    (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 hv
    (Ssz.Proofs.Reference.ChildMain.child_slot m a.desc a.node a.slot (L m a) (idx m a) hv hL hm hk).2.1.1
  unfold Ssz.Reference.subtreeOwnBytes at hown
  have r1 : ∀ z, leafChildWorkSize z = z - 104 := fun _ => rfl
  have r2 : ∀ z, leafChildWorkAt z = z + 104 := fun _ => rfl
  rw [r1] at wE wN
  rw [r2] at wE
  have : Ssz.Contract.L0.workNeed (D m a) (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 =
    Ssz.Contract.L0.workNeed (descriptorAt m a.desc) (Ssz.Proofs.Reference.CallSite.LeafCall.childOf m a).1 := rfl
  omega

end

end Ssz.RISCV64.ssz_level_leaf
