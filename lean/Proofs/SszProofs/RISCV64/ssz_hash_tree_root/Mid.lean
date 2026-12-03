import SszProofs.RISCV64.ssz_hash_tree_root.Call1
import SszProofs.Reference.SubtreeContract

/-! `ssz_hash_tree_root` between its calls (0x1688 to the `jal` of `ssz_level_root` at 0x16a0):
the work's size field `scratch.size − 256` at `scratch + 256`, and the arguments. -/

namespace Ssz.RISCV64.ssz_hash_tree_root

open Crypto.RISCV64
open Ssz.Contract.HashTreeRoot
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt routineBase)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_hash_tree_root.Listed
open Ssz.RISCV64.Machine (Env Bytes Address calleeName calleeSaved)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.Proofs.Reference.CallSite.HashTreeRootCall (Setup ctxOf vlArgs)

local notation "ofN" => BitVec.ofNat 64

/-- Once the check passes the scratch has at least 256 + 72 bytes: the root's work area holds
at least its size field and a frontier. -/
theorem big_scr2 {m : Bytes} {a : Args} (hv : DescriptorValid m a.type) (h : ¬scr m a < nScr m a) :
    328 ≤ scr m a := by
  have e1 := need_eq hv
  have e2 := Ssz.Proofs.Reference.HashTreeRootWalk.scratchNeed_eq m a.type hv
  have e3 := Ssz.Proofs.Reference.SubtreeContract.own_le_need m a.type (descriptorAt m a.type).root hv
    hv.2.2.2.2.2.2.2.1
  unfold Ssz.Reference.subtreeOwnBytes at e3
  unfold scrWork at e2
  omega

/-- The state right after the first call. -/
structure After1 (b : Nat) (e : Env) (m : Bytes) (a : Args) (s out : CPU) : Prop where
  st : St Tr e.base e.cpu 0x1684 (W1 e m a) (viewJ m a e) s
  post : Post Ssz.Contract.ValueLevel.spec b e (writable m a) m 128 0 (mc1 e m a) (vlArgs m a (sp1 e).toNat) s out
  lev : HoldsLevel (fun p => out.mem.read8 p) (Ssz.Reference.scrLevelAt a.scratch)
    (Ssz.Proofs.Reference.CallSite.HashTreeRootCall.topLevel m a)

/-- The view after the first call. -/
def view1 (m : Bytes) (a : Args) (e : Env) : Regs :=
  regsOf [(0, 0), (2, sp1 e), (19, ofN a.value), (20, ofN a.root), (21, ofN a.scratch), (18, ofN (nd m a)),
    (9, ofN (a.scratch + 96)), (22, ofN (a.scratch + 160))]

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {s out : CPU}

theorem st1 (h : After1 b e m a s out) : St Tr e.base out 0x1688 [] (view1 m a e) out := by
  have P := h.post
  have K := viewJ_known h.st.known
  refine ⟨?_, rfl, Ssz.RISCV64.Bytes.Auth.refl _, fun _ _ => rfl, ?_⟩
  · rw [P.pc, h.st.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  · intro x v hx
    have := regsOf_weaken (R := fun x => some (out.reg x)) (l := [(0, 0), (2, sp1 e), (19, ofN a.value),
        (20, ofN a.root), (21, ofN a.scratch), (18, ofN (nd m a)), (9, ofN (a.scratch + 96)),
        (22, ofN (a.scratch + 160))]) (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      refine ⟨⟨by decide, by simp [CPU.reg]⟩, ⟨by decide, congrArg some (P.sp.trans K.1)⟩,
        ⟨by decide, congrArg some ((P.saved 19 (by decide)).trans K.2.1)⟩,
        ⟨by decide, congrArg some ((P.saved 20 (by decide)).trans K.2.2.1)⟩,
        ⟨by decide, congrArg some ((P.saved 21 (by decide)).trans K.2.2.2.1)⟩,
        ⟨by decide, congrArg some ((P.saved 18 (by decide)).trans K.2.2.2.2.1)⟩,
        ⟨by decide, congrArg some ((P.saved 9 (by decide)).trans K.2.2.2.2.2.1)⟩,
        ⟨by decide, congrArg some ((P.saved 22 (by decide)).trans K.2.2.2.2.2.2.1)⟩⟩)
      x v hx
    simpa using this

/-- No byte is in the callee stack of a callee with stack bound 0. -/
theorem not_cstack0 {p : Address} : ¬CStack e 128 0 p := by
  unfold CStack; omega

/-- A byte outside the `Level` that neither a stack nor a SETUP_CTX store wrote keeps its
entry value after the first call. -/
theorem out_keep (adm : Adm b e m a) (hb : 128 ≤ b) (hF : a.scratch + 144 ≤ 2 ^ 64) (h : After1 b e m a s out)
    {p : Address} (hl : ¬Within (a.scratch + 160) levelSize p) (hs : ¬Machine.stack b e p) (hc : ¬InScr a p) :
    out.mem.read8 p = m p := by
  rw [h.post.keep p (fun hw => hl hw) not_cstack0]
  exact mc1_keep adm hb hF hs hc

/-- The value of the scratch's size field after the first call. -/
theorem out_scr (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (hbig : ¬scr m a < nScr m a)
    (h : After1 b e m a s out) : out.mem.read64 (ofN a.scratch + 0x0) = ofN (scr m a) := by
  have F := facts ent adm
  have sF := F.sF
  have hs := big_scr2 ent.1.1 hbig
  have rs := rd_scr ent
  rw [add0, Ssz.RISCV64.Bytes.read64_eq e.cpu.mem out.mem _ (fun i hi => ?_), read64_u64 adm.memory]
  · rfl
  · rw [← BitVec.ofNat_add]
    have hr := rs.rd i hi
    have hw : Within a.scratch 8 (ofN (a.scratch + i)) := by
      unfold Within; rw [toNat_of (by omega)]; omega
    rw [out_keep adm hb (by omega) h (fun hl => by unfold Within levelSize at hl; unfold Within at hw; omega)
      (fun hs' => (adm.stackApart _ hs').2.1 hr) (fun hc => by unfold InScr Within at hc; unfold Within at hw; omega),
      adm.memory]

theorem neg256 : (0xffffffffffffff00 : Addr) = -(ofN 256) := rfl

/-- `addi -256` of a value of at least 256. -/
theorem sub256 (x : Nat) (h : 256 ≤ x) : ofN x + 0xffffffffffffff00 = ofN (x - 256) := by
  rw [neg256, ← BitVec.sub_eq_add_neg]
  conv_lhs => rw [show x = (x - 256) + 256 by omega]
  rw [BitVec.ofNat_add, BitVec.add_sub_cancel]

/-- The stores of the middle block. -/
def W2 (m : Bytes) (a : Args) : List (Addr × Addr) := [(ofN (a.scratch + 256) + 0x0, ofN (scr m a - 256))]

/-- The view at the second call. -/
def viewK (m : Bytes) (a : Args) (e : Env) : Regs :=
  regsOf [(0, 0), (2, sp1 e), (10, ofN (a.scratch + 96)), (11, ofN (a.scratch + 160)), (12, ofN (a.scratch + 256)),
    (13, ofN a.root)]

set_option maxRecDepth 100000 in
/-- From the return of `ssz_value_level` to the `jal` of `ssz_level_root`. -/
theorem mid (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (hbig : ¬scr m a < nScr m a)
    (h : After1 b e m a s out) :
    ∃ A, RQ Tr e.base out (Q b e m a) 0x1688 [] (view1 m a e) 0x16a0 (W2 m a) (viewK m a e) A 8 := by
  have F := facts ent adm
  have sF := F.sF
  have sA := F.sA
  have hs := big_scr2 ent.1.1 hbig
  have hsU := hs
  have sFU := sF
  unfold scr at hsU sFU
  have P := h.post
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have rs := rd_scr ent
  have rq : Q b e m a (.read (ofN a.scratch + 0x0) .double) := by
    apply Footprint.ok_read
    intro i hi _ _
    left; rw [add0, ← BitVec.ofNat_add]; exact rs.rd i hi
  have cr : out.mem.canRead (ofN a.scratch + 0x0) 8 = true := by
    apply P.auth.read
    apply Ssz.RISCV64.Mem.canRead_from
    intro i hi
    rw [add0, ← BitVec.ofNat_add]
    exact adm.readPerm _ (rs.rd i hi)
  have wr : ∀ i < 8, writable m a (ofN (a.scratch + 256) + 0x0 + ofN i) := by
    intro i hi
    right; unfold scratchBytes Within scratchSize
    rw [add0, ← BitVec.ofNat_add, toNat_of (by omega)]; omega
  have cw : out.mem.canWrite (ofN (a.scratch + 256) + 0x0) 8 = true := by
    apply Ssz.RISCV64.Bytes.canWrite_of_bytes
    intro i hi
    exact (Ssz.RISCV64.Bytes.canWrite_of_auth P.auth _ _).trans (adm.writePerm _ (wr i hi)).2
  have wq : Q b e m a (.write (ofN (a.scratch + 256) + 0x0) .double) := by
    apply Footprint.ok_write
    intro i hi _ _
    exact wr i hi
  have C0 : RQ Tr e.base out (Q b e m a) 0x1688 [] (view1 m a e) 0x1688 [] (view1 m a e) [] 0 :=
    ⟨Run.refl _ _ _, fun x hx => absurd hx List.not_mem_nil⟩
  have C := ((((((((C0.trans
    (q1 hf (addiRv at_a8 (by imgH) (by decide) rfl (by decide) rfl (val := ofN (a.scratch + 256)) (by addrEqH)))).trans
    (q2 hf (load at_ac (by imgH) (by decide) rfl (by decide) rfl
      (by rw [add0, toNat_of (by omega)]; exact sA) cr
      (by show out.mem.read64 _ = _; exact out_scr ent adm hb hbig h)) rq)).trans
    (q1 hf (addiRv at_b0 (by imgH) (by decide) rfl (by decide) rfl (val := ofN (scr m a - 256)) (sub256 _ (by omega))))).trans
    (q2 hf (store at_b4 (by imgH) (by decide) rfl rfl
      (by rw [add0, toNat_of (by omega)]; omega) cw) wq)).trans
    (q1 hf (mvR at_b8 (by imgH) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_ba (by imgH) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_bc (by imgH) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_be (by imgH) (by decide) rfl (by decide) rfl)))
  exact ⟨_, RQ.congrW (RQ.weaken C (by unfold viewK; wkr)) rfl⟩

end

end Ssz.RISCV64.ssz_hash_tree_root
