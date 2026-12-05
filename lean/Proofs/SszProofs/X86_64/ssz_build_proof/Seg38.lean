import SszProofs.X86_64.ssz_build_proof.CallC
import SszProofs.X86_64.ssz_build_proof.Seg70
import SszProofs.X86_64.ssz_subtree_root.Loop1

/-! Label 38 of `ssz_build_proof` (offsets 621 to 680): after the tree of a level, `T ≤ depth`
ends the pass (713); else the path goes into leaf `q`: a packed level refuses (800), `q ≥ count`
refuses (807), else the index word and the arguments of `ssz_child_level` (`AtC`).
Also: `Cr` over a frame store (`cr_store`) and `Written` over `ScrMod` (`written_same`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_level_root (rip_add plain_of)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)

/-- The state at label 38 (offset 621): `q` at `SP + 64`, `T` (bits of this level) at `SP + 80`,
the tree depth at `SP + 88`. -/
structure At38 (e : Env) (m : Bytes) (a : Args) (P lv w i : Nat) (s : SlotRef) (used : Nat)
    (acc : List ByteArray) (q T : Nat) (u : Cpu) : Prop where
  cr : Cr e m a P lv w i s used acc u
  rip : u.rip = pcAt e.link 621
  qW : u.mem.readSize .q (SP e + BitVec.ofNat 64 64) = nv q
  tW : u.mem.readSize .q (SP e + BitVec.ofNat 64 80) = nv T
  dW : u.mem.readSize .q (SP e + BitVec.ofNat 64 88) = nv (refL m a i s).depth
  qf : q < 2 ^ 64
  tf : T < 2 ^ 64

theorem l_leaf0 : listed bp 621 [⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 0x50}), 5⟩] = true := by
  decide +kernel
theorem l_leaf1 : listed bp 626 [⟨.bin .cmp .q (.reg .rax) (.mem {base := some .rsp, disp := 0x58}), 5⟩] = true := by
  decide +kernel
theorem l_gap0 : listed bp 644 [⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 0x40}), 5⟩] = true := by
  decide +kernel
theorem l_gap1 : listed bp 649 [⟨.bin .cmp .q (.reg .rax) (.mem {base := some .r12, disp := 0x8}), 5⟩] = true := by
  decide +kernel

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem childB_facts :
    (runBlock childB s).ms = none ∧ (runBlock childB s).rip = s.rip + BitVec.ofNat 64 20 ∧
    (runBlock childB s).mem = s.mem.writeSize .q (s.regs.get .rsp + 0x30) (s.regs.get .rax) ∧
    (runBlock childB s).flags = s.flags ∧
    (runBlock childB s).regs.get .rdi = s.regs.get .rbx ∧ (runBlock childB s).regs.get .rsi = s.regs.get .r12 ∧
    (runBlock childB s).regs.get .rdx = s.regs.get .rsp + 0x30 ∧
    (runBlock childB s).regs.get .rcx = s.regs.get .r13 + 8 ∧
    (∀ g, CrReg g → (runBlock childB s).regs.get g = s.regs.get g) := by
  simp only [runBlock, childB, List.foldl]
  simp only [movStore_step, movReg_step, lea_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [Regs.get_set_ne]
  intro g hg
  unfold CrReg at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp (config := {decide := true}) [Regs.get_set_ne]

theorem childB_access :
    accessList (observe s childB) = [⟨true, s.regs.get .rsp + 0x30, 8⟩] := by
  simp only [observe, childB, accessList, List.flatMap_cons, List.flatMap_nil]
  simp only [movStore_step, movReg_step, lea_step, live]
  simp (config := {decide := true}) [accessOf_store, accessOf_movReg, accessOf_lea, Regs.get_set_ne]

theorem childB_rsp : ∀ x ∈ observe s childB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, childB]
  simp (config := {decide := true}) [movStore_step, movReg_step, lea_step, live, Regs.get_set_ne]

theorem childB_straight (link : Link) (text : TextLoaded link s.mem) (t1 : TextApart link (s.regs.get .rsp + 0x30)) :
    Straight link childB s := by
  have t1' : TextApart link (s.regs.get .rsp + 48#64) := t1
  simp only [Straight, childB]
  simp only [movStore_step, movReg_step, lea_step, live]
  simp (config := {decide := true}) [text, textLoaded_store t1', Regs.get_set_ne]

end

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- `Written` holds where the branch agrees, off `ScrMod`. -/
theorem written_same {M M' : Mem} (hbig : 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (hs : ∀ p, Within a.branch (branchSize m a.branch) p → M'.read p = M.read p)
    {acc : List ByteArray} (hl : acc.length ≤ dOf m a) (hw : Written m a M acc) : Written m a M' acc := by
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  intro k hk
  rw [← hw k hk]
  apply Frame.rootAt_same
  intro j hj
  have hn : nodeAt m a k = a.branch + 24 + 32 * (dOf m a - 1 - k) := rfl
  exact hs _ (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega)

/-- A word store into the frame keeps `Cr`. -/
theorem cr_store (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u v : Cpu}
    (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Cr e m a P lv w i s used acc u) (k : Nat) (hk : k + 8 ≤ 96) (hk2 : k + 8 ≤ 56 ∨ 64 ≤ k) (x : Val)
    (l : v.ms = none) (d : v.flags.df = false) (r : ∀ g, CrReg g → v.regs.get g = u.regs.get g)
    (mm : v.mem = u.mem.writeSize .q (SP e + BitVec.ofNat 64 k) x) : Cr e m a P lv w i s used acc v := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  have rr := h.room
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  obtain ⟨lo, wq, we⟩ := st_fit c.st
  have wg := LevelState.work_ge h.entry c.st
  have outW : ∀ p, writable m a p → v.mem.read p = u.mem.read p := fun p wp => by
    rw [mm, h.sp_add k (by omega)]
    have := (h.stack_iff p).not.mp (h.writable_not_stack wp)
    exact store_nat_outside _ _ (by omega) _ _ (by omega)
  refine ⟨l, d, by rw [r _ (by unfold CrReg; simp)]; exact c.rsp,
    by rw [r _ (by unfold CrReg; simp)]; exact c.rbx, by rw [r _ (by unfold CrReg; simp)]; exact c.rbp,
    by rw [r _ (by unfold CrReg; simp)]; exact c.r15, by rw [r _ (by unfold CrReg; simp)]; exact c.r12,
    by rw [r _ (by unfold CrReg; simp)]; exact c.r13, by rw [r _ (by unfold CrReg; simp)]; exact c.r14,
    by rw [mm]; exact h.inv_store c.inv hb k hk x,
    by rw [mm, show (0x38 : Val) = BitVec.ofNat 64 56 from rfl, h.frame_store k 56 (by omega) (by omega) (by omega)]
       exact c.pass, ?_, ?_, c.usedLe, c.len, ?_⟩
  · intro hP
    have bns (y : Nat) (hy : a.branch ≤ y ∧ y + 8 ≤ a.branch + 24) : ∀ j < 8, ¬stack e (nv (y + j)) := fun j hj =>
      h.writable_not_stack (Or.inl (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega))
    rw [mm, h.off_store k (by omega) _ _ (by omega) (bns _ (by omega)),
      h.off_store k (by omega) _ _ (by omega) (bns _ (by omega))]
    exact c.head hP
  · exact state_same c.st (fun j hj => outW _ (h.scr_w _ (by omega) (by omega)))
      (fun j hj => outW _ (h.scr_w _ (by omega) (by omega)))
  · intro hP
    exact h.written_same (hbig hP) (fun p wp => outW p (Or.inl wp)) (by rw [c.len hP]; exact c.usedLe) (c.nodes hP)

/-- A word store into the frame keeps every writable byte. -/
theorem store_w (k : Nat) (hk : k + 8 ≤ 184) (M : Mem) (x : Val) (p : Val) (wp : writable m a p) :
    (M.writeSize .q (SP e + BitVec.ofNat 64 k) x).read p = M.read p := by
  have rr := h.room
  rw [h.sp_add k (by omega)]
  have := (h.stack_iff p).not.mp (h.writable_not_stack wp)
  exact store_nat_outside _ _ (by omega) _ _ (by omega)

end Setup

end Ssz.X86_64.ssz_build_proof
