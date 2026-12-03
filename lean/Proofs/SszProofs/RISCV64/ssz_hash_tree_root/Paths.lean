import SszProofs.RISCV64.ssz_hash_tree_root.Call3
import SszProofs.RISCV64.ssz_hash_tree_root.Fin

/-! `ssz_hash_tree_root`: the two paths to LEAVE. `pathSmall`: the check fails, `li a0, 1`.
`pathOk`: after `ssz_level_root` returns, `li a0, 0` and `j` to LEAVE; the frame slots still
hold the saved registers. -/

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
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)
open Ssz.Proofs.Reference.CallSite.HashTreeRootCall (lrArgs)

local notation "ofN" => BitVec.ofNat 64

/-- Two 8-byte ranges whose bytes meet exclusive properties are apart. -/
theorem sep8 {x w : Addr} (P Q : Address → Prop) (hx : ∀ i < 8, P (x + ofN i)) (hw : ∀ j < 8, Q (w + ofN j))
    (h : ∀ p, P p → ¬Q p) : ∀ i < 8, 8 ≤ (x + ofN i - w).toNat := by
  intro i hi
  by_contra hc
  obtain ⟨j, hj, he⟩ := near (Nat.lt_of_not_le hc)
  exact h _ (hx i hi) (he ▸ hw j hj)

theorem slot_eq (S : Addr) {k i : Nat} (hk : k < 11) (hi : i < 8) :
    slot S k + ofN i = S - ofN (96 - 8 * k - i) := by unfold slot; bv_omega

theorem slot_loc (S : Addr) (big : 128 ≤ S.toNat) {k i : Nat} (hk : k < 11) (hi : i < 8) (c : Addr) (hc : c.toNat ≤ 16) :
    8 ≤ (slot S k + ofN i - (S + -(ofN 128) + c)).toNat := by unfold slot; bv_omega

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

theorem slot_frame (adm : Adm b e m a) (hb : 128 ≤ b) {k i : Nat} (hk : k < 11) (hi : i < 8) :
    Frame e 128 (slot (e.cpu.reg 2) k + ofN i) := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  unfold Frame
  rw [slot_eq _ hk hi]
  generalize e.cpu.reg 2 = S at big
  constructor <;> bv_omega

theorem saved_stack (adm : Adm b e m a) (hb : 128 ≤ b) {k i : Nat} (hk : k < 11) (hi : i < 8) :
    Machine.stack b e (slot (e.cpu.reg 2) k + ofN i) := frame_stack hb (slot_frame adm hb hk hi)

/-- The slots at the first call. -/
theorem slotsW1 (adm : Adm b e m a) (hb : 128 ≤ b) (hs : 144 ≤ scr m a) (hF : a.scratch + 144 ≤ 2 ^ 64)
    {k : Nat} (hk : k < 11) : (writes e.cpu.mem (W1 e m a)).read64 (slot (e.cpu.reg 2) k) = e.cpu.reg (savedReg k) := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  unfold W1
  rw [List.append_assoc, Ssz.RISCV64.Mem.writes_append]
  apply slots_of (b := b) (by omega) _ hk
  intro w hw k' hk' i hi
  rcases List.mem_append.mp hw with hw | hw
  · exact sep8 (Machine.stack b e) (InScr a) (fun i hi => saved_stack adm hb hk' hi)
      (scrW_in hF e.base w hw) (fun p h1 h2 => inScr_notStack adm hs h2 h1) i hi
  · simp only [slotW, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact slot_loc _ (by omega) hk' hi 0x0 (by decide)
    · exact slot_loc _ (by omega) hk' hi 0x8 (by decide)
    · exact slot_loc _ (by omega) hk' hi 0x10 (by decide)

/-- The check fails: from the entry to LEAVE with status `BUFFER_TOO_SMALL`. -/
theorem pathSmall (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (hsm : scr m a < nScr m a) :
    ∃ u A, Seg e.base e.cpu.mem e.cpu 0 u 0 A 25 [] ∧ (∀ x ∈ A, Q b e m a x) ∧ AtL b e m a 1 u := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hv := ent.1.1
  obtain ⟨A0, R0⟩ := pre ent adm hb
  have R := (R0.trans (brSmall hsm)).trans
    (q1 (fun _ _ => Footprint.ok_fetch _ _) (liR at_c8 (by imgH) (by decide) rfl (by decide)))
  obtain ⟨u, g, su⟩ := R.1 adm.placed e.cpu (st0 ent adm)
  have chg : Chg b e (writable m a) m u.mem := by
    rw [su.mem]; exact Chg.writes (Chg.entry adm) (enter_stack hb big)
  refine ⟨u, _, g, R.2, ⟨su.pc, su.known 2 _ rfl, su.frame 8 rfl, su.frame 27 rfl, by rw [su.known 10 _ rfl]; rfl,
    fun k hk => ?_, su.auth, placed_of_chg adm su.auth chg, chg, ?_⟩⟩
  · rw [su.mem]; exact Ssz.RISCV64.FrameMacros.enter_read64 _ _ (by omega) hk
  · show result m a 1 _
    unfold result
    rw [if_pos (by rw [need_eq hv]; exact hsm)]
    rfl

/-- The view after the second call. -/
def view2 (e : Env) : Regs := regsOf [(0, 0), (2, sp1 e)]

/-- After `ssz_level_root` returns: to LEAVE with status 0. -/
theorem pathOk (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (hbig : ¬scr m a < nScr m a) {s out t out2 : CPU}
    (h : After1 b e m a s out) (st : St Tr e.base out 0x16a0 (W2 m a) (viewK m a e) t)
    (P2 : Post Ssz.Contract.LevelRoot.spec b e (writable m a) m 128 (b - 128) (mc2 m a out) (lrArgs m a) t out2)
    (hres : result m a 0 (fun p => out2.mem.read8 p)) :
    ∃ u A, Seg e.base e.cpu.mem out2 0 u 0 A 2 [] ∧ (∀ x ∈ A, Q b e m a x) ∧ AtL b e m a 0 u := by
  have F := facts ent adm
  have big : b ≤ (e.cpu.reg 2).toNat := by have := F.sp; omega
  have hs := big_scr2 ent.1.1 hbig
  have sF := F.sF
  have P := h.post
  have K := viewK_known st.known
  have st2 : St Tr e.base out2 0x16a4 [] (view2 e) out2 := by
    refine ⟨?_, rfl, Ssz.RISCV64.Bytes.Auth.refl _, fun _ _ => rfl, ?_⟩
    · rw [P2.pc, st.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
    · intro x v hx
      have := regsOf_weaken (R := fun x => some (out2.reg x)) (l := [(0, 0), (2, sp1 e)]) (by
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        exact ⟨⟨by decide, by simp [CPU.reg]⟩, ⟨by decide, congrArg some (P2.sp.trans K.1)⟩⟩) x v hx
      simpa using this
  have C0 : RQ Tr e.base out2 (Q b e m a) 0x16a4 [] (view2 e) 0x16a4 [] (view2 e) [] 0 :=
    ⟨Run.refl _ _ _, fun x hx => absurd hx List.not_mem_nil⟩
  have R := (C0.trans (q1 (fun _ _ => Footprint.ok_fetch _ _) (liR at_c4 (by imgH) (by decide) rfl (by decide)))).trans
    (q1 (fun _ _ => Footprint.ok_fetch _ _) (jumpR at_c6 (by imgH) (by decide) (T := 0x16aa) (by decide)))
  obtain ⟨u, g, su⟩ := R.1 P2.placed out2 st2
  have mu : u.mem = out2.mem := su.mem
  have r8 : out2.reg 8 = e.cpu.reg 8 := by
    rw [P2.saved 8 (by decide), st.frame 8 rfl, P.saved 8 (by decide), h.st.frame 8 rfl]
  have r27 : out2.reg 27 = e.cpu.reg 27 := by
    rw [P2.saved 27 (by decide), st.frame 27 rfl, P.saved 27 (by decide), h.st.frame 27 rfl]
  refine ⟨u, _, Seg.lift P2.auth g, R.2, ⟨su.pc, su.known 2 _ rfl, by rw [su.frame 8 rfl, r8],
    by rw [su.frame 27 rfl, r27], by rw [su.known 10 _ rfl]; rfl, fun k hk => ?_,
    by rw [mu]; exact P2.auth, by rw [mu]; exact P2.placed, by rw [mu]; exact P2.chg, by rw [mu]; exact hres⟩⟩
  rw [mu, Ssz.RISCV64.Bytes.read64_eq (writes out.mem (W2 m a)) out2.mem _ (fun i hi => P2.fkeep _ (slot_frame adm hb hk hi)),
    Ssz.RISCV64.Mem.writes_read64_outside _ _ _ (fun w hw i hi => ?_),
    Ssz.RISCV64.Bytes.read64_eq (writes e.cpu.mem (W1 e m a)) out.mem _ (fun i hi => P.fkeep _ (slot_frame adm hb hk hi)),
    slotsW1 adm hb (by omega) (by omega) hk]
  simp only [W2, List.mem_singleton] at hw
  subst hw
  refine sep8 (Machine.stack b e) (writable m a) (fun i hi => saved_stack adm hb hk hi) (fun j hj => ?_)
    (fun p h1 h2 => (adm.stackApart p h1).2.2 h2) i hi
  right; unfold scratchBytes Within scratchSize; unfold scr at hs sF
  rw [add0, ← BitVec.ofNat_add, toNat_of (by omega)]; omega

end

end Ssz.RISCV64.ssz_hash_tree_root
