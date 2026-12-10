import SszProofs.RISCV64.ssz_build_proof.PubCall
import SszProofs.RISCV64.ssz_build_proof.PubA

/-! `ssz_build_proof` public trace: from label 30 to label 31 of a pass with the exact pieces
(`pass30T`): `slotRun_acc` segment, the `ssz_value_level` call with its trace, `workRun_acc` segment. -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt Event runCall)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.MachineL (Admissible)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState vlArgs initState)

open Ssz.Reference (valueLevel topSlotRef)

local notation "ofN" => BitVec.ofNat 64

/-- The 80 bytes of the `Level` at `lv` are equal in two states. Two calls of `ssz_subtree_root` or
`ssz_child_level` read all 80 bytes (`RdSn`, `RdCn`), the walk fields included, which the earlier calls on the
same `Level` may have moved. -/
def LvB (lv : Nat) (u₁ u₂ : CPU) : Prop :=
  ∀ i < 80, u₁.mem.read8 (addr (lv + i)) = u₂.mem.read8 (addr (lv + i))

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

set_option maxHeartbeats 2000000 in
/-- From label 30 to label 31, with the exact pieces: the three segments and the callee's trace. -/
theorem pass30T (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hbig : ¬scr m a < nScr m a) {P : Nat} {u : CPU}
    (h : At30 b e m a P u) :
    ∃ (s out t : CPU) (ec : Env) (trace : List Event),
      Seg e.base e.cpu.mem u 0 s 0 (slotRun_acc_A (e := e) (m := m) (a := a)) 11 [] ∧ s.pc = e.base + ofN 0xbd6 ∧
      ec.base = e.base ∧
      Admissible Image.ssz_value_level (ssz_value_level.args (vlArgs m a (sp1 e).toNat)) ssz_value_level.bound
        (Ssz.Contract.ValueLevel.spec.readable (fun p => s.mem.read8 p) (vlArgs m a (sp1 e).toNat))
        (Ssz.Contract.ValueLevel.spec.writable (fun p => s.mem.read8 p) (vlArgs m a (sp1 e).toNat)) ec
        (fun p => s.mem.read8 p) ∧
      runCall e.base ec.cpu 0 trace.length = some (out, trace) ∧
      Seg e.base e.cpu.mem s 0 out 0 ([.fetch s.pc 4] ++ Machine.accesses trace) (1 + trace.length)
        (Machine.calleeName e.base (Ssz.RISCV64.routineBase e.base Image.ssz_value_level) ::
          Machine.calls e.base trace) ∧
      Seg e.base e.cpu.mem out 0 t 0 (workRun_acc_A (e := e) (a := a)) 5 [] ∧
      Ssz.Contract.ValueLevel.entry (fun p => s.mem.read8 p) (vlArgs m a (sp1 e).toNat) ∧
      Inv b e m a s.mem ∧ slotAt (fun p => s.mem.read8 p) (sp1 e).toNat = topSlotRef m a.type a.value ∧
      t.pc = e.base + ofN 0xbec ∧
      HoldsLevel (fun p => t.mem.read8 p) (a.scratch + scrLevel)
        (valueLevel (descriptorAt m a.type) m (descriptorAt m a.type).root
          (Ssz.Proofs.Reference.MerkleLinks.topSlot m a.type a.value)) ∧
      Cr b e m a P (a.scratch + 160) (a.scratch + 256) (descriptorAt m a.type).root
        (Ssz.Proofs.Reference.MerkleLinks.topSlot m a.type a.value) 0 [] t := by
  have F := facts ent adm
  have hv := ent.1.1
  have hs := big_scr hv hbig
  have sF := F.sF
  have sA := F.sA
  have big : b ≤ (e.cpu.reg 2).toNat := by have := F.sp; omega
  have spA := F.spA
  obtain ⟨-, -, ⟨-, s8, sF'⟩, ⟨-, b24, bF⟩, hBS, -⟩ := id ent
  unfold Fits at sF' bF
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := scr_facts ent adm hbig
  have R0 := slotRun_acc ent adm hb h
  obtain ⟨s, g0, st⟩ := R0.1 h.placed u h.st
  obtain ⟨out, ec, trace, hecb, admc, hrun, g1, hE, invS, hslotS, P1, inv1, hch1, hl1⟩ := call1T ent adm hb hbig h st
  have R2 := workRun_acc ent adm hbig inv1 P1.auth
  obtain ⟨t, g2, st2⟩ := R2.1 P1.placed out (stA h st P1)
  have hsm : s.mem = writes u.mem (slotWB e m a) := st.mem
  have htm : t.mem = writes out.mem (workW m a) := st2.mem
  have K : ∀ x v, viewK m a e (a.scratch + 160) (a.scratch + 256) 0 x = some v → t.reg x = v := st2.known
  -- the work word
  have wW : ∀ w ∈ workW m a, ∀ i < 8, Within (a.scratch + 256) 8 (w.1 + ofN i) := by
    intro w hw i hi
    simp only [workW, List.mem_singleton] at hw
    subst hw
    unfold Within; rw [add0, ← BitVec.ofNat_add, toNat_of (by omega)]; omega
  have wC : ∀ w ∈ workW m a, ∀ i < 8, CallW m a (w.1 + ofN i) := fun w hw i hi =>
    callW_scr ent (x := a.scratch + 256) (n := 8) (by omega) (by unfold scratchSize; omega) (wW w hw i hi)
  -- bytes of the branch header and of the frame keep their values from `u` to `t`
  have brKeep : ∀ p, Within a.branch 24 p → t.mem.read8 p = u.mem.read8 p := by
    intro p hp
    have hpw : writable m a p := Or.inl (by unfold Within at hp ⊢; omega)
    have e2 : out.mem.read8 p = s.mem.read8 p := by
      by_contra hne
      have := hch1 p hne
      unfold Within at this hp; unfold Apart at hBS; omega
    rw [htm, writes_read8_keep (fun w hw i hi he => by
        have := wW w hw i hi; rw [← he] at this; unfold Within at this hp; unfold Apart at hBS; omega), e2, hsm]
    exact writes_read8_keep fun w hw i hi he => by
      have := slotWB_stack adm hb w hw i hi; rw [← he] at this
      exact (adm.stackApart _ this).2.2 hpw
  have u64B : ∀ k, k + 8 ≤ 24 → u64At (fun p => t.mem.read8 p) (a.branch + k) =
      u64At (fun p => u.mem.read8 p) (a.branch + k) := fun k hk =>
    Ssz.Proofs.Reference.Frame.u64At_same fun j hj => brKeep _ (by unfold Within addr; rw [toNat_of (by omega)]; omega)
  have passT : t.mem.read64 (sp1 e + 0x38) = ofN P := by
    have e1 : t.mem.read64 (sp1 e + 0x38) = out.mem.read64 (sp1 e + 0x38) := by
      rw [htm]
      apply Ssz.RISCV64.Bytes.read64_eq
      intro i hi
      apply writes_read8_keep
      intro w hw j hj he
      have h1 := wW w hw j hj
      rw [← he] at h1
      have h2 : Machine.stack b e (sp1 e + 0x38 + ofN i) := fr_stack (e := e) hb big (k := 56) (by omega) hi
      exact (adm.stackApart _ h2).2.2 (Or.inr (by unfold scratchBytes Within scratchSize; unfold Within at h1; omega))
    have e2 : out.mem.read64 (sp1 e + 0x38) = s.mem.read64 (sp1 e + 0x38) :=
      frame_word (by omega) P1 (fun _ => rfl) (k := 56) (by omega)
    have e3 : s.mem.read64 (sp1 e + 0x38) = u.mem.read64 (sp1 e + 0x38) := by
      rw [hsm, Ssz.RISCV64.Mem.writes_read64_outside _ _ _ ?_]
      intro w hw j hj
      simp only [slotWB, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl <;>
      · simp only
        unfold sp1
        generalize e.cpu.reg 2 = S at big spA ⊢
        bv_omega
    rw [e1, e2, e3, h.pass]
  have chgT : Chg b e (writable m a) m t.mem := by
    rw [htm]; exact Chg.writesW P1.chg fun w hw i hi => Or.inr (wC w hw i hi).1
  have authT : Auth e.cpu.mem t.mem := LocalCallL.Auth.trans P1.auth st2.auth
  have hlev : HoldsLevel (fun p => t.mem.read8 p) (a.scratch + scrLevel)
      (valueLevel (descriptorAt m a.type) m (descriptorAt m a.type).root
        (Ssz.Proofs.Reference.MerkleLinks.topSlot m a.type a.value)) := by
    rw [htm]
    refine holdsLevel_same hl1 (same_of_writes (by unfold scrLevel; omega) fun w hw i hi h1 => ?_)
    have := wW w hw i hi
    unfold Within at this h1; unfold scrLevel at h1; omega
  have hwork : HoldsU64 (fun p => t.mem.read8 p) (a.scratch + scrWork) (scratchSize m a.scratch - scrWork) := by
    refine ⟨by unfold scratchSize; omega, ?_⟩
    rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ t.mem (fun _ => rfl), htm]
    unfold workW
    rw [show ofN (a.scratch + scrWork) = ofN (a.scratch + 256) + 0x0 by rw [add0]; rfl,
      show [(ofN (a.scratch + 256) + 0x0, ofN (scr m a - 256))] = [] ++ [(ofN (a.scratch + 256) + 0x0,
        ofN (scr m a - 256))] from rfl,
      Ssz.RISCV64.Mem.writes_read64_at _ _ _ _ _ (fun w hw => absurd hw List.not_mem_nil), toNat_of (by unfold scr; omega)]
    rfl
  refine ⟨s, out, t, ec, trace, Seg.lift h.auth g0, st.pc, hecb, admc, hrun, g1, Seg.lift P1.auth g2, hE, invS, hslotS,
    st2.pc, hlev, ⟨K 2 _ rfl, K 9 _ rfl, K 18 _ rfl, K 19 _ rfl, K 20 _ rfl, K 21 _ rfl, K 22 _ rfl,
    K 23 _ rfl, K 24 _ rfl, K 25 _ rfl, K 26 _ rfl, ?_, ?_, ?_, passT, h.p01, ?_, authT,
    placed_of_chg adm authT chgT, chgT, initState ent (big_root hv hbig) hlev hwork, Nat.zero_le _,
    fun _ => ⟨Nat.le_refl 0, Nat.zero_le 1⟩, fun _ k hk => absurd hk (Nat.not_lt_zero _)⟩⟩
  · rw [st2.frame 8 rfl, P1.saved 8 (by decide), st.frame 8 rfl, h.r8]
  · rw [st2.frame 27 rfl, P1.saved 27 (by decide), st.frame 27 rfl, h.r27]
  · rw [htm]; exact inv1.writes ent adm hb (by unfold scr; omega) fun w hw i hi => Or.inr (wC w hw i hi)
  · intro hP
    obtain ⟨h1, h2, h3⟩ := h.head hP
    exact ⟨(u64B 8 (by omega)).trans h1, (u64B 16 (by omega)).trans h2, h3⟩

end

end Ssz.RISCV64.ssz_build_proof
