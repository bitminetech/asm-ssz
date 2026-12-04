import SszProofs.RISCV64.ssz_hash_tree_root.Setup1
import SszProofs.RISCV64.ssz_value_level.Main

/-! `ssz_hash_tree_root`: the call of `ssz_value_level` at 0x1684 as one segment (`call1`), from
the callee's `equal`. -/

namespace Ssz.RISCV64.ssz_hash_tree_root

open Crypto.RISCV64
open Ssz.Contract.HashTreeRoot
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt routineBase)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeName)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.Proofs.Reference.CallSite.HashTreeRootCall (Setup ctxOf vlArgs valueLevel_call)

local notation "ofN" => BitVec.ofNat 64

theorem name_value (base : Addr) :
    calleeName base (routineBase base Image.ssz_value_level) = "ssz_value_level" :=
  calleeName_of base _ (by decide) (by decide) (by decide) (by decide) (by decide)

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

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

theorem nodeAddr_eq : (descriptorAt m a.type).nodeAddr (descriptorAt m a.type).root = nd m a := by
  unfold Descriptor.nodeAddr nd nOff rootI; simp only [descriptorAt, nodeStride]

theorem big_root {m : Bytes} {a : Args} (hv : DescriptorValid m a.type) (hbig : ¬scr m a < nScr m a) :
    ¬scratchSize m a.scratch < (rootNode m a.type).scratch := by
  have := need_eq hv
  unfold scratchNeed at this
  rw [this]; exact hbig

theorem viewJ_known {s : CPU} (h : ∀ x v, viewJ m a e x = some v → s.reg x = v) :
    s.reg 2 = sp1 e ∧ s.reg 19 = ofN a.value ∧ s.reg 20 = ofN a.root ∧ s.reg 21 = ofN a.scratch ∧
    s.reg 18 = ofN (nd m a) ∧ s.reg 9 = ofN (a.scratch + 96) ∧ s.reg 22 = ofN (a.scratch + 160) ∧
    s.reg 10 = ofN (a.scratch + 96) ∧ s.reg 11 = ofN (nd m a) ∧ s.reg 12 = sp1 e ∧
    s.reg 13 = ofN (a.scratch + 160) :=
  ⟨h 2 _ rfl, h 19 _ rfl, h 20 _ rfl, h 21 _ rfl, h 18 _ rfl, h 9 _ rfl, h 22 _ rfl, h 10 _ rfl, h 11 _ rfl,
    h 12 _ rfl, h 13 _ rfl⟩

/-- The call of `ssz_value_level`, as one segment. -/
theorem call1 (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (hbig : ¬scr m a < nScr m a) {s : CPU}
    (st : St Tr e.base e.cpu 0x1684 (W1 e m a) (viewJ m a e) s) :
    ∃ out A n cs, Seg e.base e.cpu.mem s 0 out 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      n ≤ 1 + 320 ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧
      Post Ssz.Contract.ValueLevel.spec b e (writable m a) m 128 0 (mc1 e m a) (vlArgs m a (sp1 e).toNat) s out ∧
      HoldsLevel (fun p => out.mem.read8 p) (Ssz.Reference.scrLevelAt a.scratch)
        (Ssz.Proofs.Reference.CallSite.HashTreeRootCall.topLevel m a) := by
  have F := facts ent adm
  have hv := ent.1.1
  have hs := big_scr hv hbig
  have sF := F.sF
  have big : b ≤ (e.cpu.reg 2).toNat := by have := F.sp; omega
  obtain ⟨hSet, hslot⟩ := setup1 ent adm hb hbig
  obtain ⟨hE, hres, hRd, hWr⟩ := valueLevel_call ent hSet (big_root hv hbig) hslot
  have eqV : EqualAt Ssz.Contract.ValueLevel.spec .riscv64 ssz_value_level.stepBound
      (MachineL.machine Image.ssz_value_level ssz_value_level.args ssz_value_level.bound
        Ssz.Contract.ValueLevel.spec.readable Ssz.Contract.ValueLevel.spec.writable) (mc1 e m a)
      (vlArgs m a (sp1 e).toNat) :=
    (MachineL.equal_iff _ _ _ _).mp ssz_value_level.equal _ _ hE
  have K := viewJ_known st.known
  have nO := no_lt hv
  have ndF : nd m a < 2 ^ 64 := by
    obtain ⟨tA, tF, no, -, hr, hnc, s48⟩ := desc_facts hv
    have : 72 * rootI m a + 72 ≤ 72 * u64At m (a.type + 16) := by omega
    unfold nd; omega
  have hsp : sp1 e = ofN (sp1 e).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have h1 := sp1_toNat (e := e) (by omega)
  obtain ⟨out, A, n, cs, seg, ok, hn, hc, P⟩ := callStepI eqV adm st.auth st.pc Listed.at_a4 (by imgH)
    (by decide) (by decide) (fun p => by rw [st.mem]; rfl)
    (by
      rw [st.mem]
      exact Chg.writesW (Chg.entry adm) (fun w hw i hi =>
        (w1_in adm hb (by omega) w hw i hi).imp id (inScr_w (by omega))))
    (by rw [K.1]; exact sp1_eq) (by unfold ssz_value_level.bound; omega) (by decide)
    (argRegs4 (by rw [K.2.2.2.2.2.2.2.1]; rfl) (by rw [K.2.2.2.2.2.2.2.2.1]; show ofN (nd m a) = ofN ((descriptorAt m a.type).nodeAddr (descriptorAt m a.type).root); rw [nodeAddr_eq])
      (by rw [K.2.2.2.2.2.2.2.2.2.1]; exact hsp) (by rw [K.2.2.2.2.2.2.2.2.2.2]; rfl))
    (by
      intro x hx
      simp only [ssz_value_level.args, vlArgs, ctxOf, scrCtx, Ssz.Reference.scrLevelAt, scrLevel, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with h | h | h | h <;> rw [h]
      · omega
      · rw [nodeAddr_eq]; exact ndF
      · exact (sp1 e).isLt
      · omega)
    (by simp only [ssz_value_level.args, List.length_cons, List.length_nil]; omega)
    (fun p hp => by
      rcases hRd p hp with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (frame_bytes (b := b) (by omega) (j := 0) (n := 32) (by omega)
          (by rw [Nat.add_zero]; exact h))))
      · have hz : ctxZero (mc1 e m a) (ctxOf a) = (zv e.base).toNat := by
          unfold ctxZero ctxOf scrCtx
          rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega]
          exact (words1 adm hb (by omega) (by omega)).zero
        rw [hz] at h
        exact Or.inr (Or.inr (Or.inr (zt_image adm h))))
    hWr
  refine ⟨out, A, n, cs, seg, ok, hn, ?_, P, (hres _ _ P.res).2⟩
  intro c hcs
  rcases hc c hcs with h | h
  · rw [h, name_value]; exact (by decide : "ssz_value_level" ∈ spec.callees)
  · exact absurd h (by simp [Ssz.Contract.ValueLevel.spec])

end

end Ssz.RISCV64.ssz_hash_tree_root
