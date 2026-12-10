import SszProofs.RISCV64.ssz_hash_tree_root.PubA
import SszProofs.RISCV64.ssz_hash_tree_root.Call1
import SszProofs.RISCV64.ssz_hash_tree_root.Call3

/-! `ssz_hash_tree_root`: the two calls (`ssz_value_level` at 0x844, `ssz_level_root` at 0x860) with
the callee's entry, admissible entry, finished run and exact caller accesses (copies of `call1` and
`call2` through `callTraceI`). -/

namespace Ssz.RISCV64.ssz_hash_tree_root

open Crypto.RISCV64
open Ssz.Contract.HashTreeRoot
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt routineBase runCall)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeName calleeSaved)
open Ssz.RISCV64.MachineL (EqualAt Admissible)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.HashTreeRootCall (Setup ctxOf vlArgs valueLevel_call lrArgs topLevel levelRoot_call)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {s out t : CPU}

/-- The call of `ssz_value_level`, as one segment. -/
theorem call1T (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (hbig : ¬scr m a < nScr m a) {s : CPU}
    (st : St Tr e.base e.cpu 0x844 (W1 e m a) (viewJ m a e) s) :
    ∃ (out : CPU) (ec : Env) (tr : List Ssz.RISCV64.Event), ec.base = e.base ∧ ec.cpu.reg 2 = sp1 e ∧
      Admissible Image.ssz_value_level (ssz_value_level.args (vlArgs m a (sp1 e).toNat)) ssz_value_level.bound
        (Ssz.Contract.ValueLevel.spec.readable (mc1 e m a) (vlArgs m a (sp1 e).toNat))
        (Ssz.Contract.ValueLevel.spec.writable (mc1 e m a) (vlArgs m a (sp1 e).toNat)) ec (mc1 e m a) ∧
      Ssz.Contract.ValueLevel.entry (mc1 e m a) (vlArgs m a (sp1 e).toNat) ∧
      runCall e.base ec.cpu 0 tr.length = some (out, tr) ∧
      Seg e.base e.cpu.mem s 0 out 0 ([.fetch s.pc 4] ++ Machine.accesses tr) (1 + tr.length)
        (calleeName e.base (routineBase e.base Image.ssz_value_level) :: Machine.calls e.base tr) ∧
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
  obtain ⟨out, ec, tr, hec, heb, admc, hrun, seg, P⟩ := callTraceI eqV adm st.auth st.pc Listed.at_a4 (by imgH)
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
  refine ⟨out, ec, tr, heb, ?_, admc, hE, hrun, seg, P, (hres _ _ P.res).2⟩
  rw [hec, jal_reg' _ _ (by decide) (by decide), K.1]

/-- The call of `ssz_level_root`, as one segment. -/
theorem call2T (rootS : RootStep) (progS : ProgStep) (subS : SubStep) (leafS : LeafStep)
    (ent : entry m a) (adm : Adm b e m a) (hb1 : 6624 + 128 ≤ b) (hb2 : b ≤ 6720 + 128)
    (hbig : ¬scr m a < nScr m a) (h : After1 b e m a s out)
    (st : St Tr e.base out 0x860 (W2 m a) (viewK m a e) t) :
    ∃ (out2 : CPU) (ec : Env) (tr : List Ssz.RISCV64.Event), ec.base = e.base ∧ ec.cpu.reg 2 = sp1 e ∧
      Admissible Image.ssz_level_root (Root.args (lrArgs m a)) (b - 128)
        (Ssz.Contract.LevelRoot.spec.readable (mc2 m a out) (lrArgs m a))
        (Ssz.Contract.LevelRoot.spec.writable (mc2 m a out) (lrArgs m a)) ec (mc2 m a out) ∧
      Ssz.Contract.LevelRoot.entry (mc2 m a out) (lrArgs m a) ∧
      runCall e.base ec.cpu 0 tr.length = some (out2, tr) ∧
      Seg e.base e.cpu.mem t 0 out2 0 ([.fetch t.pc 4] ++ Machine.accesses tr) (1 + tr.length)
        (calleeName e.base (routineBase e.base Image.ssz_level_root) :: Machine.calls e.base tr) ∧
      Post Ssz.Contract.LevelRoot.spec b e (writable m a) m 128 (b - 128) (mc2 m a out) (lrArgs m a) t out2 ∧
      (out2.reg 10).toNat = 0 ∧ result m a 0 (fun p => out2.mem.read8 p) := by
  have F := facts ent adm
  have hv := ent.1.1
  have hs := big_scr2 hv hbig
  have sF := F.sF
  unfold scr at sF hs
  have P := h.post
  have hS2 := setup2 ent adm (by omega) hbig h
  obtain ⟨hE, hres, hRd, hWr⟩ := levelRoot_call ent hS2 (big_root hv hbig) (lev2 ent adm hbig h) (work2 ent adm hbig)
    (zal2 ent adm (by omega) hbig h)
  have M := mem2 ent adm (by omega) hbig h
  have dAg2 : AgreeOn (descriptorBytes m a.type) m (mc2 m a out) := fun p hp => M.readable p (Or.inl hp)
  have hlv : lvR (mc2 m a out) (lrArgs m a) ≤ 12 := by
    show levelsOf (descriptorAt (mc2 m a out) a.type) (descriptorAt m a.type).root ≤ 12
    rw [levelsOf_agree hv dAg2]; exact levels_le hv
  have eqR : EqualAt Ssz.Contract.LevelRoot.spec .riscv64 sbRoot
      (MachineL.machine Image.ssz_level_root Root.args (b - 128) Ssz.Contract.LevelRoot.spec.readable
        Ssz.Contract.LevelRoot.spec.writable) (mc2 m a out) (lrArgs m a) :=
    root_tight rootS progS subS leafS hE (by
      have h12 : lvR (mc2 m a out) (lrArgs m a) ≤ 12 := hlv
      unfold tR; omega) (by
      show b - 128 ≤ Ssz.Contract.L0.recursiveStack .riscv64
      have : Ssz.Contract.L0.recursiveStack .riscv64 = 6720 := rfl
      omega)
  have K := viewK_known st.known
  have hz : ctxZero (mc2 m a out) (ctxOf a) = (zv e.base).toNat := by
    have hF : a.scratch + 144 ≤ 2 ^ 64 := by omega
    unfold ctxZero ctxOf scrCtx
    rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega, word2 M hF (by omega) (by omega)]
    exact (words1 adm (by omega) (by unfold scr; omega) hF).zero
  obtain ⟨out2, ec, tr, hec, heb, admc, hrun, seg, P2⟩ := callTraceI eqR adm (LocalCallL.Auth.trans P.auth st.auth) st.pc
    Listed.at_c0 (by imgH) (by decide) (by decide) (fun p => by rw [st.mem]; rfl)
    (by
      rw [st.mem]
      refine Chg.writesW P.chg (fun w hw i hi => Or.inr ?_)
      simp only [W2, List.mem_singleton] at hw
      subst hw
      right; unfold scratchBytes Within scratchSize
      rw [add0, ← BitVec.ofNat_add, toNat_of (by omega)]; omega)
    (by rw [K.1]; exact sp1_eq) (by omega) (by decide)
    (argRegs4 (by rw [K.2.1]; rfl) (by rw [K.2.2.1]; rfl) (by rw [K.2.2.2.1]; rfl) K.2.2.2.2)
    (by
      intro x hx
      simp only [Root.args, lrArgs, ctxOf, scrCtx, Ssz.Reference.scrLevelAt, scrLevel, Ssz.Reference.scrWorkAt,
        scrWork, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h' | h' | h' | h' <;> rw [h']
      · omega
      · omega
      · omega
      · have := F.rF; omega)
    (by simp only [Root.args, List.length_cons, List.length_nil]; omega)
    (fun p hp => by
      rcases hRd p hp with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · rw [hz] at h'
        exact Or.inr (Or.inr (Or.inr (zt_image adm h'))))
    hWr
  have R := hres _ _ P2.res
  refine ⟨out2, ec, tr, heb, ?_, admc, hE, hrun, seg, P2, R.1, R.2.2⟩
  rw [hec, jal_reg' _ _ (by decide) (by decide), K.1]

end

end Ssz.RISCV64.ssz_hash_tree_root
