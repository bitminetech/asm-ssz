import SszProofs.RISCV64.ssz_hash_tree_root.Call2

/-! `ssz_hash_tree_root`: the call of `ssz_level_root` at 0x860 as one segment (`call2`). The
callee runs at stack bound `b − 128` (6624 for the contract's 6752), which the tight joint
induction covers for the root's nesting (at most 12). -/

namespace Ssz.RISCV64.ssz_hash_tree_root

open Crypto.RISCV64
open Ssz.Contract.HashTreeRoot
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt routineBase)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeName calleeSaved)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.HashTreeRootCall (Setup ctxOf vlArgs lrArgs topLevel levelRoot_call)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)
open Ssz.Proofs.Reference.CallSite.ProgressiveBounds (rootStepsP rootStepsP_mono)

local notation "ofN" => BitVec.ofNat 64

/-- The steps of the second call: one `ssz_level_root` at nesting at most 12. -/
def lrSteps : Nat := rootStepsP cst KK 12

theorem rootStepsP_le {l n : Nat} (h : l ≤ n) : rootStepsP cst KK l ≤ rootStepsP cst KK n := by
  induction n with
  | zero => have : l = 0 := by omega
            subst this; exact Nat.le_refl _
  | succ n ih =>
    rcases Nat.lt_or_ge l (n + 1) with h' | h'
    · exact Nat.le_trans (ih (by omega)) (rootStepsP_mono cst KK n)
    · have : l = n + 1 := by omega
      subst this; exact Nat.le_refl _

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {s out t : CPU}

theorem levels_le (hv : DescriptorValid m a.type) : levelsOf (descriptorAt m a.type) (descriptorAt m a.type).root ≤ 12 := by
  have := Ssz.Proofs.Reference.CallSite.root_levels_le m a.type hv
  unfold levelsOf; exact this

theorem viewK_known (h : ∀ x v, viewK m a e x = some v → t.reg x = v) :
    t.reg 2 = sp1 e ∧ t.reg 10 = ofN (a.scratch + 96) ∧ t.reg 11 = ofN (a.scratch + 160) ∧
    t.reg 12 = ofN (a.scratch + 256) ∧ t.reg 13 = ofN a.root :=
  ⟨h 2 _ rfl, h 10 _ rfl, h 11 _ rfl, h 12 _ rfl, h 13 _ rfl⟩

/-- The call of `ssz_level_root`, as one segment. -/
theorem call2 (rootS : RootStep) (progS : ProgStep) (subS : SubStep) (leafS : LeafStep)
    (ent : entry m a) (adm : Adm b e m a) (hb1 : 6624 + 128 ≤ b) (hb2 : b ≤ 6720 + 128)
    (hbig : ¬scr m a < nScr m a) (h : After1 b e m a s out)
    (st : St Tr e.base out 0x860 (W2 m a) (viewK m a e) t) :
    ∃ out2 A n cs, Seg e.base e.cpu.mem t 0 out2 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      n ≤ 1 + lrSteps ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧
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
      have := levels_le hv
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
  obtain ⟨out2, A, n, cs, seg, ok, hn, hc, P2⟩ := callStepI eqR adm (LocalCallL.Auth.trans P.auth st.auth) st.pc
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
  refine ⟨out2, A, n, cs, seg, ok, ?_, ?_, P2, R.1, ?_⟩
  · have := rootStepsP_le hlv
    unfold lrSteps; unfold sbRoot at hn; omega
  · intro c hcs
    rcases hc c hcs with h' | h'
    · rw [h', name_root]; exact (by decide : "ssz_level_root" ∈ spec.callees)
    · exact (by decide : ∀ c ∈ Ssz.Contract.LevelRoot.spec.callees, c ∈ spec.callees) c h'
  · exact R.2.2

end

end Ssz.RISCV64.ssz_hash_tree_root
