import SszProofs.ARM64.ssz_level_root.PubAgree

/-!
`ssz_level_root`, one run, for the two-run proof: the events of any walk of an admissible entry are the
head (`enterTrace`, `preTr`), the two events at the branch on the depth, the BL to the callee with its
events, the jump (non-spine only), and the tail (`MidShape`); with the facts about the callee call.
-/

namespace Ssz.ARM64.ssz_level_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.Frame Ssz.Reference
  Ssz.Contract.L0

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

section
variable {e : Env} {m : Bytes} {a : LevelRoot.Args}

theorem shape_sub (he : LevelRoot.entry m a) (A : Adm e m a) (hnsp : ¬(LevelRoot.L m a).depth = depthSpine)
    (ih : IHSub m a) {f : State} {evs : List Event} (w : DWalk e.base e.sha 0 e.state f evs) :
    ∃ t g evsS evs2,
      Ctx e.base e.sha (s0 e.state) F18 (Wr e.state (fun _ => False) 0) t ∧
      BlOut e.base 1300 e.state t (dep e.state) ∧ SubOut e m a t g evsS ∧ MidShape e m a evs2 ∧
      evs = (enterTrace e.base 1216 e.state.sp 144 ++ preTr e.base e.state) ++
        ([pev e.base 1292 (S0 e.state), aev e.base 1296 (S0 e.state) true (S0 e.state + 104#64)] ++
          (((mkEvent e.sha (.bl 0x7c#64) t :: evsS) ++ [pev e.base 1304 (S0 e.state)]) ++ evs2)) := by
  have r := room he A
  have al := S0_aligned A.spAligned r.1
  have w96 := w96_of he A
  obtain ⟨u, sgH, c0, po⟩ := head (ret := e.state.readReg64 (x 30)) he A
  have hne : dep e.state ≠ 64#64 := dep_ne he A hnsp
  obtain ⟨t, sgB, ct, pt⟩ := pre_bounded (ret := e.state.readReg64 (x 30)) c0 po hne al w96
  obtain ⟨f₀, evs1, sgS, so⟩ := call_sub (ret := e.state.readReg64 (x 30)) he A ih hnsp ct pt
  obtain ⟨g, evsM, sgM, mo, hM⟩ := mid_of_sub he A ct pt sgS so
  obtain ⟨fin, evs2, ⟨w', -⟩, ms⟩ := after_mid he A mo
  obtain ⟨-, rfl⟩ := w.unique (sgH.walk (sgB.walk (sgM.walk w'))).1
  subst hM
  exact ⟨t, f₀, evs1, evs2, ct, pt, so, ms, rfl⟩

theorem shape_prog (he : LevelRoot.entry m a) (A : Adm e m a) (hsp : (LevelRoot.L m a).depth = depthSpine)
    (ih : IHProg m a) {f : State} {evs : List Event} (w : DWalk e.base e.sha 0 e.state f evs) :
    ∃ t g evsS evs2,
      Ctx e.base e.sha (s0 e.state) F18 (Wr e.state (fun _ => False) 0) t ∧
      BlOut e.base 1312 e.state t 0#64 ∧ ProgOut e m a t g evsS ∧ MidShape e m a evs2 ∧
      evs = (enterTrace e.base 1216 e.state.sp 144 ++ preTr e.base e.state) ++
        ([pev e.base 1292 (S0 e.state), aev e.base 1308 (S0 e.state) true (S0 e.state + 104#64)] ++
          ((mkEvent e.sha (.bl 0x260#64) t :: evsS) ++ evs2)) := by
  have r := room he A
  have al := S0_aligned A.spAligned r.1
  have w96 := w96_of he A
  obtain ⟨u, sgH, c0, po⟩ := head (ret := e.state.readReg64 (x 30)) he A
  obtain ⟨t, sgB, ct, pt⟩ := pre_spine (ret := e.state.readReg64 (x 30)) c0 po (dep_eq64 he A hsp) al w96
  obtain ⟨f₀, evs1, sgS, so⟩ := call_prog (ret := e.state.readReg64 (x 30)) he A ih hsp ct pt
  obtain ⟨g, evsM, sgM, mo, hM⟩ := mid_of_prog he A ct pt sgS so
  obtain ⟨fin, evs2, ⟨w', -⟩, ms⟩ := after_mid he A mo
  obtain ⟨-, rfl⟩ := w.unique (sgH.walk (sgB.walk (sgM.walk w'))).1
  subst hM
  exact ⟨t, f₀, evs1, evs2, ct, pt, so, ms, rfl⟩

end

end Ssz.ARM64.ssz_level_root
