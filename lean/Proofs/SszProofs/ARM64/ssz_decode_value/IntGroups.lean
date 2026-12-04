import SszProofs.ARM64.ssz_decode_value.IntFacts
import SszProofs.ARM64.ssz_decode_value.PathC
import SszProofs.ARM64.ssz_decode_value.PathD3
import SszProofs.ARM64.ssz_decode_value.PathE15
import SszProofs.ARM64.ssz_decode_value.PathsN

/-!
Groups C, D, E with no hypothesis, for the `stB` of Paths.lean: `path_c`, `path_d`
(`PathDn`, the statement of PathD3.lean), `path_e'`, and `path_dN : PathDN stB` (group D
for `PathsN`: labels 30 and 31 with the bounds 32 and 48; the proof of `path_d_of` with
`J31N` in place of `J31`).
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.ARM64.ssz_verify_merkle_proof (subFlags)
open Ssz.Layout (u64At ctxWrite u64Bytes byteAt SlotRef)
open Ssz.Reference (DState decStep decFinish decPart partRefWrite DecChild)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- **Group (c)**, no hypothesis. -/
theorem path_c : PathC stB := path_c_of errNZ callStores

/-- **Group (d)** in the form of PathD3.lean (`PathDn`: `J31` to `J30n`), no hypothesis. -/
theorem path_d : PathDn stB := path_d_of errNZ callStores baseLeI

/-- **Group (e)**, no hypothesis. -/
theorem path_e' : PathE stB := path_e errNZ callStores

/-- **Group (d)** for `PathsN` (`J31N` to `J30N`), no hypothesis. -/
theorem path_dN : PathDN stB := by
  intro e m a he adm ih j31 j288 u evs r b stp core hl pc hP pr cur
  have A : Adm e m a := adm
  have klt : (nd m a).kind < 2 ^ 64 := by rw [nd, (node_of he).2.2]; exact u64_lt m _
  obtain ⟨u1, q1, c1, f1⟩ := step_cmpi (ret := ret e) core.ctx pc (by decide) i1872
  have core1 := core.ext q1 c1 (good_pev1 A 1872) (fun j _ => f1.regs j) (fun p _ => by rw [f1.mem])
  by_cases hk : (nd m a).kind = Ssz.Layout.kindContainer
  · obtain ⟨u2, q2, c2, j2⟩ := step_bcond_next (ret := ret e) c1 f1.pc (by decide) i1876
      (by rw [f1.pstate, ne_iff', pr.x24, hk]; decide)
    have core2 := core1.ext q2 c2 (good_pev1 A 1876) (fun j _ => j2.regs j) (fun p _ => by rw [j2.mem])
    have kk : ∀ j, u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j => by rw [j2.regs, f1.regs]
    rcases hP with ⟨_, hk', _⟩ | ⟨hpl, hs0, rfl, rfl, rfl⟩
    · exact absurd hk hk'
    · exact d_cont errNZ callStores baseLeI he A ih j288 hpl hs0 hk core2
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j2.pc
        ⟨by rw [kk]; exact pr.x22, by rw [kk]; exact pr.x23, by rw [kk]; exact pr.x24, by rw [kk]; exact pr.x25⟩
        (g_cur cur (by rw [j2.mem, f1.mem]))
  · obtain ⟨u2, q2, c2, j2⟩ := step_bcond_taken (ret := ret e) (d := 1956) c1 f1.pc (by decide) i1876 (by decide)
      (by rw [f1.pstate, ne_iff', pr.x24]
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]
          intro h
          exact hk ((ofNat_eq_iff klt (by decide)).mp h))
    have core2 := core1.ext q2 c2 (good_pev1 A 1876) (fun j _ => j2.regs j) (fun p _ => by rw [j2.mem])
    have kk : ∀ j, u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j => by rw [j2.regs, f1.regs]
    exact j31 u2 _ r b stp core2 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      j2.pc hP hk ⟨by rw [kk]; exact pr.x22, by rw [kk]; exact pr.x23, by rw [kk]; exact pr.x24,
        by rw [kk]; exact pr.x25⟩ (g_cur cur (by rw [j2.mem, f1.mem]))

end Ssz.ARM64.ssz_decode_value
