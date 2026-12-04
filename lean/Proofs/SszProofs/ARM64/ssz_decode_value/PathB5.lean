import SszProofs.ARM64.ssz_decode_value.PathB4
import SszProofs.ARM64.ssz_decode_value.PathA
import SszProofs.ARM64.ssz_decode_value.PathsN

/-!
Group (b), the dispatch of a part that is not a container (label 31, 1956 to 2092):
`ByteList` (kind 4) to 1964 (`bytelist`), `BitList` (kind 6) to 2096, else label 50.

- `JBits`: the continuation at 2096 (a `BitList` part).
- `path_b_of`: `PathBN stB` (label 31 with at most 48 events) from `BaseLe` and the `BitList` continuation.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.Reference (DState)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- 2096, a `BitList` part. -/
def JBits (stB : Bytes → Args → Nat) (e : Env) (m : Bytes) (a : Args) : Prop :=
  ∀ u evs r b stp, Core e m a u evs → evs.length ≤ 70 → u.pc = e.base + BitVec.ofNat 64 2096 →
    PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp →
    (nd m a).kind = Ssz.Layout.kindBitList → PartRegs m a u r b → CurAt m a u stp → Done e m a stB

theorem pr_keep {m : Bytes} {a : Args} {u v : State} {r b : Nat}
    (h : ∀ j, v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) (p : PartRegs m a u r b) : PartRegs m a v r b :=
  ⟨by rw [h]; exact p.x22, by rw [h]; exact p.x23, by rw [h]; exact p.x24, by rw [h]; exact p.x25⟩

/-- **Group (b)** given `BaseLe` and the `BitList` part. -/
theorem path_b_of (bl : BaseLe)
    (bits : ∀ e m a, entry m a → bmachine.admissible e m a → J288 stB e m a → JBits stB e m a) : PathBN stB := by
  intro e m a he adm j50 j288 u evs r b stp core hl pc hp hk9 pr cur
  have A : Adm e m a := adm
  have klt := kind_lt he
  obtain ⟨u1, s1, c1, f1⟩ := step_cmpi (ret := ret e) core.ctx pc (by decide) i1956
  have core1 := core.ext s1 c1 (good_pev1 A 1956) (fun j _ => f1.regs j) (fun p _ => by rw [f1.mem])
  by_cases h4 : (nd m a).kind = Ssz.Layout.kindByteList
  · obtain ⟨u2, s2, c2, j2⟩ := step_bcond_next (ret := ret e) c1 f1.pc (by decide) i1960
      (by rw [f1.pstate, ne_iff', pr.x24, h4]; rfl)
    have core2 := core1.ext s2 c2 (good_pev1 A 1960) (fun j _ => j2.regs j) (fun p _ => by rw [j2.mem])
    exact bytelist he A bl j288 (stB_ge70 m a) core2
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j2.pc hp h4
      (pr_keep (fun j => by rw [j2.regs, f1.regs]) pr) (cur.mem_eq (by rw [j2.mem, f1.mem]))
  · obtain ⟨u2, s2, c2, j2⟩ := step_bcond_taken (ret := ret e) (d := 2088) c1 f1.pc (by decide) i1960 (by decide)
      (by rw [f1.pstate, ne_iff', pr.x24]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]
          intro h; exact h4 ((ofNat_eq_iff klt (by decide)).mp h))
    have core2 := core1.ext s2 c2 (good_pev1 A 1960) (fun j _ => j2.regs j) (fun p _ => by rw [j2.mem])
    obtain ⟨u3, s3, c3, f3⟩ := step_cmpi (ret := ret e) c2 j2.pc (by decide) i2088
    have core3 := core2.ext s3 c3 (good_pev1 A 2088) (fun j _ => f3.regs j) (fun p _ => by rw [f3.mem])
    have x24 : u2.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nd m a).kind := by rw [j2.regs, f1.regs]; exact pr.x24
    by_cases h6 : (nd m a).kind = Ssz.Layout.kindBitList
    · obtain ⟨u4, s4, c4, j4⟩ := step_bcond_next (ret := ret e) c3 f3.pc (by decide) i2092
        (by rw [f3.pstate, ne_iff', x24, h6]; rfl)
      have core4 := core3.ext s4 c4 (good_pev1 A 2092) (fun j _ => j4.regs j) (fun p _ => by rw [j4.mem])
      exact bits e m a he adm j288 u4 _ r b stp core4
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j4.pc hp h6
        (pr_keep (fun j => by rw [j4.regs, f3.regs, j2.regs, f1.regs]) pr)
        (cur.mem_eq (by rw [j4.mem, f3.mem, j2.mem, f1.mem]))
    · obtain ⟨u4, s4, c4, j4⟩ := step_bcond_taken (ret := ret e) (d := 2808) c3 f3.pc (by decide) i2092 (by decide)
        (by rw [f3.pstate, ne_iff', x24]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]
            intro h; exact h6 ((ofNat_eq_iff klt (by decide)).mp h))
      have core4 := core3.ext s4 c4 (good_pev1 A 2092) (fun j _ => j4.regs j) (fun p _ => by rw [j4.mem])
      exact j50 u4 _ r b stp core4
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j4.pc hp hk9 h4 h6
        (pr_keep (fun j => by rw [j4.regs, f3.regs, j2.regs, f1.regs]) pr)
        (cur.mem_eq (by rw [j4.mem, f3.mem, j2.mem, f1.mem]))

end Ssz.ARM64.ssz_decode_value
