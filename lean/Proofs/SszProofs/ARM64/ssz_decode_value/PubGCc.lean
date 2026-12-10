import SszProofs.ARM64.ssz_decode_value.PubGCb
import SszProofs.ARM64.MerkleRecPubCall

/-!
Public trace, group C (label 20), part 3: the pair lemma for the child call (`child_pr_g`, a copy of
`child_pr` with the child's setup at the slot `t0` and cursor state `st0` -- the wrapped ones in measure
mode -- and the bounds of `st0.pos` as hypotheses instead of `TopCall`), and `c_call_two`: one `DE_CHILD`
call in both runs: the callee's events are equal (the induction hypothesis `IHypP` at the callee's `Pr`).
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.Layout (u64At HoldsU64 SlotRef slotAt slotScope readLE byteAt SameBytes addr)
open Ssz.Reference (DState decWalk nodeRec)
open Ssz.ARM64.ssz_decode_value Ssz.ARM64.MerkleRec
open Ssz.Proofs.Reference.CallSite.DecodeChild (childArgs ChildSetup TopCall)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section child
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- `child_pr` with the child's setup at `(t0, st0)`. -/
theorem child_pr_g (p : Pr e₁ e₂ m₁ m₂ a)
    {u₁ u₂ : State} {evs₁ evs₂ : List Event}
    (core₁ : Core e₁ m₁ a u₁ evs₁) (core₂ : Core e₂ m₂ a u₂ evs₂)
    {off : BitVec 64} {j sl room : Nat} {t0 : SlotRef} {sc : Nat} {st0 : DState}
    (tgt₁ : u₁.pc + off = e₁.base + BitVec.ofNat 64 6448)
    (x0₁ : u₁.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (x1₁ : u₁.readReg64 (.gpr 1#5) = BitVec.ofNat 64 ((D m₁ a).nodeAddr j))
    (x2₁ : u₁.readReg64 (.gpr 2#5) = BitVec.ofNat 64 sl)
    (x3₁ : u₁.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.cursor)
    (tgt₂ : u₂.pc + off = e₂.base + BitVec.ofNat 64 6448)
    (x0₂ : u₂.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx)
    (x1₂ : u₂.readReg64 (.gpr 1#5) = BitVec.ofNat 64 ((D m₂ a).nodeAddr j))
    (x2₂ : u₂.readReg64 (.gpr 2#5) = BitVec.ofNat 64 sl)
    (x3₂ : u₂.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a.cursor)
    (hsl₁ : (S0 e₁.state + 96#64).toNat = sl) (hj : j < (D m₁ a).nodesCount)
    (hBc : 192 + levelStack (fun q => u₁.mem.read8 q) (childArgs m₁ a j sl room) ≤ levelStack m₁ a)
    (Crd : ∀ q, readable (fun q => u₁.mem.read8 q) (childArgs m₁ a j sl room) q →
      readable m₁ a q ∨ Ssz.Layout.Within sl 32 q)
    (Cwr : ∀ q, writable (fun q => u₁.mem.read8 q) (childArgs m₁ a j sl room) q → writable m₁ a q)
    (cs₁ : ChildSetup m₁ (fun q => u₁.mem.read8 q) a sl t0 sc st0)
    (cs₂ : ChildSetup m₂ (fun q => u₂.mem.read8 q) a sl t0 sc st0)
    (hl1 : pos m₁ a ≤ st0.pos) (hl2 : st0.pos ≤ endAddr m₁ a)
    (hent : entry (fun q => u₁.mem.read8 q) (childArgs m₁ a j sl room)) :
    Pr (calleeEnv e₁.base e₁.sha (.bl off) u₁ (levelStack (fun q => u₁.mem.read8 q) (childArgs m₁ a j sl room)))
      (calleeEnv e₂.base e₂.sha (.bl off) u₂ (levelStack (fun q => u₂.mem.read8 q) (childArgs m₁ a j sl room)))
      (fun q => u₁.mem.read8 q) (fun q => u₂.mem.read8 q) (childArgs m₁ a j sl room) :=
  child_pr_of_pos p core₁ core₂ tgt₁ x0₁ x1₁ x2₁ x3₁ tgt₂ x0₂ x1₂ x2₂ x3₂ hsl₁ hj hBc Crd Cwr cs₁ cs₂
    ⟨hl1, hl2⟩ hent


/-- **One `DE_CHILD` call of the two runs.** `c₁`, `c₂` are `de_call_c_x` for the two runs (the same slot, cursor
state and child setup). The events of the BL and the callee are the same: the callee entry of the two runs is a
`Pr` (`child_pr_g`), so `IHypP` gives its two walks, which are the callee's walks of the runs. -/
theorem c_call_two (pr : Pr e₁ e₂ m₁ m₂ a) (ihp : IHypP m₁ a)
    {u₁ u₂ : State} {evs₁ evs₂ : List Event} {off : BitVec 64} {j : Nat} {t : Ssz.Layout.SlotRef} {sc : Nat}
    {st' : DState} {t0 : Ssz.Layout.SlotRef} {st0 : DState} {v₁ v₂ g₁ g₂ : State} {e₁' e₂' : List Event}
    (core₁ : Core e₁ m₁ a u₁ evs₁) (core₂ : Core e₂ m₂ a u₂ evs₂)
    (c₁ : CCall e₁ m₁ a u₁ evs₁ off j t sc st' t0 st0 v₁ g₁ e₁')
    (c₂ : CCall e₂ m₂ a u₂ evs₂ off j t sc st' t0 st0 v₂ g₂ e₂') :
    (mkEvent e₁.sha (.bl off) v₁ :: e₁') = (mkEvent e₂.sha (.bl off) v₂ :: e₂') := by
  have hS0 : S0 e₂.state = S0 e₁.state := by unfold S0; rw [pr.sp]
  have x2₂ : v₂.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (S0 e₁.state + 96#64).toNat := by
    rw [c₂.x2, hS0]
  have cs₂ : ChildSetup m₂ (fun q => v₂.mem.read8 q) a (S0 e₁.state + 96#64).toNat t0 sc st0 := by
    rw [← hS0]
    exact c₂.cs
  have prc := child_pr_g pr c₁.core c₂.core (sl := (S0 e₁.state + 96#64).toNat) (room := 0)
    c₁.tgt c₁.x0 c₁.x1 c₁.x2 c₁.x3 c₂.tgt c₂.x0 c₂.x1 x2₂ c₂.x3
    rfl c₁.hj c₁.hBc c₁.Crd c₁.Cwr c₁.cs cs₂ c₁.hl1 c₁.hl2 c₁.ent
  obtain ⟨f₁, f₂, L₁, L₂, W₁, W₂, hS⟩ := ihp _ _ _ _ _ (by have := c₁.hlt; omega) prc
  obtain ⟨-, rfl⟩ := DWalk.unique c₁.walk W₁.1
  obtain ⟨-, rfl⟩ := DWalk.unique c₂.walk W₂.1
  have hsp : v₂.sp = v₁.sp := by
    rw [c₁.core.ctx.sp, c₂.core.ctx.sp, sp_T0, sp_T0]; unfold S0; rw [pr.sp]
  have hpc : v₂.pc = v₁.pc := by rw [c₁.pc, c₂.pc, pr.base]
  have hne : v₁.pc + off ≠ e₁.sha := by
    rw [c₁.tgt]
    exact Ssz.ARM64.MerkleRec.local_ne_sha (by have ts : textBytes = 11728 := rfl; omega) pr.A₁.placed
  have hev : mkEvent e₂.sha (.bl off) v₂ = mkEvent e₁.sha (.bl off) v₁ := by
    rw [← pr.sha]
    exact Ssz.ARM64.MerkleRec.mkEvent_bl_congr hpc hsp (by rw [hpc]; exact hne)
  rw [hev]
  exact congrArg (List.cons _) hS


/-- A `CCall` for equal parameters. -/
theorem CCall.cast {e : Env} {m : Bytes} {a : Args} {u : State} {evs : List Event} {off : BitVec 64}
    {j j' : Nat} {t t' : Ssz.Layout.SlotRef} {sc sc' : Nat} {st₁ st₁' : DState} {t0 t0' : Ssz.Layout.SlotRef}
    {st0 st0' : DState} {v g : State} {evs' : List Event} (hj : j = j') (ht : t = t') (hsc : sc = sc')
    (hst : st₁ = st₁') (h0 : t0 = t0') (h1 : st0 = st0') (c : CCall e m a u evs off j t sc st₁ t0 st0 v g evs') :
    CCall e m a u evs off j' t' sc' st₁' t0' st0' v g evs' := by
  subst hj ht hsc hst h0 h1
  exact c

end child

end Ssz.ARM64.ssz_decode_value.Pub
