import SszProofs.ARM64.ssz_decode_value.PubChildFootprint
import SszProofs.ARM64.ssz_decode_value.PubR
import SszProofs.ARM64.ssz_decode_value.SelfCall2

/-!
The pair lemma for a child call (`child_pr`): the callee entry built from the two call states is
a `Pr`. The two callers are a `Pr`; at the BL both runs have the same slot `(t, sc)` at `sl` and the
same cursor `st'` (`ChildSetup` of each run). Then the two call memories agree on the child's
readable bytes, the callee's `Adm` of run 2 follows from run 1's data (same `room`), and the
base, `sha` and SP of the two callee entries agree.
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

/-! ## The pair lemma -/

section child
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- **The callee entry of two runs is a `Pr`.** The callers are a `Pr`; at the BL of each run the state
`u_i` calls the callee with the call memory `u_i.mem` and the arguments `childArgs m₁ a j sl room` (the
same in both runs: the node address, `sl`, the cursor and `room`). Both runs have the same slot `(t, sc)`
at `sl` and the same cursor `st'` (`ChildSetup`); `top` is the caller's reference call.
The hypotheses `tgt` to `Cwr` are those of `call_adm` for run 1; run 2 has its own `tgt`, argument
registers and `core`. The callee environments are `calleeEnv` with the stack grant `levelStack` of each
run's call memory (equal). -/
theorem child_pr_of_pos (p : Pr e₁ e₂ m₁ m₂ a)
    {u₁ u₂ : State} {evs₁ evs₂ : List Event}
    (core₁ : Core e₁ m₁ a u₁ evs₁) (core₂ : Core e₂ m₂ a u₂ evs₂)
    {off : BitVec 64} {j sl room : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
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
    (cs₁ : ChildSetup m₁ (fun q => u₁.mem.read8 q) a sl t sc st')
    (cs₂ : ChildSetup m₂ (fun q => u₂.mem.read8 q) a sl t sc st')
    (hpos : pos m₁ a ≤ st'.pos ∧ st'.pos ≤ endAddr m₁ a)
    (hent : entry (fun q => u₁.mem.read8 q) (childArgs m₁ a j sl room)) :
    Pr (calleeEnv e₁.base e₁.sha (.bl off) u₁ (levelStack (fun q => u₁.mem.read8 q) (childArgs m₁ a j sl room)))
      (calleeEnv e₂.base e₂.sha (.bl off) u₂ (levelStack (fun q => u₂.mem.read8 q) (childArgs m₁ a j sl room)))
      (fun q => u₁.mem.read8 q) (fun q => u₂.mem.read8 q) (childArgs m₁ a j sl room) := by
  have he₁ := p.he₁
  have he₂ := p.he₂
  have haC : Ssz.Proofs.Reference.Frame.AgreeOn (DecRdN m₁ a) m₁ m₂ := fun q hq => (p.ag q hq).symm
  obtain ⟨hS, -⟩ := nums_frame_narrow he₁ haC
  have hca : childArgs m₂ a j sl room = childArgs m₁ a j sl room := by
    unfold childArgs; rw [Ssz.Proofs.Reference.Frame.nodeAddr_same hS]
  have haCh := child_agree_narrow he₁ haC cs₁ cs₂ hpos.1 hpos.2 (j := j) (room := room)
  have agc := fun q hq => (haCh q hq).symm
  have hctx₂ := Ssz.Proofs.Reference.Frame.context_frame he₂.1 cs₂.shared
  have hn := cs₂.cnext.2.trans cs₁.cnext.2.symm
  have hent₂ := child_entry_frame_narrow hent haCh hctx₂ hn
  have rc := refAgree_of_agree he₁ p.ag
  have rch := refAgree_of_agree hent agc
  obtain ⟨rdC, wrC⟩ := footprint_frame_narrow he₁ haC
  obtain ⟨rdCh, wrCh⟩ := footprint_frame_narrow hent haCh
  have lsA : levelStack m₂ a = levelStack m₁ a := by rw [levelStack_eq, levelStack_eq, rc.rank]
  have lsC : levelStack (fun q => u₂.mem.read8 q) (childArgs m₁ a j sl room) =
      levelStack (fun q => u₁.mem.read8 q) (childArgs m₁ a j sl room) := by
    rw [levelStack_eq, levelStack_eq, rch.rank]
  have A₁c := call_adm he₁ p.A₁ core₁ tgt₁ x0₁ x1₁ x2₁ x3₁ hsl₁ hj hBc Crd Cwr
  have hsl₂ : (S0 e₂.state + 96#64).toNat = sl := by
    rw [← hsl₁]; unfold S0; rw [p.sp]
  have hj₂ : j < (D m₂ a).nodesCount := by rw [hS.nodesCount]; exact hj
  have hBc₂ : 192 + levelStack (fun q => u₂.mem.read8 q) (childArgs m₂ a j sl room) ≤ levelStack m₂ a := by
    rw [hca, lsC, lsA]; exact hBc
  have Crd₂ : ∀ q, readable (fun q => u₂.mem.read8 q) (childArgs m₂ a j sl room) q →
      readable m₂ a q ∨ Ssz.Layout.Within sl 32 q := by
    intro q hq
    rw [hca, rdCh] at hq
    rw [rdC]
    exact Crd q hq
  have Cwr₂ : ∀ q, writable (fun q => u₂.mem.read8 q) (childArgs m₂ a j sl room) q → writable m₂ a q := by
    intro q hq
    rw [hca, wrCh] at hq
    rw [wrC]
    exact Cwr q hq
  have A₂c := call_adm he₂ p.A₂ core₂ tgt₂ x0₂ x1₂ x2₂ x3₂ hsl₂ hj₂ hBc₂ Crd₂ Cwr₂
  rw [hca] at A₂c
  refine ⟨hent, hent₂, A₁c, A₂c, p.base, p.sha, ?_, agc⟩
  show (calleeEnv e₁.base e₁.sha (.bl off) u₁ _).state.sp = (calleeEnv e₂.base e₂.sha (.bl off) u₂ _).state.sp
  rw [Ssz.ARM64.MerkleRec.callee_sp, Ssz.ARM64.MerkleRec.callee_sp, core₁.ctx.sp, core₂.ctx.sp,
    sp_T0, sp_T0]
  unfold S0; rw [p.sp]

theorem child_pr (p : Pr e₁ e₂ m₁ m₂ a)
    {u₁ u₂ : State} {evs₁ evs₂ : List Event}
    (core₁ : Core e₁ m₁ a u₁ evs₁) (core₂ : Core e₂ m₂ a u₂ evs₂)
    {off : BitVec 64} {j sl room : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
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
    (cs₁ : ChildSetup m₁ (fun q => u₁.mem.read8 q) a sl t sc st')
    (cs₂ : ChildSetup m₂ (fun q => u₂.mem.read8 q) a sl t sc st')
    (top : TopCall m₁ a j t sc st')
    (hent : entry (fun q => u₁.mem.read8 q) (childArgs m₁ a j sl room)) :
    Pr (calleeEnv e₁.base e₁.sha (.bl off) u₁ (levelStack (fun q => u₁.mem.read8 q) (childArgs m₁ a j sl room)))
      (calleeEnv e₂.base e₂.sha (.bl off) u₂ (levelStack (fun q => u₂.mem.read8 q) (childArgs m₁ a j sl room)))
      (fun q => u₁.mem.read8 q) (fun q => u₂.mem.read8 q) (childArgs m₁ a j sl room) := by
  obtain ⟨hco, -⟩ := Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk p.he₁ top
  exact child_pr_of_pos p core₁ core₂ tgt₁ x0₁ x1₁ x2₁ x3₁ tgt₂ x0₂ x1₂ x2₂ x3₂ hsl₁ hj hBc Crd Cwr cs₁ cs₂
    ⟨hco.1.2.1, hco.1.1.2.2.2.1⟩ hent

end child

end Ssz.ARM64.ssz_decode_value.Pub
