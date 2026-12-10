import SszProofs.RISCV64.ssz_hash_tree_root.PubF
import SszProofs.RISCV64.ssz_hash_tree_root.Main

/-! `ssz_hash_tree_root`: one run as pieces with exact accesses (`runOkT`, `runSmallT`), for the two-run
proof. The accesses of the run: the local pieces (lists of `PubA`, `PubC`, `finAcc`) and the two
callee runs (`ssz_value_level`, `ssz_level_root`) as events `tr₁`, `tr₂`. -/

namespace Ssz.RISCV64.ssz_hash_tree_root

open Crypto.RISCV64
open Ssz.Contract.HashTreeRoot
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt routineBase Event runCall)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeName)
open Ssz.RISCV64.MachineL (Admissible EqualAt)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.Proofs.Reference.CallSite.HashTreeRootCall (vlArgs lrArgs)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-- The accesses of a run whose check passes. -/
def okAcc (e : Env) (m : Bytes) (a : Args) (tr₁ tr₂ : List Event) : List Access :=
  pre_acc_A (e := e) (m := m) (a := a) ++ [.fetch (e.base + ofN 0x7da) 4] ++ ctxA_acc_A (e := e) (a := a) ++
    ctxB_acc_A (e := e) (a := a) ++ ctxC_acc_A (e := e) (m := m) (a := a) ++
    ([.fetch (e.base + ofN 0x844) 4] ++ Machine.accesses tr₁) ++ mid_acc_A (e := e) (a := a) ++
    ([.fetch (e.base + ofN 0x860) 4] ++ Machine.accesses tr₂) ++
    ([] ++ [.fetch (e.base + ofN 0x864) 2] ++ [.fetch (e.base + ofN (0x864 + 2)) 2]) ++ finAcc e.base (e.cpu.reg 2)

/-- The calls of a run whose check passes. -/
def okCalls (e : Env) (tr₁ tr₂ : List Event) : List String :=
  [] ++ (calleeName e.base (routineBase e.base Image.ssz_value_level) :: Machine.calls e.base tr₁) ++ [] ++
    (calleeName e.base (routineBase e.base Image.ssz_level_root) :: Machine.calls e.base tr₂) ++ [] ++ []

/-- The accesses of a run whose check fails. -/
def smallAcc (e : Env) (m : Bytes) (a : Args) : List Access :=
  pre_acc_A (e := e) (m := m) (a := a) ++ [.fetch (e.base + ofN 0x7da) 4] ++ [.fetch (e.base + ofN 0x868) 2] ++
    finAcc e.base (e.cpu.reg 2)

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The run when the check fails, with exact accesses. -/
theorem runSmallT (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (hsm : scr m a < nScr m a) :
    ∃ tf, Done e.base e.cpu tf (smallAcc e m a) (25 + 13) [] := by
  obtain ⟨u, g, -, hu⟩ := pathSmallT ent adm hb hsm
  obtain ⟨tf, d, -, -, -⟩ := finish adm hb (by decide) hu
  exact ⟨tf, g.done d⟩

/-- The run when the check passes, with exact accesses and the two callee runs. -/
theorem runOkT (rootS : RootStep) (progS : ProgStep) (subS : SubStep) (leafS : LeafStep)
    (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (hb1 : 6624 + 128 ≤ b) (hb2 : b ≤ 6720 + 128)
    (hbig : ¬scr m a < nScr m a) :
    ∃ (s out t out2 tf : CPU) (ec₁ ec₂ : Env) (tr₁ tr₂ : List Event), After1 b e m a s out ∧
      ec₁.base = e.base ∧ ec₁.cpu.reg 2 = sp1 e ∧
      Admissible Image.ssz_value_level (ssz_value_level.args (vlArgs m a (sp1 e).toNat)) ssz_value_level.bound
        (Ssz.Contract.ValueLevel.spec.readable (mc1 e m a) (vlArgs m a (sp1 e).toNat))
        (Ssz.Contract.ValueLevel.spec.writable (mc1 e m a) (vlArgs m a (sp1 e).toNat)) ec₁ (mc1 e m a) ∧
      Ssz.Contract.ValueLevel.entry (mc1 e m a) (vlArgs m a (sp1 e).toNat) ∧
      runCall e.base ec₁.cpu 0 tr₁.length = some (out, tr₁) ∧
      ec₂.base = e.base ∧ ec₂.cpu.reg 2 = sp1 e ∧
      Admissible Image.ssz_level_root (Root.args (lrArgs m a)) (b - 128)
        (Ssz.Contract.LevelRoot.spec.readable (mc2 m a out) (lrArgs m a))
        (Ssz.Contract.LevelRoot.spec.writable (mc2 m a out) (lrArgs m a)) ec₂ (mc2 m a out) ∧
      Ssz.Contract.LevelRoot.entry (mc2 m a out) (lrArgs m a) ∧
      runCall e.base ec₂.cpu 0 tr₂.length = some (out2, tr₂) ∧
      Done e.base e.cpu tf (okAcc e m a tr₁ tr₂) (55 + (1 + tr₁.length) + 8 + (1 + tr₂.length) + 2 + 13)
        (okCalls e tr₁ tr₂) := by
  obtain ⟨s, g0, st⟩ := toCall1T ent adm hb hbig
  obtain ⟨out, ec₁, tr₁, heb₁, hsp₁, admc₁, hE₁, hrun₁, g1, P, hl⟩ := call1T ent adm hb hbig st
  have h : After1 b e m a s out := ⟨st, P, hl⟩
  have R2 := mid_acc ent adm hb hbig h
  obtain ⟨t, g2, st2⟩ := R2.1 P.placed out (st1 h)
  obtain ⟨out2, ec₂, tr₂, heb₂, hsp₂, admc₂, hE₂, hrun₂, g3, P2, -, hres⟩ := call2T rootS progS subS leafS ent adm hb1 hb2 hbig h st2
  obtain ⟨u, g4, -, hu⟩ := pathOkT ent adm hb hbig h st2 P2 hres
  obtain ⟨tf, d, -, -, -⟩ := finish adm hb (by decide) hu
  rw [st.pc] at g1
  rw [st2.pc] at g3
  exact ⟨s, out, t, out2, tf, ec₁, ec₂, tr₁, tr₂, h, heb₁, hsp₁, admc₁, hE₁, hrun₁, heb₂, hsp₂, admc₂, hE₂, hrun₂,
    ((((g0.trans g1).trans (Seg.lift P.auth g2)).trans g3).trans g4).done d⟩

end

end Ssz.RISCV64.ssz_hash_tree_root
