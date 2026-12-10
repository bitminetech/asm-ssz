import SszProofs.RISCV64.ssz_deserialize_size.CallAdm

/-! The code from the entry to each `jal`, to label 89 with a refusal of the length check,
and to `li a0, 1` (size check failed), as segments with checked accesses. -/

namespace Ssz.RISCV64.ssz_deserialize_size

open Crypto.RISCV64
open Ssz.Contract.DeserializeSize
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.ssz_deserialize_size.Listed
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_child_level (regsOf regsOf_weaken toNat_of u64_lt)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

theorem tk_ltu {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    Branch.taken .ltu (ofN x) (ofN y) = decide (x < y) := by
  simp only [Branch.taken, BitVec.ult, toNat_of hx, toNat_of hy]

theorem scr_lt {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) :
    P.scr < 2 ^ 64 ∧ P.nScr < 2 ^ 64 := by
  have V := pubv g
  rw [← V.2.2.2.2.1, ← V.2.2.2.2.2.1]; exact ⟨u64_lt _ _, u64_lt _ _⟩

/-- The size check passes: to the dispatch of `DE_TOP`. -/
theorem preRun (base : Addr) (a : Args) (P : Pub) (hp : P.nScr ≤ P.scr) :
    RunG base a P 0x1cf0 (fun _ _ => []) (fun e _ => view0 a e.cpu) 0x1d9c (Wt base a P) (fun _ _ => viewK a P) 63 := by
  have B : RunG base a P 0x1d2a W0 (fun _ _ => viewC a P) 0x1d2e W0 (fun _ _ => viewS a P) 1 := by
    exact RunG.ofQ (fun e m g => by
      have L := scr_lt g
      exact RQ.weaken (q1 (brF at_3a (by imgS) (by decide) rfl rfl
        (by rw [tk_ltu L.1 L.2]; simp; omega))) (by unfold viewS viewC coreL; wk)) (le_refl _)
  exact (((head base a P).trans B).trans (ctx base a P hp)).trans (topHead base a P hp)

/-- A fixed-size root that goes to the call: to its `jal`. -/
theorem fixRun (base : Addr) (a : Args) (P : Pub) (hp : P.nScr ≤ P.scr) (h0 : P.nSsz ≠ 0) (hg : FixGo P) :
    RunG base a P 0x1cf0 (fun _ _ => []) (fun e _ => view0 a e.cpu) 0x1dce (Wx base a P (fixW P))
      (fun _ _ => viewJ a P) 78 :=
  ((preRun base a P hp).trans (fixDispatch base a P h0 hg)).trans (fixSetup base a P hp)

/-- A variable-size root: to its `jal`. -/
theorem varRun (base : Addr) (a : Args) (P : Pub) (hp : P.nScr ≤ P.scr) (h0 : P.nSsz = 0) :
    RunG base a P 0x1cf0 (fun _ _ => []) (fun e _ => view0 a e.cpu) 0x1de6 (Wx base a P (varW P))
      (fun _ _ => viewJ a P) 71 :=
  (preRun base a P hp).trans (varSetup base a P h0)

/-- A fixed-size root whose encoding has the wrong length: to label 89. -/
theorem refRun (base : Addr) (a : Args) (P : Pub) (hp : P.nScr ≤ P.scr) (h0 : P.nSsz ≠ 0) (hg : ¬FixGo P) :
    RunG base a P 0x1cf0 (fun _ _ => []) (fun e _ => view0 a e.cpu) 0x1e10 (Wt base a P)
      (fun _ _ => viewE a P (refCode P)) 74 :=
  (preRun base a P hp).trans (fixRefuse base a P h0 hg)

/-- The size check fails: to `li a0, 1`. -/
theorem smallRun (base : Addr) (a : Args) (P : Pub) (hp : P.scr < P.nScr) :
    RunG base a P 0x1cf0 (fun _ _ => []) (fun e _ => view0 a e.cpu) 0x1e1a W0 (fun _ _ => viewC a P) 24 := by
  have B : RunG base a P 0x1d2a W0 (fun _ _ => viewC a P) 0x1e1a W0 (fun _ _ => viewC a P) 1 := by
    exact RunG.ofQ (fun e m g => by
      have L := scr_lt g
      exact q1 (brT at_3a (by imgS) (by decide) rfl rfl
        (by rw [tk_ltu L.1 L.2]; simp; omega) (by decide))) (le_refl _)
  exact (head base a P).trans B

/-- The view at entry holds at the entry state. -/
theorem known0 {e : Env} {m : Bytes} {a : Args} (F : Facts e m a) :
    ∀ x v, view0 a e.cpu x = some v → e.cpu.reg x = v := by
  intro x v hx
  have := regsOf_weaken (R := fun x => some (e.cpu.reg x)) (l := [(0, 0), (2, e.cpu.reg 2), (9, e.cpu.reg 9),
      (18, e.cpu.reg 18), (19, e.cpu.reg 19), (20, e.cpu.reg 20), (21, e.cpu.reg 21), (22, e.cpu.reg 22),
      (10, ofN a.type), (11, ofN a.serialized), (12, ofN a.scratch), (13, ofN a.size)]) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨⟨by decide, by simp [CPU.reg]⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
      ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, by rw [← F.r10]; rfl⟩,
      ⟨by decide, by rw [← F.r11]; rfl⟩, ⟨by decide, by rw [← F.r12]; rfl⟩, ⟨by decide, by rw [← F.r13]; rfl⟩⟩) x v hx
  simpa using this

/-- The entry state. -/
theorem st0 {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) :
    St Tr base e.cpu 0x1cf0 [] (view0 a e.cpu) e.cpu :=
  ⟨by rw [g.adm.pc, g.base]; rfl, rfl, Ssz.RISCV64.Bytes.Auth.refl _, fun _ _ => rfl, known0 (facts g.ent g.adm)⟩

end Ssz.RISCV64.ssz_deserialize_size
