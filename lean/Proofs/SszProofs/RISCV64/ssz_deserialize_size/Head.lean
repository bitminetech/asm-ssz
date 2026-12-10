import SszProofs.RISCV64.ssz_deserialize_size.Pre

/-! From the entry to the size comparison (linked offsets 0x1cf0 to 0x1d2a): ENTER 64, the
moves, the root node address `nd`, the scratch size and the node's `scratch`. -/

namespace Ssz.RISCV64.ssz_deserialize_size

open Crypto.RISCV64
open Ssz.Contract.DeserializeSize
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.ssz_deserialize_size.Listed
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites)
open Ssz.RISCV64.ssz_child_level (regsOf regsOf_weaken Away toNat_of u64_lt)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-! ## Register instructions with a stated result -/

section
variable {Tr : Reg → Bool} {base : Addr} {c0 : CPU} {N k : Nat} {W : List (Addr × Addr)} {R : Regs}

theorem addRv {dst x y : Reg} {vx vy val : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.add dst x y, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hx : R x = some vx) (hy : R y = some vy)
    (he : vx + vy = val) :
    Run Tr base c0 N W R (N + k) W (Function.update R dst (some val)) [.fetch (base + BitVec.ofNat 64 N) k] 1 := by
  rw [← he]; exact addR listed hN even hd hd0 hx hy

theorem mulRv {dst x y : Reg} {vx vy val : Addr}
    (listed : localAt N = some (.mul false dst x y)) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hx : R x = some vx) (hy : R y = some vy)
    (he : BitVec.ofNat 64 (vx.toNat * vy.toNat) = val) :
    Run Tr base c0 N W R (N + 4) W (Function.update R dst (some val)) [.fetch (base + BitVec.ofNat 64 N) 4] 1 := by
  rw [← he]; exact mulR listed hN even hd hd0 hx hy

theorem addiRv {dst src : Reg} {imm v val : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.addi dst src imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hv : R src = some v) (he : v + imm = val) :
    Run Tr base c0 N W R (N + k) W (Function.update R dst (some val)) [.fetch (base + BitVec.ofNat 64 N) k] 1 := by
  rw [← he]; exact addiR listed hN even hd hd0 hv

end

/-! ## The block -/

/-- The registers after the moves. -/
def coreL (a : Args) (P : Pub) : List (Nat × Addr) :=
  [(0, 0), (2, P.sp + -(ofN 160)), (10, ofN a.type), (19, ofN a.serialized), (20, ofN a.size), (21, ofN a.scratch)]

/-- The root node address as the code computes it. -/
def ndP (a : Args) (P : Pub) : Nat := a.type + P.nOff + 72 * P.root

/-- At the comparison: s2 = the root node, t0 = scratch size, t1 = the node's `scratch`. -/
def viewC (a : Args) (P : Pub) : Regs :=
  regsOf ([(18, ofN (ndP a P)), (5, ofN P.scr), (6, ofN P.nScr)] ++ coreL a P)

def W0 : Env → Bytes → List (Addr × Addr) := fun e _ => enterWrites e.cpu

theorem nd_eq {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) :
    nd m a = ndP a P := by
  have V := pubv g
  unfold nd ndP; rw [V.2.1, V.2.2.1]

theorem ndv {a : Args} {P : Pub} (hr : P.root < 2 ^ 64) :
    BitVec.ofNat 64 ((ofN P.root).toNat * (0x48 : Addr).toNat) + (ofN P.nOff + ofN a.type) = ofN (ndP a P) := by
  rw [toNat_of hr]
  unfold ndP
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have : (0x48 : Addr).toNat = 72 := rfl
  rw [this]
  omega

theorem head (base : Addr) (a : Args) (P : Pub) :
    RunG base a P 0x1cf0 (fun _ _ => []) (fun e _ => view0 a e.cpu) 0x1d2a W0 (fun _ _ => viewC a P) 23 := by
  exact RunG.ofQ (fun e m g => by
    have F := facts g.ent g.adm
    have V := pubv g
    have big : 160 ≤ (e.cpu.reg 2).toNat := by have := F.sp; unfold bound at this; omega
    have canW : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canWrite (e.cpu.reg 2 - BitVec.ofNat 64 j) 1 = true := by
      intro j h0 hj
      exact (g.adm.stackPerm _ (by unfold Machine.stack bound; bv_omega)).2
    have E : RQ base e m a 0x1cf0 [] (view0 a e.cpu) 0x1d08 (enterWrites e.cpu)
        (Function.update (view0 a e.cpu) 2 (some (e.cpu.reg 2 + -(ofN 160)))) (enterAcc base 0x1cf0 P.sp) 12 := by
      rw [V.1]
      refine ⟨enterRun big F.spA canW, ?_⟩
      intro x hx
      simp only [enterAcc, List.mem_cons, List.mem_flatMap, List.mem_range'_1] at hx
      rcases hx with rfl | ⟨k, hk, hx⟩
      · exact Footprint.ok_fetch _ _
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · exact Footprint.ok_fetch _ _
        · apply Footprint.ok_write
          intro i hi hs
          have hi' : i < 8 := hi
          exact absurd (by unfold Machine.stack bound slot; bv_omega) hs
    have IF := inFrame_enter e.cpu
    have r8 := rd_desc g.ent (k := 8) (by decide) (by decide)
    have r40 := rd_desc g.ent (k := 40) (by decide) (by decide)
    have rs := rd_scr g.ent
    have rn := rd_node g.ent (k := 64) (by decide) (by decide)
    obtain ⟨l1, c1, v1, q1'⟩ := ldOk g.adm r8 (away_frame g.adm r8 IF) (ad := ofN a.type + 0x8)
      (by addrEqS)
    obtain ⟨l2, c2, v2, q2'⟩ := ldOk g.adm r40 (away_frame g.adm r40 IF) (ad := ofN a.type + 0x28)
      (by addrEqS)
    obtain ⟨l3, c3, v3, q3'⟩ := ldOk g.adm rs (away_frame g.adm rs IF) (ad := ofN a.scratch + 0x0) (add0 _)
    obtain ⟨l4, c4, v4, q4'⟩ := ldOk g.adm rn (away_frame g.adm rn IF) (ad := ofN (ndP a P) + 0x40)
      (by rw [← nd_eq g]; addrEqS)
    have hr : P.root < 2 ^ 64 := by rw [← V.2.2.1]; exact u64_lt _ _
    have B1 := (((E.trans
      (q1 (mvR at_18 (by imgS) (by decide) rfl (by decide) rfl))).trans
      (q1 (mvR at_1a (by imgS) (by decide) rfl (by decide) rfl))).trans
      (q1 (mvR at_1c (by imgS) (by decide) rfl (by decide) rfl)))
    have B2 := ((((B1.trans
      (q2 (load at_1e (by imgS) (by decide) rfl (by decide) rfl l1 c1 (v1.trans (congrArg (BitVec.ofNat 64) V.2.1))) q1')).trans
      (q1 (addR at_22 (by imgS) (by decide) rfl (by decide) rfl rfl))).trans
      (q2 (load at_24 (by imgS) (by decide) rfl (by decide) rfl l2 c2 (v2.trans (congrArg (BitVec.ofNat 64) V.2.2.1))) q2')).trans
      (q1 (liR at_28 (by imgS) (by decide) rfl (by decide))))
    have B3 := (((B2.trans
      (q1 (mulRv at_2c (by imgS) (by decide) rfl (by decide) rfl rfl rfl))).trans
      (q1 (addRv at_30 (by imgS) (by decide) rfl (by decide) rfl rfl (ndv hr)))).trans
      (q2 (load at_32 (by imgS) (by decide) rfl (by decide) rfl l3 c3 (v3.trans (congrArg (BitVec.ofNat 64) V.2.2.2.2.1))) q3'))
    refine RQ.weaken (B3.trans
      (q2 (load at_36 (by imgS) (by decide) rfl (by decide) rfl l4 c4
        (v4.trans (congrArg (BitVec.ofNat 64) V.2.2.2.2.2.1)) ) q4')) ?_
    unfold viewC coreL; rw [V.1]; wk) (le_refl _)

end Ssz.RISCV64.ssz_deserialize_size
