import SszProofs.RISCV64.ssz_deserialize_size.Post

/-! One call of `DE_TOP` (either `jal`): the callee's run through `LocalCallL.call` with
its statement at the bound 4224 from `DecAll`. -/

namespace Ssz.RISCV64.ssz_deserialize_size

open Crypto.RISCV64
open Ssz.Contract.DeserializeSize
open Ssz.Layout
open Ssz.RISCV64 (Op localAt Event runCall routineBase)
open Ssz.RISCV64.VL
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)
open Ssz.Proofs.Reference.CallSite.DecodeTop (deSlot)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem callStep (hD : ssz_decode_value.DecAll) {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}
    (g : Good base e m a P) (hp : P.nScr ≤ P.scr) {x xn : List (Addr × Addr)} (hxx : x = xn) (hx : XN P xn)
    (hform : u64At (mcOf base e a P xn) (slN P + 16) = (deSlot (descriptorAt m a.type) 0).form)
    (hnx : (Ssz.Reference.nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 →
      u64At (mcOf base e a P xn) (slN P + 40) =
        (Ssz.Reference.nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).memSize)
    {J : Nat} {rel : Addr} (listed : localAt J = some (jalOp rel)) (hJ : J + 4 ≤ imageSpan) (hJ2 : J % 2 = 0)
    (hrel : ofN J + rel = ofN 0x1540) {s : CPU} (stJ : St Tr base e.cpu J (Wx base a P x e m) (viewJ a P) s) :
    ∃ (e' : Env) (out : CPU) (trace : List Event),
      e'.cpu = (jalOp rel).step s ∧ e'.base = base ∧
      Seg base e.cpu.mem s 0 out 0 ((jalOp rel).accesses s ++ Machine.accesses trace) (1 + trace.length)
        (Machine.calleeName base ((jalOp rel).step s).pc :: Machine.calls base trace) ∧
      Ssz.Contract.DecodeValue.spec.Guarantees .riscv64 ssz_decode_value.stepBound (Machine.stack cBound e')
        (mcOf base e a P xn) (calleeA m a P) (Machine.project cBound e' out trace) ∧
      out.pc = ((jalOp rel).step s).reg 1 ∧ out.reg 2 = ((jalOp rel).step s).reg 2 ∧
      (∀ y ∈ Machine.calleeSaved, out.reg y = ((jalOp rel).step s).reg y) ∧ Placed base out.mem ∧
      CalleeFacts m a P (mcOf base e a P xn) ∧
      Ssz.Proofs.Reference.Frame.DescSame (descriptorAt m a.type) (descriptorAt (mcOf base e a P xn) a.type) := by
  have C := callFacts g hp
  have S := setup g C hx hform hnx
  have hS := Ssz.Proofs.Reference.Frame.descSame_of_agree S.valid S.desc
  have hw0 : ctxWrite (mcOf base e a P xn) (a.scratch + 96) = 0 := by
    unfold ctxWrite; rw [show a.scratch + 96 + 16 = a.scratch + 112 by omega]; exact w_write C hx
  have CF := callee S hw0
  have eqC : MachineL.EqualAt Ssz.Contract.DecodeValue.spec .riscv64 ssz_decode_value.stepBound
      (ssz_decode_value.machineB cBound) (mcOf base e a P xn) (calleeA m a P) :=
    hD cBound _ _ CF.entry CF.rank (by unfold cBound ssz_decode_value.bound; omega)
  have adm := g.adm
  have placed : Placed base e.cpu.mem := g.base ▸ adm.placed
  have listed' : localAt (s.pc - base).toNat = some (jalOp rel) := stJ.listed (by have := span_lt placed; omega) listed
  have perms : ((jalOp rel).accesses s).all (Access.permitted e.cpu.mem) = true := by
    show [Access.fetch s.pc 4].all _ = true
    rw [stJ.pc]
    simp [Ssz.RISCV64.Ops.fetch_ok placed (N := J) (w := 4) hJ hJ2]
  have hmem : ∀ p, s.mem.read8 p = mcOf base e a P xn p := by
    intro p; rw [stJ.mem, Wx_eq base e m a P x xn hxx]; rfl
  obtain ⟨e', out, trace, he'c, he'b, -, -, segC, G, opc, osp, osaved, opl⟩ :=
    LocalCallL.call eqC adm.view.ram 0 stJ.auth listed' perms rfl
      (fun sail bd vw => callee_adm g C hx CF hS hJ hJ2 hrel stJ.pc stJ.auth hmem (stJ.known 2 _ rfl)
        (stJ.known 10 _ rfl) (stJ.known 11 _ rfl) (stJ.known 12 _ rfl) (stJ.known 13 _ rfl) sail bd vw)
  exact ⟨e', out, trace, he'c, he'b, segC, G, opc, osp, osaved, opl, CF, hS⟩

/-- Every access of the callee's trace meets the caller's footprint. -/
theorem callAcc {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) (C : CallFacts e m a P)
    {x : List (Addr × Addr)} (hx : XN P x) (CF : CalleeFacts m a P (mcOf base e a P x))
    (hS : Ssz.Proofs.Reference.Frame.DescSame (descriptorAt m a.type) (descriptorAt (mcOf base e a P x) a.type))
    {e' : Env} {out : CPU} {trace : List Event} (he'b : e'.base = base) (e2 : e'.cpu.reg 2 = spc P)
    (G : Ssz.Contract.DecodeValue.spec.Guarantees .riscv64 ssz_decode_value.stepBound (Machine.stack cBound e')
        (mcOf base e a P x) (calleeA m a P) (Machine.project cBound e' out trace)) :
    ∀ y ∈ Machine.accesses trace, Q e m a y := by
  have sl := slN_eq g C
  have big := spBig C
  have cstk : ∀ q, Machine.stack cBound e' q → Machine.stack bound e q := by
    intro q hq
    unfold Machine.stack cBound at hq
    rw [e2] at hq
    unfold spc at hq
    rw [stk_iff g C]; generalize P.sp = sp at *; bv_omega
  have cimg : ∀ q, Machine.image e' q ↔ Machine.image e q := by
    intro q; unfold Machine.image; rw [he'b, g.base]
  have curStk : ∀ q, Within (slN P) 48 q → Machine.stack bound e q := fun q h => loc_stack g C h
  intro y hy p hp hs hi
  have hs' : ¬Machine.stack cBound e' p := fun h => hs (cstk p h)
  have hi' : ¬Machine.image e' p := fun h => hi ((cimg p).mp h)
  have mem : ∀ pick : Access → Bool, pick y = true → p ∈ Machine.dataBytes cBound e' pick trace := by
    intro pick hpk
    unfold Machine.dataBytes
    simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨y, ⟨hy, hpk⟩, hp⟩, hs', hi'⟩
  refine ⟨fun hw => ?_, fun hr => ?_⟩
  · exact absurd (curStk p (within_sub (by omega) (by omega) (CF.writes p (G.writes p (mem _ hw))))) hs
  · rcases G.reads p (mem _ hr) with h | h
    · rcases cread g C hx hS (CF.reads p h) with h | h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hi
      · exact absurd (curStk p h) hs
    · exact absurd (curStk p (within_sub (by omega) (by omega) (CF.writes p h))) hs

end Ssz.RISCV64.ssz_deserialize_size
