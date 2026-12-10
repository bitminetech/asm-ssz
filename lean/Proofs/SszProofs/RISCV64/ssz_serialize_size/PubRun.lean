import SszProofs.RISCV64.ssz_serialize_size.Ok

/-! The runs of `ssz_serialize_size` with their traces exposed, for the public trace: the
code's own blocks enter as uniform data (from `okRun`, `smallRun`), and the run with the
call exposes the callee's trace. -/

namespace Ssz.RISCV64.ssz_serialize_size

open Crypto.RISCV64
open Ssz.Contract.SerializeSize
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (Op localAt Event runCall routineBase)
open Ssz.RISCV64.VL
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites leaveAcc)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- The accesses of the end after the call. -/
def finAccOk (base : Addr) (a : Args) (P : Pub) : List Access :=
  [.fetch (base + ofN 0x1418) 2, .read (P.sp + -(ofN 144) + 0x20) .double,
    .fetch (base + ofN 0x141a) 2, .fetch (base + ofN 0x141c) 4, .write (ofN a.size + 0x0) .double,
    .fetch (base + ofN 0x1420) 2, .fetch (base + ofN 0x1422) 2] ++ leaveAcc base 0x1426 P.sp

/-- The run with the call, its trace exposed. -/
theorem runOkT (hEq : EncEq) {base : Addr} {a : Args} {P : Pub} {A1 : List Access} {n1 : Nat}
    (H1 : ∀ e m, Good base e m a P → RQ base e m a 0x1370 [] (view0 a e.cpu) 0x1412 (WL base e a P) (viewJ a P) A1 n1)
    {e : Env} {m : Bytes} (g : Good base e m a P) (hp : P.nScr ≤ P.scr) {bytes : ByteArray} {ok : Bool}
    (CF : CalleeFacts m a P (mcOf base e a P) bytes ok) (hok : ok = true) :
    ∃ (t : CPU) (evs : List Event) (e1 : Env) (c0 : CPU) (tr : List Event),
      runCall base e.cpu 0 evs.length = some (t, evs) ∧
      Machine.accesses evs = ((A1 ++ (Access.fetch (base + ofN 0x1412) 4 :: Machine.accesses tr)) ++
        [Access.fetch (base + ofN 0x1416) 2]) ++ finAccOk base a P ∧
      evs.length = n1 + (1 + tr.length) + 1 + 18 ∧
      Machine.calls base evs = (([] ++ "ssz_encode_value" :: Machine.calls base tr) ++ []) ++ [] ∧
      e1.base = base ∧ e1.cpu.reg 2 = spc P ∧
      ssz_encode_value.AdmB ssz_encode_value.bound e1 (mcOf base e a P) (calleeA m a P) ∧
      runCall base e1.cpu 0 tr.length = some (c0, tr) := by
  have W := wordFacts g hp
  have C := W.C
  have F := facts g.ent g.adm
  have V := pubv g
  have adm := g.adm
  have placed : Placed base e.cpu.mem := g.base ▸ adm.placed
  obtain ⟨R1, -⟩ := H1 e m g
  obtain ⟨s, seg1, stJ⟩ := R1 placed e.cpu (st0 g)
  have stJ' : St Tr base e.cpu 0x1412 (WL base e a P) (viewJ a P) s := stJ
  have listed : localAt (s.pc - base).toNat = some jalOp := stJ.listed (by decide) Listed.at_a2
  have perms : (jalOp.accesses s).all (Access.permitted e.cpu.mem) = true := by
    show [Access.fetch s.pc 4].all _ = true
    rw [stJ.pc]
    simp [Ssz.RISCV64.Ops.fetch_ok placed (N := 0x1412) (w := 4) (by have := span_ge; omega) (by decide)]
  have eqC := hEq.at CF.entry
  obtain ⟨e', out, trace, he'c, he'b, adm', hrun, segC, G, opc, osp, osaved, -⟩ :=
    LocalCallL.call eqC adm.view.ram 0 stJ.auth listed perms rfl (fun sail bd vw => callee_adm g W hp stJ' sail bd vw)
  have big : 144 ≤ P.sp.toNat := by rw [V.1]; have := F.sp; unfold bound at this; omega
  have big2 := spBig W
  have spA : P.sp.toNat % 16 = 0 := by rw [V.1]; exact F.spA
  have zF := F.zF
  have zA := F.zA
  have stkN : ∀ q : Addr, 0 < (P.sp - q).toNat → (P.sp - q).toNat ≤ 1872 → Machine.stack bound e q := by
    intro q h1 h2; rw [stk_iff g W]; exact ⟨h1, h2⟩
  have canR : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canRead (P.sp - BitVec.ofNat 64 j) 1 = true := by
    intro j h0 hj
    exact (adm.stackPerm _ (stkN _ (by generalize P.sp = sp at *; bv_omega) (by generalize P.sp = sp at *; bv_omega))).1
  have spcE : s.reg 2 = spc P := stJ.known 2 _ rfl
  have hpc : out.pc = base + ofN 0x1416 := by
    rw [opc, jal_reg, if_neg (by decide), if_pos rfl, stJ.pc, show (4#64 : Addr) = ofN 4 from rfl,
      Ssz.RISCV64.Ops.pc_add]
  have hsp2 : out.reg 2 = P.sp + -(ofN 144) := by rw [osp, jal_reg' s (by decide) (by decide), spcE]; rfl
  have h20 : out.reg 20 = ofN a.size := by
    rw [osaved 20 (by decide), jal_reg' s (by decide) (by decide)]; exact stJ.known 20 _ rfl
  have canRc : e.cpu.mem.canRead (P.sp + -(ofN 144) + 0x20) 8 = true :=
    Ssz.RISCV64.Mem.canRead_from _ _ _ fun i hi =>
      (adm.stackPerm _ (stkN _ (by generalize P.sp = sp at *; bv_omega) (by generalize P.sp = sp at *; bv_omega))).1
  have szW : ∀ i < 8, writable m a (ofN a.size + 0 + ofN i) := by
    intro i hi; left; unfold Within; rw [add0, ← BitVec.ofNat_add, toNat_of (by omega)]; omega
  have szA : (ofN a.size + 0).toNat % 8 = 0 := by rw [add0, toNat_of (by omega)]; exact zA
  have canW : e.cpu.mem.canWrite (ofN a.size + 0) 8 = true :=
    Ssz.RISCV64.Mem.canWrite_from _ _ _ fun i hi => (adm.writePerm _ (szW i hi)).2
  have nsz : ∀ j < 8, ¬(0 < (P.sp - ofN (a.size + j)).toNat ∧ (P.sp - ofN (a.size + j)).toNat ≤ 1872) := by
    intro j hj hs
    have hw := szW j hj
    rw [add0, ← BitVec.ofNat_add] at hw
    exact (adm.stackApart _ (stkN _ hs.1 hs.2)).2.2 hw
  have hsep := sep_of zF (by omega) nsz
  have hs0 : (out.reg 10).toNat = 0 := ((CF.result _ _ G.result).1 hok).1
  have h10 : out.reg 10 = 0 := BitVec.eq_of_toNat_eq (by rw [hs0]; rfl)
  obtain ⟨u, gB, upc, ur, um⟩ := bneFall placed segC.auth hpc h10
  obtain ⟨t, dT, -, -, -, -, -, -⟩ := finOk placed gB.auth upc P.sp (by rw [ur]; exact hsp2) big spA canR
    canRc (by rw [ur]; exact h20) szA canW hsep
  have hc : Machine.calleeName base (jalOp.step s).pc = "ssz_encode_value" := by
    rw [jal_pc, stJ.pc, show base + ofN 0x1412 + 0xfffffffffffffbfe = base + ofN 0x1010 by bv_omega]
    exact callee_name base
  rw [hc] at segC
  have segC' : Seg base e.cpu.mem s 0 out 0 (Access.fetch (base + ofN 0x1412) 4 :: Machine.accesses trace)
      (1 + trace.length) ("ssz_encode_value" :: Machine.calls base trace) :=
    segC.cast (by show Access.fetch s.pc 4 :: _ = _; rw [stJ.pc]; rfl) rfl rfl
  obtain ⟨evs, hrunE, hacc, hlen, hcalls⟩ := ((seg1.trans segC').trans gB).done dT
  refine ⟨t, evs, e', out, trace, by rw [hlen]; exact hrunE, hacc, hlen, hcalls, he'b, ?_, adm', by rw [he'c]; exact hrun⟩
  rw [he'c, jal_reg' s (by decide) (by decide), spcE]

/-- The run with the call that the reference refuses, its trace exposed. -/
theorem runRefuseT (hEq : EncEq) {base : Addr} {a : Args} {P : Pub} {A1 : List Access} {n1 : Nat}
    (H1 : ∀ e m, Good base e m a P → RQ base e m a 0x1370 [] (view0 a e.cpu) 0x1412 (WL base e a P) (viewJ a P) A1 n1)
    {e : Env} {m : Bytes} (g : Good base e m a P) (hp : P.nScr ≤ P.scr) {bytes : ByteArray} {ok : Bool}
    (CF : CalleeFacts m a P (mcOf base e a P) bytes ok) (hok : ok = false) :
    ∃ (t : CPU) (evs : List Event) (e1 : Env) (c0 : CPU) (tr : List Event),
      runCall base e.cpu 0 evs.length = some (t, evs) ∧
      Machine.accesses evs = ((A1 ++ (Access.fetch (base + ofN 0x1412) 4 :: Machine.accesses tr)) ++
        [Access.fetch (base + ofN 0x1416) 2]) ++ leaveAcc base 0x1426 P.sp ∧
      evs.length = n1 + (1 + tr.length) + 1 + 13 ∧
      Machine.calls base evs = (([] ++ "ssz_encode_value" :: Machine.calls base tr) ++ []) ++ [] ∧
      e1.base = base ∧ e1.cpu.reg 2 = spc P ∧
      ssz_encode_value.AdmB ssz_encode_value.bound e1 (mcOf base e a P) (calleeA m a P) ∧
      runCall base e1.cpu 0 tr.length = some (c0, tr) := by
  have W := wordFacts g hp
  have C := W.C
  have F := facts g.ent g.adm
  have V := pubv g
  have adm := g.adm
  have placed : Placed base e.cpu.mem := g.base ▸ adm.placed
  obtain ⟨R1, -⟩ := H1 e m g
  obtain ⟨s, seg1, stJ⟩ := R1 placed e.cpu (st0 g)
  have stJ' : St Tr base e.cpu 0x1412 (WL base e a P) (viewJ a P) s := stJ
  have listed : localAt (s.pc - base).toNat = some jalOp := stJ.listed (by decide) Listed.at_a2
  have perms : (jalOp.accesses s).all (Access.permitted e.cpu.mem) = true := by
    show [Access.fetch s.pc 4].all _ = true
    rw [stJ.pc]
    simp [Ssz.RISCV64.Ops.fetch_ok placed (N := 0x1412) (w := 4) (by have := span_ge; omega) (by decide)]
  have eqC := hEq.at CF.entry
  obtain ⟨e', out, trace, he'c, he'b, adm', hrun, segC, G, opc, osp, osaved, -⟩ :=
    LocalCallL.call eqC adm.view.ram 0 stJ.auth listed perms rfl (fun sail bd vw => callee_adm g W hp stJ' sail bd vw)
  have big : 144 ≤ P.sp.toNat := by rw [V.1]; have := F.sp; unfold bound at this; omega
  have big2 := spBig W
  have spA : P.sp.toNat % 16 = 0 := by rw [V.1]; exact F.spA
  have zF := F.zF
  have zA := F.zA
  have stkN : ∀ q : Addr, 0 < (P.sp - q).toNat → (P.sp - q).toNat ≤ 1872 → Machine.stack bound e q := by
    intro q h1 h2; rw [stk_iff g W]; exact ⟨h1, h2⟩
  have canR : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canRead (P.sp - BitVec.ofNat 64 j) 1 = true := by
    intro j h0 hj
    exact (adm.stackPerm _ (stkN _ (by generalize P.sp = sp at *; bv_omega) (by generalize P.sp = sp at *; bv_omega))).1
  have spcE : s.reg 2 = spc P := stJ.known 2 _ rfl
  have hpc : out.pc = base + ofN 0x1416 := by
    rw [opc, jal_reg, if_neg (by decide), if_pos rfl, stJ.pc, show (4#64 : Addr) = ofN 4 from rfl,
      Ssz.RISCV64.Ops.pc_add]
  have hsp2 : out.reg 2 = P.sp + -(ofN 144) := by rw [osp, jal_reg' s (by decide) (by decide), spcE]; rfl
  have h20 : out.reg 20 = ofN a.size := by
    rw [osaved 20 (by decide), jal_reg' s (by decide) (by decide)]; exact stJ.known 20 _ rfl
  have canRc : e.cpu.mem.canRead (P.sp + -(ofN 144) + 0x20) 8 = true :=
    Ssz.RISCV64.Mem.canRead_from _ _ _ fun i hi =>
      (adm.stackPerm _ (stkN _ (by generalize P.sp = sp at *; bv_omega) (by generalize P.sp = sp at *; bv_omega))).1
  have szW : ∀ i < 8, writable m a (ofN a.size + 0 + ofN i) := by
    intro i hi; left; unfold Within; rw [add0, ← BitVec.ofNat_add, toNat_of (by omega)]; omega
  have szA : (ofN a.size + 0).toNat % 8 = 0 := by rw [add0, toNat_of (by omega)]; exact zA
  have canW : e.cpu.mem.canWrite (ofN a.size + 0) 8 = true :=
    Ssz.RISCV64.Mem.canWrite_from _ _ _ fun i hi => (adm.writePerm _ (szW i hi)).2
  have nsz : ∀ j < 8, ¬(0 < (P.sp - ofN (a.size + j)).toNat ∧ (P.sp - ofN (a.size + j)).toNat ≤ 1872) := by
    intro j hj hs
    have hw := szW j hj
    rw [add0, ← BitVec.ofNat_add] at hw
    exact (adm.stackApart _ (stkN _ hs.1 hs.2)).2.2 hw
  have hsep := sep_of zF (by omega) nsz
  have hs0 : (out.reg 10).toNat = Status.RANGE := (CF.result _ _ G.result).2 hok
  have h10 : out.reg 10 ≠ 0 := fun h => by rw [h] at hs0; exact absurd hs0 (by decide)
  obtain ⟨u, gB, upc, ur, um⟩ := bneTaken placed segC.auth hpc h10
  obtain ⟨t, dT, -, -, -, -, -, -⟩ := finLeave placed gB.auth upc P.sp (by rw [ur]; exact hsp2) big spA canR
  have hc : Machine.calleeName base (jalOp.step s).pc = "ssz_encode_value" := by
    rw [jal_pc, stJ.pc, show base + ofN 0x1412 + 0xfffffffffffffbfe = base + ofN 0x1010 by bv_omega]
    exact callee_name base
  rw [hc] at segC
  have segC' : Seg base e.cpu.mem s 0 out 0 (Access.fetch (base + ofN 0x1412) 4 :: Machine.accesses trace)
      (1 + trace.length) ("ssz_encode_value" :: Machine.calls base trace) :=
    segC.cast (by show Access.fetch s.pc 4 :: _ = _; rw [stJ.pc]; rfl) rfl rfl
  obtain ⟨evs, hrunE, hacc, hlen, hcalls⟩ := ((seg1.trans segC').trans gB).done dT
  refine ⟨t, evs, e', out, trace, by rw [hlen]; exact hrunE, hacc, hlen, hcalls, he'b, ?_, adm', by rw [he'c]; exact hrun⟩
  rw [he'c, jal_reg' s (by decide) (by decide), spcE]

/-- The accesses of the end after the call and the branch, by the reference's verdict. -/
def finAcc : Bool → Addr → Args → Pub → List Access
  | true, base, a, P => finAccOk base a P
  | false, base, _, P => leaveAcc base 0x1426 P.sp

/-- The instructions of the end after the call and the branch. -/
def finLen : Bool → Nat
  | true => 18
  | false => 13

/-- The run with the call, its trace exposed, for either verdict. -/
theorem runT (hEq : EncEq) {base : Addr} {a : Args} {P : Pub} {A1 : List Access} {n1 : Nat}
    (H1 : ∀ e m, Good base e m a P → RQ base e m a 0x1370 [] (view0 a e.cpu) 0x1412 (WL base e a P) (viewJ a P) A1 n1)
    {e : Env} {m : Bytes} (g : Good base e m a P) (hp : P.nScr ≤ P.scr) {bytes : ByteArray} {ok : Bool}
    (CF : CalleeFacts m a P (mcOf base e a P) bytes ok) :
    ∃ (t : CPU) (evs : List Event) (e1 : Env) (c0 : CPU) (tr : List Event),
      runCall base e.cpu 0 evs.length = some (t, evs) ∧
      Machine.accesses evs = ((A1 ++ (Access.fetch (base + ofN 0x1412) 4 :: Machine.accesses tr)) ++
        [Access.fetch (base + ofN 0x1416) 2]) ++ finAcc ok base a P ∧
      evs.length = n1 + (1 + tr.length) + 1 + finLen ok ∧
      Machine.calls base evs = (([] ++ "ssz_encode_value" :: Machine.calls base tr) ++ []) ++ [] ∧
      e1.base = base ∧ e1.cpu.reg 2 = spc P ∧
      ssz_encode_value.AdmB ssz_encode_value.bound e1 (mcOf base e a P) (calleeA m a P) ∧
      runCall base e1.cpu 0 tr.length = some (c0, tr) := by
  cases ok
  · exact runRefuseT hEq H1 g hp CF rfl
  · exact runOkT hEq H1 g hp CF rfl

/-- The run without the call, its trace exposed. -/
theorem runSmallT {base : Addr} {a : Args} {P : Pub} {A : List Access} {n : Nat}
    (H : ∀ e m, Good base e m a P → RQ base e m a 0x1370 [] (view0 a e.cpu) 0x1424 (enterWrites e.cpu) (viewC a P) A n)
    {e : Env} {m : Bytes} (g : Good base e m a P) :
    ∃ (t : CPU) (evs : List Event), runCall base e.cpu 0 evs.length = some (t, evs) ∧
      Machine.accesses evs = A ++ ([.fetch (base + ofN 0x1424) 2] ++ leaveAcc base 0x1426 P.sp) ∧
      evs.length = n + 14 ∧ Machine.calls base evs = [] ++ [] := by
  obtain ⟨R, -⟩ := H e m g
  have F := facts g.ent g.adm
  have V := pubv g
  have placed : Placed base e.cpu.mem := g.base ▸ g.adm.placed
  obtain ⟨s, seg, st⟩ := R placed e.cpu (st0 g)
  have big : 144 ≤ P.sp.toNat := by rw [V.1]; have := F.sp; unfold bound at this; omega
  have spA : P.sp.toNat % 16 = 0 := by rw [V.1]; exact F.spA
  have canR : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canRead (P.sp - BitVec.ofNat 64 j) 1 = true := by
    intro j h0 hj
    refine (g.adm.stackPerm _ ?_).1
    unfold Machine.stack bound; rw [← V.1]
    generalize P.sp = sp at big
    bv_omega
  obtain ⟨t, dT, -⟩ := finSmall placed seg.auth st.pc P.sp (st.known 2 _ rfl) big spA canR
  obtain ⟨evs, hrun, hacc, hlen, hcalls⟩ := seg.done dT
  exact ⟨t, evs, by rw [hlen]; exact hrun, hacc, hlen, hcalls⟩

end Ssz.RISCV64.ssz_serialize_size
