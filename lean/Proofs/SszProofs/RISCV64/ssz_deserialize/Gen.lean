import SszProofs.RISCV64.ssz_deserialize.Call

/-! The common part of every run that calls `ssz_decode_value`: the run to the `jal`, the
call (`callStep`), and what the code after the call may use of the state `out`. -/

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64
open Ssz.Contract.Deserialize
open Ssz.Layout
open Ssz.RISCV64 (Op localAt Event runCall routineBase)
open Ssz.RISCV64.VL
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites leaveAcc)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)
open Ssz.Proofs.Reference.CallSite.DecodeTop (deSlot)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem Auth.trans' {m0 m1 m2 : Memory} (h1 : Auth m0 m1) (h2 : Auth m1 m2) : Auth m0 m2 :=
  ⟨fun p => (h2.perm p).trans (h1.perm p), fun p n r => h2.read p n (h1.read p n r)⟩

theorem Seg.reauth {base : Addr} {m0 m0' : Memory} {s t : CPU} {d d' : Nat} {acc : List Access} {n : Nat}
    {cs : List String} (h : Seg base m0 s d t d' acc n cs) (a : Auth m0' t.mem) : Seg base m0' s d t d' acc n cs :=
  ⟨h.run, a⟩

theorem off_ne (base : Addr) {o : Nat} (ho : o < 2 ^ 64) (hne : o ≠ 0x1540) :
    (base + ofN o = base + ofN 0x1540) = False := by
  rw [Ssz.RISCV64.Bytes.addr_eq_iff base ho (by decide)]; simp [hne]

theorem callee_name (base : Addr) : Machine.calleeName base (base + ofN 0x1540) = "ssz_decode_value" := by
  unfold Machine.calleeName
  rw [if_neg (by
    unfold Ssz.RISCV64.shaBase Image.shaOffset
    rw [Ssz.RISCV64.Bytes.addr_eq_iff base (by decide) (by decide)]; decide)]
  have nv : Image.ssz_decode_value.name = "ssz_decode_value" := rfl
  simp only [Image.functions, List.find?_cons, routineBase, show Image.ssz_hash_pair.offset = 0x0 from rfl, show Image.ssz_value_level.offset = 0x90 from rfl, show Image.ssz_child_level.offset = 0x220 from rfl, show Image.ssz_level_leaf.offset = 0x340 from rfl, show Image.ssz_level_root.offset = 0x410 from rfl, show Image.ssz_subtree_root.offset = 0x4b0 from rfl, show Image.ssz_progressive_root.offset = 0x680 from rfl, show Image.ssz_active_fields_word.offset = 0x740 from rfl, show Image.ssz_hash_tree_root.offset = 0x7a0 from rfl, show Image.ssz_get_generalized_index.offset = 0x890 from rfl, show Image.ssz_build_proof.offset = 0xb10 from rfl, show Image.ssz_verify_merkle_proof.offset = 0xe80 from rfl, show Image.ssz_encode_value.offset = 0x1010 from rfl, show Image.ssz_serialize_size.offset = 0x1370 from rfl, show Image.ssz_serialize.offset = 0x1440 from rfl, show Image.ssz_decode_value.offset = 0x1540 from rfl, show Image.ssz_deserialize_size.offset = 0x1cf0 from rfl, show Image.ssz_deserialize.offset = 0x1e40 from rfl,
    off_ne base (o := 0x0) (by decide) (by decide), off_ne base (o := 0x90) (by decide) (by decide), off_ne base (o := 0x220) (by decide) (by decide), off_ne base (o := 0x340) (by decide) (by decide), off_ne base (o := 0x410) (by decide) (by decide), off_ne base (o := 0x4b0) (by decide) (by decide), off_ne base (o := 0x680) (by decide) (by decide), off_ne base (o := 0x740) (by decide) (by decide), off_ne base (o := 0x7a0) (by decide) (by decide), off_ne base (o := 0x890) (by decide) (by decide), off_ne base (o := 0xb10) (by decide) (by decide), off_ne base (o := 0xe80) (by decide) (by decide), off_ne base (o := 0x1010) (by decide) (by decide), off_ne base (o := 0x1370) (by decide) (by decide), off_ne base (o := 0x1440) (by decide) (by decide), off_ne base (o := 0x1cf0) (by decide) (by decide), off_ne base (o := 0x1e40) (by decide) (by decide),
    decide_false, decide_true, Option.map_some, nv, Option.getD_some]

theorem scrN_addr (base : Addr) (a : Args) (P : Pub) :
    ∀ w ∈ scrN base a P, ∃ j, j ≤ 136 ∧ w.1 = ofN (a.scratch + j) := by
  intro w hw
  simp only [scrN, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨96, by omega, rfl⟩
  · exact ⟨104, by omega, rfl⟩
  · exact ⟨112, by omega, rfl⟩
  · exact ⟨120, by omega, rfl⟩
  · exact ⟨128, by omega, rfl⟩
  · exact ⟨8, by omega, rfl⟩
  · exact ⟨16, by omega, rfl⟩
  · exact ⟨24, by omega, rfl⟩
  · exact ⟨136, by omega, rfl⟩
  · exact ⟨120, by omega, rfl⟩

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (C : CallFacts e m a P)
include C

/-- The frame slots of the call memory hold the entry's saved registers. -/
theorem mc_slot {xn : List (Addr × Addr)} (hx : XN P xn) {k : Nat} (hk : k < 11) :
    (writes e.cpu.mem (WN base e a P xn)).read64 (slot P.sp k) = e.cpu.reg (savedReg k) := by
  have big := spBig C
  unfold WN
  rw [Ssz.RISCV64.Mem.writes_append, Ssz.RISCV64.Mem.writes_read64_outside _ _ _ ?ap]
  · rw [C.sp]; exact Ssz.RISCV64.FrameMacros.enter_read64 _ _ (by rw [← C.sp]; omega) hk
  intro w hw i hi
  rcases List.mem_append.mp hw with h | h
  · obtain ⟨j, hj8, hwj⟩ := scrN_addr base a P w h
    rw [hwj]
    by_contra hc
    apply C.ns (j + (slot P.sp k + ofN i - ofN (a.scratch + j)).toNat) (by omega)
    generalize hd : (slot P.sp k + ofN i - ofN (a.scratch + j)).toNat = d at *
    have : ofN (a.scratch + (j + d)) = slot P.sp k + ofN i := by
      rw [← hd]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; bv_omega
    rw [this]; unfold slot; generalize P.sp = sp at *; bv_omega
  · rcases List.mem_append.mp h with h | h
    · simp only [topN, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl <;> (unfold slot; generalize P.sp = sp at *; bv_omega)
    · rcases hx w h with h1 | h1 <;> (rw [h1]; unfold slot; generalize P.sp = sp at *; bv_omega)

end

/-- What the code after a call may use: the state `out` after the callee returned. -/
structure Out (base : Addr) (e : Env) (m : Bytes) (a : Args) (P : Pub) (xn : List (Addr × Addr)) (J : Nat)
    (out : CPU) (trace : List Event) (e' : Env) : Prop where
  placed : Placed base out.mem
  auth : Auth e.cpu.mem out.mem
  pc : out.pc = base + ofN (J + 4)
  sp : out.reg 2 = spc P
  r9 : out.reg 9 = ofN (a.scratch + 96)
  r18 : out.reg 18 = ofN (ndP a P)
  r19 : out.reg 19 = ofN a.serialized
  r20 : out.reg 20 = ofN a.value
  r22 : out.reg 22 = 0
  r8 : out.reg 8 = e.cpu.reg 8
  r27 : out.reg 27 = e.cpu.reg 27
  mem : ∀ p, ¬Within (slN P + 32) 16 p → ¬Machine.stack cBound e' p → out.mem.read8 p = mcOf base e a P xn p
  slots : ∀ k, k < 11 → out.mem.read64 (slot P.sp k) = e.cpu.reg (savedReg k)
  e2 : e'.cpu.reg 2 = spc P
  eb : e'.base = base
  G : Ssz.Contract.DecodeValue.spec.Guarantees .riscv64 ssz_decode_value.stepBound (Machine.stack cBound e')
        (mcOf base e a P xn) (calleeA m a P) (Machine.project cBound e' out trace)
  CF : CalleeFacts m a P (mcOf base e a P xn)
  steps : trace.length ≤ ssz_decode_value.stepsFor 22
  calls : ∀ c ∈ Machine.calls base trace, c = "ssz_decode_value"

/-- The run to the `jal`, the call, and the state after it. -/
theorem callTo (hD : ssz_decode_value.DecAll) {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}
    (g : Good base e m a P) (hp : P.nScr ≤ P.scr) {x xn : List (Addr × Addr)} (hxx : x = xn) (hx : XN P xn)
    (hform : u64At (mcOf base e a P xn) (slN P + 16) = (deSlot (descriptorAt m a.type) 0).form)
    (hnx : (Ssz.Reference.nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 →
      u64At (mcOf base e a P xn) (slN P + 40) =
        (Ssz.Reference.nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).memSize)
    {J : Nat} {rel : Addr} (listed : localAt J = some (jalOp rel)) (hJ : J + 4 ≤ imageSpan) (hJ2 : J % 2 = 0)
    (hrel : ofN J + rel = ofN 0x1540) {L1 : Nat}
    (pre : RunG base a P 0x1e40 (fun _ _ => []) (fun e _ => view0 a e.cpu) J (Wx base a P x) (fun _ _ => viewJ a P) L1) :
    ∃ (e' : Env) (out : CPU) (trace : List Event) (A : List Access) (n : Nat),
      n ≤ L1 ∧ (∀ y ∈ A, Q e m a y) ∧ (∀ y ∈ Machine.accesses trace, Q e m a y) ∧
      Seg base e.cpu.mem e.cpu 0 out 0 (A ++ [Access.fetch (base + ofN J) 4] ++ Machine.accesses trace)
        (n + (1 + trace.length)) ("ssz_decode_value" :: Machine.calls base trace) ∧
      Out base e m a P xn J out trace e' := by
  obtain ⟨A1, n1, hn1, H1⟩ := pre
  obtain ⟨R1, Q1⟩ := H1 e m g
  have placed : Placed base e.cpu.mem := g.base ▸ g.adm.placed
  obtain ⟨s, seg1, stJ⟩ := R1 placed e.cpu (st0 g)
  have C := callFacts g hp
  obtain ⟨e', out, trace, he'c, he'b, segC, G, opc, osp, osaved, opl, CF, hS⟩ :=
    callStep hD g hp hxx hx hform hnx listed hJ hJ2 hrel stJ
  have sa := callAcc g C hx CF hS he'b (by rw [he'c, jal_reg' rel s (by decide) (by decide), stJ.known 2 _ rfl]) G
  have spcE : s.reg 2 = spc P := stJ.known 2 _ rfl
  have e2 : e'.cpu.reg 2 = spc P := by rw [he'c, jal_reg' rel s (by decide) (by decide), spcE]
  have hpcs : s.pc = base + ofN J := stJ.pc
  have jacc : (jalOp rel).accesses s = [Access.fetch (base + ofN J) 4] := by
    show [Access.fetch s.pc 4] = _; rw [hpcs]
  have nm : Machine.calleeName base ((jalOp rel).step s).pc = "ssz_decode_value" := by
    have : ((jalOp rel).step s).pc = base + ofN 0x1540 := by
      rw [show ((jalOp rel).step s).pc = s.pc + rel from jal_pc1 rel s, hpcs, BitVec.add_assoc, hrel]
    rw [this]; exact callee_name base
  have big := spBig C
  have sl := slN_eq g C
  have outEq : ∀ p, ¬Within (slN P + 32) 16 p → ¬Machine.stack cBound e' p →
      out.mem.read8 p = mcOf base e a P xn p := fun p h1 h2 => G.unchanged p (fun hw => h1 (CF.writes p hw)) h2
  have slotOut : ∀ k, k < 11 → out.mem.read64 (slot P.sp k) = e.cpu.reg (savedReg k) := by
    intro k hk
    rw [← mc_slot C hx hk]
    apply Ssz.RISCV64.Bytes.read64_eq
    intro i hi
    rw [outEq _ ?_ ?_]
    · rfl
    · unfold Within slot; rw [sl]; generalize P.sp = sp at *; bv_omega
    · unfold Machine.stack cBound slot; rw [e2]; unfold spc; generalize P.sp = sp at *; bv_omega
  refine ⟨e', out, trace, A1, n1, hn1, fun y hy => Q1 y hy, sa, ?_, ?_⟩
  · refine (seg1.trans segC).cast ?_ rfl ?_
    · rw [jacc]; simp
    · rw [nm]; rfl
  · refine ⟨opl, segC.auth, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, outEq, slotOut, e2, he'b, G, CF, ?_, ?_⟩
    · have h1 : ((jalOp rel).step s).reg 1 = s.pc + 4#64 := by
        have := jal_reg1 rel s 1
        simpa [jalOp] using this
      rw [opc, h1, hpcs, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
    · rw [osp, jal_reg' rel s (by decide) (by decide), spcE]
    · rw [osaved 9 (by decide), jal_reg' rel s (by decide) (by decide)]; exact stJ.known 9 _ rfl
    · rw [osaved 18 (by decide), jal_reg' rel s (by decide) (by decide)]; exact stJ.known 18 _ rfl
    · rw [osaved 19 (by decide), jal_reg' rel s (by decide) (by decide)]; exact stJ.known 19 _ rfl
    · rw [osaved 20 (by decide), jal_reg' rel s (by decide) (by decide)]; exact stJ.known 20 _ rfl
    · rw [osaved 22 (by decide), jal_reg' rel s (by decide) (by decide)]; exact stJ.known 22 _ rfl
    · rw [osaved 8 (by decide), jal_reg' rel s (by decide) (by decide)]; exact stJ.frame 8 rfl
    · rw [osaved 27 (by decide), jal_reg' rel s (by decide) (by decide)]; exact stJ.frame 27 rfl
    · have hs := G.steps
      have hst : (Machine.project cBound e' out trace).steps = trace.length := rfl
      rw [hst] at hs
      have h22 : ssz_decode_value.rank (mcOf base e a P xn) (calleeA m a P) ≤ 22 := by
        have := CF.rank; unfold ssz_decode_value.frameBytes cBound at this; omega
      exact le_trans hs (ssz_decode_value.stepsFor_mono h22)
    · intro c hc
      have := G.calls c (by show c ∈ Machine.calls e'.base trace; rw [he'b]; exact hc)
      simpa [Ssz.Contract.DecodeValue.spec] using this

end Ssz.RISCV64.ssz_deserialize
