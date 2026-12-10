import SszProofs.RISCV64.ssz_deserialize.WriteLocal
import SszProofs.RISCV64.ssz_deserialize.WriteFacts
import SszProofs.RISCV64.ssz_decode_value.Keep

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64 Ssz.Contract.Deserialize Ssz.Layout
open Ssz.RISCV64 (localAt Event runCall routineBase)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (imageSpan Placed)
open Ssz.RISCV64.ssz_encode_value.E (St span_lt)
open Ssz.RISCV64.ssz_decode_value (decAllExact resultKeep_of_exec)
open Ssz.Proofs.Reference.DecodePadding (resultKeep)
open Ssz.Proofs.Reference.CallSite.DecodeTop (topArgs topRoom)
open Ssz.RISCV64.MerkleRec (Chg Frame CStack)
open Ssz.RISCV64.ssz_child_level (toNat_of)

local notation "ofN" => BitVec.ofNat 64


set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}
variable {J : Nat} {s : CPU} {size : Nat}

theorem writeCallee_regs (g : Good base e m a P) (C : CallFacts e m a P)
    {mem : Memory} {M : Memory → Prop} {keep : Addr × Addr}
    (hs : St base mem J (writeArgView keep a P size) M s) :
    (∀ i (_ : i < (ssz_decode_value.args (writeCallee m a P size)).length),
      s.reg (BitVec.ofNat 5 (10 + i)) = ofN (ssz_decode_value.args (writeCallee m a P size))[i]) := by
  have hnode := nodeAddr_eq g C
  have hslot : ofN (slN P + 32) = spc P + 0x20 := by
    rw [BitVec.ofNat_add, spc_nat]
    rfl
  intro i hi
  change i < 4 at hi
  interval_cases i
  · exact hs.known 10 _ rfl
  · change s.reg 11 = ofN ((descriptorAt m a.type).nodeAddr (descriptorAt m a.type).root)
    rw [hnode]
    exact hs.known 11 _ rfl
  · change s.reg 12 = ofN (slN P)
    rw [spc_nat]
    exact hs.known 12 _ rfl
  · change s.reg 13 = ofN (slN P + 32)
    rw [hslot]
    exact hs.known 13 _ rfl

/-- The second decoder call uses the same private stack slice as the measure call. Its
read footprint additionally includes the cleared output, and its writes include that region. -/
theorem writeCallee_admissible (g : Good base e m a P) (C : CallFacts e m a P)
    {rel : Addr} (hJ : J + 4 ≤ imageSpan) (hJ2 : J % 2 = 0) (hrel : ofN J + rel = ofN 0x1540)
    (hpc : s.pc = base + ofN J) (auth : Ssz.RISCV64.Bytes.Auth e.cpu.mem s.mem)
    (chg : Chg bound e (writable m a) m s.mem)
    (hsp : s.reg 2 = spc P) (h10 : s.reg 10 = ofN (a.scratch + 96)) (h11 : s.reg 11 = ofN (ndP a P))
    (h12 : s.reg 12 = spc P) (h13 : s.reg 13 = spc P + 0x20)
    (rd : ∀ p, Ssz.Contract.DecodeValue.readable (fun q => s.mem.read8 q) (writeCallee m a P size) p →
      readable m a p ∨ writable m a p ∨ Machine.image e p ∨ Within (slN P) 48 p)
    (wr : ∀ p, Ssz.Contract.DecodeValue.writable (fun q => s.mem.read8 q) (writeCallee m a P size) p →
      writable m a p ∨ Within (slN P) 48 p)
    (sail : Crypto.RISCV64.SailPort.Machine) (board : Crypto.RISCV64.SailPort.ScalarBoard sail)
    (view : Crypto.RISCV64.SailPort.StateAgrees sail ((jalOp rel).step s)) :
    ssz_decode_value.AdmB cBound ⟨sail, (jalOp rel).step s, base⟩
      (fun p => s.mem.read8 p) (writeCallee m a P size) := by
  have hb := g.base
  have adm := g.adm
  have placed : Placed base e.cpu.mem := hb ▸ adm.placed
  have sl := slN_eq g C
  have big := spBig C
  have spA := C.spA
  have sF : a.scratch + scratchSize m a.scratch ≤ 2 ^ 64 := C.sF
  have sbig : 256 ≤ scratchSize m a.scratch := C.big
  have hspc : (spc P).toNat = P.sp.toNat - 160 := by unfold spc; bv_omega
  have cstk : ∀ q, Machine.stack cBound ⟨sail, (jalOp rel).step s, base⟩ q →
      Machine.stack bound e q ∧ ¬Within (slN P) 48 q := by
    intro q hq
    unfold Machine.stack cBound at hq
    simp only at hq
    rw [jal_reg' rel s (by decide) (by decide), hsp] at hq
    refine ⟨?_, ?_⟩
    · rw [stk_iff g C]; unfold spc at hq; generalize P.sp = sp at *; bv_omega
    · unfold Within; rw [sl]; unfold spc at hq; generalize P.sp = sp at *; bv_omega
  have himg : ∀ p, Machine.image ⟨sail, (jalOp rel).step s, base⟩ p ↔ Machine.image e p := by
    intro p; unfold Machine.image; rw [hb]
  have mem : ∀ p, ((jalOp rel).step s).mem.read8 p = s.mem.read8 p := by
    intro p
    exact congrArg (fun mem => mem.read8 p) (jal_mem1 rel s)
  refine ⟨board, view, ?_, ?_, mem, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Placed base ((jalOp rel).step s).mem
    rw [show ((jalOp rel).step s).mem = s.mem from jal_mem1 rel s]
    refine LocalCallL.placed_of placed auth fun k hk => ?_
    have hi : Machine.image e (base + ofN k) := by
      unfold Machine.image
      rw [hb, Ssz.RISCV64.Bytes.offset_toNat base (by have := placed.window.2; omega)]
      exact hk
    rw [adm.memory]
    by_contra ne
    exact (chg _ ne).elim (fun hs => (adm.stackApart _ hs).1 hi) (fun hw => adm.dataApart _ hw hi)
  · show ((jalOp rel).step s).mem.canRead base imageSpan = true
    rw [show ((jalOp rel).step s).mem = s.mem from jal_mem1 rel s]; exact auth.read _ _ (hb ▸ adm.imageRead)
  · show ((jalOp rel).step s).pc = routineBase base Image.ssz_decode_value
    rw [show ((jalOp rel).step s).pc = s.pc + rel from jal_pc1 rel s, hpc, BitVec.add_assoc, hrel]
    rfl
  · have r12 : ((jalOp rel).step s).reg 12 = ofN (slN P) := by
      rw [jal_reg' rel s (by decide) (by decide), h12]
      apply BitVec.eq_of_toNat_eq; rw [toNat_of (by unfold slN; exact BitVec.isLt _)]; unfold slN spc; bv_omega
    have r13 : ((jalOp rel).step s).reg 13 = ofN (slN P + 32) := by
      rw [jal_reg' rel s (by decide) (by decide), h13]
      apply BitVec.eq_of_toNat_eq; rw [toNat_of (by rw [sl]; omega)]; rw [sl]; unfold spc; bv_omega
    have r11 : ((jalOp rel).step s).reg 11 =
        ofN ((descriptorAt m a.type).nodeAddr (descriptorAt m a.type).root) := by
      rw [jal_reg' rel s (by decide) (by decide), nodeAddr_eq g C]; exact h11
    exact argRegs4 (by rw [jal_reg' rel s (by decide) (by decide)]; exact h10) r11 r12 r13
  · intro y hy
    have := nd_lt g C
    simp only [ssz_decode_value.args, writeCallee, topArgs, List.mem_cons, List.not_mem_nil, or_false] at hy
    rw [nodeAddr_eq g C] at hy
    rcases hy with h | h | h | h <;> rw [h] <;> (try rw [sl]) <;> omega
  · show (((jalOp rel).step s).reg 2).toNat % 16 = 0
    rw [jal_reg' rel s (by decide) (by decide), hsp, hspc]; omega
  · show 0x80000000 + cBound ≤ (((jalOp rel).step s).reg 2).toNat ∧ (((jalOp rel).step s).reg 2).toNat ≤ 0x100000000
    rw [jal_reg' rel s (by decide) (by decide), hsp, hspc]; unfold cBound
    have := C.spR; unfold bound at this; omega
  · show (((jalOp rel).step s).reg 1).toNat % 2 = 0
    have h4 : (s.pc + 4#64).toNat = base.toNat + (J + 4) := by
      rw [hpc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
      exact Ssz.RISCV64.Ops.addr_toNat placed hJ
    rw [show ((jalOp rel).step s).reg 1 = _ from jal_reg1 rel s 1, if_neg (by decide), if_pos rfl, h4]
    have := placed.aligned
    omega
  · intro q hq
    obtain ⟨hs, hl⟩ := cstk q hq
    have A := adm.stackApart q hs
    refine ⟨by rw [himg]; exact A.1, fun hr => ?_, fun hw => ?_⟩
    · rcases rd q hr with h | h | h | h
      · exact A.2.1 h
      · exact A.2.2 h
      · exact A.1 h
      · exact hl h
    · exact (wr q hw).elim A.2.2 hl
  · intro p hw
    rw [himg]
    exact (wr p hw).elim (adm.dataApart p) (fun h => (loc_apart g C h).1)
  · intro q hq
    obtain ⟨hs, -⟩ := cstk q hq
    obtain ⟨r, w⟩ := adm.stackPerm q hs
    show ((jalOp rel).step s).mem.canRead q 1 = true ∧ ((jalOp rel).step s).mem.canWrite q 1 = true
    rw [show ((jalOp rel).step s).mem = s.mem from jal_mem1 rel s]
    exact ⟨auth.read _ _ r, by rw [Ssz.RISCV64.Bytes.canWrite_of_auth auth]; exact w⟩
  · intro p hr
    show ((jalOp rel).step s).mem.canRead p 1 = true
    rw [show ((jalOp rel).step s).mem = s.mem from jal_mem1 rel s]
    apply auth.read
    rcases rd p hr with h | h | h | h
    · exact adm.readPerm p h
    · exact (adm.writePerm p h).1
    · unfold Machine.image at h; rw [hb] at h
      have := Ssz.RISCV64.Mem.canRead_byte _ base imageSpan (hb ▸ adm.imageRead) _ h
      rwa [show base + ofN (p - base).toNat = p by
        rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega] at this
    · exact (adm.stackPerm p (loc_stack g C h)).1
  · intro p hw
    show ((jalOp rel).step s).mem.canRead p 1 = true ∧ ((jalOp rel).step s).mem.canWrite p 1 = true
    rw [show ((jalOp rel).step s).mem = s.mem from jal_mem1 rel s]
    have hp : e.cpu.mem.canRead p 1 = true ∧ e.cpu.mem.canWrite p 1 = true :=
      (wr p hw).elim (adm.writePerm p) (fun h => adm.stackPerm p (loc_stack g C h))
    obtain ⟨r, w⟩ := hp
    exact ⟨auth.read _ _ r, by rw [Ssz.RISCV64.Bytes.canWrite_of_auth auth]; exact w⟩


/-- The actual write call, with the callee's padding preservation composed with its ordinary
result and footprint guarantees. -/
theorem writeCallStepExact (g : Good base e m a P) (C : CallFacts e m a P)
    {anchor : Memory} {M : Memory → Prop} {keep : Addr × Addr}
    (hs : St base anchor J (writeArgView keep a P size) M s)
    (auth : Ssz.RISCV64.Bytes.Auth e.cpu.mem s.mem)
    {rel : Addr} (listed : localAt J = some (jalOp rel)) (hJ : J + 4 ≤ imageSpan)
    (even : J % 2 = 0)
    (hEntry : Ssz.Contract.DecodeValue.entry (fun p => s.mem.read8 p) (writeCallee m a P size))
    (hRank : ssz_decode_value.frameBytes * ssz_decode_value.rank (fun p => s.mem.read8 p)
      (writeCallee m a P size) ≤ cBound)
    (hAdm : ∀ sail : Crypto.RISCV64.SailPort.Machine, Crypto.RISCV64.SailPort.ScalarBoard sail →
      Crypto.RISCV64.SailPort.StateAgrees sail ((jalOp rel).step s) →
      ssz_decode_value.AdmB cBound ⟨sail, (jalOp rel).step s, base⟩
        (fun p => s.mem.read8 p) (writeCallee m a P size)) :
    ∃ ec out trace, ec.cpu = (jalOp rel).step s ∧ ec.base = base ∧
      ssz_decode_value.AdmB cBound ec (fun p => s.mem.read8 p) (writeCallee m a P size) ∧
      runCall ec.base ec.cpu 0 trace.length = some (out, trace) ∧
      Seg base e.cpu.mem s 0 out 0 ((jalOp rel).accesses s ++ Machine.accesses trace) (1 + trace.length)
        (Machine.calleeName base ((jalOp rel).step s).pc :: Machine.calls base trace) ∧
      Ssz.Contract.DecodeValue.spec.Guarantees .riscv64 ssz_decode_value.stepBound (Machine.stack cBound ec)
        (fun p => s.mem.read8 p) (writeCallee m a P size) (Machine.project cBound ec out trace) ∧
      resultKeep (fun p => s.mem.read8 p) (writeCallee m a P size) (out.reg 10).toNat
        (fun p => out.mem.read8 p) ∧
      out.pc = ((jalOp rel).step s).reg 1 ∧ out.reg 2 = ((jalOp rel).step s).reg 2 ∧
      (∀ r ∈ Machine.calleeSaved, out.reg r = ((jalOp rel).step s).reg r) ∧ Placed base out.mem := by
  have p := g.adm
  have placed : Placed base e.cpu.mem := g.base ▸ p.placed
  have hbd : cBound ≤ ssz_decode_value.bound := by decide
  have eq := (decAllExact cBound _ _ hEntry hRank hbd).1
  have listEq : localAt (s.pc - base).toNat = some (jalOp rel) := by
    rw [hs.pc, Ssz.RISCV64.Ops.off_toNat _ (by have := span_lt placed; omega)]
    exact listed
  have permissions : ((jalOp rel).accesses s).all (Access.permitted e.cpu.mem) = true := by
    show [Access.fetch s.pc 4].all _ = true
    rw [hs.pc]
    simp [Ssz.RISCV64.Ops.fetch_ok placed (N := J) (w := 4) hJ even]
  obtain ⟨ec, out, tr, ecCpu, ecBase, adm, run, seg, G, opc, osp, save, outPlaced⟩ :=
    LocalCallL.call eq p.view.ram 0 auth listEq permissions rfl hAdm
  have run' : runCall ec.base ec.cpu 0 tr.length = some (out, tr) := by
    rw [ecBase, ecCpu]
    exact run
  obtain ⟨f, ex, final⟩ := MachineL.exec_of_runCall adm run'
  have keeps := resultKeep_of_exec hEntry hRank hbd adm ex
  rw [final] at keeps
  exact ⟨ec, out, tr, ecCpu, ecBase, adm, run', seg, G, keeps, opc, osp, save, outPlaced⟩

theorem writeCallStep (g : Good base e m a P) (C : CallFacts e m a P)
    {anchor : Memory} {M : Memory → Prop} {keep : Addr × Addr}
    (hs : St base anchor J (writeArgView keep a P size) M s)
    (auth : Ssz.RISCV64.Bytes.Auth e.cpu.mem s.mem)
    {rel : Addr} (listed : localAt J = some (jalOp rel)) (hJ : J + 4 ≤ imageSpan)
    (even : J % 2 = 0)
    (hEntry : Ssz.Contract.DecodeValue.entry (fun p => s.mem.read8 p) (writeCallee m a P size))
    (hRank : ssz_decode_value.frameBytes * ssz_decode_value.rank (fun p => s.mem.read8 p)
      (writeCallee m a P size) ≤ cBound)
    (hAdm : ∀ sail : Crypto.RISCV64.SailPort.Machine, Crypto.RISCV64.SailPort.ScalarBoard sail →
      Crypto.RISCV64.SailPort.StateAgrees sail ((jalOp rel).step s) →
      ssz_decode_value.AdmB cBound ⟨sail, (jalOp rel).step s, base⟩
        (fun p => s.mem.read8 p) (writeCallee m a P size)) :
    ∃ ec out trace, ec.cpu = (jalOp rel).step s ∧ ec.base = base ∧
      Seg base e.cpu.mem s 0 out 0 ((jalOp rel).accesses s ++ Machine.accesses trace) (1 + trace.length)
        (Machine.calleeName base ((jalOp rel).step s).pc :: Machine.calls base trace) ∧
      Ssz.Contract.DecodeValue.spec.Guarantees .riscv64 ssz_decode_value.stepBound (Machine.stack cBound ec)
        (fun p => s.mem.read8 p) (writeCallee m a P size) (Machine.project cBound ec out trace) ∧
      resultKeep (fun p => s.mem.read8 p) (writeCallee m a P size) (out.reg 10).toNat
        (fun p => out.mem.read8 p) ∧
      out.pc = ((jalOp rel).step s).reg 1 ∧ out.reg 2 = ((jalOp rel).step s).reg 2 ∧
      (∀ r ∈ Machine.calleeSaved, out.reg r = ((jalOp rel).step s).reg r) ∧ Placed base out.mem := by
  obtain ⟨ec, out, trace, cpu, baseEq, _, _, rest⟩ :=
    writeCallStepExact g C hs auth listed hJ even hEntry hRank hAdm
  exact ⟨ec, out, trace, cpu, baseEq, rest⟩

end

end Ssz.RISCV64.ssz_deserialize
