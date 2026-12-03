import SszProofs.RISCV64.ssz_child_level.VP
import SszProofs.RISCV64.LocalCallL

/-! The whole run of `ssz_child_level`: the code to the call (`toCall`), the call of
`ssz_value_level` through `LocalCallL.call` with the callee's `equal`, and LEAVE (`fin`).
Its accesses and step count depend only on the public values (`whole`). -/

namespace Ssz.RISCV64.ssz_child_level

open Crypto.RISCV64
open Ssz.Contract.ChildLevel
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (Op localAt routineBase)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.VL (St)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.Proofs.Reference.ChildSlot (childSlot)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

/-- The call instruction. -/
def jalOp : Op := .base (.jal 1 0xfffffffffffffdf4)

theorem off_eq (base : Addr) {o : Nat} (ho : o < 2 ^ 64) (hne : o ≠ 0x10a0) :
    (base + ofN o = base + ofN 0x10a0) = False := by
  rw [Ssz.RISCV64.Bytes.addr_eq_iff base ho (by decide)]; simp [hne]

theorem callee_name (base : Addr) : Machine.calleeName base (base + ofN 0x10a0) = "ssz_value_level" := by
  unfold Machine.calleeName
  rw [if_neg (by
    unfold Ssz.RISCV64.shaBase Image.shaOffset
    rw [Ssz.RISCV64.Bytes.addr_eq_iff base (by decide) (by decide)]; decide)]
  have o1 : Image.ssz_encode_value.offset = 0x0 := rfl
  have o2 : Image.ssz_serialize_size.offset = 0x330 := rfl
  have o3 : Image.ssz_serialize.offset = 0x400 := rfl
  have o4 : Image.ssz_decode_value.offset = 0x500 := rfl
  have o5 : Image.ssz_deserialize_size.offset = 0xca0 := rfl
  have o6 : Image.ssz_deserialize.offset = 0xdf0 := rfl
  have o7 : Image.ssz_hash_pair.offset = 0x1010 := rfl
  have o8 : Image.ssz_value_level.offset = 0x10a0 := rfl
  have nv : Image.ssz_value_level.name = "ssz_value_level" := rfl
  simp only [Image.functions, List.find?_cons, routineBase, o1, o2, o3, o4, o5, o6, o7, o8,
    off_eq base (o := 0x0) (by decide) (by decide), off_eq base (o := 0x330) (by decide) (by decide),
    off_eq base (o := 0x400) (by decide) (by decide), off_eq base (o := 0x500) (by decide) (by decide),
    off_eq base (o := 0xca0) (by decide) (by decide), off_eq base (o := 0xdf0) (by decide) (by decide),
    off_eq base (o := 0x1010) (by decide) (by decide), decide_false, decide_true, Option.map_some, nv,
    Option.getD_some]

/-- The view at entry holds at the entry state. -/
theorem known0 {e : Env} {m : Bytes} {a : Args} (F : Facts e m a) :
    ∀ x v, view0 a e.cpu x = some v → e.cpu.reg x = v := by
  intro x v hx
  have := regsOf_weaken (R := fun x => some (e.cpu.reg x)) (l := [(0, 0), (2, e.cpu.reg 2), (9, e.cpu.reg 9),
      (18, e.cpu.reg 18), (19, e.cpu.reg 19), (20, e.cpu.reg 20),
      (10, ofN a.ctx), (11, ofN a.level), (12, ofN a.index), (13, ofN a.child)]) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨⟨by decide, by simp [CPU.reg]⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
      ⟨by decide, rfl⟩, ⟨by decide, by rw [← F.r10]; rfl⟩, ⟨by decide, by rw [← F.r11]; rfl⟩,
      ⟨by decide, by rw [← F.r12]; rfl⟩, ⟨by decide, by rw [← F.r13]; rfl⟩⟩) x v hx
  simpa using this

theorem jal_mem0 (rel : Addr) (s : CPU) : (Op.base (.jal 1 rel)).step s = { s.put 1 (s.pc + 4#64) with pc := s.pc + rel } := rfl
theorem jal_mem1 (rel : Addr) (s : CPU) : ((Op.base (.jal 1 rel)).step s).mem = s.mem := rfl
theorem jal_pc1 (rel : Addr) (s : CPU) : ((Op.base (.jal 1 rel)).step s).pc = s.pc + rel := rfl
theorem jal_reg1 (rel : Addr) (s : CPU) (x : Reg) :
    ((Op.base (.jal 1 rel)).step s).reg x = if x = 0 then 0 else if x = 1 then s.pc + 4#64 else s.reg x := by
  show (s.put 1 (s.pc + 4#64)).reg x = _
  simp only [reg_put]
theorem jal_mem (s : CPU) : (jalOp.step s).mem = s.mem := jal_mem1 _ s
theorem jal_pc (s : CPU) : (jalOp.step s).pc = s.pc + 0xfffffffffffffdf4 := jal_pc1 _ s
theorem jal_reg (s : CPU) (x : Reg) :
    (jalOp.step s).reg x = if x = 0 then 0 else if x = 1 then s.pc + 4#64 else s.reg x := jal_reg1 _ s x
theorem pcv : (ofN 0x12ac + 0xfffffffffffffdf4 : Addr) = ofN 0x10a0 := by
  apply BitVec.eq_of_toNat_eq; simp

theorem jal_reg' (s : CPU) {x : Reg} (h0 : x ≠ 0) (h1 : x ≠ 1) : (jalOp.step s).reg x = s.reg x := by
  rw [jal_reg, if_neg h0, if_neg h1]

theorem argRegs4 {t : CPU} {x0 x1 x2 x3 : Nat} (h0 : t.reg 10 = ofN x0) (h1 : t.reg 11 = ofN x1)
    (h2 : t.reg 12 = ofN x2) (h3 : t.reg 13 = ofN x3) :
    ∀ i (h : i < [x0, x1, x2, x3].length), t.reg (BitVec.ofNat 5 (10 + i)) = ofN [x0, x1, x2, x3][i] := by
  intro i h
  simp only [List.length_cons, List.length_nil] at h
  match i, h with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

theorem slot_stack {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    {p : Crypto.Baseline.Address} (hp : Within (slAt P) 32 p) : Machine.stack bound e p := by
  obtain ⟨h1, -, -, -⟩ := sl_facts g
  have F := facts g.ent g.adm
  have big := F.sp
  unfold Machine.stack bound
  unfold Within at hp
  rw [h1] at hp
  generalize e.cpu.reg 2 = sp at big hp
  bv_omega

theorem image_of_chg {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    {p : Crypto.Baseline.Address} (hc : Chg e a p) : ¬Machine.image e p := by
  rcases hc with hs | hw
  · exact (g.adm.stackApart p hs).1
  · exact g.adm.dataApart p (Or.inr hw)

/-- The callee's admissible entry at the call, for every Sail state that agrees. -/
theorem callee_adm {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) {s : CPU}
    (stJ : St Tr base e.cpu 0x12ac (Wmid a P e m) (viewJ a P) s) (sail : Crypto.RISCV64.SailPort.Machine)
    (board : Crypto.RISCV64.SailPort.ScalarBoard sail) (view : Crypto.RISCV64.SailPort.StateAgrees sail (jalOp.step s)) :
    MachineL.Admissible Image.ssz_value_level (ssz_value_level.args (calleeB a P)) ssz_value_level.bound
      (Ssz.Contract.ValueLevel.spec.readable (mcOf e a P m) (calleeB a P))
      (Ssz.Contract.ValueLevel.spec.writable (mcOf e a P m) (calleeB a P)) ⟨sail, jalOp.step s, base⟩ (mcOf e a P m) := by
  have hb := g.base
  have adm := g.adm
  have F := facts g.ent g.adm
  have V := pubv g
  obtain ⟨hsl, hlo, hhi, hal⟩ := sl_facts g
  obtain ⟨-, -, CR⟩ := callee_frame g
  obtain ⟨-, hn⟩ := slot_child g
  obtain ⟨-, -, -, -, -, -, hnl, -⟩ := slot_ref g.ent
  have placed : Placed base e.cpu.mem := hb ▸ adm.placed
  have auth := stJ.auth
  have hsp : s.reg 2 = P.sp + -(ofN 128) := stJ.known 2 _ rfl
  have himg : ∀ p, Machine.image ⟨sail, jalOp.step s, base⟩ p ↔ Machine.image e p := by
    intro p; unfold Machine.image; rw [hb]
  have hpc : s.pc = base + ofN 0x12ac := stJ.pc
  have nodeLt : P.node < 2 ^ 64 := by
    have : P.node = nodeOf m a := by rw [← g.pub]; rfl
    rw [hn]; exact hnl
  refine ⟨board, view, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Placed base (jalOp.step s).mem
    rw [jal_mem]
    refine LocalCallL.placed_of placed auth fun k hk => ?_
    rw [stJ.mem, Ssz.RISCV64.Mem.writes_read8_outside]
    intro w hw
    by_contra hc
    obtain ⟨i, hi, he⟩ := near (Nat.lt_of_not_le hc)
    apply image_of_chg g (he ▸ wmid_chg g w hw i hi)
    unfold Machine.image; rw [hb, Ssz.RISCV64.Bytes.offset_toNat base (by have := placed.window.2; omega)]
    exact hk
  · show (jalOp.step s).mem.canRead base imageSpan = true
    rw [jal_mem]; exact auth.read _ _ (hb ▸ adm.imageRead)
  · intro p; rw [jal_mem, stJ.mem]; rfl
  · show (jalOp.step s).pc = base + ofN 0x10a0
    rw [jal_pc, hpc, BitVec.add_assoc, pcv]
  · have r10 : (jalOp.step s).reg 10 = ofN a.ctx := by
      rw [jal_reg' s (by decide) (by decide)]; exact stJ.known 10 _ rfl
    have r11 : (jalOp.step s).reg 11 = ofN P.node := by
      rw [jal_reg' s (by decide) (by decide)]; exact stJ.known 11 _ rfl
    have r12 : (jalOp.step s).reg 12 = ofN (slAt P) := by
      have k12 : s.reg 12 = P.sp + -(ofN 128) := stJ.known 12 (P.sp + -(ofN 128)) rfl
      rw [jal_reg' s (by decide) (by decide), ofN_sl, k12]
    have r13 : (jalOp.step s).reg 13 = ofN a.child := by
      rw [jal_reg' s (by decide) (by decide)]; exact stJ.known 13 _ rfl
    exact argRegs4 r10 r11 r12 r13
  · intro x hx
    simp only [ssz_value_level.args, calleeB, Ssz.Proofs.Reference.Frame.calleeArgs, List.mem_cons,
      List.not_mem_nil, or_false] at hx
    have cF := g.ent.1.2.2.1
    unfold Fits at cF
    have chF := F.cF
    rcases hx with h | h | h | h <;> rw [h]
    · omega
    · exact nodeLt
    · exact BitVec.isLt _
    · omega
  · show ((jalOp.step s).reg 2).toNat % 16 = 0
    rw [jal_reg' s (by decide) (by decide), hsp]; unfold slAt at hal; exact hal
  · show 0x80000000 + 0 ≤ ((jalOp.step s).reg 2).toNat ∧ ((jalOp.step s).reg 2).toNat ≤ 0x100000000
    rw [jal_reg' s (by decide) (by decide), hsp]; unfold slAt at hlo hhi; omega
  · show ((jalOp.step s).reg 1).toNat % 2 = 0
    have h4 : (s.pc + 4#64).toNat = base.toNat + 0x12b0 := by
      rw [hpc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
      exact Ssz.RISCV64.Ops.addr_toNat placed (N := 0x12ac + 4) (by have := span_ge; omega)
    rw [jal_reg, if_neg (by decide), if_pos rfl, h4]
    have := placed.aligned; omega
  · intro p hp; unfold Machine.stack ssz_value_level.bound at hp; omega
  · intro p hw
    rw [himg]
    exact adm.dataApart p (Or.inl hw)
  · intro p hp; unfold Machine.stack ssz_value_level.bound at hp; omega
  · intro p hr
    rw [jal_mem]
    apply auth.read
    rcases CR p hr with h | h
    · exact adm.readPerm p h
    · exact (adm.stackPerm p (slot_stack g h)).1
  · intro p hw
    rw [jal_mem]
    obtain ⟨r, w⟩ := adm.writePerm p (Or.inl hw)
    exact ⟨auth.read _ _ r, by rw [Ssz.RISCV64.Bytes.canWrite_of_auth auth]; exact w⟩

end Ssz.RISCV64.ssz_child_level
