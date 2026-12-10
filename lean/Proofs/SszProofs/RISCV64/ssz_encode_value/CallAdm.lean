import SszProofs.RISCV64.ssz_encode_value.CallSet
import SszProofs.RISCV64.LocalCallL

/-! The callee's general admissible entry at a recursive `jal`: stack bound `B − 144` below
the call's `sp`, inside the caller's region. -/

namespace Ssz.RISCV64.ssz_encode_value

open Crypto.RISCV64
open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.RISCV64 (Op localAt routineBase)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.Proofs.Reference.CallSite.EncodeChild (CallFacts)
open Ssz.Proofs.Reference.CallSite.EncodeCall (childArgs)
open Ssz.RISCV64.ssz_encode_value.G (V Mp upd)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

theorem jal_mem (rel : Addr) (s : CPU) : ((Op.base (.jal 1 rel)).step s).mem = s.mem := rfl
theorem jal_pc (rel : Addr) (s : CPU) : ((Op.base (.jal 1 rel)).step s).pc = s.pc + rel := rfl
theorem jal_reg (rel : Addr) (s : CPU) (x : Reg) :
    ((Op.base (.jal 1 rel)).step s).reg x = if x = 0 then 0 else if x = 1 then s.pc + 4#64 else s.reg x := by
  show (s.put 1 (s.pc + 4#64)).reg x = _
  simp only [reg_put]
theorem jal_reg' (rel : Addr) (s : CPU) {x : Reg} (h0 : x ≠ 0) (h1 : x ≠ 1) :
    ((Op.base (.jal 1 rel)).step s).reg x = s.reg x := by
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

section
variable {C : Call} {e : Env} {m' : Bytes} (g : Good C e m')
include g

/-- An image byte of the current memory is the entry's. -/
theorem Good.imgByte {W : ByteArray} {H : Nat → Prop} {mem : Memory} (I : Inv C e m' W H mem)
    {p : Crypto.Baseline.Address} (hi : Machine.image e p) : mem.read8 p = e.cpu.mem.read8 p := by
  rw [g.adm.memory]
  refine I.rest p (fun hs => (g.adm.stackApart p hs).1 hi) (fun hc => g.adm.dataApart p (g.curW hc) hi)
    fun ⟨hw, ho⟩ => g.adm.dataApart p (g.outW hw ho) hi

/-- The callee's stack bytes are the caller's, below the call's `sp`. -/
theorem Good.calleeStack {q : Addr} (h : 0 < (C.spc - q).toNat ∧ (C.spc - q).toNat ≤ C.B - 144) :
    Machine.stack C.B e q ∧ ¬Within C.sl 32 q := by
  have big := g.big; have hB := g.hB
  have ram := g.adm.stackRAM; rw [g.sp] at ram
  have e1 : C.sp - q = (C.spc - q) + ofN 144 := by unfold Call.spc; bv_omega
  have e2 : (C.sp - q).toNat = (C.spc - q).toNat + 144 := by
    rw [e1, BitVec.toNat_add, toNat_of (by decide)]; omega
  have hspc : C.spc.toNat = C.sp.toNat - 144 := by unfold Call.spc; bv_omega
  have e4 : q.toNat = C.spc.toNat - (C.spc - q).toNat := by have := h.2; bv_omega
  refine ⟨?_, ?_⟩
  · unfold Machine.stack; rw [g.sp, e2]; omega
  · unfold Within Call.sl; rw [e4]; omega

/-- The callee's general admissible entry. -/
theorem Good.calleeAdm {N : Nat} {rel : Addr} {s : CPU} {W : ByteArray} {H : Nat → Prop} {j nd : Nat}
    (pl : Placed C.base e.cpu.mem) (auth : Ssz.RISCV64.Bytes.Auth e.cpu.mem s.mem)
    (hpc : s.pc = C.base + ofN N) (htg : ofN N + rel = ofN 0x1010) (hev : N % 2 = 0) (hNs : N + 4 ≤ imageSpan)
    (r2 : s.reg 2 = C.spc) (r10 : s.reg 10 = ofN C.a.ctx) (r11 : s.reg 11 = ofN nd)
    (r12 : s.reg 12 = C.spc) (r13 : s.reg 13 = ofN C.a.cursor)
    (I : Inv C e m' W H s.mem) (hnd : nd = (D m' C.a).nodeAddr j) (hnd64 : nd < 2 ^ 64)
    {cb : ByteArray} {ok : Bool} (CF : CallFacts m' (fun p => s.mem.read8 p) C.a j C.sl W cb ok)
    (sail : Crypto.RISCV64.SailPort.Machine) (board : Crypto.RISCV64.SailPort.ScalarBoard sail)
    (view : Crypto.RISCV64.SailPort.StateAgrees sail ((Op.base (.jal 1 rel)).step s)) :
    MachineL.Admissible Image.ssz_encode_value (args (childArgs m' C.a j C.sl)) (C.B - 144)
      (readable (fun p => s.mem.read8 p) (childArgs m' C.a j C.sl))
      (writable (fun p => s.mem.read8 p) (childArgs m' C.a j C.sl))
      ⟨sail, (Op.base (.jal 1 rel)).step s, C.base⟩ (fun p => s.mem.read8 p) := by
  have adm := g.adm
  have hb := g.base
  have big := g.big
  have hB := g.hB
  obtain ⟨sl8, slF, slE, slS⟩ := g.slFacts
  have hsp2 : ((Op.base (.jal 1 rel)).step s).reg 2 = C.spc := by rw [jal_reg' _ _ (by decide) (by decide), r2]
  have cstk : ∀ q, Machine.stack (C.B - 144) ⟨sail, (Op.base (.jal 1 rel)).step s, C.base⟩ q →
      Machine.stack C.B e q ∧ ¬Within C.sl 32 q := by
    intro q hq
    unfold Machine.stack at hq; simp only at hq; rw [hsp2] at hq
    exact g.calleeStack hq
  have himg : ∀ p, Machine.image ⟨sail, (Op.base (.jal 1 rel)).step s, C.base⟩ p ↔ Machine.image e p := by
    intro p; unfold Machine.image; rw [hb]
  obtain ⟨hcR, hcW⟩ := (show _ ∧ _ from ⟨CF.2.2.1, CF.2.2.2⟩)
  refine ⟨board, view, ?_, ?_, fun _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Placed C.base s.mem
    refine LocalCallL.placed_of pl auth fun k hk => ?_
    have hi : Machine.image e (C.base + ofN k) := by
      unfold Machine.image; rw [hb, Ssz.RISCV64.Bytes.offset_toNat _ (by have := pl.window.2; omega)]; exact hk
    exact g.imgByte I hi
  · show s.mem.canRead C.base imageSpan = true
    exact auth.read _ _ (hb ▸ adm.imageRead)
  · show s.pc + rel = routineBase C.base Image.ssz_encode_value
    rw [hpc, BitVec.add_assoc, htg]
    unfold routineBase; rw [show Image.ssz_encode_value.offset = 0x1010 from rfl]; try rfl
  · refine argRegs4 (by rw [jal_reg' _ _ (by decide) (by decide), r10]; try rfl)
      (by rw [jal_reg' _ _ (by decide) (by decide), r11, hnd]; try rfl)
      (by rw [jal_reg' _ _ (by decide) (by decide), r12]; exact slE.symm)
      (by rw [jal_reg' _ _ (by decide) (by decide), r13]; try rfl)
  · intro x hx
    obtain ⟨⟨-, hctx⟩, -, -, -, -, -, cF, -⟩ := id g.ent
    have := hctx.2.1
    unfold Fits at cF this
    simp only [args, childArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
    rw [← hnd] at hx
    rcases hx with h | h | h | h <;> rw [h] <;> omega
  · show (((Op.base (.jal 1 rel)).step s).reg 2).toNat % 16 = 0
    rw [hsp2]; unfold Call.spc; generalize C.sp = sp at *; bv_omega
  · show 0x80000000 + (C.B - 144) ≤ (((Op.base (.jal 1 rel)).step s).reg 2).toNat ∧ _
    have := adm.stackRAM; rw [g.sp] at this
    rw [hsp2]; unfold Call.spc; generalize C.sp = sp at *; bv_omega
  · show (((Op.base (.jal 1 rel)).step s).reg 1).toNat % 2 = 0
    rw [jal_reg, if_neg (by decide), if_pos rfl, hpc, show (4#64 : Addr) = ofN 4 from rfl,
      Ssz.RISCV64.Ops.pc_add, Ssz.RISCV64.Ops.addr_toNat pl (by omega)]
    have := pl.aligned; omega
  · intro q hq
    obtain ⟨hs, hl⟩ := cstk q hq
    have A := adm.stackApart q hs
    refine ⟨by rw [himg]; exact A.1, fun hr => ?_, fun hw => A.2.2 (hcW q hw)⟩
    rcases hcR q hr with h | h
    · exact A.2.1 h
    · exact hl h
  · intro p hw; rw [himg]; exact adm.dataApart p (hcW p hw)
  · intro q hq
    obtain ⟨hs, -⟩ := cstk q hq
    obtain ⟨r, w⟩ := adm.stackPerm q hs
    show s.mem.canRead q 1 = true ∧ s.mem.canWrite q 1 = true
    exact ⟨auth.read _ _ r, by rw [Ssz.RISCV64.Bytes.canWrite_of_auth auth]; exact w⟩
  · intro p hr
    show s.mem.canRead p 1 = true
    apply auth.read
    rcases hcR p hr with h | h
    · exact adm.readPerm p h
    · exact (adm.stackPerm p (slS p h)).1
  · intro p hw
    show s.mem.canRead p 1 = true ∧ s.mem.canWrite p 1 = true
    obtain ⟨r, w⟩ := adm.writePerm p (hcW p hw)
    exact ⟨auth.read _ _ r, by rw [Ssz.RISCV64.Bytes.canWrite_of_auth auth]; exact w⟩

end

end Ssz.RISCV64.ssz_encode_value
