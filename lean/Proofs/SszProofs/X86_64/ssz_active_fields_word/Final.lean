import SszProofs.X86_64.ssz_active_fields_word.Reads
import SszProofs.X86_64.ssz_active_fields_word.Link
import SszProofs.X86_64.ssz_hash_pair.Entry

/-! The whole run of `ssz_active_fields_word` from an admissible entry: the finished run, the
data accesses (a function of the descriptor bytes), the instruction count `13 n + 12`, and the
word that `out` holds at the end. -/
namespace Ssz.X86_64.ssz_active_fields_word
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ActiveFieldsWord Ssz.Contract.L0 Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- The data accesses of a whole run, in order. -/
def accTop (m : Bytes) (a : Args) (rsp : Val) : List DataAccess :=
  [⟨true, nv a.out + 0, 8⟩, ⟨true, nv a.out + 8, 8⟩, ⟨true, nv a.out + 0x10, 8⟩, ⟨true, nv a.out + 0x18, 8⟩,
   ⟨false, nv a.node + 8, 8⟩, ⟨false, nv a.node + 0x10, 8⟩, ⟨false, nv a.ctx + 8, 8⟩] ++
  accP m a.out ((descriptorAt m a.desc).fieldAddr (Setup.El m a)) (Setup.Ln m a) ++ [⟨false, rsp, 8⟩]

/-- The instruction bound: `13 n + 12` for `n` field records. -/
def stepBound (m : Bytes) (a : Args) : Nat := 13 * u64At m (a.node + 8) + 12

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The return address is as at entry. -/
theorem keep_ret {M : Mem} (hk : Keep e a M) :
    M.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
  apply load_congr
  intro j hj
  apply hk
  intro w
  have r := h.room
  have : stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j) := by
    rw [h.stack_iff, BitVec.toNat_add, toNat_ofNat_lt (by omega)]
    have := (e.cpu.regs.get .rsp).isLt
    omega
  exact (h.adm.stackApart _ this).2.2 w

set_option maxHeartbeats 1600000 in
theorem final :
    ∃ tr f, Ssz.X86_64.Run e.link e.cpu tr f ∧ closes 0 tr = true ∧ Keep e a f.mem ∧ f.regs.get .rax = 0 ∧
      Returned e f ∧
      accessList (observe e.cpu (tr.map Prod.snd)) = accTop m a (e.cpu.regs.get .rsp) ∧
      tr.length = stepBound m a ∧
      (∀ x ∈ observe e.cpu (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      Machine.calls e.link (observe e.cpu (tr.map Prod.snd)) = [] ∧
      rootAt f.mem.read a.out = activeWordOf (positions m a) := by
  obtain ⟨hl0, hle, hP, hpos⟩ := h.facts
  have l := h.layout
  have nin := h.node_in
  have of := h.outFits
  have cf := h.ctxFits
  have hfa : (descriptorAt m a.desc).fieldAddr (El m a) =
      a.desc + (descriptorAt m a.desc).fieldsOffset + 32 * El m a := by
    unfold Descriptor.fieldAddr fieldStride; rfl
  have hfc : (descriptorAt m a.desc).fieldsCount = (descriptorAt m a.desc).fieldsCount := rfl
  have hn : Ln m a < 2 ^ 64 := by omega
  have keepMZ := h.keep_MZ
  have h8 : (MZ e.cpu.regs e.cpu.mem).readSize .q (e.cpu.regs.get .rsi + 8) = nv (Ln m a) := by
    rw [h.rsi, ofNat_add_lit]; exact h.rd_desc keepMZ (a.node + 8) (by omega) (by omega)
  have h10 : (MZ e.cpu.regs e.cpu.mem).readSize .q (e.cpu.regs.get .rsi + 0x10) = nv (El m a) := by
    rw [h.rsi, ofNat_add_lit]; exact h.rd_desc keepMZ (a.node + 0x10) (by omega) (by omega)
  have hfp : (MZ e.cpu.regs e.cpu.mem).readSize .q (e.cpu.regs.get .rdi + 8) = nv (u64At m (a.ctx + 8)) := by
    rw [h.rdi, ofNat_add_lit]; exact h.rd_ctx keepMZ
  have hel : El m a * 32 < 2 ^ 64 := by omega
  have hA : nv (El m a) <<< 5 + nv (u64At m (a.ctx + 8)) = nv ((descriptorAt m a.desc).fieldAddr (El m a)) := by
    rw [h.ctx_fields, hfa]
    have : nv (El m a) <<< 5 = nv (El m a * 32) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_shiftLeft, toNat_ofNat_lt (by omega), toNat_ofNat_lt hel, Nat.shiftLeft_eq]
      simp only [Nat.pow_succ, Nat.pow_zero]
      omega
    rw [this, ← BitVec.ofNat_add]
    exact congrArg nv (by omega)
  have lf := h.loop_facts (Ln m a) (MZ e.cpu.regs e.cpu.mem) ((descriptorAt m a.desc).fieldAddr (El m a))
    keepMZ (by rw [hfa]; omega) (by rw [hfa]; omega) hP
  have pc0 : e.cpu.rip = pcAt e.link 0 := by rw [h.adm.pc, pcAt, Nat.add_zero]
  have F := run h.ok pc0 (Ln m a) (El m a) (u64At m (a.ctx + 8)) hn h8 h10 hfp
    (by rw [h.rdx, hA]; exact lf.1)
    (by rw [h.rdx, hA, h.keep_ret lf.2.1]; exact h.adm.returnCanonical)
  obtain ⟨tr, f, rn, len, cl, acc, rs, nc, fm, fr, fsp, fs, fa⟩ := F
  rw [h.rdx, hA] at fm fr
  have kf : Keep e a f.mem := by rw [fm]; exact lf.2.1
  have bits : ∀ b i, b < 32 → i < 8 → (f.mem.read (nv (a.out + b))).getLsbD i = decide (b * 8 + i ∈ pos m
      ((descriptorAt m a.desc).fieldAddr (El m a)) (Ln m a)) := by
    intro b i hb hi
    rw [fm, lf.2.2.2 b i hb hi, MZ_zero e.cpu.regs e.cpu.mem a.out h.rdx of b hb]
    simp
  have h256 : ∀ p ∈ pos m ((descriptorAt m a.desc).fieldAddr (El m a)) (Ln m a), p < 256 := by
    rw [← pos_eq]
    intro p hp
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp
    exact hP k (List.mem_range.1 hk)
  refine ⟨tr, f, rn, cl, kf, fa, ⟨by rw [fr, ← fm]; exact h.keep_ret kf, fsp, fs, rn.df.trans h.adm.direction⟩,
    ?_, len, rs, ?_, ?_⟩
  · rw [acc, h.rdx, h.rsi, h.rdi, hA, lf.2.2.1]
    rfl
  · apply calls_none
    intro x hx
    have := List.mem_map_of_mem (f := Prod.snd) hx
    rw [observe_instr] at this
    obtain ⟨y, hy, hyx⟩ := List.mem_map.mp this
    rw [← hyx]; exact nc y hy
  · rw [hpos]
    exact root_eq _ _ _ h256 bits

end Setup

end Ssz.X86_64.ssz_active_fields_word
