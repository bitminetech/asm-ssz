import SszProofs.X86_64.ssz_decode_value.SelfCall
import SszProofs.X86_64.ssz_hash_pair.Witness
import SszProofs.X86_64.ssz_child_level.CallEntry

/-! The self call of `ssz_decode_value` on x86-64, part 1: the six call sites, the callee's
name, the `call` step (the return address of `J + 5` pushed at `R − 176`, `R` the entry
RSP), the memory after it (`mcall`), and the callee's stack region (`cenv`, the `B` bytes
below the caller's `SP = R − 168`). -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)

/-- The entry RSP as a number. -/
abbrev rE (e : Env) : Nat := (e.cpu.regs.get .rsp).toNat

/-- The six call sites. -/
def CallSite (J : Nat) : Prop := J = 352 ∨ J = 442 ∨ J = 1014 ∨ J = 1322 ∨ J = 1552 ∨ J = 1973

theorem callSite_of_mem {J : Nat} (h : J ∈ [352, 442, 1014, 1322, 1552, 1973]) : CallSite J := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h; exact h

/-- The displacement of the `call` at a site: back to offset 0. -/
def callD (J : Nat) : Val := BitVec.ofNat 64 (2 ^ 64 - (J + 5))

def callI (J : Nat) : Instr := ⟨.call (.rel (callD J)), 5⟩

theorem call_facts {J : Nat} (hJ : CallSite J) : listed dv J [callI J] = true ∧
    BitVec.ofNat 64 (dv.offset + J) + BitVec.ofNat 64 5 + callD J = BitVec.ofNat 64 (dv.offset + 0) ∧
    J + 5 < 2164 ∧ ∃ i, listed dv (J + 5) [i] = true ∧ Crypto.X86_64.isReturn i = false := by
  rcases hJ with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨i352_l, by rw [offset_eq]; decide, by decide, i357, i357_l, rfl⟩
  · exact ⟨i442_l, by rw [offset_eq]; decide, by decide, i447, i447_l, rfl⟩
  · exact ⟨i1014_l, by rw [offset_eq]; decide, by decide, i1019, i1019_l, rfl⟩
  · exact ⟨i1322_l, by rw [offset_eq]; decide, by decide, i1327, i1327_l, rfl⟩
  · exact ⟨i1552_l, by rw [offset_eq]; decide, by decide, i1557, i1557_l, rfl⟩
  · exact ⟨i1973_l, by rw [offset_eq]; decide, by decide, i1978, i1978_l, rfl⟩

theorem calleeName_dv (link : Link) (valid : link.Valid) :
    calleeName link (pcOf dv link 0) = "ssz_decode_value" := by
  unfold calleeName
  have ne : pcOf dv link 0 ≠ link.sha := by
    intro c
    have ap := valid.apart
    have t := valid.text
    unfold pcOf at c
    rw [offset_eq] at c
    have h0 := congrArg BitVec.toNat c
    rw [BitVec.toNat_add, show (BitVec.ofNat 64 (0x1930 + 0)).toNat = 0x1930 from rfl] at h0
    have ts : textSize = 0x2e40 := rfl
    have is : Crypto.X86_64.image.size = 1200 := ssz_hash_pair.Witness.image_size
    have := (link.base).isLt
    rw [Nat.mod_eq_of_lt (by omega)] at h0
    omega
  rw [if_neg ne]
  have hf : (fun r : Routine => link.base + BitVec.ofNat 64 r.offset == pcOf dv link 0) =
      (fun r : Routine => BitVec.ofNat 64 r.offset == BitVec.ofNat 64 dv.offset) := by
    funext r
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq, pcOf, Nat.add_zero]
    exact ⟨fun h => by have := congrArg (· - link.base) h; simpa using this, fun h => by rw [h]⟩
  rw [hf]
  decide +kernel

/-- The memory right after the `call` at offset `J`. -/
def mcall (e : Env) (u : Cpu) (J : Nat) : Mem :=
  u.mem.writeSize .q (nv (rE e - 176)) (pcOf dv e.link (J + 5))

/-- The return address at the callee's RSP. -/
theorem mcall_ret (e : Env) (u : Cpu) (J : Nat) :
    (mcall e u J).readSize .q (nv (rE e - 176)) = pcOf dv e.link (J + 5) := by
  unfold mcall; exact load_store _ _ _

/-- The callee's environment after the `call` at offset `J`, stack bound `B`. -/
def cenv (e : Env) (u : Cpu) (J B : Nat) : Env := ⟨e.link, X86.step (callI J) u, e.authority, B⟩

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem rE_facts : e.bound ≤ rE e + 8 ∧ rE e + 8 ≤ 2 ^ 64 ∧ 176 ≤ e.bound ∧ rE e % 16 = 8 :=
  ⟨h.room.1, h.room.2, h.big, h.adm.aligned⟩

theorem sp_toNat : (SP e).toNat = rE e - 168 := by
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  unfold SP; exact toNat_ofNat_lt (by omega)

/-- A byte at `x` of `[R + 8 − bound, R + 8)` is a stack byte. -/
theorem stack_nat (x : Nat) (lo : rE e + 8 - e.bound ≤ x) (hi : x < rE e + 8) : stack e (nv x) := by
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  rw [h.stack_iff, toNat_ofNat_lt (by omega)]; exact ⟨lo, hi⟩

/-- The `call` at a call site: RSP down 8, the return address of `J + 5` pushed at
`R − 176`, to offset 0. -/
theorem call_step_eq {J : Nat} (hJ : CallSite J) {u : Cpu} (live : u.ms = none)
    (pc : u.rip = pcOf dv e.link J) (sp : u.regs.get .rsp = SP e) (b2 : 184 ≤ e.bound) :
    X86.step (callI J) u =
      {u with regs := u.regs.set .rsp (nv (rE e - 176)), mem := mcall e u J, rip := pcOf dv e.link 0} := by
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  obtain ⟨_, tgt, hJ5, _⟩ := call_facts hJ
  have tg := pcOf_jump dv e.link J 5 0 (callD J) tgt
  have st := call_step u live (callD J) 5 (by rw [pc, tg]; exact pc_canonical e.link h.adm.valid 0 (by decide))
  have r8 : u.regs.get .rsp - 8 = nv (rE e - 176) := by
    rw [sp, SP]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    rw [show (8 : Val).toNat = 8 from rfl]; omega
  rw [callI, st, r8, pc, tg, pcOf_next]
  rfl

/-- The push of the return address writes only stack bytes. -/
theorem mcall_other (b2 : 184 ≤ e.bound) (u : Cpu) (J : Nat) (p : Address) (hp : ¬stack e p) :
    (mcall e u J).read p = u.mem.read p := by
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  unfold mcall
  rw [store_nat_outside _ _ (by omega) _ _ ?_]
  by_contra c0
  apply hp
  have : p = nv p.toNat := by simp
  rw [this]
  exact h.stack_nat _ (by omega) (by omega)

/-- The push of the return address leaves every byte at or above `SP`. -/
theorem mcall_high (b2 : 184 ≤ e.bound) (u : Cpu) (J : Nat) (p : Address) (hp : rE e - 168 ≤ p.toNat) :
    (mcall e u J).read p = u.mem.read p := by
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  unfold mcall
  rw [store_nat_outside _ _ (by omega) _ _ (by omega)]

/-- The callee's stack region: the `B` bytes ending at the caller's `SP`. -/
theorem cstack_iff {J : Nat} (hJ : CallSite J) {u : Cpu} (live : u.ms = none) (pc : u.rip = pcOf dv e.link J)
    (sp : u.regs.get .rsp = SP e) (b2 : 184 ≤ e.bound) (B : Nat) (hB : B + 176 ≤ e.bound) (p : Address) :
    stack (cenv e u J B) p ↔ rE e - 168 - B ≤ p.toNat ∧ p.toNat < rE e - 168 := by
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  have rsp' : (cenv e u J B).cpu.regs.get .rsp = nv (rE e - 176) := by
    show (X86.step (callI J) u).regs.get .rsp = _
    rw [h.call_step_eq hJ live pc sp b2]; simp
  have hb : (cenv e u J B).bound = B := rfl
  have := stack_iff_gen (cenv e u J B) (by rw [hb, rsp', toNat_ofNat_lt (by omega)]; omega)
    (by rw [rsp', toNat_ofNat_lt (by omega)]; omega) p
  rw [this, rsp', hb, toNat_ofNat_lt (by omega)]
  omega

theorem cstack_sub {J : Nat} (hJ : CallSite J) {u : Cpu} (live : u.ms = none) (pc : u.rip = pcOf dv e.link J)
    (sp : u.regs.get .rsp = SP e) (b2 : 184 ≤ e.bound) (B : Nat) (hB : B + 176 ≤ e.bound) (p : Address)
    (hp : stack (cenv e u J B) p) : stack e p ∧ p.toNat < rE e - 168 := by
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  have := (h.cstack_iff hJ live pc sp b2 B hB p).mp hp
  refine ⟨?_, this.2⟩
  rw [h.stack_iff]; omega

end Setup

end Ssz.X86_64.ssz_decode_value
