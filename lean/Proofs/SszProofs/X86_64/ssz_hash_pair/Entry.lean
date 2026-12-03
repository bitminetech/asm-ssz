import SszProofs.X86_64.Frame
import SszProofs.X86_64.Bridge
import SszReference.Contract.ssz_hash_pair

/-! The x86-64 machine of `ssz_hash_pair` and what an admissible entry gives at
the level of natural-number addresses. -/
namespace Ssz.X86_64.ssz_hash_pair
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.HashPair

def args (a : Args) : List Nat := [a.ctx, a.left, a.right, a.out]

/-- The x86-64 machine of `ssz_hash_pair`. -/
def machine : Ssz.Contract.Machine Args :=
  Machine.machine hash_pair args (spec.stackBound .x86_64) readable writable

/-- An entry that meets the contract and the admissible assumptions. -/
structure Setup (e : Env) (m : Bytes) (a : Args) : Prop where
  entry : Ssz.Contract.HashPair.entry m a
  adm : Admissible hash_pair (args a) (readable m a) (writable m a) e m
  bound : e.bound = 576

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem fit (x : Nat) (hx : x ∈ args a) : x < 2 ^ 64 := h.adm.argFit x hx

theorem rdi : e.cpu.regs.get .rdi = BitVec.ofNat 64 a.ctx := h.adm.argValues 0 (by simp [args])
theorem rsi : e.cpu.regs.get .rsi = BitVec.ofNat 64 a.left := h.adm.argValues 1 (by simp [args])
theorem rdx : e.cpu.regs.get .rdx = BitVec.ofNat 64 a.right := h.adm.argValues 2 (by simp [args])
theorem rcx : e.cpu.regs.get .rcx = BitVec.ofNat 64 a.out := h.adm.argValues 3 (by simp [args])

/-- The entry RSP as a number. -/
abbrev R : Nat := (e.cpu.regs.get .rsp).toNat

theorem room : 568 ≤ (e.cpu.regs.get .rsp).toNat ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := by
  have := h.adm.stackFits; rw [h.bound] at this; omega

theorem aligned : (e.cpu.regs.get .rsp).toNat % 16 = 8 := h.adm.aligned

/-- The stack region in natural numbers. -/
theorem stack_iff (p : Address) :
    stack e p ↔ (e.cpu.regs.get .rsp).toNat - 568 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat + 8 := by
  have r := h.room
  have low : (stackLow e).toNat = (e.cpu.regs.get .rsp).toNat - 568 := by
    unfold stackLow
    rw [h.bound, BitVec.toNat_sub, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    have := (e.cpu.regs.get .rsp).isLt
    rw [show (8 : Val).toNat = 8 from rfl]
    omega
  unfold stack
  rw [h.bound, delta_toNat, low]
  have := p.isLt
  omega

/-- A byte the contract lets the call read or write is outside the stack region. -/
theorem off_stack (p : Address) (hp : readable m a p ∨ writable m a p) :
    p.toNat < (e.cpu.regs.get .rsp).toNat - 568 ∨ (e.cpu.regs.get .rsp).toNat + 8 ≤ p.toNat := by
  have ns : ¬stack e p := by
    intro st
    have := h.adm.stackApart p st
    rcases hp with r | w
    · exact this.2.1 r
    · exact this.2.2 w
  rw [h.stack_iff] at ns
  omega

/-- The `sha` ByteList facts. -/
theorem shaList : ShaList m (sha m a) := h.entry.2.2.1

theorem shaFits : sha m a + 88 ≤ 2 ^ 64 := h.shaList.2.1
theorem shaAligned : sha m a % 8 = 0 := h.shaList.1
theorem ctxFits : a.ctx + 64 ≤ 2 ^ 64 := h.entry.2.1
theorem leftFits : a.left + 32 ≤ 2 ^ 64 := h.entry.2.2.2.1.2
theorem rightFits : a.right + 32 ≤ 2 ^ 64 := h.entry.2.2.2.2.1.2
theorem outFits : a.out + 32 ≤ 2 ^ 64 := h.entry.2.2.2.2.2.1.2

omit h in
/-- A byte of `[x, x + n)` at a natural-number address. -/
theorem within_ofNat {x n k : Nat} (hx : x + n ≤ 2 ^ 64) (hk : k < n) : Within x n (BitVec.ofNat 64 (x + k)) := by
  unfold Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

end Setup

end Ssz.X86_64.ssz_hash_pair

namespace Ssz.X86_64
open X86 Machine

/-- An 8-byte store at a natural-number address whose bytes are not code. -/
theorem textApart_nat (link : Link) (A : Nat) (hA : A + 8 ≤ 2 ^ 64)
    (h : ∀ p : Val, A ≤ p.toNat → p.toNat < A + 8 → ¬code link p) : TextApart link (BitVec.ofNat 64 A) := by
  intro p hp
  have hAv : (BitVec.ofNat 64 A).toNat = A := by rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [delta_toNat, hAv]
  have := p.isLt
  by_contra c
  by_cases lo : A ≤ p.toNat
  · rw [show 2 ^ 64 - A + p.toNat = (p.toNat - A) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at c
    exact h p lo (by omega) (Or.inl hp)
  · rw [Nat.mod_eq_of_lt (by omega)] at c
    omega

/-- The six pushes of ENTER leave every byte outside `[sp - 48, sp)`. -/
theorem pushMem_outside (mem : Mem) (sp : Val) (s : Cpu) (hsp : 48 ≤ sp.toNat) (p : Val)
    (hp : p.toNat < sp.toNat - 48 ∨ sp.toNat ≤ p.toNat) : (pushMem mem sp s).read p = mem.read p := by
  have at_ (k : Nat) (hk : k ≤ 48) : sp - BitVec.ofNat 64 k = BitVec.ofNat 64 (sp.toNat - k) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega)]
    have := sp.isLt
    rw [Nat.mod_eq_of_lt (show sp.toNat - k < 2 ^ 64 by omega)]
    omega
  have := sp.isLt
  unfold pushMem
  rw [show (8 : Val) = BitVec.ofNat 64 8 from rfl, show (16 : Val) = BitVec.ofNat 64 16 from rfl,
    show (24 : Val) = BitVec.ofNat 64 24 from rfl, show (32 : Val) = BitVec.ofNat 64 32 from rfl,
    show (40 : Val) = BitVec.ofNat 64 40 from rfl, show (48 : Val) = BitVec.ofNat 64 48 from rfl,
    at_ 8 (by omega), at_ 16 (by omega), at_ 24 (by omega), at_ 32 (by omega), at_ 40 (by omega), at_ 48 (by omega)]
  rw [store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega),
    store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega),
    store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega)]

end Ssz.X86_64
