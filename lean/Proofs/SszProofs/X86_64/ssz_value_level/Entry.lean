import SszProofs.X86_64.ssz_value_level.Head
import SszProofs.X86_64.ssz_hash_pair.Entry
import SszReference.Contract.ssz_value_level

/-! The x86-64 machine of `ssz_value_level` and what an admissible entry gives:
argument registers, the 8-byte stack region (the return slot), the routine facts
`Ok`, memory that changes only inside `level` (`Keep`), and loads of contract bytes. -/
namespace Ssz.X86_64.ssz_value_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ValueLevel

def args (a : Args) : List Nat := [a.ctx, a.node, a.slot, a.level]

/-- The x86-64 machine of `ssz_value_level`. -/
def machine : Ssz.Contract.Machine Args :=
  Machine.machine value_level args (spec.stackBound .x86_64) readable writable

/-- An entry that meets the contract and the admissible assumptions. -/
structure Setup (e : Env) (m : Bytes) (a : Args) : Prop where
  entry : Ssz.Contract.ValueLevel.entry m a
  adm : Admissible value_level (args a) (readable m a) (writable m a) e m
  bound : e.bound = 8

theorem within_of {x n y : Nat} (hfit : x + n ≤ 2 ^ 64) (lo : x ≤ y) (hi : y < x + n) :
    Within x n (BitVec.ofNat 64 y) := by
  unfold Within; rw [toNat_ofNat_lt (by omega)]; omega

theorem ofNat_add_val (x : Nat) (d : Val) : BitVec.ofNat 64 x + d = BitVec.ofNat 64 (x + d.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

/-- Memory that differs from the entry only inside `level`. -/
def Keep (e : Env) (a : Args) (M : Mem) : Prop :=
  ∀ p : Val, ¬Within a.level 96 p → M.read p = e.cpu.mem.read p

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem rdi : e.cpu.regs.get .rdi = BitVec.ofNat 64 a.ctx := h.adm.argValues 0 (by simp [args])
theorem rsi : e.cpu.regs.get .rsi = BitVec.ofNat 64 a.node := h.adm.argValues 1 (by simp [args])
theorem rdx : e.cpu.regs.get .rdx = BitVec.ofNat 64 a.slot := h.adm.argValues 2 (by simp [args])
theorem rcx : e.cpu.regs.get .rcx = BitVec.ofNat 64 a.level := h.adm.argValues 3 (by simp [args])

theorem fit (x : Nat) (hx : x ∈ args a) : x < 2 ^ 64 := h.adm.argFit x hx

theorem levelFits : a.level + 96 ≤ 2 ^ 64 := h.entry.2.2.2.2.2.2.1
theorem levelAligned : a.level % 8 = 0 := h.entry.2.2.2.2.2.1
theorem slotFits : a.slot + 32 ≤ 2 ^ 64 := h.entry.2.2.2.1

theorem room : (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := h.adm.stackFits.2

/-- The stack region is the return slot. -/
theorem stack_iff (p : Address) :
    stack e p ↔ (e.cpu.regs.get .rsp).toNat ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat + 8 := by
  have r := h.room
  have low : stackLow e = e.cpu.regs.get .rsp := by
    unfold stackLow; rw [h.bound]; exact BitVec.add_sub_cancel _ _
  unfold stack
  rw [h.bound, delta_toNat, low]
  have := p.isLt
  omega

theorem level_not_code (p : Val) (hp : Within a.level 96 p) : ¬code e.link p :=
  h.adm.dataApart p hp

/-- Every 8-byte store inside `level` is apart from the text. -/
theorem tx (d : Val) (hd : d.toNat + 8 ≤ 96) : TextApart e.link (e.cpu.regs.get .rcx + d) := by
  have lf := h.levelFits
  rw [h.rcx, ofNat_add_val]
  apply textApart_nat _ _ (by omega)
  intro p lo hi
  exact h.level_not_code p ⟨by omega, by omega⟩

theorem ok : Ok e.link e.cpu :=
  ⟨h.adm.live, h.adm.loaded.text, h.adm.valid, h.tx⟩

theorem start : To e.link e.cpu 0 e.cpu.regs e.cpu.mem := ⟨h.ok, h.adm.pc, rfl, rfl⟩

omit h in
theorem keep_entry : Keep e a e.cpu.mem := fun _ _ => rfl

/-- A store inside `level` keeps `Keep`. -/
theorem keep_store {M : Mem} (hk : Keep e a M) (d : Val) (hd : d.toNat + 8 ≤ 96) (v : Val) :
    Keep e a (M.writeSize .q (e.cpu.regs.get .rcx + d) v) := by
  have lf := h.levelFits
  intro p hp
  rw [h.rcx, ofNat_add_val]
  unfold Within at hp
  rw [store_nat_outside _ _ (by omega) _ _ (by omega)]
  exact hk p hp

/-- A load of 8 bytes outside `level`. -/
theorem keep_load {M : Mem} (hk : Keep e a M) (x : Nat) (fit : x + 8 ≤ 2 ^ 64)
    (out : ∀ j < 8, ¬Within a.level 96 (BitVec.ofNat 64 (x + j))) :
    M.readSize .q (BitVec.ofNat 64 x) = BitVec.ofNat 64 (u64At m x) :=
  u64_read_local m M x (fun j hj => by rw [hk _ (out j hj), h.adm.memory])

/-- A readable byte is not in `level`. -/
theorem readable_not_level {p : Val} (hp : readable m a p) : ¬Within a.level 96 p := by
  obtain ⟨_, _, _, _, _, _, _, ⟨hd, hc, hs, hz⟩, hsl, hv⟩ := h.entry
  intro w
  unfold Within at w
  rcases hp with hsh | hsl' | hspan
  · rcases hsh with d | c | s | z
    · unfold descriptorBytes Within at d; unfold Apart at hd; simp only [levelSize] at hd; omega
    · unfold Within at c; unfold Apart at hc; simp only [levelSize] at hc; omega
    · unfold Within at s; unfold Apart at hs; simp only [levelSize] at hs; omega
    · unfold Within at z; unfold Apart at hz; simp only [levelSize] at hz; omega
  · unfold Within at hsl'; unfold Apart at hsl; simp only [levelSize] at hsl; omega
  · exact hv p hspan ⟨w.1, by simpa [levelSize] using w.2⟩

/-- The return slot is not in `level`. -/
theorem stack_not_level {p : Val} (hp : stack e p) : ¬Within a.level 96 p :=
  fun w => (h.adm.stackApart p hp).2.2 w

/-- The return address is as at entry. -/
theorem keep_ret {M : Mem} (hk : Keep e a M) :
    M.readSize .q (e.cpu.regs.get .rsp) = e.cpu.mem.readSize .q (e.cpu.regs.get .rsp) := by
  apply load_congr
  intro j hj
  apply hk
  apply h.stack_not_level
  rw [h.stack_iff]
  have r := h.room
  rw [BitVec.toNat_add, toNat_ofNat_lt (by omega)]
  have := (e.cpu.regs.get .rsp).isLt
  omega

/-- A load of 8 readable bytes. -/
theorem read_u64 {M : Mem} (hk : Keep e a M) (x : Nat) (fit : x + 8 ≤ 2 ^ 64)
    (r : ∀ j < 8, readable m a (BitVec.ofNat 64 (x + j))) :
    M.readSize .q (BitVec.ofNat 64 x) = BitVec.ofNat 64 (u64At m x) :=
  h.keep_load hk x fit (fun j hj => h.readable_not_level (r j hj))

end Setup

end Ssz.X86_64.ssz_value_level
