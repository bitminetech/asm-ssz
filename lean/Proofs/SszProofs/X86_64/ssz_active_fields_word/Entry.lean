import SszProofs.X86_64.ssz_active_fields_word.Bits
import SszProofs.X86_64.ssz_hash_pair.Entry
import SszReference.Contract.ssz_active_fields_word

/-! The x86-64 machine of `ssz_active_fields_word`, what an admissible entry gives (argument
registers, the stack region, the routine facts `Ok`, memory that changes only inside `out`
(`Keep`), loads of descriptor bytes), and what a valid container node gives (its field
records, the layout positions). -/
namespace Ssz.X86_64.ssz_active_fields_word
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ActiveFieldsWord Ssz.Contract.L0 Ssz.Reference

def args (a : Args) : List Nat := [a.ctx, a.node, a.out]

/-- The x86-64 machine of `ssz_active_fields_word`. -/
def machine : Ssz.Contract.Machine Args :=
  Machine.machine active_fields_word args (spec.stackBound .x86_64) readable writable

/-- An entry that meets the contract and the admissible assumptions. -/
structure Setup (e : Env) (m : Bytes) (a : Args) : Prop where
  entry : Ssz.Contract.ActiveFieldsWord.entry m a
  adm : Admissible active_fields_word (args a) (readable m a) (writable m a) e m
  bound : e.bound = 8

theorem ofNat_add_val (x : Nat) (d : Val) : nv x + d = nv (x + d.toNat) := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.add_mod]

/-- Memory that differs from the entry only inside `out`. -/
def Keep (e : Env) (a : Args) (M : Mem) : Prop :=
  ∀ p : Val, ¬Within a.out 32 p → M.read p = e.cpu.mem.read p

theorem within_nv {x n k : Nat} (hx : x + n ≤ 2 ^ 64) (hk : k < n) : Within x n (nv (x + k)) := by
  unfold Within
  rw [toNat_ofNat_lt (by omega)]
  omega

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem rdi : e.cpu.regs.get .rdi = nv a.ctx := h.adm.argValues 0 (by simp [args])
theorem rsi : e.cpu.regs.get .rsi = nv a.node := h.adm.argValues 1 (by simp [args])
theorem rdx : e.cpu.regs.get .rdx = nv a.out := h.adm.argValues 2 (by simp [args])

theorem fit (x : Nat) (hx : x ∈ args a) : x < 2 ^ 64 := h.adm.argFit x hx

theorem outFits : a.out + 32 ≤ 2 ^ 64 := h.entry.2.2.2.2.1.2
theorem ctxFits : a.ctx + 64 ≤ 2 ^ 64 := h.entry.1.2.2.1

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

/-- A readable byte is not in `out`. -/
theorem readable_not_out {p : Val} (hp : readable m a p) : ¬Within a.out 32 p := by
  obtain ⟨_, _, _, _, _, hc, hd⟩ := h.entry
  intro w
  unfold Within at w
  have hd' : a.out + 32 ≤ a.desc ∨ a.desc + (descriptorAt m a.desc).size ≤ a.out := hd
  rcases hp with c | d
  · unfold Within at c; unfold Apart at hc; omega
  · unfold descriptorBytes Within at d; omega

/-- A byte of `out` is not code. -/
theorem out_not_code {p : Val} (hp : Within a.out 32 p) : ¬code e.link p := h.adm.dataApart p hp

theorem textApart_out (A : Nat) (lo : a.out ≤ A) (hi : A + 8 ≤ a.out + 32) : TextApart e.link (nv A) := by
  have of := h.outFits
  apply textApart_nat _ _ (by omega)
  intro p l u
  exact h.out_not_code ⟨by omega, by omega⟩

theorem textApart1_out (A : Nat) (lo : a.out ≤ A) (hi : A < a.out + 32) : TextApart1 e.link (nv A) := by
  have of := h.outFits
  intro p hp
  by_contra c
  have c0 : (p - nv A).toNat = 0 := by omega
  have pe : p = nv A := by
    have : p - nv A = 0 := BitVec.eq_of_toNat_eq (by simpa using c0)
    calc p = (p - nv A) + nv A := (BitVec.sub_add_cancel p (nv A)).symm
      _ = nv A := by rw [this]; simp
  subst pe
  exact h.out_not_code ⟨by rw [toNat_ofNat_lt (by omega)]; exact lo, by rw [toNat_ofNat_lt (by omega)]; omega⟩ (Or.inl hp)

theorem ok : Ok e.link e.cpu :=
  ⟨h.adm.live, h.adm.loaded.text, h.adm.valid,
    fun d hd => by rw [h.rdx, ofNat_add_val]; exact h.textApart_out _ (by omega) (by omega),
    fun d hd => by rw [h.rdx, ofNat_add_val]; exact h.textApart1_out _ (by omega) (by omega)⟩

theorem start : To e.link e.cpu 0 e.cpu.regs e.cpu.mem := ⟨h.ok, h.adm.pc, rfl, rfl⟩

omit h in
theorem keep_entry : Keep e a e.cpu.mem := fun _ _ => rfl

/-- A store inside `out` keeps `Keep`. -/
theorem keep_store {M : Mem} (hk : Keep e a M) (d : Val) (hd : d.toNat + 8 ≤ 32) (v : Val) :
    Keep e a (M.writeSize .q (e.cpu.regs.get .rdx + d) v) := by
  have of := h.outFits
  intro p hp
  rw [h.rdx, ofNat_add_val]
  unfold Within at hp
  rw [store_nat_outside _ _ (by omega) _ _ (by omega)]
  exact hk p (fun w => hp w)

theorem keep_MZ : Keep e a (MZ e.cpu.regs e.cpu.mem) :=
  h.keep_store (h.keep_store (h.keep_store (h.keep_store Setup.keep_entry _ (by decide) _) _ (by decide) _) _ (by decide) _)
    _ (by decide) _

/-- A byte `or` into `out` at a byte index below 32 keeps `Keep`. -/
theorem keep_orBit {M : Mem} (hk : Keep e a M) (p : Val) (hp : (p >>> 3).toNat < 32) :
    Keep e a (orBit M (nv a.out) p) := by
  have of := h.outFits
  intro q hq
  rw [orBit_read, if_neg, hk q hq]
  intro qe
  apply hq
  rw [qe, ofNat_add_val]
  exact within_nv of hp

/-- A load of 8 bytes of the descriptor. -/
theorem rd_desc {M : Mem} (hk : Keep e a M) (y : Nat) (lo : a.desc ≤ y) (hi : y + 8 ≤ a.desc + (descriptorAt m a.desc).size) :
    M.readSize .q (nv y) = nv (u64At m y) := by
  have l : a.desc + (descriptorAt m a.desc).size ≤ 2 ^ 64 := h.entry.1.1.2.1
  apply u64_read_local
  intro j hj
  have rj : readable m a (nv (y + j)) := Or.inr (by
    unfold descriptorBytes Within; rw [toNat_ofNat_lt (by omega)]; omega)
  rw [hk _ (h.readable_not_out rj), h.adm.memory]

/-- A load of the `ctx.fields` word. -/
theorem rd_ctx {M : Mem} (hk : Keep e a M) : M.readSize .q (nv (a.ctx + 8)) = nv (u64At m (a.ctx + 8)) := by
  have cf := h.ctxFits
  apply u64_read_local
  intro j hj
  have rj : readable m a (nv (a.ctx + 8 + j)) := Or.inl (within_nv (x := a.ctx + 8) (n := 8) (by omega) hj)
  rw [hk _ (h.readable_not_out rj), h.adm.memory]

theorem ctx_fields : u64At m (a.ctx + 8) = a.desc + (descriptorAt m a.desc).fieldsOffset :=
  h.entry.1.2.2.2.2.1

end Setup

end Ssz.X86_64.ssz_active_fields_word
