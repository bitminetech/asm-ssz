import SszProofs.X86_64.ssz_verify_merkle_proof.Copy
import SszProofs.X86_64.ssz_hash_pair.Entry
import SszReference.Contract.ssz_verify_merkle_proof

/-! The x86-64 machine of `ssz_verify_merkle_proof` and what an admissible entry
gives at the level of natural-number addresses: the stack region, the bytes the
call may change (`Keep`), and loads of contract bytes. -/
namespace Ssz.X86_64.ssz_verify_merkle_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.VerifyMerkleProof

def args (a : Args) : List Nat := [a.leaf, a.branch, a.gindex, a.root, a.valid]

/-- The x86-64 machine of `ssz_verify_merkle_proof`. -/
def machine : Ssz.Contract.Machine Args :=
  Machine.machine verify_merkle_proof args (spec.stackBound .x86_64) readable writable

/-- The index, the branch length, the first branch node, the leaf and the nodes at entry. -/
def gOf (m : Bytes) (a : Args) : Nat := gindexAt m a.gindex
def dOf (m : Bytes) (a : Args) : Nat := branchCount m a.branch
def bOf (m : Bytes) (a : Args) : Nat := a.branch + branchOffset m a.branch
def leafOf (m : Bytes) (a : Args) : ByteArray := rootAt m a.leaf
def nodesOf (m : Bytes) (a : Args) : List ByteArray := branchNodes m a.branch

/-- An entry that meets the contract and the admissible assumptions. -/
structure Setup (e : Env) (m : Bytes) (a : Args) : Prop where
  entry : Ssz.Contract.VerifyMerkleProof.entry m a
  adm : Admissible verify_merkle_proof (args a) (readable m a) (writable m a) e m
  bound : e.bound = 704


/-- A byte of `[x, x + n)` at a natural-number address. -/
theorem within_of {x n y : Nat} (hfit : x + n ≤ 2 ^ 64) (lo : x ≤ y) (hi : y < x + n) :
    Within x n (BitVec.ofNat 64 y) := by
  unfold Within; rw [toNat_ofNat_lt (by omega)]; omega

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem rdi : e.cpu.regs.get .rdi = BitVec.ofNat 64 a.leaf := h.adm.argValues 0 (by simp [args])
theorem rsi : e.cpu.regs.get .rsi = BitVec.ofNat 64 a.branch := h.adm.argValues 1 (by simp [args])
theorem rdx : e.cpu.regs.get .rdx = BitVec.ofNat 64 a.gindex := h.adm.argValues 2 (by simp [args])
theorem rcx : e.cpu.regs.get .rcx = BitVec.ofNat 64 a.root := h.adm.argValues 3 (by simp [args])
theorem r8 : e.cpu.regs.get .r8 = BitVec.ofNat 64 a.valid := h.adm.argValues 4 (by simp [args])

theorem room : 696 ≤ (e.cpu.regs.get .rsp).toNat ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := by
  have := h.adm.stackFits; rw [h.bound] at this; omega

theorem aligned : (e.cpu.regs.get .rsp).toNat % 16 = 8 := h.adm.aligned

theorem stack_iff (p : Address) :
    stack e p ↔ (e.cpu.regs.get .rsp).toNat - 696 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat + 8 := by
  have r := h.room
  have low : (stackLow e).toNat = (e.cpu.regs.get .rsp).toNat - 696 := by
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

theorem off_stack (p : Address) (hp : readable m a p ∨ writable m a p) :
    p.toNat < (e.cpu.regs.get .rsp).toNat - 696 ∨ (e.cpu.regs.get .rsp).toNat + 8 ≤ p.toNat := by
  have ns : ¬stack e p := by
    intro st
    have := h.adm.stackApart p st
    rcases hp with r | w
    · exact this.2.1 r
    · exact this.2.2 w
  rw [h.stack_iff] at ns
  omega

theorem rsp_sub (k : Nat) (hk : k ≤ 696) :
    e.cpu.regs.get .rsp - BitVec.ofNat 64 k = BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - k) := by
  have := h.room
  have := (e.cpu.regs.get .rsp).isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show (e.cpu.regs.get .rsp).toNat - k < 2 ^ 64 by omega)]
  omega

theorem rsp_ge : 48 ≤ (e.cpu.regs.get .rsp).toNat := by have := h.room; omega

/-! ## Contract facts -/

theorem leafFits : a.leaf + 32 ≤ 2 ^ 64 := h.entry.1.2
theorem rootFits : a.root + 32 ≤ 2 ^ 64 := h.entry.2.1.2
theorem gindexFits : a.gindex + 8 ≤ 2 ^ 64 := h.entry.2.2.1.2
theorem header : BranchHeader m a.branch := h.entry.2.2.2.1
theorem validAligned : a.valid % 8 = 0 := h.entry.2.2.2.2.1
theorem validFits : a.valid + 8 ≤ 2 ^ 64 := h.entry.2.2.2.2.2.1
theorem branchFits : a.branch + branchSize m a.branch ≤ 2 ^ 64 := h.header.2.2.2.2
theorem headerFits : a.branch + 24 ≤ 2 ^ 64 := by
  have := h.header; unfold BranchHeader at this; have := h.branchFits; omega
theorem nodesFit : bOf m a + 32 * dOf m a ≤ 2 ^ 64 := by
  have hh := h.header; unfold BranchHeader at hh; have := h.branchFits; unfold bOf dOf; omega
theorem validApart : Apart a.valid 8 a.leaf 32 ∧ Apart a.valid 8 a.root 32 ∧ Apart a.valid 8 a.gindex 8 ∧
    Apart a.valid 8 a.branch (branchSize m a.branch) := h.entry.2.2.2.2.2.2

/-- A byte the contract lets the call read or write is not code. -/
theorem data_not_code (p : Val) (hp : writable m a p) : ¬code e.link p := h.adm.dataApart p hp

theorem stack_not_code (p : Val) (hp : (e.cpu.regs.get .rsp).toNat - 696 ≤ p.toNat ∧
    p.toNat < (e.cpu.regs.get .rsp).toNat + 8) : ¬code e.link p :=
  (h.adm.stackApart p ((h.stack_iff p).mpr hp)).1

/-! ## Memory kept outside the frame -/

/-- Memory after ENTER's pushes. -/
abbrev F : Mem := pushMem e.cpu.mem (e.cpu.regs.get .rsp) e.cpu

omit h in
/-- Every byte outside `[R - 696, R - 48)` is as ENTER left it. -/
def Keep (e : Env) (M : Mem) : Prop :=
  ∀ p : Val, ¬((e.cpu.regs.get .rsp).toNat - 696 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 48) →
    M.read p = (pushMem e.cpu.mem (e.cpu.regs.get .rsp) e.cpu).read p

omit h in
theorem keep_F : Keep e (F (e := e)) := fun _ _ => rfl

theorem keep_store {M : Mem} (hk : Keep e M) (A : Nat) (lo : (e.cpu.regs.get .rsp).toNat - 696 ≤ A)
    (hi : A + 8 ≤ (e.cpu.regs.get .rsp).toNat - 48) (v : Val) : Keep e (M.writeSize .q (BitVec.ofNat 64 A) v) := by
  intro p hp
  have := h.room
  rw [store_nat_outside _ _ (by omega) _ _ (by omega)]
  exact hk p hp

theorem keep_copy4 {M : Mem} (src : Mem) (hk : Keep e M) (A B : Nat) (lo : (e.cpu.regs.get .rsp).toNat - 696 ≤ A)
    (hi : A + 32 ≤ (e.cpu.regs.get .rsp).toNat - 48) : Keep e (copy4 M src A B) := by
  unfold copy4
  exact h.keep_store (h.keep_store (h.keep_store (h.keep_store hk _ lo (by omega) _) _ (by omega) (by omega) _)
    _ (by omega) (by omega) _) _ (by omega) (by omega) _

theorem keep_data {M : Mem} (hk : Keep e M) (p : Val) (ns : ¬stack e p) : M.read p = m p := by
  rw [h.stack_iff] at ns
  rw [hk p (by omega), pushMem_outside _ _ _ h.rsp_ge _ (by omega), h.adm.memory]

theorem keep_code {M : Mem} (hk : Keep e M) (p : Val) (c : code e.link p) : M.read p = e.cpu.mem.read p := by
  have ns : ¬stack e p := fun st => (h.adm.stackApart p st).1 c
  rw [h.keep_data hk p ns, h.adm.memory]

theorem keep_text {M : Mem} (hk : Keep e M) : TextLoaded e.link M :=
  h.adm.loaded.text.frame (fun p hp => h.keep_code hk p (Or.inl hp))

theorem keep_sha {M : Mem} (hk : Keep e M) : ShaLoaded e.link M := by
  intro i hi
  have hp : (e.link.sha + BitVec.ofNat 64 i - e.link.sha).toNat < Crypto.X86_64.image.size := by
    have := h.adm.valid.sha
    rw [BitVec.add_comm, BitVec.add_sub_cancel, toNat_ofNat_lt (by omega)]; exact hi
  rw [h.keep_code hk _ (Or.inr hp)]
  exact h.adm.loaded.sha i hi

/-- A load of 8 contract bytes outside the stack region. -/
theorem keep_u64 {M : Mem} (hk : Keep e M) (x : Nat) (fit : x + 8 ≤ 2 ^ 64)
    (ns : ∀ j < 8, ¬stack e (BitVec.ofNat 64 (x + j))) :
    M.readSize .q (BitVec.ofNat 64 x) = BitVec.ofNat 64 (u64At m x) :=
  u64_read_local m M x (fun j hj => h.keep_data hk _ (ns j hj))

theorem readable_not_stack {p : Val} (hp : readable m a p) : ¬stack e p :=
  fun st => (h.adm.stackApart p st).2.1 hp

theorem keep_saved {M : Mem} (hk : Keep e M) (p : Val) (lo : (e.cpu.regs.get .rsp).toNat - 48 ≤ p.toNat)
    (hi : p.toNat < (e.cpu.regs.get .rsp).toNat + 8) : M.read p = (F (e := e)).read p :=
  hk p (by omega)

/-- An 8-byte store inside the stack region is apart from the code. -/
theorem textApart_stack (A : Nat) (lo : (e.cpu.regs.get .rsp).toNat - 696 ≤ A)
    (hi : A + 8 ≤ (e.cpu.regs.get .rsp).toNat + 8) : TextApart e.link (BitVec.ofNat 64 A) := by
  have := h.room
  apply textApart_nat _ _ (by omega)
  intro p plo phi
  exact h.stack_not_code p (by omega)

end Setup

end Ssz.X86_64.ssz_verify_merkle_proof
