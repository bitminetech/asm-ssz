import SszProofs.X86_64.ssz_level_leaf.Code
import SszProofs.X86_64.ssz_level_root.Entry

/-! What an admissible entry of `ssz_level_leaf` gives, at a stack bound `N ≥ 168` (its
64-byte frame and the 104 bytes of `ssz_child_level`): the argument registers, the stack
region `[R + 8 - N, R + 8)` (R the entry RSP), the memory ENTER leaves, and the
predicates the run keeps (`Keep0`: entry memory off the stack; `Saved`: the saved
registers and the return slot). After ENTER RSP is `R - 56`. -/
namespace Ssz.X86_64.ssz_level_leaf
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelLeaf Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

/-- An entry that meets the contract and the admissible assumptions, at stack bound `N`. -/
structure Setup (e : Env) (m : Bytes) (a : Args) (N : Nat) : Prop where
  entry : Ssz.Contract.LevelLeaf.entry m a
  adm : Admissible ll (Leaf.args a) (readable m a) (writable m a) e m
  bound : e.bound = N
  big : 168 ≤ N

/-- The bytes an access of direction `w` may touch outside the stack and the code. -/
def Allowed (m : Bytes) (a : Args) (w : Bool) (p : Address) : Prop :=
  if w = true then writable m a p else readable m a p ∨ writable m a p

/-- The names a piece may call (callees of callees included, see `MerkleRec.closure`). -/
def CallOk (c : String) : Prop := c ∈ closure

/-- A piece of a run of `ssz_level_leaf` at bound `N`. -/
abbrev LPiece (e : Env) (m : Bytes) (a : Args) (N : Nat) := Piece e N (Allowed m a) CallOk

/-- RSP after ENTER: `R - 56`. -/
def SP (e : Env) : Val := nv ((e.cpu.regs.get .rsp).toNat - 56)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem rdi : e.cpu.regs.get .rdi = nv a.ctx := h.adm.argValues 0 (by simp [Leaf.args])
theorem rsi : e.cpu.regs.get .rsi = nv a.level := h.adm.argValues 1 (by simp [Leaf.args])
theorem rdx : e.cpu.regs.get .rdx = nv a.index := h.adm.argValues 2 (by simp [Leaf.args])
theorem rcx : e.cpu.regs.get .rcx = nv a.work := h.adm.argValues 3 (by simp [Leaf.args])
theorem r8 : e.cpu.regs.get .r8 = nv a.out := h.adm.argValues 4 (by simp [Leaf.args])

theorem room : N ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := by
  have := h.adm.stackFits; rw [h.bound] at this; exact this

theorem aligned : (e.cpu.regs.get .rsp).toNat % 16 = 8 := h.adm.aligned

theorem stack_iff (p : Address) :
    stack e p ↔ (e.cpu.regs.get .rsp).toNat + 8 - N ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat + 8 := by
  have r := h.room
  rw [stack_iff_gen e (by rw [h.bound]; exact r.1) r.2, h.bound]

theorem rsp_sub (k : Nat) (hk : k ≤ 160) :
    e.cpu.regs.get .rsp - BitVec.ofNat 64 k = nv ((e.cpu.regs.get .rsp).toNat - k) := by
  have := h.room
  have := h.big
  have := (e.cpu.regs.get .rsp).isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show (e.cpu.regs.get .rsp).toNat - k < 2 ^ 64 by omega)]
  omega

theorem readable_not_stack {p : Val} (hp : readable m a p) : ¬stack e p :=
  fun st => (h.adm.stackApart p st).2.1 hp

theorem writable_not_stack {p : Val} (hp : writable m a p) : ¬stack e p :=
  fun st => (h.adm.stackApart p st).2.2 hp

/-- The frame bytes `[R - 160, R + 8)` are stack bytes. -/
theorem stack_frame (p : Val) (lo : (e.cpu.regs.get .rsp).toNat - 160 ≤ p.toNat)
    (hi : p.toNat < (e.cpu.regs.get .rsp).toNat + 8) : stack e p := by
  have := h.room; have := h.big
  rw [h.stack_iff]; omega

theorem stack_not_code (p : Val) (lo : (e.cpu.regs.get .rsp).toNat - 160 ≤ p.toNat)
    (hi : p.toNat < (e.cpu.regs.get .rsp).toNat + 8) : ¬code e.link p :=
  (h.adm.stackApart p (h.stack_frame p lo hi)).1

theorem keep0_M1 : Keep0 e (M1 e) := by
  intro p hp
  have r := h.room
  have := h.big
  rw [h.stack_iff] at hp
  exact pushMem_outside _ _ _ (by omega) _ (by omega)

theorem keep0_text {M : Mem} (hk : Keep0 e M) : TextLoaded e.link M :=
  h.adm.loaded.text.frame (fun p hp => by
    have c : code e.link p := Or.inl hp
    exact hk p (fun st => (h.adm.stackApart p st).1 c))

theorem levelFits : a.level + 96 ≤ 2 ^ 64 := h.entry.2.2.2.1
theorem indexFits : a.index + 8 ≤ 2 ^ 64 := h.entry.2.2.2.2.2.1

theorem within_level (k : Nat) (hk : k < 96) : readable m a (nv (a.level + k)) := by
  have lf := h.levelFits
  right; left
  show a.level ≤ (nv (a.level + k)).toNat ∧ (nv (a.level + k)).toNat < a.level + levelSize
  rw [toNat_ofNat_lt (by omega)]; unfold levelSize; omega

theorem within_index (k : Nat) (hk : k < 8) : readable m a (nv (a.index + k)) := by
  have lf := h.indexFits
  right; right; left
  show a.index ≤ (nv (a.index + k)).toNat ∧ (nv (a.index + k)).toNat < a.index + 8
  rw [toNat_ofNat_lt (by omega)]; omega

/-- A level word read through a memory equal to the entry memory off the stack. -/
theorem level_u64 {M : Mem} (hk : Keep0 e M) (d : Nat) (hd : d + 8 ≤ 96) :
    M.readSize .q (nv a.level + nv d) = nv (u64At m (a.level + d)) := by
  have lf := h.levelFits
  rw [nv_add, toNat_ofNat_lt (by omega)]
  exact u64_read_local m M _ (fun j hj => by
    rw [show a.level + d + j = a.level + (d + j) by omega,
      hk _ (h.readable_not_stack (h.within_level (d + j) (by omega))), h.adm.memory])

/-- The index word. -/
theorem index_u64 {M : Mem} (hk : Keep0 e M) : M.readSize .q (nv a.index) = nv (idx m a) := by
  have lf := h.indexFits
  exact u64_read_local m M _ (fun j hj => by
    rw [hk _ (h.readable_not_stack (h.within_index j hj)), h.adm.memory])

theorem depth_le (x : Val) (k : Nat) (hk : k ≤ 64) (hx : x = e.cpu.regs.get .rsp - BitVec.ofNat 64 k) :
    (e.cpu.regs.get .rsp + 8 - x).toNat ≤ N := by
  have := h.room; have := h.big
  rw [hx, h.rsp_sub k (by omega), show e.cpu.regs.get .rsp + 8 - nv ((e.cpu.regs.get .rsp).toNat - k) =
    BitVec.ofNat 64 (k + 8) by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_add, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
        show (8 : Val).toNat = 8 from rfl]
      have := (e.cpu.regs.get .rsp).isLt
      omega, toNat_ofNat_lt (by omega)]
  omega

end Setup

end Ssz.X86_64.ssz_level_leaf
