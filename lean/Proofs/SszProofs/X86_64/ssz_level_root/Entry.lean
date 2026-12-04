import SszProofs.X86_64.ssz_level_root.Blocks
import SszProofs.X86_64.ssz_hash_pair.Post
import SszProofs.X86_64.ssz_child_level.Head

/-! What an admissible entry of `ssz_level_root` gives, at a stack bound `N ≥ 688`
(its 112-byte frame and the 576 bytes of `ssz_hash_pair`): the argument registers, the
stack region `[R + 8 - N, R + 8)` (R the entry RSP), the memory ENTER leaves, and the
predicates the run keeps (`Keep0`: entry memory off the stack; `Saved`: the saved
registers and the return slot). The frame pointer after ENTER is `SP = R - 104`: the
`Range` at `SP`, the mix-in bytes at `SP + 16`. -/
namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelRoot Ssz.Contract.L0 MerkleRec
open Crypto.ARM64.Imported (DataAccess)

abbrev nv (x : Nat) : Val := BitVec.ofNat 64 x

/-- An entry that meets the contract and the admissible assumptions, at stack bound `N`. -/
structure Setup (e : Env) (m : Bytes) (a : Args) (N : Nat) : Prop where
  entry : Ssz.Contract.LevelRoot.entry m a
  adm : Admissible lr (Root.args a) (readable m a) (writable m a) e m
  bound : e.bound = N
  big : 688 ≤ N

/-- The bytes an access of direction `w` may touch outside the stack and the code. -/
def Allowed (m : Bytes) (a : Args) (w : Bool) (p : Address) : Prop :=
  if w = true then writable m a p else readable m a p ∨ writable m a p

/-- The names a piece may call (callees of callees included, see `MerkleRec.closure`). -/
def CallOk (c : String) : Prop := c ∈ closure

/-- A piece of a run of `ssz_level_root` at bound `N`. -/
abbrev RPiece (e : Env) (m : Bytes) (a : Args) (N : Nat) := Piece e N (Allowed m a) CallOk

def M1 (e : Env) : Mem := pushMem e.cpu.mem (e.cpu.regs.get .rsp) e.cpu

/-- The frame pointer after ENTER: `R - 104`. -/
def SP (e : Env) : Val := nv ((e.cpu.regs.get .rsp).toNat - 104)

def Keep0 (e : Env) (M : Mem) : Prop := ∀ p, ¬stack e p → M.read p = e.cpu.mem.read p
def Saved (e : Env) (M : Mem) : Prop :=
  ∀ p : Val, (e.cpu.regs.get .rsp).toNat - 48 ≤ p.toNat → p.toNat < (e.cpu.regs.get .rsp).toNat + 8 →
    M.read p = (M1 e).read p

theorem nv_add (x : Nat) (d : Val) : nv x + d = nv (x + d.toNat) := ssz_value_level.ofNat_add_val x d

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem rdi : e.cpu.regs.get .rdi = nv a.ctx := h.adm.argValues 0 (by simp [Root.args])
theorem rsi : e.cpu.regs.get .rsi = nv a.level := h.adm.argValues 1 (by simp [Root.args])
theorem rdx : e.cpu.regs.get .rdx = nv a.work := h.adm.argValues 2 (by simp [Root.args])
theorem rcx : e.cpu.regs.get .rcx = nv a.out := h.adm.argValues 3 (by simp [Root.args])

theorem room : N ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := by
  have := h.adm.stackFits; rw [h.bound] at this; exact this

theorem aligned : (e.cpu.regs.get .rsp).toNat % 16 = 8 := h.adm.aligned

theorem stack_iff (p : Address) :
    stack e p ↔ (e.cpu.regs.get .rsp).toNat + 8 - N ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat + 8 := by
  have r := h.room
  rw [stack_iff_gen e (by rw [h.bound]; exact r.1) r.2, h.bound]

theorem rsp_sub (k : Nat) (hk : k ≤ 680) :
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

/-- The frame bytes `[R - 680, R + 8)` are stack bytes. -/
theorem stack_frame (p : Val) (lo : (e.cpu.regs.get .rsp).toNat - 680 ≤ p.toNat)
    (hi : p.toNat < (e.cpu.regs.get .rsp).toNat + 8) : stack e p := by
  have := h.room; have := h.big
  rw [h.stack_iff]; omega

theorem stack_not_code (p : Val) (lo : (e.cpu.regs.get .rsp).toNat - 680 ≤ p.toNat)
    (hi : p.toNat < (e.cpu.regs.get .rsp).toNat + 8) : ¬code e.link p :=
  (h.adm.stackApart p (h.stack_frame p lo hi)).1

/-- An 8-byte store inside the frame is apart from the code. -/
theorem textApart_stack (A : Nat) (lo : (e.cpu.regs.get .rsp).toNat - 680 ≤ A)
    (hi : A + 8 ≤ (e.cpu.regs.get .rsp).toNat + 8) : TextApart e.link (nv A) := by
  have := h.room
  apply textApart_nat _ _ (by omega)
  intro p plo phi
  exact h.stack_not_code p (by omega) (by omega)

/-- A buffer of non-stack bytes is apart from a range inside the frame. -/
theorem apart_frame {x n y k : Nat} (n0 : 0 < n) (k0 : 0 < k) (fx : x + n ≤ 2 ^ 64) (hx : ∀ p : Val, Within x n p → ¬stack e p)
    (lo : (e.cpu.regs.get .rsp).toNat - 680 ≤ y) (hi : y + k ≤ (e.cpu.regs.get .rsp).toNat + 8) : Apart x n y k := by
  have := h.room
  unfold Apart
  by_contra c
  have q := hx (nv (max x y)) ⟨by rw [toNat_ofNat_lt (by omega)]; omega, by rw [toNat_ofNat_lt (by omega)]; omega⟩
  apply q
  apply h.stack_frame _ <;> rw [toNat_ofNat_lt (by omega)] <;> omega

/-! ## Memory -/

theorem keep0_M1 : Keep0 e (M1 e) := by
  intro p hp
  have r := h.room
  have := h.big
  rw [h.stack_iff] at hp
  exact pushMem_outside _ _ _ (by omega) _ (by omega)

omit h in
theorem saved_M1 : Saved e (M1 e) := fun _ _ _ => rfl

/-- An 8-byte store inside the frame keeps `Keep0`. -/
theorem keep0_store {M : Mem} (hk : Keep0 e M) (A : Nat) (lo : (e.cpu.regs.get .rsp).toNat - 680 ≤ A)
    (hi : A + 8 ≤ (e.cpu.regs.get .rsp).toNat + 8) (v : Val) : Keep0 e (M.writeSize .q (nv A) v) := by
  intro p hp
  have r := h.room
  have := h.big
  have hp' := hp
  rw [h.stack_iff] at hp'
  rw [store_nat_outside _ _ (by omega) _ _ (by omega)]
  exact hk p hp

omit h in
theorem saved_store {M : Mem} (hs : Saved e M) (A : Nat) (hi : A + 8 ≤ (e.cpu.regs.get .rsp).toNat - 48 ∨
    (e.cpu.regs.get .rsp).toNat + 8 ≤ A) (fit : A + 8 ≤ 2 ^ 64) (v : Val) : Saved e (M.writeSize .q (nv A) v) := by
  intro p lo hi'
  rw [store_nat_outside _ _ fit _ _ (by omega)]
  exact hs p lo hi'

theorem keep0_text {M : Mem} (hk : Keep0 e M) : TextLoaded e.link M :=
  h.adm.loaded.text.frame (fun p hp => by
    have c : code e.link p := Or.inl hp
    exact hk p (fun st => (h.adm.stackApart p st).1 c))

theorem levelFits : a.level + 96 ≤ 2 ^ 64 := h.entry.2.2.2.1

theorem within_level (k : Nat) (hk : k < 96) : readable m a (nv (a.level + k)) := by
  have lf := h.levelFits
  right; left
  show a.level ≤ (nv (a.level + k)).toNat ∧ (nv (a.level + k)).toNat < a.level + levelSize
  rw [toNat_ofNat_lt (by omega)]; unfold levelSize; omega

/-- A level word read through a memory equal to the entry memory off the stack. -/
theorem level_u64 {M : Mem} (hk : Keep0 e M) (d : Nat) (hd : d + 8 ≤ 96) :
    M.readSize .q (nv a.level + nv d) = nv (u64At m (a.level + d)) := by
  have lf := h.levelFits
  rw [nv_add, toNat_ofNat_lt (by omega)]
  exact u64_read_local m M _ (fun j hj => by
    rw [show a.level + d + j = a.level + (d + j) by omega,
      hk _ (h.readable_not_stack (h.within_level (d + j) (by omega))), h.adm.memory])

theorem depth_le (x : Val) (k : Nat) (hk : k ≤ 112) (hx : x = e.cpu.regs.get .rsp - BitVec.ofNat 64 k) :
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

end Ssz.X86_64.ssz_level_root
