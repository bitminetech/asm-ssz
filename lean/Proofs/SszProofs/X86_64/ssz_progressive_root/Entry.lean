import SszProofs.X86_64.ssz_progressive_root.Code
import SszProofs.X86_64.ssz_hash_pair.Post
import SszProofs.X86_64.ssz_child_level.Head
import SszProofs.Reference.CallSiteProgressiveCalls
import SszProofs.Reference.MerkleWalkBounds

/-! What an admissible entry of `ssz_progressive_root` gives, at a stack bound `N ≥ 704` (its
128-byte frame and the 576 bytes of `ssz_hash_pair`): the argument registers, the stack
region `[R + 8 - N, R + 8)` (R the entry RSP), the frame `SP = R - 120` with its slots
`fs k = SP + k` (lo at 0, depth at 8, first depth at 0x10, the subtree root at 0x20). -/
namespace Ssz.X86_64.ssz_progressive_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ProgressiveRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

abbrev nv (x : Nat) : Val := BitVec.ofNat 64 x

def M1 (e : Env) : Mem := pushMem e.cpu.mem (e.cpu.regs.get .rsp) e.cpu
def Keep0 (e : Env) (M : Mem) : Prop := ∀ p, ¬stack e p → M.read p = e.cpu.mem.read p
def Saved (e : Env) (M : Mem) : Prop :=
  ∀ p : Val, (e.cpu.regs.get .rsp).toNat - 48 ≤ p.toNat → p.toNat < (e.cpu.regs.get .rsp).toNat + 8 →
    M.read p = (M1 e).read p

theorem nv_add (x : Nat) (d : Val) : nv x + d = nv (x + d.toNat) := ssz_value_level.ofNat_add_val x d

/-- An entry that meets the contract and the admissible assumptions, at stack bound `N`. -/
structure Setup (e : Env) (m : Bytes) (a : Args) (N : Nat) : Prop where
  entry : Ssz.Contract.ProgressiveRoot.entry m a
  adm : Admissible pr (Prog.args a) (readable m a) (writable m a) e m
  bound : e.bound = N
  big : 704 ≤ N

/-- The bytes an access of direction `w` may touch outside the stack and the code. -/
def Allowed (m : Bytes) (a : Args) (w : Bool) (p : Address) : Prop :=
  if w = true then writable m a p else readable m a p ∨ writable m a p

def CallOk (c : String) : Prop := c ∈ closure

abbrev SPiece (e : Env) (m : Bytes) (a : Args) (N : Nat) := Piece e N (Allowed m a) CallOk

/-- RSP after ENTER: `R - 120`. -/
def SP (e : Env) : Val := nv ((e.cpu.regs.get .rsp).toNat - 120)

/-- Frame slot `k`. -/
abbrev fs (e : Env) (k : Nat) : Val := nv ((e.cpu.regs.get .rsp).toNat - 120 + k)

/-- The range, the leaf count of the level, the first depth. -/
abbrev lo0 (m : Bytes) (a : Args) : Nat := Ssz.Contract.ProgressiveRoot.lo m a
abbrev d0 (m : Bytes) (a : Args) : Nat := Ssz.Contract.ProgressiveRoot.depth m a
abbrev cnt (m : Bytes) (a : Args) : Nat := (L m a).count

/-- The reference leaves. -/
abbrev leafF (m : Bytes) (a : Args) : Nat → ByteArray := leafRoot (D m a) m (valueFuel (D m a)) (L m a)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem rdi : e.cpu.regs.get .rdi = nv a.ctx := h.adm.argValues 0 (by simp [Prog.args])
theorem rsi : e.cpu.regs.get .rsi = nv a.level := h.adm.argValues 1 (by simp [Prog.args])
theorem rdx : e.cpu.regs.get .rdx = nv a.range := h.adm.argValues 2 (by simp [Prog.args])
theorem rcx : e.cpu.regs.get .rcx = nv a.work := h.adm.argValues 3 (by simp [Prog.args])
theorem r8 : e.cpu.regs.get .r8 = nv a.out := h.adm.argValues 4 (by simp [Prog.args])

theorem room : N ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := by
  have := h.adm.stackFits; rw [h.bound] at this; exact this

theorem aligned : (e.cpu.regs.get .rsp).toNat % 16 = 8 := h.adm.aligned

theorem stack_iff (p : Address) :
    stack e p ↔ (e.cpu.regs.get .rsp).toNat + 8 - N ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat + 8 := by
  have r := h.room
  rw [stack_iff_gen e (by rw [h.bound]; exact r.1) r.2, h.bound]

theorem rsp_sub (k : Nat) (hk : k ≤ 696) :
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

/-- The bytes `[R - 696, R + 8)` are stack bytes. -/
theorem stack_frame (p : Val) (lo : (e.cpu.regs.get .rsp).toNat - 696 ≤ p.toNat)
    (hi : p.toNat < (e.cpu.regs.get .rsp).toNat + 8) : stack e p := by
  have := h.room; have := h.big
  rw [h.stack_iff]; omega

theorem stack_not_code (p : Val) (lo : (e.cpu.regs.get .rsp).toNat - 696 ≤ p.toNat)
    (hi : p.toNat < (e.cpu.regs.get .rsp).toNat + 8) : ¬code e.link p :=
  (h.adm.stackApart p (h.stack_frame p lo hi)).1

theorem textApart_stack (A : Nat) (lo : (e.cpu.regs.get .rsp).toNat - 696 ≤ A)
    (hi : A + 8 ≤ (e.cpu.regs.get .rsp).toNat + 8) : TextApart e.link (nv A) := by
  have := h.room
  apply textApart_nat _ _ (by omega)
  intro p plo phi
  exact h.stack_not_code p (by omega) (by omega)

theorem textApart_writable (A : Nat) (fit : A + 8 ≤ 2 ^ 64) (hw : ∀ p : Val, A ≤ p.toNat → p.toNat < A + 8 → writable m a p) :
    TextApart e.link (nv A) := by
  apply textApart_nat _ _ fit
  intro p plo phi c
  exact h.adm.dataApart p (hw p plo phi) c

/-- A buffer of non-stack bytes is apart from a range inside the frame. -/
theorem apart_frame {x n y k : Nat} (n0 : 0 < n) (k0 : 0 < k) (fx : x + n ≤ 2 ^ 64) (hx : ∀ p : Val, Within x n p → ¬stack e p)
    (lo : (e.cpu.regs.get .rsp).toNat - 696 ≤ y) (hi : y + k ≤ (e.cpu.regs.get .rsp).toNat + 8) : Apart x n y k := by
  have := h.room
  unfold Apart
  by_contra c
  have q := hx (nv (max x y)) ⟨by rw [toNat_ofNat_lt (by omega)]; omega, by rw [toNat_ofNat_lt (by omega)]; omega⟩
  apply q
  apply h.stack_frame _ <;> rw [toNat_ofNat_lt (by omega)] <;> omega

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

theorem depth_le (x : Val) (k : Nat) (hk : k ≤ 128) (hx : x = e.cpu.regs.get .rsp - BitVec.ofNat 64 k) :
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

theorem depth_sp : (e.cpu.regs.get .rsp + 8 - SP e).toNat = 128 := by
  have := h.room; have := h.big
  unfold SP
  rw [BitVec.toNat_sub, BitVec.toNat_add, toNat_ofNat_lt (by omega), show (8 : Val).toNat = 8 from rfl]
  have := (e.cpu.regs.get .rsp).isLt
  omega

theorem dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ N := by rw [h.depth_sp]; have := h.big; omega

omit h in
/-- The frame slot at `SP + d`. -/
theorem sp_add (d : Val) : SP e + d = fs e d.toNat := by unfold SP fs; rw [nv_add]

/-- The bytes of a frame slot `fs k + j` (k + j < 128) are stack bytes. -/
theorem fs_stack (k j : Nat) (hk : k + j < 128) : stack e (fs e k + BitVec.ofNat 64 j) := by
  have := h.room; have := h.big
  unfold fs; rw [nv_add, toNat_ofNat_lt (by omega)]
  apply h.stack_frame <;> rw [toNat_ofNat_lt (by omega)] <;> omega

theorem fs_val (k : Nat) (hk : k ≤ 120) : (fs e k).toNat = (e.cpu.regs.get .rsp).toNat - 120 + k := by
  have := h.room; have := h.big
  unfold fs; rw [toNat_ofNat_lt (by omega)]

/-! ## Entry facts -/

theorem levelFits : a.level + 96 ≤ 2 ^ 64 := h.entry.2.2.2.1
theorem rangeFits : a.range + 16 ≤ 2 ^ 64 := h.entry.2.2.2.2.2.1
theorem outFits : a.out + 32 ≤ 2 ^ 64 := h.entry.2.2.2.2.2.2.2.2.2.1.2
theorem ctxFits : a.ctx + 64 ≤ 2 ^ 64 := h.entry.1.2.2.1
theorem workFits : a.work + workSize m a.work ≤ 2 ^ 64 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hW⟩ := h.entry
  omega

theorem within_level (k : Nat) (hk : k < 96) : readable m a (nv (a.level + k)) := by
  have lf := h.levelFits
  right; left
  show a.level ≤ (nv (a.level + k)).toNat ∧ (nv (a.level + k)).toNat < a.level + levelSize
  rw [toNat_ofNat_lt (by omega)]; unfold levelSize; omega

theorem within_range (k : Nat) (hk : k < 16) : readable m a (nv (a.range + k)) := by
  have lf := h.rangeFits
  right; right; left
  show a.range ≤ (nv (a.range + k)).toNat ∧ (nv (a.range + k)).toNat < a.range + 16
  rw [toNat_ofNat_lt (by omega)]; omega

theorem within_out (k : Nat) (hk : k < 32) : writable m a (nv (a.out + k)) := by
  have of := h.outFits
  left
  show a.out ≤ (nv (a.out + k)).toNat ∧ (nv (a.out + k)).toNat < a.out + 32
  rw [toNat_ofNat_lt (by omega)]; omega

end Setup

end Ssz.X86_64.ssz_progressive_root
