import SszProofs.X86_64.ssz_build_proof.Code
import SszProofs.X86_64.ssz_level_root.Entry
import SszProofs.X86_64.ssz_hash_tree_root.Aligned

/-! The x86-64 machine of `ssz_build_proof` and what an admissible entry gives.

The machine is the shared one (`Machine.machine`) with one more admissible fact:
`link.base % 8 = 0`. SETUP_CTX points `ctx.zero` at `link.base + 0x20f8` and the
`ssz_subtree_root` entry asks `ctxZero % 8 = 0`; the shared `Admissible` has no alignment of
`link.base`. The assembly puts `.p2align 3` before the zero table, so a linked text section
is 8 byte aligned.

The stack region is `[R + 8 - 4240, R + 8)` (R the entry RSP). After ENTER 128 RSP is
`SP = R - 184`. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

def args (a : Args) : List Nat := [a.type, a.value, a.gindex, a.scratch, a.branch]

/-- The x86-64 machine of `ssz_build_proof`: the shared machine and `link.base % 8 = 0`
(`Aligned.alignedMachine`, the machine of `ssz_hash_tree_root` too). -/
def machine : Ssz.Contract.Machine Args :=
  Aligned.alignedMachine bp args (spec.stackBound .x86_64) readable writable

/-- An entry that meets the contract and the admissible assumptions. -/
structure Setup (e : Env) (m : Bytes) (a : Args) : Prop where
  entry : Ssz.Contract.BuildProof.entry m a
  adm : Admissible bp (args a) (readable m a) (writable m a) e m
  bound : e.bound = 4240
  base8 : e.link.base.toNat % 8 = 0

/-- The bytes an access of direction `w` may touch outside the stack: writes the footprint,
reads the readable bytes, the footprint, and the code (the zero hash table). -/
def Allowed (e : Env) (m : Bytes) (a : Args) (w : Bool) (p : Address) : Prop :=
  if w = true then writable m a p else readable m a p ∨ writable m a p ∨ code e.link p

def CallOk (c : String) : Prop := c ∈ spec.callees

/-- A piece of a run of `ssz_build_proof`. -/
abbrev BPiece (e : Env) (m : Bytes) (a : Args) := Piece e 4240 (Allowed e m a) CallOk

/-- RSP after ENTER: `R - 184`. -/
def SP (e : Env) : Val := nv ((e.cpu.regs.get .rsp).toNat - 184)

/-- The root `TypeNode` address. -/
abbrev rootAddr (m : Bytes) (a : Args) : Nat :=
  (descriptorAt m a.type).nodeAddr (descriptorAt m a.type).root

theorem within_nv {x n k : Nat} (hx : x + n ≤ 2 ^ 64) (hk : k < n) : Within x n (nv (x + k)) := by
  unfold Within; rw [toNat_ofNat_lt (by omega)]; omega

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem rdi : e.cpu.regs.get .rdi = nv a.type := h.adm.argValues 0 (by simp [args])
theorem rsi : e.cpu.regs.get .rsi = nv a.value := h.adm.argValues 1 (by simp [args])
theorem rdx : e.cpu.regs.get .rdx = nv a.gindex := h.adm.argValues 2 (by simp [args])
theorem rcx : e.cpu.regs.get .rcx = nv a.scratch := h.adm.argValues 3 (by simp [args])
theorem r8 : e.cpu.regs.get .r8 = nv a.branch := h.adm.argValues 4 (by simp [args])

theorem argFit : a.type < 2 ^ 64 ∧ a.value < 2 ^ 64 ∧ a.gindex < 2 ^ 64 ∧ a.scratch < 2 ^ 64 ∧ a.branch < 2 ^ 64 :=
  ⟨h.adm.argFit _ (by simp [args]), h.adm.argFit _ (by simp [args]), h.adm.argFit _ (by simp [args]),
    h.adm.argFit _ (by simp [args]), h.adm.argFit _ (by simp [args])⟩

theorem room : 4240 ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := by
  have := h.adm.stackFits; rw [h.bound] at this; exact this

theorem aligned : (e.cpu.regs.get .rsp).toNat % 16 = 8 := h.adm.aligned

theorem stack_iff (p : Address) :
    stack e p ↔ (e.cpu.regs.get .rsp).toNat + 8 - 4240 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat + 8 := by
  have r := h.room
  rw [stack_iff_gen e (by rw [h.bound]; exact r.1) r.2, h.bound]

theorem rsp_sub (k : Nat) (hk : k ≤ 4232) :
    e.cpu.regs.get .rsp - BitVec.ofNat 64 k = nv ((e.cpu.regs.get .rsp).toNat - k) := by
  have := h.room
  have := (e.cpu.regs.get .rsp).isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show (e.cpu.regs.get .rsp).toNat - k < 2 ^ 64 by omega)]
  omega

theorem readable_not_stack {p : Val} (hp : readable m a p) : ¬stack e p :=
  fun st => (h.adm.stackApart p st).2.1 hp

theorem writable_not_stack {p : Val} (hp : writable m a p) : ¬stack e p :=
  fun st => (h.adm.stackApart p st).2.2 hp

theorem code_not_stack {p : Val} (hp : code e.link p) : ¬stack e p :=
  fun st => (h.adm.stackApart p st).1 hp

theorem stack_frame (p : Val) (lo : (e.cpu.regs.get .rsp).toNat - 4232 ≤ p.toNat)
    (hi : p.toNat < (e.cpu.regs.get .rsp).toNat + 8) : stack e p := by
  have := h.room
  rw [h.stack_iff]; omega

theorem stack_not_code (p : Val) (lo : (e.cpu.regs.get .rsp).toNat - 4232 ≤ p.toNat)
    (hi : p.toNat < (e.cpu.regs.get .rsp).toNat + 8) : ¬code e.link p :=
  (h.adm.stackApart p (h.stack_frame p lo hi)).1

theorem textApart_stack (A : Nat) (lo : (e.cpu.regs.get .rsp).toNat - 4232 ≤ A)
    (hi : A + 8 ≤ (e.cpu.regs.get .rsp).toNat + 8) : TextApart e.link (nv A) := by
  have := h.room
  apply textApart_nat _ _ (by omega)
  intro p plo phi
  exact h.stack_not_code p (by omega) (by omega)

theorem textApart_writable (A : Nat) (hA : A + 8 ≤ 2 ^ 64) (hw : ∀ k < 8, writable m a (nv (A + k))) :
    TextApart e.link (nv A) := by
  apply textApart_nat _ _ hA
  intro p plo phi
  have := hw (p.toNat - A) (by omega)
  rw [show A + (p.toNat - A) = p.toNat by omega, show nv p.toNat = p by simp] at this
  exact h.adm.dataApart p this

theorem keep0_M1 : Keep0 e (M1 e) := by
  intro p hp
  have r := h.room
  rw [h.stack_iff] at hp
  exact pushMem_outside _ _ _ (by omega) _ (by omega)

theorem keep0_text {M : Mem} (hk : Keep0 e M) : TextLoaded e.link M :=
  h.adm.loaded.text.frame (fun p hp => by
    have c : code e.link p := Or.inl hp
    exact hk p (fun st => (h.adm.stackApart p st).1 c))

/-- An 8-byte store inside the frame keeps `Keep0`. -/
theorem keep0_store {M : Mem} (hk : Keep0 e M) (A : Nat) (lo : (e.cpu.regs.get .rsp).toNat - 4232 ≤ A)
    (hi : A + 8 ≤ (e.cpu.regs.get .rsp).toNat + 8) (v : Val) : Keep0 e (M.writeSize .q (nv A) v) := by
  intro p hp
  have r := h.room
  have hp' := hp
  rw [h.stack_iff] at hp'
  rw [store_nat_outside _ _ (by omega) _ _ (by omega)]
  exact hk p hp

/-- A word of non-stack bytes read through a memory equal to the entry memory off the stack. -/
theorem u64_off {M : Mem} (hk : Keep0 e M) (x : Nat) (hx : ∀ j < 8, ¬stack e (nv (x + j))) :
    M.readSize .q (nv x) = nv (u64At m x) :=
  u64_read_local m M _ (fun j hj => by rw [hk _ (hx j hj), h.adm.memory])

theorem desc_valid : DescriptorValid m a.type := h.entry.1.1

theorem scratch_fits : a.scratch + scratchSize m a.scratch < 2 ^ 64 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, f, _⟩ := h.entry
  exact f

theorem type_end : a.type + (descriptorAt m a.type).size < 2 ^ 64 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, f⟩ := h.entry
  exact f

theorem depth_le (x : Val) (k : Nat) (hk : k ≤ 192) (hx : x = e.cpu.regs.get .rsp - BitVec.ofNat 64 k) :
    (e.cpu.regs.get .rsp + 8 - x).toNat ≤ 4240 := by
  have := h.room
  rw [hx, h.rsp_sub k (by omega), show e.cpu.regs.get .rsp + 8 - nv ((e.cpu.regs.get .rsp).toNat - k) =
    BitVec.ofNat 64 (k + 8) by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_add, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
        show (8 : Val).toNat = 8 from rfl]
      have := (e.cpu.regs.get .rsp).isLt
      omega, toNat_ofNat_lt (by omega)]
  omega

theorem depth_sp : (e.cpu.regs.get .rsp + 8 - SP e).toNat = 192 := by
  have := h.room
  unfold SP
  rw [BitVec.toNat_sub, BitVec.toNat_add, toNat_ofNat_lt (by omega), show (8 : Val).toNat = 8 from rfl]
  have := (e.cpu.regs.get .rsp).isLt
  omega

theorem sp_toNat : (SP e).toNat = (e.cpu.regs.get .rsp).toNat - 184 := by
  have := h.room; unfold SP; rw [toNat_ofNat_lt (by omega)]

/-- A stack slot `SP + k`. -/
theorem sp_add (k : Nat) (hk : k ≤ 184) : SP e + BitVec.ofNat 64 k = nv ((e.cpu.regs.get .rsp).toNat - 184 + k) := by
  have := h.room; unfold SP; rw [nv_add, toNat_ofNat_lt (by omega)]

end Setup

end Ssz.X86_64.ssz_build_proof
