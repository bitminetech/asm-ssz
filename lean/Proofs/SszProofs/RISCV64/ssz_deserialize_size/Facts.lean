import SszProofs.RISCV64.ssz_child_level.Facts
import SszProofs.RISCV64.ssz_deserialize_size.Listed
import SszProofs.RISCV64.ssz_decode_value.Spec
import SszReference.Contract.ssz_deserialize_size

/-! The machine view of `ssz_deserialize_size`: the argument list, the admissible entry, the
footprint check of one access, the registers the code writes before its call, the values
it reads, and the entry facts in natural-number form.

The code runs ENTER 64 (a 160-byte frame), finds the root node, compares the scratch size
with the node's `scratch`, fills the `Ctx` in the scratch, runs `DE_TOP` (the top slot at
`sp`, the cursor at `sp + 32`, the call of `ssz_decode_value` in measure mode, the checks
after it) and stores the size in `size`. -/

namespace Ssz.RISCV64.ssz_deserialize_size

open Crypto.RISCV64
open Ssz.Contract.DeserializeSize
open Ssz.Layout
open Ssz.RISCV64.Machine (Env)

abbrev Bytes := Crypto.Baseline.Memory

local notation "ofN" => BitVec.ofNat 64

/-- The contract's argument list. -/
def args (a : Args) : List Nat := [a.type, a.serialized, a.scratch, a.size]

/-- The RISC-V stack bound of the contract: its own frame (160) and 22 frames of
`ssz_decode_value` (192 each). -/
def bound : Nat := 4384

theorem bound_eq : bound = Ssz.Contract.L2.deserializeStack .riscv64 := rfl

abbrev Adm (e : Env) (m : Bytes) (a : Args) : Prop :=
  MachineL.Admissible Image.ssz_deserialize_size (args a) bound (readable m a) (writable m a) e m

/-- The footprint check of one access. -/
abbrev Q (e : Env) (m : Bytes) (a : Args) : Access → Prop :=
  Footprint.Ok bound e (readable m a) (writable m a)

/-- x0 and the registers that the code writes before its call. -/
def Tr (x : Reg) : Bool := [0, 2, 5, 6, 7, 9, 10, 11, 12, 13, 18, 19, 20, 21, 22, 28, 29, 30].contains x.toNat

/-! ## The values the code reads -/

/-- `nodes_offset` of the descriptor. -/
def nOff (m : Bytes) (a : Args) : Nat := u64At m (a.type + 8)
/-- `root`. -/
def rootI (m : Bytes) (a : Args) : Nat := u64At m (a.type + 40)
/-- `fields_offset`. -/
def fOff (m : Bytes) (a : Args) : Nat := u64At m (a.type + 24)
/-- The scratch size. -/
def scr (m : Bytes) (a : Args) : Nat := u64At m a.scratch
/-- The root node address. -/
def nd (m : Bytes) (a : Args) : Nat := a.type + nOff m a + 72 * rootI m a
/-- The root node's `scratch` and `ssz_size`. -/
def nScr (m : Bytes) (a : Args) : Nat := u64At m (nd m a + 64)
def nSsz (m : Bytes) (a : Args) : Nat := u64At m (nd m a + 24)
/-- The root node's `kind` and `mem_size`. -/
def nKind (m : Bytes) (a : Args) : Nat := u64At m (nd m a)
def nMem (m : Bytes) (a : Args) : Nat := u64At m (nd m a + 32)
/-- The `offset` and `count` of the serialized `ByteList`. -/
def bOff (m : Bytes) (a : Args) : Nat := u64At m (a.serialized + 8)
def bCnt (m : Bytes) (a : Args) : Nat := u64At m (a.serialized + 16)

/-- A u64 that the code may read: aligned, below 2^64, every byte readable. -/
structure ReadOk (m : Bytes) (a : Args) (x : Nat) : Prop where
  al : x % 8 = 0
  fit : x + 8 ≤ 2 ^ 64
  rd : ∀ i < 8, readable m a (ofN (x + i))

/-- A readable byte is not a stack byte. -/
theorem notStack {e : Env} {m : Bytes} {a : Args} (adm : Adm e m a) {p : Crypto.Baseline.Address}
    (h : readable m a p) : ¬Machine.stack bound e p := fun hs => (adm.stackApart p hs).2.1 h

/-- The side conditions of a load of a readable u64 after stores away from it. -/
theorem ldOk {e : Env} {m : Bytes} {a : Args} (adm : Adm e m a) {x : Nat}
    (h : ReadOk m a x) {W : List (Addr × Addr)} (hW : ssz_child_level.Away W (ofN x)) {ad : Addr}
    (hd : ad = ofN x) :
    ad.toNat % 8 = 0 ∧ e.cpu.mem.canRead ad 8 = true ∧
      (Ssz.RISCV64.Mem.writes e.cpu.mem W).read64 ad = ofN (u64At m x) ∧ Q e m a (.read ad .double) := by
  subst hd
  have fit := h.fit
  refine ⟨by rw [ssz_child_level.toNat_of (by omega)]; exact h.al, ?_, ?_, ?_⟩
  · apply Ssz.RISCV64.Mem.canRead_from
    intro i hi
    rw [← BitVec.ofNat_add]
    exact adm.readPerm _ (h.rd i hi)
  · rw [Ssz.RISCV64.Mem.writes_read64_outside _ _ _ hW]
    exact ssz_child_level.read64_u64 adm.memory x
  · apply Footprint.ok_read
    intro i hi _ _
    left; rw [← BitVec.ofNat_add]; exact h.rd i hi

/-- A readable byte lies below 2^32 (every mapped byte is in the RAM window). -/
theorem read_low {e : Env} {m : Bytes} {a : Args} (adm : Adm e m a) {p : Crypto.Baseline.Address}
    (h : readable m a p) : p.toNat < 0x100000000 := by
  have c := adm.readPerm p h
  have r : e.cpu.mem.allPerm (·.r) p 1 = true := by
    simp only [Arm64.Memory.canRead, Bool.and_eq_true] at c; exact c.1
  have := (Crypto.ARM64.Imported.allPerm_true_iff _ _ p 1).mp r 0 (by omega)
  have hs : (e.cpu.mem.perm p).isSome := by
    rw [BitVec.add_zero] at this
    cases hp : e.cpu.mem.perm p <;> simp_all
  exact (adm.placed.ram p hs).2

/-! ## The entry -/

/-- Entry facts in natural-number form. -/
structure Facts (e : Env) (m : Bytes) (a : Args) : Prop where
  sp : 0x80000000 + bound ≤ (e.cpu.reg 2).toNat ∧ (e.cpu.reg 2).toNat ≤ 0x100000000
  spA : (e.cpu.reg 2).toNat % 16 = 0
  r10 : e.cpu.reg 10 = ofN a.type
  r11 : e.cpu.reg 11 = ofN a.serialized
  r12 : e.cpu.reg 12 = ofN a.scratch
  r13 : e.cpu.reg 13 = ofN a.size
  tA : a.type % 8 = 0
  sA : a.scratch % 8 = 0
  sF : a.scratch + scratchSize m a.scratch ≤ 2 ^ 64
  s8 : 8 ≤ scratchSize m a.scratch
  zA : a.size % 8 = 0
  zF : a.size + 8 ≤ 2 ^ 64

theorem facts {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) : Facts e m a := by
  obtain ⟨hv, -, ⟨sA, s8, sF⟩, zA, zF, -⟩ := ent
  have r := adm.argRegs
  unfold Fits at *
  exact ⟨by have := adm.stackRAM; omega, adm.spAligned, r 0 (by simp [args]), r 1 (by simp [args]),
    r 2 (by simp [args]), r 3 (by simp [args]), hv.1, sA, sF, s8, zA, zF⟩

end Ssz.RISCV64.ssz_deserialize_size
