import SszProofs.ARM64.ssz_verify_merkle_proof.EntryOf

/-!
Non-vacuity of the ARM64 `ssz_verify_merkle_proof` contract instance: one
concrete entry environment meets both the contract's entry conditions and
`Admissible`.

Placement: the asm-ssz text at 0x100000, `crypto_sha256` right after it,
`leaf`, `root`, `gindex` (= 2), `valid` at 0x200000, 0x200020, 0x200040,
0x200048, the `Branch` at 0x200100 (size 56, offset 24, count 1), SP =
0x300000 with 640 read-write stack bytes below it, X30 = 0x400000.
-/

namespace Ssz.ARM64.ssz_verify_merkle_proof.Example

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.VerifyMerkleProof

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def base : BitVec 64 := 0x100000#64
def shaAt : BitVec 64 := 0x102DD0#64

def inLib (p : BitVec 64) : Bool := decide ((p - base).toNat < 11728)
def inSha (p : BitVec 64) : Bool := decide ((p - shaAt).toNat < 896)
def inData (p : BitVec 64) : Bool := decide ((0x200000 : Nat) ≤ p.toNat ∧ p.toNat < 0x200160)
def inStack (p : BitVec 64) : Bool := decide ((0x300000 : Nat) - 640 ≤ p.toNat ∧ p.toNat < (0x300000 : Nat))

/-- `gindex` = 2 and the `Branch` header 56, 24, 1; every other data byte 0. -/
def dataByte (p : BitVec 64) : BitVec 8 :=
  if p.toNat = (0x200040 : Nat) then 2#8 else if p.toNat = (0x200100 : Nat) then 56#8
  else if p.toNat = (0x200108 : Nat) then 24#8 else if p.toNat = (0x200110 : Nat) then 1#8 else 0#8

def bytes (p : BitVec 64) : BitVec 8 :=
  if inLib p then ((program base shaAt).code[(p - base).toNat]?).getD 0
  else if inSha p then ((shaProgram shaAt).code[(p - shaAt).toNat]?).getD 0 else dataByte p

def perms (p : BitVec 64) : Option Perm :=
  if inLib p || inSha p then some Perm.rx else if inData p || inStack p then some Perm.rw else none

def mem : Arm64.Memory := Memory.ofFn bytes perms

def state : State :=
  (((((({ mem := mem, pc := base + BitVec.ofNat 64 4512, sp := BitVec.ofNat 64 (0x300000 : Nat) } : State).writeReg64
    (x 0) (BitVec.ofNat 64 (0x200000 : Nat))).writeReg64 (x 1) (BitVec.ofNat 64 (0x200100 : Nat))).writeReg64 (x 2)
    (BitVec.ofNat 64 (0x200040 : Nat))).writeReg64 (x 3) (BitVec.ofNat 64 (0x200020 : Nat))).writeReg64 (x 4)
    (BitVec.ofNat 64 (0x200048 : Nat))).writeReg64 (x 30) (BitVec.ofNat 64 (0x400000 : Nat))

def env : Env := ⟨state, base, shaAt, 640⟩

def contractMem : Crypto.Baseline.Memory := fun p => mem.read8 p

def args : Args := ⟨0x200000, 0x200100, 0x200040, 0x200020, 0x200048⟩

theorem read8_mem (p : BitVec 64) : mem.read8 p = bytes p := rfl

theorem perm_mem (p : BitVec 64) : mem.perm p = (perms p).map Perm.rwx := by
  simp only [mem, Memory.ofFn, Memory.perm]
  cases perms p <;> rfl

theorem lazy_mem (p : BitVec 64) : mem.isLazyFree p = false := by
  simp only [mem, Memory.ofFn, Memory.isLazyFree, perms]
  split_ifs <;> rfl

theorem rw_perm {p : BitVec 64} (h : perms p = some Perm.rw) :
    mem.canRead p 1 = true ∧ mem.canWrite p 1 = true := by
  simp [Memory.canRead, Memory.canWrite, Memory.allPerm, Memory.allNoLazyFree, perm_mem, lazy_mem, h,
    Perm.rw, Perm.rwx]

theorem lib_length : (program base shaAt).code.length = 11728 := by
  simp only [program, Program.ofWords, List.length_flatMap, Program.wordToBytesLE, List.length_cons,
    List.length_nil]
  have sum4 : ∀ l : List (BitVec 32), (l.map fun _ => 4).sum = 4 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons w l ih => simp only [List.map_cons, List.sum_cons, ih, List.length_cons]; omega
  rw [sum4, linkedWords_length, textWords_size]

theorem sha_length : (shaProgram shaAt).code.length = 896 := program_code_length shaAt

theorem perms_rw {p : BitVec 64}
    (h : ((0x200000 : Nat) ≤ p.toNat ∧ p.toNat < 0x200160) ∨ ((0x300000 : Nat) - 640 ≤ p.toNat ∧ p.toNat < (0x300000 : Nat))) :
    perms p = some Perm.rw := by
  have l : inLib p = false := by
    apply decide_eq_false_iff_not.mpr
    change ¬ (p - 0x100000#64).toNat < 11728
    bv_omega
  have s : inSha p = false := by
    apply decide_eq_false_iff_not.mpr
    change ¬ (p - 0x102DD0#64).toNat < 896
    bv_omega
  have d : (inData p || inStack p) = true := by
    simp only [inData, inStack, Bool.or_eq_true, decide_eq_true_eq]
    exact h
  simp only [perms, l, s, Bool.or_false, d, ite_true, Bool.false_eq_true, ite_false]

theorem linked : Linked base shaAt mem := by
  refine ⟨?_, ?_, ?_⟩
  · apply codeLoaded_iff.mpr
    rw [show (program base shaAt).base = base from rfl]
    refine ⟨by decide, by rw [lib_length]; decide, ?_⟩
    intro i hi
    rw [lib_length] at hi
    have off : (base + BitVec.ofNat 64 i - base).toNat = i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, toNat_ofNat_lt (by omega)]
    have l : inLib (base + BitVec.ofNat 64 i) = true := by
      simp only [inLib, off, decide_eq_true_eq]; exact hi
    refine ⟨?_, ?_, lazy_mem _⟩
    · rw [read8_mem, bytes, if_pos l, off]
      simp [List.getElem?_eq_getElem (by rw [lib_length]; exact hi)]
    · rw [perm_mem, perms, if_pos (by simp [l])]; rfl
  · apply codeLoaded_iff.mpr
    rw [show (shaProgram shaAt).base = shaAt from rfl]
    refine ⟨by decide, by rw [sha_length]; decide, ?_⟩
    intro i hi
    rw [sha_length] at hi
    have off : (shaAt + BitVec.ofNat 64 i - shaAt).toNat = i := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, toNat_ofNat_lt (by omega)]
    have nl : inLib (shaAt + BitVec.ofNat 64 i) = false := by
      apply decide_eq_false_iff_not.mpr
      change ¬ (0x102DD0#64 + BitVec.ofNat 64 i - 0x100000#64).toNat < 11728
      bv_omega
    have s : inSha (shaAt + BitVec.ofNat 64 i) = true := by
      simp only [inSha, off, decide_eq_true_eq]; exact hi
    refine ⟨?_, ?_, lazy_mem _⟩
    · rw [read8_mem, bytes, if_neg (by simp [nl]), if_pos s, off]
      simp [List.getElem?_eq_getElem (by rw [sha_length]; exact hi)]
    · rw [perm_mem, perms, if_pos (by simp [s])]; rfl
  · intro r hr
    simp only [relocations, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl <;> (unfold CallReach callImm; decide)

theorem size_value : Ssz.Layout.branchSize contractMem 0x200100 = 56 := by decide
theorem off_value : Ssz.Layout.branchOffset contractMem 0x200100 = 24 := by decide
theorem cnt_value : Ssz.Layout.branchCount contractMem 0x200100 = 1 := by decide

theorem entry_holds : entry contractMem args := by
  unfold entry Ssz.Layout.BranchHeader Ssz.Layout.RootBuffer Ssz.Layout.GindexBuffer Ssz.Layout.Fits
    Ssz.Layout.Apart
  simp only [args, size_value, off_value, cnt_value]
  decide

theorem admissible_holds : machine.admissible env contractMem args := by
  have spN : state.sp.toNat = (0x300000 : Nat) := by decide
  refine
    { linked := linked, placed := by decide, running := rfl, pc := rfl, memory := fun _ => rfl,
      argRegs := ?_, argFit := by decide, spAligned := by decide, stackBytes := rfl,
      stackRoom := by decide, stackApart := ?_, dataApart := ?_,
      stackPerm := ?_, readPerm := ?_, writePerm := ?_ }
  · intro i hi
    simp only [argList, args, List.length_cons, List.length_nil] at hi
    interval_cases i <;> rfl
  · intro p hp
    simp only [stack, env, spN] at hp
    simp only [spec, image, readable, writable, branchBytes, off_value, cnt_value, Ssz.Layout.Within, env, base,
      shaAt, args, textBytes] at hp ⊢
    bv_omega
  · intro p hp
    simp only [spec, image, readable, writable, branchBytes, off_value, cnt_value, Ssz.Layout.Within, env, base,
      shaAt, args, textBytes] at hp ⊢
    bv_omega
  · intro p hp
    simp only [stack, env, spN] at hp
    exact rw_perm (perms_rw (Or.inr hp))
  · intro p hp
    simp only [spec, readable, branchBytes, off_value, cnt_value, Ssz.Layout.Within, args] at hp
    exact (rw_perm (perms_rw (Or.inl (by omega)))).1
  · intro p hp
    simp only [spec, writable, Ssz.Layout.Within, args] at hp
    exact rw_perm (perms_rw (Or.inl (by omega)))

/-- Non-vacuity: an environment exists that meets the entry conditions and `Admissible`. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨env, contractMem, args, entry_holds, admissible_holds⟩

end Ssz.ARM64.ssz_verify_merkle_proof.Example
