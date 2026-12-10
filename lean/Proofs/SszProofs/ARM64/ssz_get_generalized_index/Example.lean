import SszProofs.ARM64.ssz_get_generalized_index.Call

/-!
Non-vacuity of the ARM64 `ssz_get_generalized_index` contract instance: one
concrete entry environment meets both the contract's entry conditions and
`Admissible`.

Placement: the asm-ssz text at 0x100000, `crypto_sha256` right after it, a
descriptor of one `Boolean` node at 0x200000 (120 bytes), an empty `Path` at
0x200100, `gindex` at 0x200200, SP = 0x300000 with no stack bytes granted
(the stack bound is 0), X30 = 0x400000.
-/

namespace Ssz.ARM64.ssz_get_generalized_index.Example

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.GetGeneralizedIndex

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def base : BitVec 64 := 0x100000#64
def shaAt : BitVec 64 := 0x102DD0#64

def inLib (p : BitVec 64) : Bool := decide ((p - base).toNat < 11728)
def inSha (p : BitVec 64) : Bool := decide ((p - shaAt).toNat < 896)
def inData (p : BitVec 64) : Bool := decide ((0x200000 : Nat) ≤ p.toNat ∧ p.toNat < 0x200208)
def inStack (p : BitVec 64) : Bool := false

/-- A descriptor of one `Boolean` node at 0x200000 and an empty `Path` at 0x200100. -/
def dataByte (p : BitVec 64) : BitVec 8 :=
  if p.toNat = (0x200000 : Nat) then 120#8 else if p.toNat = (0x200008 : Nat) then 48#8
  else if p.toNat = (0x200010 : Nat) then 1#8 else if p.toNat = (0x200018 : Nat) then 120#8
  else if p.toNat = (0x200030 : Nat) then 2#8 else if p.toNat = (0x200048 : Nat) then 1#8
  else if p.toNat = (0x200050 : Nat) then 1#8 else if p.toNat = (0x200058 : Nat) then 1#8
  else if p.toNat = (0x200060 : Nat) then 1#8 else if p.toNat = (0x200068 : Nat) then 1#8
  else if p.toNat = (0x200070 : Nat) then 0x48#8 else if p.toNat = (0x200071 : Nat) then 1#8
  else if p.toNat = (0x200100 : Nat) then 24#8 else if p.toNat = (0x200108 : Nat) then 24#8 else 0#8

def bytes (p : BitVec 64) : BitVec 8 :=
  if inLib p then ((program base shaAt).code[(p - base).toNat]?).getD 0
  else if inSha p then ((shaProgram shaAt).code[(p - shaAt).toNat]?).getD 0 else dataByte p

def perms (p : BitVec 64) : Option Perm :=
  if inLib p || inSha p then some Perm.rx else if inData p || inStack p then some Perm.rw else none

def mem : Arm64.Memory := Memory.ofFn bytes perms

def state : State :=
  (((({ mem := mem, pc := base + BitVec.ofNat 64 2544, sp := BitVec.ofNat 64 (0x300000 : Nat) } : State).writeReg64
    (x 0) (BitVec.ofNat 64 (0x200000 : Nat))).writeReg64 (x 1) (BitVec.ofNat 64 (0x200100 : Nat))).writeReg64 (x 2)
    (BitVec.ofNat 64 (0x200200 : Nat))).writeReg64 (x 30) (BitVec.ofNat 64 (0x400000 : Nat))

def env : Env := ⟨state, base, shaAt, 0⟩

def contractMem : Crypto.Baseline.Memory := fun p => mem.read8 p

def args : Args := ⟨0x200000, 0x200100, 0x200200⟩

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

/-- A data or stack byte is mapped read-write. -/
theorem perms_rw {p : BitVec 64} (h : (0x200000 : Nat) ≤ p.toNat ∧ p.toNat < 0x200208) :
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
    simp only [inData, inStack, Bool.or_false, decide_eq_true_eq]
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

theorem nodes_one : (Ssz.Layout.descriptorAt contractMem 0x200000).nodesCount = 1 := by decide

theorem node_zero : (Ssz.Layout.descriptorAt contractMem 0x200000).node? 0 = some ⟨2, 0, 0, 1, 1, 1, 1, 1, 328⟩ := by
  decide

theorem node_only (i : Nat) (n : Ssz.Layout.TypeNode)
    (hn : (Ssz.Layout.descriptorAt contractMem 0x200000).node? i = some n) : n = ⟨2, 0, 0, 1, 1, 1, 1, 1, 328⟩ := by
  have hi : i < 1 := by
    unfold Ssz.Layout.Descriptor.node? at hn
    split at hn
    · rename_i h; rw [nodes_one] at h; exact h
    · cases hn
  have : i = 0 := by omega
  subst this
  rw [node_zero] at hn; cases hn; rfl

theorem info_zero : Ssz.Layout.Builder.info (Ssz.Layout.descriptorAt contractMem 0x200000)
    (Ssz.Layout.descriptorAt contractMem 0x200000).fuel 0 = some ⟨1, 1, 1, 1, 1, 72, 1, []⟩ := by
  decide +kernel

theorem entry_holds : entry contractMem args := by
  unfold entry
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  rotate_left
  · unfold Ssz.Layout.PathHeader Ssz.Layout.Fits; decide
  · unfold Ssz.Layout.GindexBuffer Ssz.Layout.Fits; decide
  · unfold Ssz.Layout.Apart; decide
  · unfold Ssz.Layout.Apart; decide
  unfold Ssz.Layout.DescriptorValid
  refine ⟨by decide, by unfold Ssz.Layout.Fits; decide, by decide, by decide, by decide, by decide, by decide,
    by decide, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [show args.type = 0x200000 from rfl, nodes_one] at hi
    have : i = 0 := by omega
    subst this
    exact ⟨⟨2, 0, 0, 1, 1, 1, 1, 1, 328⟩, ⟨1, 1, 1, 1, 1, 72, 1, []⟩, node_zero, info_zero, rfl, rfl, rfl, rfl, rfl,
      rfl, fun h => by revert h; decide, fun h => by revert h; decide,
      fun h => absurd h (by decide), fun _ => by decide, fun hk => absurd hk (by decide)⟩
  · exact ⟨⟨1, 1, 1, 1, 1, 72, 1, []⟩, info_zero, by decide⟩
  · exact ⟨.bool, by rfl, rfl⟩
  · refine ⟨?_, ?_⟩
    · intro i _ n hn hk
      have e := node_only i n hn; subst e; revert hk; decide
    · intro i n hn hk
      have e := node_only i n hn; subst e; revert hk; decide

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
    simp only [stack, env] at hp
    omega
  · intro p hp
    have hs : Ssz.Layout.pathOffset contractMem 0x200100 = 24 := by decide
    have hc : Ssz.Layout.pathCount contractMem 0x200100 = 0 := by decide
    have hd : (Ssz.Layout.descriptorAt contractMem 0x200000).size = 120 := by decide
    simp only [spec, image, readable, writable, Ssz.Layout.descriptorBytes, hd, hs, hc, Ssz.Layout.Within, env,
      base, shaAt, args, textBytes] at hp ⊢
    bv_omega
  · intro p hp
    simp only [stack, env] at hp
    omega
  · intro p hp
    have hs : Ssz.Layout.pathOffset contractMem 0x200100 = 24 := by decide
    have hc : Ssz.Layout.pathCount contractMem 0x200100 = 0 := by decide
    have hd : (Ssz.Layout.descriptorAt contractMem 0x200000).size = 120 := by decide
    simp only [spec, readable, Ssz.Layout.descriptorBytes, hd, hs, hc, Ssz.Layout.Within, args] at hp
    exact (rw_perm (perms_rw (by omega))).1
  · intro p hp
    simp only [spec, writable, Ssz.Layout.Within, args] at hp
    exact rw_perm (perms_rw (by omega))

/-- Non-vacuity: an environment exists that meets the entry conditions and `Admissible`. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨env, contractMem, args, entry_holds, admissible_holds⟩

end Ssz.ARM64.ssz_get_generalized_index.Example
