import SszProofs.ARM64.ssz_child_level.Example
import SszProofs.ARM64.MerkleRecDefs

/-!
The concrete memory and entry environments of the ARM64 witness of `ssz_progressive_root`.

Placement as in `MerkleWitness`, with a progressive `BitList` instead of a container: the descriptor
(one node, kind BitList, `chunks` = `chunksSpine`, 120 bytes) at 0x200000, the `Ctx` at 0x200200, the
`sha` header at 0x200300, the value at 0x200400 (a `PartRef` (offset 16, count 1) and the part byte 1 at
0x200410), `level` at 0x200500 as `ssz_value_level` writes it (packed, one leaf, depth 64, mixin
length), the range (0, 0) at 0x200600, the work area at 0x200800 with size word 2120, `out` at 0x201100,
the 65 zero roots at 0x210000. SP = 0x300000, X30 = 0x400000.
-/

namespace Ssz.ARM64.ProgWitness

open Arm64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.L0 Ssz.Layout Ssz.Reference
open Ssz.ARM64.ssz_child_level.Example (base shaAt inLib inSha lib_length sha_length n0 n1)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def desc : Nat := 0x200000
def ctx : Nat := 0x200200
def level : Nat := 0x200500
def index : Nat := 0x200580
def range : Nat := 0x200600
def work : Nat := 0x200800
def out : Nat := 0x201100
def zero : Nat := 0x210000

def inData (p : BitVec 64) : Bool := decide ((0x200000 : Nat) ≤ p.toNat ∧ p.toNat < 0x210820)
def inStack (p : BitVec 64) : Bool := decide ((0x2F0000 : Nat) ≤ p.toNat ∧ p.toNat < 0x300000)

/-- `n` bytes 0xff from `a`. -/
def ones (a n : Nat) : List (Nat × BitVec 8) := (List.range n).map fun i => (a + i, 0xff)

/-- The nonzero data bytes: the descriptor, the `Ctx`, the `sha` header, the value, `level`, the work
size word 2120. -/
def dataList : List (Nat × BitVec 8) :=
  [(0x200000, 0x78), (0x200008, 48), (0x200010, 1), (0x200018, 0x78), (0x200030, 6),
    (0x200038, 0xf8)] ++ ones 0x200039 7 ++
  [(0x200050, 16), (0x200058, 8), (0x200060, 24)] ++ ones 0x200068 8 ++ [(0x200070, 0x48), (0x200071, 0x09),
    (0x200200, 0x30), (0x200202, 0x20), (0x200208, 0x78), (0x20020a, 0x20), (0x200221, 0x03), (0x200222, 0x20),
    (0x20022a, 0x21),
    (0x200300, 88), (0x200308, 24), (0x200310, 64),
    (0x200400, 16), (0x200408, 1), (0x200410, 1),
    (0x200500, 0), (0x200508, 1), (0x200510, 0x10), (0x200511, 0x04), (0x200512, 0x20), (0x200518, 1),
    (0x200528, 64), (0x200530, 1), (0x200538, 1),
    (0x200800, 0x48), (0x200801, 0x08)]

def dataByte (p : BitVec 64) : BitVec 8 := (dataList.lookup p.toNat).getD 0

def dataT : Crypto.Baseline.Memory := Ssz.Proofs.Reference.ZeroTable.withTable dataByte zero

def bytes (p : BitVec 64) : BitVec 8 :=
  if inLib p then ((program base shaAt).code[(p - base).toNat]?).getD 0
  else if inSha p then ((shaProgram shaAt).code[(p - shaAt).toNat]?).getD 0 else dataT p

def perms (p : BitVec 64) : Option Perm :=
  if inLib p || inSha p then some Perm.rx else if inData p || inStack p then some Perm.rw else none

def mem : Arm64.Memory := Memory.ofFn bytes perms

/-- The contract memory: the data bytes in [0x200000, 0x201200), the machine memory elsewhere. -/
def m : Crypto.Baseline.Memory := fun p =>
  if (0x200000 : Nat) ≤ p.toNat ∧ p.toNat < 0x201200 then dataByte p else mem.read8 p

def stOf (off r0 r1 r2 r3 r4 : Nat) : State :=
  (((((({ mem := mem, pc := base + BitVec.ofNat 64 off, sp := BitVec.ofNat 64 (0x300000 : Nat) } : State).writeReg64
    (x 0) (BitVec.ofNat 64 r0)).writeReg64 (x 1) (BitVec.ofNat 64 r1)).writeReg64 (x 2)
    (BitVec.ofNat 64 r2)).writeReg64 (x 3) (BitVec.ofNat 64 r3)).writeReg64 (x 4) (BitVec.ofNat 64 r4)).writeReg64
    (x 30) (BitVec.ofNat 64 (0x400000 : Nat))

def envOf (off r0 r1 r2 r3 r4 bound : Nat) : Env := ⟨stOf off r0 r1 r2 r3 r4, base, shaAt, bound⟩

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

theorem not_lib {p : BitVec 64} (h : (0x200000 : Nat) ≤ p.toNat) : inLib p = false := by
  apply decide_eq_false_iff_not.mpr
  change ¬ (p - 0x100000#64).toNat < 11728
  bv_omega

theorem not_sha {p : BitVec 64} (h : (0x200000 : Nat) ≤ p.toNat) : inSha p = false := by
  apply decide_eq_false_iff_not.mpr
  change ¬ (p - 0x102DD0#64).toNat < 896
  bv_omega

theorem perms_rw {p : BitVec 64} (h : (0x200000 : Nat) ≤ p.toNat ∧ p.toNat < 0x210820) :
    perms p = some Perm.rw := by
  have d : inData p = true := by
    simp only [inData, decide_eq_true_eq]
    exact h
  simp only [perms, not_lib h.1, not_sha h.1, Bool.or_false, d, Bool.true_or, ite_true, Bool.false_eq_true,
    ite_false]

theorem perms_stack {p : BitVec 64} (h : (0x2F0000 : Nat) ≤ p.toNat ∧ p.toNat < 0x300000) :
    perms p = some Perm.rw := by
  have d : inStack p = true := by
    simp only [inStack, decide_eq_true_eq]
    exact h
  simp only [perms, not_lib (by omega : (0x200000 : Nat) ≤ p.toNat), not_sha (by omega : (0x200000 : Nat) ≤ p.toNat),
    Bool.or_false, d, Bool.or_true, ite_true, Bool.false_eq_true, ite_false]

theorem read8_data {p : BitVec 64} (h : (0x200000 : Nat) ≤ p.toNat) : mem.read8 p = dataT p := by
  rw [read8_mem, bytes, if_neg (by rw [not_lib h]; decide), if_neg (by rw [not_sha h]; decide)]

theorem mem_m (p : BitVec 64) : mem.read8 p = m p := by
  unfold m
  split_ifs with hp
  · rw [read8_data hp.1, dataT, Ssz.Proofs.Reference.ZeroTable.withTable_outside]
    unfold zero; omega
  · rfl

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

/-! ## The general admissible entry -/

theorem image_range (e : Env) (hb : e.base = base) (hs : e.sha = shaAt) (p : Address) (h : image e p) :
    p.toNat < 0x200000 := by
  unfold image Ssz.Layout.Within at h
  have h1 : e.base.toNat = 0x100000 := by rw [hb]; rfl
  have h2 : e.sha.toNat = 0x102DD0 := by rw [hs]; rfl
  have h3 : textBytes = 11728 := rfl
  omega

theorem adm_gen (off r0 r1 r2 r3 r4 bound : Nat) (args : List Nat) (R W : Address → Prop)
    (hb : bound ≤ 0x10000) (hoff : (stOf off r0 r1 r2 r3 r4).pc = base + BitVec.ofNat 64 off)
    (hargs : ∀ i (h : i < args.length), (stOf off r0 r1 r2 r3 r4).readReg64 (x i) = BitVec.ofNat 64 args[i])
    (hfit : ∀ a ∈ args, a < 2 ^ 64)
    (hdata : ∀ p, R p ∨ W p → 0x200000 ≤ p.toNat ∧ p.toNat < 0x210820) :
    Admissible off args bound R W (envOf off r0 r1 r2 r3 r4 bound) m := by
  have hsp : (envOf off r0 r1 r2 r3 r4 bound).state.sp.toNat = 0x300000 := rfl
  have hk : (envOf off r0 r1 r2 r3 r4 bound).stackBytes = bound := rfl
  have srange : ∀ p, stack (envOf off r0 r1 r2 r3 r4 bound) p → 0x2F0000 ≤ p.toNat ∧ p.toNat < 0x300000 := by
    intro p hp; unfold stack at hp; rw [hsp, hk] at hp; omega
  have hmem : (envOf off r0 r1 r2 r3 r4 bound).state.mem = mem := rfl
  have hpl : base.toNat + textBytes ≤ 2 ^ 64 ∧ shaAt.toNat + 896 ≤ 2 ^ 64 ∧
      (base.toNat + textBytes ≤ shaAt.toNat ∨ shaAt.toNat + 896 ≤ base.toNat) := by decide
  refine
    { linked := linked, placed := hpl, running := rfl, pc := hoff, memory := ?_,
      argRegs := hargs, argFit := hfit, spAligned := by rw [hsp], stackBytes := rfl,
      stackRoom := by rw [hsp]; omega, stackApart := ?_, dataApart := ?_,
      stackPerm := ?_, readPerm := ?_, writePerm := ?_ }
  · intro p; rw [hmem]; exact mem_m p
  · intro p hp
    have s := srange p hp
    refine ⟨fun hi => ?_, fun r => ?_, fun w => ?_⟩
    · have := image_range _ rfl rfl p hi; omega
    · have := hdata p (Or.inl r); omega
    · have := hdata p (Or.inr w); omega
  · intro p hp hi
    have := hdata p (Or.inr hp)
    have := image_range _ rfl rfl p hi
    omega
  · intro p hp
    rw [hmem]; exact rw_perm (perms_stack (srange p hp))
  · intro p hp
    rw [hmem]; exact (rw_perm (perms_rw (hdata p (Or.inl hp)))).1
  · intro p hp
    rw [hmem]; exact rw_perm (perms_rw (hdata p (Or.inr hp)))

/-! ## The contract memory -/

theorem zeroTable : ZeroTable m zero := by
  apply Ssz.Proofs.Reference.ZeroTable.zeroTable_of_bits m zero (by unfold Fits zero; omega)
  intro i hi
  have v : (addr (zero + i)).toNat = zero + i := by
    show (BitVec.ofNat 64 (zero + i)).toNat = _
    rw [toNat_ofNat_lt (by unfold zero; omega)]
  have hm : m (addr (zero + i)) = dataT (addr (zero + i)) := by
    rw [← mem_m, read8_data (by rw [v]; unfold zero; omega)]
  rw [hm, dataT, Ssz.Proofs.Reference.ZeroTable.withTable_at _ _ _ (by unfold Fits zero; omega) hi]
  have : i < Ssz.Reference.ZeroTableBytes.bits.length := by
    rw [Ssz.Proofs.Reference.ZeroTable.bits_length]; exact hi
  simp [List.getElem?_eq_getElem this]

def n0 : TypeNode := ⟨6, 2 ^ 64 - 8, 0, 0, 16, 8, 24, 2 ^ 64 - 1, 2376⟩

def i0 : Builder.Info := ⟨0, 16, 8, 24, 2 ^ 64 - 1, 2120, 1, []⟩

theorem nodes_one : (descriptorAt m desc).nodesCount = 1 := by decide +kernel
theorem fields_zero : (descriptorAt m desc).fieldsCount = 0 := by decide +kernel
theorem node_zero : (descriptorAt m desc).node? 0 = some n0 := by decide +kernel

theorem node_cases (i : Nat) (n : TypeNode) (hn : (descriptorAt m desc).node? i = some n) : n = n0 := by
  have hi : i < 1 := by
    unfold Descriptor.node? at hn
    split at hn
    · rename_i h; rw [nodes_one] at h; exact h
    · cases hn
  rcases (show i = 0 by omega) with rfl
  rw [node_zero] at hn; cases hn; rfl

theorem info_zero : Builder.info (descriptorAt m desc) (descriptorAt m desc).fuel 0 = some i0 := by
  decide +kernel

theorem size_eq : (descriptorAt m desc).size = 120 := by decide +kernel

theorem dvalid : DescriptorValid m desc := by
  unfold DescriptorValid
  refine ⟨by decide, by unfold Fits; decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [nodes_one] at hi
    rcases (show i = 0 by omega) with rfl
    exact ⟨n0, i0, node_zero, info_zero, rfl, rfl, rfl, rfl, rfl,
      rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => Or.inr (Or.inl ⟨rfl, rfl⟩), fun h => absurd rfl h, fun h => absurd h (by decide)⟩
  · exact ⟨i0, info_zero, by decide⟩
  · have hs : (descriptorAt m desc).rootDesc.isSome = true := by decide +kernel
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨d, hd, by
      have : (descriptorAt m desc).rootDesc.map (fun d => decide (d.wellFormed = .ok ())) = some true := by
        decide +kernel
      rw [hd] at this
      simpa using this⟩
  · refine ⟨?_, ?_⟩
    · intro i _ n hn hk
      obtain rfl := node_cases i n hn; revert hk; decide
    · intro i n hn hk
      obtain rfl := node_cases i n hn; revert hk; decide

theorem zero_eq : ctxZero m ctx = zero := by decide +kernel
theorem sha_eq : ctxSha m ctx = 0x200300 := by decide +kernel

theorem ctxFor : CtxFor m ctx desc := by
  refine ⟨by decide, by unfold Fits ctx; decide, by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel⟩
  · rw [sha_eq]; refine ⟨by decide, by unfold Fits; decide, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rw [zero_eq]; exact zeroTable

def slot0 : SlotRef := ⟨0x200400, 0x200400, 0⟩

theorem part_off : 0x200400 + partOffset m 0x200400 = 0x200410 := by decide +kernel
theorem part_used : partUsed (descriptorAt m desc) m 0 0x200410 (partCount m 0x200400) = 1 := by decide +kernel

theorem slotValid : SlotValid (descriptorAt m desc) m 0 slot0 := by
  have hn : (descriptorAt m desc).node? 0 = some n0 := node_zero
  refine ⟨by show 0 < (descriptorAt m desc).nodesCount; rw [nodes_one]; decide, by decide +kernel, ?_, ?_⟩
  · simp only [SlotAligned, hn, Option.getD_some, n0, slot0, formPlace]
    refine ⟨by decide, by decide, fun _ => ?_⟩
    decide +kernel
  · simp only [SlotFits, hn, Option.getD_some, n0, slot0, formPlace, part_off, part_used]
    simp only [Fits]
    decide

theorem L_eq : levelAt m level = valueLevel (descriptorAt m desc) m 0 slot0 := by decide +kernel

theorem span (p : Address) (hp : slotSpan (descriptorAt m desc) m 0 slot0 p) :
    0x200400 ≤ p.toNat ∧ p.toNat < 0x200411 := by
  have hn : (descriptorAt m desc).node? 0 = some n0 := node_zero
  have h2 : slotSpan (descriptorAt m desc) m 0 slot0 p ↔
      (Ssz.Layout.Within 0x200400 16 p ∨ Ssz.Layout.Within 0x200410 1 p) := by
    unfold slotSpan
    simp only [hn, Option.getD_some, n0, slot0, formPlace, part_off, part_used]
    simp
  rw [h2] at hp
  simp only [Ssz.Layout.Within] at hp
  omega

theorem ws_eq : workSize m work = 2120 := by decide +kernel

theorem levels_le : ((Builder.info (descriptorAt m desc) (descriptorAt m desc).fuel 0).map (·.levels)).getD 0 ≤
    Builder.maxLevels := by
  rw [info_zero]; decide

theorem shared (w n : Nat) (h : 0x200400 ≤ w ∧ w + n ≤ 0x210000 ∧ (w + n ≤ 0x200300 ∨ 0x200358 ≤ w)) :
    ApartFromShared m ctx desc w n := by
  show Ssz.Layout.Apart w n desc (descriptorAt m desc).size ∧ Ssz.Layout.Apart w n ctx 64 ∧
    Ssz.Layout.Apart w n (ctxSha m ctx) 88 ∧ Ssz.Layout.Apart w n (ctxZero m ctx) (65 * 32)
  rw [size_eq, sha_eq, zero_eq]; unfold Ssz.Layout.Apart desc ctx zero at *; omega

theorem value_apart (w n : Nat) (h : 0x200411 ≤ w ∨ w + n ≤ 0x200400) :
    ApartFromValue (descriptorAt m desc) m 0 slot0 w n := by
  intro p hp hw
  have := span p hp
  unfold Ssz.Layout.Within at hw
  omega

theorem shared_range (p : Address) (h : sharedReads m ctx desc p) :
    0x200000 ≤ p.toNat ∧ p.toNat < 0x210820 := by
  simp only [sharedReads, descriptorBytes] at h
  rw [size_eq, sha_eq, zero_eq] at h
  simp only [Ssz.Layout.Within, desc, ctx, zero] at h
  omega

theorem sha_range (p : Address) (h : shaInput m ctx p) : 0x200000 ≤ p.toNat ∧ p.toNat < 0x210820 := by
  simp only [shaInput, Ssz.Layout.Within] at h; rw [sha_eq] at h; omega

theorem need_le : workNeed (descriptorAt m desc) 0 ≤ 2120 := by decide +kernel

theorem stack_le : recursiveStack .arm64 ≤ 0x10000 := by decide

end Ssz.ARM64.ProgWitness
