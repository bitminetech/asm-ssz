import SszProofs.ARM64.ssz_child_level.Entry
import SszProofs.Reference.ZeroTable

/-!
Non-vacuity of the ARM64 `ssz_child_level` contract instance: one concrete
entry environment meets both the contract's entry conditions and `Admissible`.

Placement: the asm-ssz text at 0x100000, `crypto_sha256` right after it, a
descriptor at 0x200000 (224 bytes) of a container (node 0) with one `Boolean`
field (node 1, field record 0), the `Ctx` at 0x200200 (nodes 0x200030, fields
0x2000c0, write 0, sha 0x200300, zero 0x210000), the `sha` ByteList header at
0x200300 (88, 24, 64), the container value (one byte 0) at 0x200400, `level` at
0x200500 exactly as `ssz_value_level` writes it for that value
(`SSZ_MODE_FIELDS`, one leaf), `index` = 0 at 0x200580, `child` at 0x200600,
the 65 true zero roots at 0x210000 (`ZeroTable.withTable`), SP = 0x300000 with
the 128 stack bytes below it granted, X30 = 0x400000.
-/

namespace Ssz.ARM64.ssz_child_level.Example

open Arm64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.ChildLevel Ssz.Contract.L0 Ssz.Layout Ssz.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def base : BitVec 64 := 0x100000#64
def shaAt : BitVec 64 := 0x102DD0#64

def desc : Nat := 0x200000
def ctx : Nat := 0x200200
def level : Nat := 0x200500
def index : Nat := 0x200580
def child : Nat := 0x200600
def zero : Nat := 0x210000

def inLib (p : BitVec 64) : Bool := decide ((p - base).toNat < 11728)
def inSha (p : BitVec 64) : Bool := decide ((p - shaAt).toNat < 896)
def inData (p : BitVec 64) : Bool := decide ((0x200000 : Nat) ≤ p.toNat ∧ p.toNat < 0x210820)
def inStack (p : BitVec 64) : Bool := decide ((0x2FFF80 : Nat) ≤ p.toNat ∧ p.toNat < 0x300000)

/-- The nonzero data bytes below 0x200700: the descriptor, the `Ctx`, the `sha`
header and `level`. -/
def dataList : List (Nat × BitVec 8) :=
  [(0x200000, 224), (0x200008, 48), (0x200010, 2), (0x200018, 192), (0x200020, 1),
    (0x200030, 9), (0x200038, 1), (0x200048, 1), (0x200050, 1), (0x200058, 1), (0x200060, 1), (0x200068, 1),
    (0x200070, 0xf8), (0x200071, 1),
    (0x200078, 2), (0x200090, 1), (0x200098, 1), (0x2000a0, 1), (0x2000a8, 1), (0x2000b0, 1), (0x2000b8, 0x48),
    (0x2000b9, 1),
    (0x2000c0, 1),
    (0x200200, 0x30), (0x200202, 0x20), (0x200208, 0xc0), (0x20020a, 0x20), (0x200221, 0x03), (0x200222, 0x20),
    (0x20022a, 0x21),
    (0x200300, 88), (0x200308, 24), (0x200310, 64),
    (0x200500, 3), (0x200508, 1), (0x200510, 0x30), (0x200512, 0x20), (0x200519, 0x04), (0x20051a, 0x20)]

def dataByte (p : BitVec 64) : BitVec 8 := (dataList.lookup p.toNat).getD 0

/-- The data with the zero table at 0x210000. -/
def dataT : Crypto.Baseline.Memory := Ssz.Proofs.Reference.ZeroTable.withTable dataByte zero

def bytes (p : BitVec 64) : BitVec 8 :=
  if inLib p then ((program base shaAt).code[(p - base).toNat]?).getD 0
  else if inSha p then ((shaProgram shaAt).code[(p - shaAt).toNat]?).getD 0 else dataT p

def perms (p : BitVec 64) : Option Perm :=
  if inLib p || inSha p then some Perm.rx else if inData p || inStack p then some Perm.rw else none

def mem : Arm64.Memory := Memory.ofFn bytes perms

/-- The contract memory: the data bytes in [0x200000, 0x200700), the machine memory elsewhere. -/
def m : Crypto.Baseline.Memory := fun p =>
  if (0x200000 : Nat) ≤ p.toNat ∧ p.toNat < 0x200700 then dataByte p else mem.read8 p

def state : State :=
  ((((({ mem := mem, pc := base + BitVec.ofNat 64 624, sp := BitVec.ofNat 64 (0x300000 : Nat) } : State).writeReg64
    (x 0) (BitVec.ofNat 64 ctx)).writeReg64 (x 1) (BitVec.ofNat 64 level)).writeReg64 (x 2)
    (BitVec.ofNat 64 index)).writeReg64 (x 3) (BitVec.ofNat 64 child)).writeReg64 (x 30)
    (BitVec.ofNat 64 (0x400000 : Nat))

def env : Env := ⟨state, base, shaAt, 128⟩

def args : Args := ⟨ctx, level, index, child, desc, 0, ⟨0x200400, 0x200400, 0⟩⟩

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

theorem not_lib {p : BitVec 64} (h : (0x200000 : Nat) ≤ p.toNat) : inLib p = false := by
  apply decide_eq_false_iff_not.mpr
  change ¬ (p - 0x100000#64).toNat < 11728
  bv_omega

theorem not_sha {p : BitVec 64} (h : (0x200000 : Nat) ≤ p.toNat) : inSha p = false := by
  apply decide_eq_false_iff_not.mpr
  change ¬ (p - 0x102DD0#64).toNat < 896
  bv_omega

/-- A data byte is mapped read-write. -/
theorem perms_rw {p : BitVec 64} (h : (0x200000 : Nat) ≤ p.toNat ∧ p.toNat < 0x210820) :
    perms p = some Perm.rw := by
  have d : inData p = true := by
    simp only [inData, decide_eq_true_eq]
    exact h
  simp only [perms, not_lib h.1, not_sha h.1, Bool.or_false, d, Bool.true_or, ite_true, Bool.false_eq_true,
    ite_false]

/-- A stack byte is mapped read-write. -/
theorem perms_stack {p : BitVec 64} (h : (0x2FFF80 : Nat) ≤ p.toNat ∧ p.toNat < 0x300000) :
    perms p = some Perm.rw := by
  have d : inStack p = true := by
    simp only [inStack, decide_eq_true_eq]
    exact h
  simp only [perms, not_lib (by omega : (0x200000 : Nat) ≤ p.toNat), not_sha (by omega : (0x200000 : Nat) ≤ p.toNat),
    Bool.or_false, d, Bool.or_true, ite_true, Bool.false_eq_true, ite_false]

/-- Above 0x200000 the machine memory holds the data with the table. -/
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

/-! ## The zero table -/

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

/-! ## The descriptor and the entry -/

/-! ## The descriptor and the entry -/

def n0 : TypeNode := ⟨9, 1, 0, 1, 1, 1, 1, 1, 504⟩
def n1 : TypeNode := ⟨2, 0, 0, 1, 1, 1, 1, 1, 328⟩

theorem nodes_two : (descriptorAt m desc).nodesCount = 2 := by decide +kernel
theorem fields_one : (descriptorAt m desc).fieldsCount = 1 := by decide +kernel
theorem node_zero : (descriptorAt m desc).node? 0 = some n0 := by decide +kernel
theorem node_one : (descriptorAt m desc).node? 1 = some n1 := by decide +kernel
theorem field_zero : (descriptorAt m desc).fieldsOf n0 = some [⟨1, 0, 0, 0⟩] := by decide +kernel

theorem node_cases (i : Nat) (n : TypeNode) (hn : (descriptorAt m desc).node? i = some n) : n = n0 ∨ n = n1 := by
  have hi : i < 2 := by
    unfold Descriptor.node? at hn
    split at hn
    · rename_i h; rw [nodes_two] at h; exact h
    · cases hn
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [node_zero] at hn; cases hn; exact Or.inl rfl
  · rw [node_one] at hn; cases hn; exact Or.inr rfl

theorem info_zero : Builder.info (descriptorAt m desc) (descriptorAt m desc).fuel 0 =
    some ⟨1, 1, 1, 1, 1, 248, 2, [(0, 0, 0)]⟩ := by decide +kernel
theorem info_one : Builder.info (descriptorAt m desc) (descriptorAt m desc).fuel 1 =
    some ⟨1, 1, 1, 1, 1, 72, 1, []⟩ := by decide +kernel

theorem size_eq : (descriptorAt m desc).size = 224 := by decide +kernel

theorem dvalid : DescriptorValid m desc := by
  unfold DescriptorValid
  refine ⟨by decide, by unfold Fits; decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [nodes_two] at hi
    rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · exact ⟨n0, ⟨1, 1, 1, 1, 1, 248, 2, [(0, 0, 0)]⟩, node_zero, info_zero, rfl, rfl, rfl, rfl, rfl,
        rfl, fun h => absurd h (by decide),
        fun _ => ⟨by rw [fields_one]; decide, [⟨1, 0, 0, 0⟩], field_zero,
          fun f hf => by simp at hf; subst hf; rw [nodes_two]; decide, rfl⟩,
        fun h => absurd h (by decide), fun _ => by decide, fun _ h => absurd h (by decide)⟩
    · exact ⟨n1, ⟨1, 1, 1, 1, 1, 72, 1, []⟩, node_one, info_one, rfl, rfl, rfl, rfl, rfl,
        rfl, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun _ => by decide, fun h => absurd h (by decide)⟩
  · exact ⟨⟨1, 1, 1, 1, 1, 248, 2, [(0, 0, 0)]⟩, info_zero, by decide⟩
  · have hs : (descriptorAt m desc).rootDesc.isSome = true := by decide +kernel
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨d, hd, by
      have : (descriptorAt m desc).rootDesc.map (fun d => decide (d.wellFormed = .ok ())) = some true := by
        decide +kernel
      rw [hd] at this
      simpa using this⟩
  · refine ⟨?_, ?_⟩
    · intro i _ n hn hk
      rcases node_cases i n hn with rfl | rfl <;> revert hk <;> decide
    · intro i n hn hk
      rcases node_cases i n hn with rfl | rfl <;> revert hk <;> decide

theorem zero_eq : ctxZero m ctx = zero := by decide +kernel
theorem sha_eq : ctxSha m ctx = 0x200300 := by decide +kernel

theorem ctxFor : CtxFor m ctx desc := by
  refine ⟨by decide, by unfold Fits ctx; decide, by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel⟩
  · rw [sha_eq]; refine ⟨by decide, by unfold Fits; decide, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rw [zero_eq]; exact zeroTable

theorem slotValid : SlotValid (D m args) m 0 ⟨0x200400, 0x200400, 0⟩ := by
  have hn : (D m args).node? 0 = some n0 := node_zero
  refine ⟨by show 0 < (descriptorAt m desc).nodesCount; rw [nodes_two]; decide, by decide +kernel, ?_, ?_⟩
  · simp only [SlotAligned, hn, Option.getD_some, n0]; decide
  · simp only [SlotFits, hn, Option.getD_some, Fits, n0]; decide

/-- `level` holds the `Level` that `ssz_value_level` writes for the container value. -/
theorem L_eq : L m args = valueLevel (D m args) m 0 ⟨0x200400, 0x200400, 0⟩ := by decide +kernel

theorem span (p : Address) (hp : slotSpan (D m args) m 0 ⟨0x200400, 0x200400, 0⟩ p) :
    0x200400 ≤ p.toNat ∧ p.toNat < 0x200401 := by
  have hn : (D m args).node? 0 = some n0 := node_zero
  simp only [slotSpan, hn, Option.getD_some, Ssz.Layout.Within, n0] at hp
  rw [if_pos (show 0 = formPlace from rfl)] at hp
  exact hp

theorem facts : args.ctx = 0x200200 ∧ args.desc = 0x200000 ∧ args.level = 0x200500 ∧ args.index = 0x200580 ∧
    args.child = 0x200600 ∧ args.node = 0 ∧ args.slot = ⟨0x200400, 0x200400, 0⟩ ∧ Ssz.Layout.levelSize = 96 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem shared_apart (w : Nat) (hw : w = 0x200500 ∨ w = 0x200600) :
    ApartFromShared m args.ctx args.desc w Ssz.Layout.levelSize := by
  unfold ApartFromShared
  rw [show args.ctx = ctx from rfl, show args.desc = desc from rfl, size_eq, sha_eq, zero_eq]
  unfold Ssz.Layout.Apart Ssz.Layout.levelSize desc ctx zero
  omega

theorem entry_holds : spec.entry m args := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := facts
  refine ⟨⟨dvalid, ctxFor⟩, ⟨?_, Or.inl ?_⟩, by decide, by unfold Fits; rw [f3, f8]; decide,
    by decide, by unfold Fits; rw [f4]; decide, by decide +kernel, by decide +kernel, by decide,
    by unfold Fits; rw [f5, f8]; decide, by unfold Ssz.Layout.Apart; rw [f5, f3, f8]; decide,
    by unfold Ssz.Layout.Apart; rw [f5, f4, f8]; decide, shared_apart _ (Or.inr f5), shared_apart _ (Or.inl f3),
    ?_, ?_⟩
  · rw [f6, f7]; exact slotValid
  · rw [f6, f7]; exact L_eq
  · intro p hp w
    rw [f6, f7] at hp
    have := span p hp
    unfold Ssz.Layout.Within at w
    omega
  · intro p hp w
    rw [f6, f7] at hp
    have := span p hp
    unfold Ssz.Layout.Within at w
    omega

/-- The readable and writable bytes of the example lie in `[0x200000, 0x210820)`. -/
theorem data_range (p : Address) (hp : readable m args p ∨ writable m args p) :
    0x200000 ≤ p.toNat ∧ p.toNat < 0x210820 := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8⟩ := facts
  rcases hp with r | w
  · rcases r with sh | sl | ix | sp
    · unfold sharedReads descriptorBytes at sh
      rw [f1, f2, show (0x200000 : Nat) = desc from rfl, show (0x200200 : Nat) = ctx from rfl, size_eq, sha_eq,
        zero_eq] at sh
      unfold Ssz.Layout.Within desc ctx zero at sh
      omega
    · unfold Ssz.Layout.Within at sl; omega
    · unfold Ssz.Layout.Within at ix; omega
    · rw [f6, f7] at sp
      have := span p sp; omega
  · rcases w with c | wb
    · unfold Ssz.Layout.Within at c; omega
    · unfold walkBytes Ssz.Layout.Within at wb; omega

theorem image_range (p : Address) (h : image env p) : p.toNat < 0x200000 := by
  unfold image Ssz.Layout.Within at h
  have h1 : env.base.toNat = 0x100000 := rfl
  have h2 : env.sha.toNat = 0x102DD0 := rfl
  have h3 : textBytes = 11728 := rfl
  omega

theorem stack_range (p : Address) (h : stack env p) : 0x2FFF80 ≤ p.toNat ∧ p.toNat < 0x300000 := by
  unfold stack at h
  have h1 : env.state.sp.toNat = 0x300000 := rfl
  have h2 : env.stackBytes = 128 := rfl
  omega

theorem admissible_holds : machine.admissible env m args := by
  refine
    { linked := linked, placed := by decide, running := rfl, pc := rfl, memory := mem_m,
      argRegs := ?_, argFit := by decide, spAligned := by decide, stackBytes := rfl,
      stackRoom := by decide, stackApart := ?_, dataApart := ?_,
      stackPerm := ?_, readPerm := ?_, writePerm := ?_ }
  · intro i hi
    simp only [argList, args, List.length_cons, List.length_nil] at hi
    interval_cases i <;> rfl
  · intro p hp
    have s := stack_range p hp
    refine ⟨fun hi => ?_, fun r => ?_, fun w => ?_⟩
    · have := image_range p hi; omega
    · have := data_range p (Or.inl r); omega
    · have := data_range p (Or.inr w); omega
  · intro p hp hi
    have := data_range p (Or.inr hp)
    have := image_range p hi
    omega
  · intro p hp
    exact rw_perm (perms_stack (stack_range p hp))
  · intro p hp
    exact (rw_perm (perms_rw (data_range p (Or.inl hp)))).1
  · intro p hp
    exact rw_perm (perms_rw (data_range p (Or.inr hp)))

/-- Non-vacuity: an environment exists that meets the entry conditions and `Admissible`. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨env, m, args, entry_holds, admissible_holds⟩

end Ssz.ARM64.ssz_child_level.Example
