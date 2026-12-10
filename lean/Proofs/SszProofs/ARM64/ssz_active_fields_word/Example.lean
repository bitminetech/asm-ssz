import SszProofs.ARM64.ssz_active_fields_word.Entry
import SszProofs.Reference.ZeroTable

/-!
Non-vacuity of the ARM64 `ssz_active_fields_word` contract instance: one concrete entry
environment meets both the contract's entry conditions and `Admissible`.

Placement: the asm-ssz text at 0x100000, `crypto_sha256` right after it, a descriptor at 0x200000
(224 bytes) of a progressive container (node 0, `chunks` = `SSZ_CHUNKS_SPINE`) with one `Boolean`
field (node 1, field record 0) at layout position 3 (`flags` 768), the `Ctx` at 0x200200 (nodes
0x200030, fields 0x2000c0, write 0, sha 0x200300, zero 0x210000), the `sha` ByteList header at
0x200300 (88, 24, 64), `out` at 0x200400, the 65 true zero roots at 0x210000
(`ZeroTable.withTable`), SP = 0x300000 with no stack bytes granted (the stack bound is 0),
X30 = 0x400000.
-/

namespace Ssz.ARM64.ssz_active_fields_word.Example

open Arm64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.ActiveFieldsWord Ssz.Contract.L0 Ssz.Layout Ssz.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def base : BitVec 64 := 0x100000#64
def shaAt : BitVec 64 := 0x102DD0#64

def desc : Nat := 0x200000
def ctx : Nat := 0x200200
def node : Nat := 0x200030
def out : Nat := 0x200400
def zero : Nat := 0x210000

def inLib (p : BitVec 64) : Bool := decide ((p - base).toNat < 11728)
def inSha (p : BitVec 64) : Bool := decide ((p - shaAt).toNat < 896)
def inData (p : BitVec 64) : Bool := decide ((0x200000 : Nat) ≤ p.toNat ∧ p.toNat < 0x210820)

/-- The nonzero data bytes below 0x200600: the descriptor, the `Ctx` and the `sha` header. -/
def dataList : List (Nat × BitVec 8) :=
  [(0x200000, 224), (0x200008, 48), (0x200010, 2), (0x200018, 192), (0x200020, 1),
    (0x200030, 9), (0x200038, 1), (0x200048, 1), (0x200050, 1), (0x200058, 1), (0x200060, 1),
    (0x200068, 0xff), (0x200069, 0xff), (0x20006a, 0xff), (0x20006b, 0xff), (0x20006c, 0xff), (0x20006d, 0xff),
    (0x20006e, 0xff), (0x20006f, 0xff), (0x200070, 0xf8), (0x200071, 0x09),
    (0x200078, 2), (0x200090, 1), (0x200098, 1), (0x2000a0, 1), (0x2000a8, 1), (0x2000b0, 1), (0x2000b8, 0x48),
    (0x2000b9, 1),
    (0x2000c0, 1), (0x2000d9, 3),
    (0x200200, 0x30), (0x200202, 0x20), (0x200208, 0xc0), (0x20020a, 0x20), (0x200221, 0x03), (0x200222, 0x20),
    (0x20022a, 0x21),
    (0x200300, 88), (0x200308, 24), (0x200310, 64)]

def dataByte (p : BitVec 64) : BitVec 8 := (dataList.lookup p.toNat).getD 0

/-- The data with the zero table at 0x210000. -/
def dataT : Crypto.Baseline.Memory := Ssz.Proofs.Reference.ZeroTable.withTable dataByte zero

def bytes (p : BitVec 64) : BitVec 8 :=
  if inLib p then ((program base shaAt).code[(p - base).toNat]?).getD 0
  else if inSha p then ((shaProgram shaAt).code[(p - shaAt).toNat]?).getD 0 else dataT p

def perms (p : BitVec 64) : Option Perm :=
  if inLib p || inSha p then some Perm.rx else if inData p then some Perm.rw else none

def mem : Arm64.Memory := Memory.ofFn bytes perms

/-- The contract memory: the data bytes in [0x200000, 0x200600), the machine memory elsewhere. -/
def m : Crypto.Baseline.Memory := fun p =>
  if (0x200000 : Nat) ≤ p.toNat ∧ p.toNat < 0x200600 then dataByte p else mem.read8 p

def state : State :=
  (((({ mem := mem, pc := base + BitVec.ofNat 64 2160, sp := BitVec.ofNat 64 (0x300000 : Nat) } : State).writeReg64
    (x 0) (BitVec.ofNat 64 ctx)).writeReg64 (x 1) (BitVec.ofNat 64 node)).writeReg64 (x 2)
    (BitVec.ofNat 64 out)).writeReg64 (x 30) (BitVec.ofNat 64 (0x400000 : Nat))

def env : Env := ⟨state, base, shaAt, 0⟩

def args : Args := ⟨ctx, node, out, desc⟩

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
  simp only [perms, not_lib h.1, not_sha h.1, Bool.or_false, d, ite_true, Bool.false_eq_true, ite_false]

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

def n0 : TypeNode := ⟨9, 1, 0, 1, 1, 1, 1, chunksSpine, 2552⟩
def n1 : TypeNode := ⟨2, 0, 0, 1, 1, 1, 1, 1, 328⟩

theorem nodes_two : (descriptorAt m desc).nodesCount = 2 := by decide +kernel
theorem fields_one : (descriptorAt m desc).fieldsCount = 1 := by decide +kernel
theorem node_zero : (descriptorAt m desc).node? 0 = some n0 := by decide +kernel
theorem node_one : (descriptorAt m desc).node? 1 = some n1 := by decide +kernel
theorem field_zero : (descriptorAt m desc).fieldsOf n0 = some [⟨1, 0, 0, 768⟩] := by decide +kernel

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
    some ⟨1, 1, 1, 1, chunksSpine, 2296, 2, [(0, 0, 768)]⟩ := by decide +kernel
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
    · refine ⟨n0, ⟨1, 1, 1, 1, chunksSpine, 2296, 2, [(0, 0, 768)]⟩, node_zero, info_zero, rfl, rfl, rfl, rfl, rfl,
        rfl, fun h => absurd h (by decide), ?_, fun _ => Or.inr (Or.inr rfl), fun h => (h rfl).elim, ?_⟩
      · intro _
        refine ⟨by rw [fields_one]; decide, [⟨1, 0, 0, 768⟩], field_zero, ?_, rfl⟩
        intro f hf
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        subst hf
        rw [nodes_two]
        decide
      · intro _ _ fs hfs
        rw [field_zero] at hfs
        cases hfs
        exact ⟨by decide, by decide⟩
    · exact ⟨n1, ⟨1, 1, 1, 1, 1, 72, 1, []⟩, node_one, info_one, rfl, rfl, rfl, rfl, rfl,
        rfl, fun h => absurd h (by decide), fun h => absurd h (by decide), fun h => absurd h (by decide),
        fun _ => by decide, fun h => absurd h (by decide)⟩
  · exact ⟨⟨1, 1, 1, 1, chunksSpine, 2296, 2, [(0, 0, 768)]⟩, info_zero, by decide⟩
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

theorem facts : args.ctx = 0x200200 ∧ args.desc = 0x200000 ∧ args.node = 0x200030 ∧ args.out = 0x200400 :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem entry_holds : spec.entry m args := by
  obtain ⟨f1, f2, f3, f4⟩ := facts
  refine ⟨⟨dvalid, ctxFor⟩, ⟨0, by show 0 < (descriptorAt m desc).nodesCount; rw [nodes_two]; decide,
    by decide +kernel⟩, by decide +kernel, by decide +kernel, ⟨by rw [f4]; try decide, by unfold Fits; rw [f4]; try decide⟩,
    by unfold Ssz.Layout.Apart; rw [f4, f1]; try decide, ?_⟩
  show Ssz.Layout.Apart args.out 32 args.desc (descriptorAt m args.desc).size
  rw [f4, f2]
  show Ssz.Layout.Apart 0x200400 32 0x200000 (descriptorAt m desc).size
  rw [size_eq]
  unfold Ssz.Layout.Apart
  decide

/-- The readable and writable bytes of the example lie in `[0x200000, 0x210820)`. -/
theorem data_range (p : Address) (hp : readable m args p ∨ writable m args p) :
    0x200000 ≤ p.toNat ∧ p.toNat < 0x210820 := by
  obtain ⟨f1, f2, f3, f4⟩ := facts
  rcases hp with r | w
  · rcases r with sh | sl
    · unfold Ssz.Layout.Within at sh
      rw [f1] at sh
      omega
    · have hs : (descriptorAt m args.desc).size = 224 := by
        have : args.desc = desc := rfl
        rw [this]; exact size_eq
      unfold Ssz.Layout.descriptorBytes Ssz.Layout.Within at sl
      rw [hs, f2] at sl
      omega
  · unfold writable Ssz.Layout.Within at w
    rw [f4] at w
    omega

theorem image_range (p : Address) (h : image env p) : p.toNat < 0x200000 := by
  unfold image Ssz.Layout.Within at h
  have h1 : env.base.toNat = 0x100000 := rfl
  have h2 : env.sha.toNat = 0x102DD0 := rfl
  have h3 : textBytes = 11728 := rfl
  omega

theorem sp_eq : env.state.sp.toNat = 0x300000 := rfl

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
    simp only [stack, sp_eq] at hp
    have : env.stackBytes = 0 := rfl
    omega
  · intro p hp hi
    have := data_range p (Or.inr hp)
    have := image_range p hi
    omega
  · intro p hp
    simp only [stack, sp_eq] at hp
    have : env.stackBytes = 0 := rfl
    omega
  · intro p hp
    exact (rw_perm (perms_rw (data_range p (Or.inl hp)))).1
  · intro p hp
    exact rw_perm (perms_rw (data_range p (Or.inr hp)))

/-- Non-vacuity: an environment exists that meets the entry conditions and `Admissible`. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨env, m, args, entry_holds, admissible_holds⟩

end Ssz.ARM64.ssz_active_fields_word.Example
