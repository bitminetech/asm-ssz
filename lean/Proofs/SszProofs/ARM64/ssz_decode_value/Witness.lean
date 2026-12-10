import SszProofs.ARM64.ssz_decode_value.Equal
import SszProofs.ARM64.ssz_child_level.Example
import SszProofs.Reference.ZeroTable

/-!
Non-vacuity of the ARM64 `ssz_decode_value` contract instance: one concrete entry
environment meets both the contract's entry conditions and `Admissible`.

Placement (the memory of `ssz_level_root.WitnessMem` with other data words): the asm-ssz text
at 0x100000, `crypto_sha256` after it, the descriptor of a container with one `Boolean` field at
0x200000 (`nodes` 0x200030, the `Boolean` is node 1 at 0x200078), the `Ctx` at 0x200200 (`write`
0 so the call measures, `end` 0x200601, `sha` 0x200300, `zero` 0x210000), the `sha` ByteList
header at 0x200300, the slot at 0x200580 (`p` and `b` 0x200400, form `SSZ_FORM_PLACE`, scope 1),
the cursor at 0x200680 (`pos` 0x200600, `next` 0x200700), the one encoded byte at 0x200600, the 65
true zero roots at 0x210000. SP = 0x300000 with up to 0x10000 stack bytes mapped below it,
X30 = 0x400000.
-/

namespace Ssz.ARM64.ssz_decode_value.Witness

open Arm64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.L0 Ssz.Layout Ssz.Reference
open Ssz.Contract.DecodeValue
open Ssz.ARM64.ssz_child_level.Example (base shaAt inLib inSha lib_length sha_length n0 n1)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def B : Nat := 0x200000
def desc : Nat := 0x200000
def ctx : Nat := 0x200200
def zero : Nat := 0x210000
def node : Nat := 0x200078
def slot : Nat := 0x200580
def cursor : Nat := 0x200680

def inData (p : BitVec 64) : Bool := decide ((0x200000 : Nat) ≤ p.toNat ∧ p.toNat < 0x210820)
def inStack (p : BitVec 64) : Bool := decide ((0x2F0000 : Nat) ≤ p.toNat ∧ p.toNat < 0x300000)

/-- The bytes of `ssz_child_level.Example`, `ctx.end`, the slot and the cursor. -/
def dataList : List (Nat × BitVec 8) := Ssz.ARM64.ssz_child_level.Example.dataList ++
  [(0x200218, 0x01), (0x200219, 0x06), (0x20021a, 0x20),
   (0x200581, 0x04), (0x200582, 0x20), (0x200589, 0x04), (0x20058a, 0x20), (0x200598, 1),
   (0x200681, 0x06), (0x200682, 0x20), (0x200689, 0x07), (0x20068a, 0x20)]

def dataByte (p : BitVec 64) : BitVec 8 := (dataList.lookup p.toNat).getD 0

def dataT : Crypto.Baseline.Memory := Ssz.Proofs.Reference.ZeroTable.withTable dataByte zero

def bytes (p : BitVec 64) : BitVec 8 :=
  if inLib p then ((program base shaAt).code[(p - base).toNat]?).getD 0
  else if inSha p then ((shaProgram shaAt).code[(p - shaAt).toNat]?).getD 0 else dataT p

def perms (p : BitVec 64) : Option Perm :=
  if inLib p || inSha p then some Perm.rx else if inData p || inStack p then some Perm.rw else none

def mem : Arm64.Memory := Memory.ofFn bytes perms

/-- The contract memory: the data bytes in [0x200000, 0x200c00), the machine memory elsewhere. -/
def m : Crypto.Baseline.Memory := fun p =>
  if (0x200000 : Nat) ≤ p.toNat ∧ p.toNat < 0x200c00 then dataByte p else mem.read8 p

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
        rfl, fun h => by revert h; decide,
        fun _ => ⟨by rw [fields_one]; decide, [⟨1, 0, 0, 0⟩], field_zero,
          fun f hf => by simp at hf; subst hf; rw [nodes_two]; decide, rfl⟩,
        fun h => absurd h (by decide), fun _ => by decide, fun _ h => absurd h (by decide)⟩
    · exact ⟨n1, ⟨1, 1, 1, 1, 1, 72, 1, []⟩, node_one, info_one, rfl, rfl, rfl, rfl, rfl,
        rfl, fun h => by revert h; decide, fun h => by revert h; decide,
        fun h => absurd h (by decide), fun _ => by decide, fun _ h => absurd h (by decide)⟩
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

def a0 : Args := ⟨ctx, node, slot, cursor, desc, 0⟩

theorem node_one' : (D m a0).node? 1 = some n1 := node_one

theorem nodeIndex_eq : nodeIndex m a0 = 1 := by decide +kernel
theorem slotRef_eq : slotRef m a0 = ⟨B + 0x400, B + 0x400, 0⟩ := by decide +kernel
theorem pos_eq : pos m a0 = B + 0x600 := by decide +kernel
theorem next_eq : next m a0 = B + 0x700 := by decide +kernel
theorem end_eq : endAddr m a0 = B + 0x601 := by decide +kernel
theorem writes_false : writes m a0 = false := by decide +kernel
theorem size_ne : (nodeOf m a0).sszSize ≠ 0 := by decide +kernel

theorem desc_ok : ∃ d, (D m a0).descOf (nodeIndex m a0) = some d ∧ d.wellFormed = .ok () := by
  have hs : ((D m a0).descOf (nodeIndex m a0)).isSome = true := by decide +kernel
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hs
  refine ⟨d, hd, ?_⟩
  have : ((D m a0).descOf (nodeIndex m a0)).map (fun d => decide (d.wellFormed = .ok ())) = some true := by
    decide +kernel
  rw [hd] at this
  simpa using this

theorem entryW : spec.entry m a0 := by
  refine ⟨⟨dvalid, ctxFor⟩, ⟨1, by show 1 < (descriptorAt m desc).nodesCount; rw [nodes_two]; decide,
    by decide +kernel⟩, by decide, by unfold Fits; decide, by decide, by unfold Fits; decide,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, desc_ok, ?_, ?_, ?_, by decide +kernel, ?_, ?_, ?_⟩
  · rw [pos_eq, end_eq]; unfold B; decide
  · rw [pos_eq, end_eq]; unfold Fits B; decide
  · left; rw [slotRef_eq]; rfl
  · show Ssz.Layout.Apart cursor 16 desc (descriptorAt m desc).size ∧ Ssz.Layout.Apart cursor 16 ctx 64 ∧
      Ssz.Layout.Apart cursor 16 (ctxSha m ctx) 88 ∧ Ssz.Layout.Apart cursor 16 (ctxZero m ctx) (65 * 32)
    rw [size_eq, sha_eq, zero_eq]; unfold Ssz.Layout.Apart cursor desc ctx zero; decide
  · show Ssz.Layout.Apart cursor 16 slot 32
    unfold Ssz.Layout.Apart cursor slot; decide
  · right
    show Ssz.Layout.Apart cursor 16 (pos m a0) (endAddr m a0 - pos m a0)
    rw [pos_eq, end_eq]; unfold Ssz.Layout.Apart cursor B; decide
  · intro _ h; exact absurd h size_ne
  · exact (writeRegion_iff _ _).mpr (fun h => by rw [writes_false] at h; cases h)
  · rw [end_eq]; unfold B; decide
  · exact (writeOk_iff _ _).mpr (fun h => by rw [writes_false] at h; cases h)
  · exact (measureOk_iff _ _).mpr (fun _ h => absurd h size_ne)
  · exact (writeAligned_iff _ _).mpr (fun h => by rw [writes_false] at h; cases h)
  · intro _ h; exact absurd h size_ne
  · show desc + (descriptorAt m desc).size < 2 ^ 64
    rw [size_eq]; unfold desc; decide

/-- The readable and writable bytes lie in `[B, zero + 2080)`. -/
theorem data_range (p : Crypto.Baseline.Address) (hp : spec.readable m a0 p ∨ spec.writable m a0 p) :
    0x200000 ≤ p.toNat ∧ p.toNat < 0x210820 := by
  rcases hp with r | w
  · rcases r with sh | sl | cu | en
    · simp only [sharedReads, descriptorBytes, a0] at sh
      rw [size_eq, sha_eq, zero_eq] at sh
      simp only [Ssz.Layout.Within, desc, ctx, zero] at sh
      omega
    · simp only [Ssz.Layout.Within, a0, slot] at sl; omega
    · simp only [Ssz.Layout.Within, a0, cursor] at cu; omega
    · simp only [Ssz.Layout.Within] at en
      rw [pos_eq, end_eq] at en
      simp only [B] at en
      omega
  · rcases w with w | ⟨h, -⟩
    · simp only [Ssz.Layout.Within, a0, cursor] at w; omega
    · rw [writes_false] at h; cases h

def e0 : Env := envOf 6448 ctx node slot cursor 0 (spec.stackBound .arm64 m a0)

theorem adm0 : machine.admissible e0 m a0 :=
  adm_gen 6448 ctx node slot cursor 0 _ (argList a0) _ _ (by decide +kernel) rfl
    (fun i h => by
      simp only [argList, a0, List.length_cons, List.length_nil] at h
      interval_cases i <;> rfl)
    (fun x hx => by
      simp only [argList, a0, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> decide)
    (fun p hp => data_range p hp)

/-- Non-vacuity: an environment exists that meets the entry conditions and `Admissible`. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨e0, m, a0, entryW, adm0⟩

end Ssz.ARM64.ssz_decode_value.Witness
