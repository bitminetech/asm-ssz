import SszProofs.X86_64.ssz_child_level.Equal
import SszProofs.X86_64.ssz_value_level.Witness

/-! Non-vacuity of the `ssz_child_level` contract on x86-64: one concrete entry meets the
contract's entry conditions and the admissible assumptions of `machine`.

Placement: the asm-ssz text at 0x400000, the SHA-256 image at 0x404000, a descriptor at
0x200000 (224 bytes) of a container (node 0) with one `Boolean` field (node 1, field
record 0), the `Ctx` at 0x200200, the `sha` header at 0x200300, the container value (one
byte) at 0x200400, `level` at 0x200500 as `ssz_value_level` writes it for that value
(`SSZ_MODE_FIELDS`, one leaf), `index` = 0 at 0x200580, `child` at 0x200600, the 65 zero
roots at 0x210000, RSP = 0x7fff0008 with the 104-byte stack region. -/
namespace Ssz.X86_64.ssz_child_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ChildLevel Ssz.Contract.L0 Ssz.Reference

namespace Witness

def desc : Nat := 0x200000
def ctx : Nat := 0x200200
def level : Nat := 0x200500
def index : Nat := 0x200580
def child : Nat := 0x200600
def zero : Nat := 0x210000
def rsp : Val := 0x7fff0008

def link : Link := ⟨0x400000, 0x404000⟩

def data : Mem :=
  { bytes := [(0x200000, 224), (0x200008, 48), (0x200010, 2), (0x200018, 192), (0x200020, 1),
      (0x200030, 9), (0x200038, 1), (0x200048, 1), (0x200050, 1), (0x200058, 1), (0x200060, 1), (0x200068, 1),
      (0x200070, 0xf8), (0x200071, 1),
      (0x200078, 2), (0x200090, 1), (0x200098, 1), (0x2000a0, 1), (0x2000a8, 1), (0x2000b0, 1), (0x2000b8, 0x48),
      (0x2000b9, 1),
      (0x2000c0, 1),
      (0x200200, 0x30), (0x200202, 0x20), (0x200208, 0xc0), (0x20020a, 0x20), (0x200221, 0x03), (0x200222, 0x20),
      (0x20022a, 0x21),
      (0x200300, 88), (0x200308, 24), (0x200310, 64),
      (0x200500, 3), (0x200508, 1), (0x200510, 0x30), (0x200512, 0x20), (0x200519, 0x04), (0x20051a, 0x20)] }

def dataT : Mem := writeSeg data (BitVec.ofNat 64 zero) ssz_value_level.Witness.tbl 2080

def mem : Mem := linkedMem link dataT

def m : Bytes := fun p => if p.toNat < 0x200700 then data.read p else mem.read p

def regs : Regs :=
  ((((({} : Regs).set .rdi (BitVec.ofNat 64 ctx)).set .rsi (BitVec.ofNat 64 level)).set .rdx
    (BitVec.ofNat 64 index)).set .rcx (BitVec.ofNat 64 child)).set .rsp rsp

def cpu : Cpu := { regs := regs, rip := link.base + BitVec.ofNat 64 cl.offset, mem := mem }

def env : Env := ⟨link, cpu, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 104⟩

def args : Args := ⟨ctx, level, index, child, desc, 0, ⟨0x200400, 0x200400, 0⟩⟩

theorem images_read (p : Val) (hp : p.toNat < 0x400000) : mem.read p = dataT.read p := by
  unfold mem linkedMem
  have := p.isLt
  rw [writeSeg_outside _ _ _ _ _ ?_, writeSeg_outside _ _ _ _ _ ?_]
  · rw [delta_toNat, show link.base.toNat = 0x400000 from rfl, Nat.mod_eq_of_lt (by omega)]
    unfold textSize; omega
  · rw [delta_toNat, show link.sha.toNat = 0x404000 from rfl, Nat.mod_eq_of_lt (by omega),
      ssz_hash_pair.Witness.image_size]
    omega

theorem data_read (p : Val) (hp : p.toNat < 0x200700) : mem.read p = data.read p := by
  rw [images_read p (by omega)]
  unfold dataT
  apply writeSeg_outside
  rw [delta_toNat, show (BitVec.ofNat 64 zero).toNat = 0x210000 from rfl]
  have := p.isLt
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem mem_m (p : Val) : mem.read p = m p := by
  unfold m
  split_ifs with hp
  · exact data_read p hp
  · rfl

theorem table_read (i : Nat) (hi : i < 2080) : m (Ssz.Layout.addr (zero + i)) = ssz_value_level.Witness.tbl i := by
  have v : (Ssz.Layout.addr (zero + i)).toNat = zero + i := by
    show (BitVec.ofNat 64 (zero + i)).toNat = _; rw [toNat_ofNat_lt (by unfold zero; omega)]
  unfold m
  rw [if_neg (by rw [v]; unfold zero; omega), images_read _ (by rw [v]; unfold zero; omega)]
  have e : Ssz.Layout.addr (zero + i) = BitVec.ofNat 64 zero + BitVec.ofNat 64 i := by
    show BitVec.ofNat 64 (zero + i) = _; rw [BitVec.ofNat_add]
  rw [e]
  exact writeSeg_inside _ _ _ _ _ hi (by decide)

theorem zeroTable : ZeroTable m zero := by
  apply Ssz.Proofs.Reference.ZeroTable.zeroTable_of_list m zero _ rfl (by unfold Fits zero; decide)
  intro i hi
  rw [table_read i hi]
  unfold ssz_value_level.Witness.tbl
  have hl : i < Ssz.Reference.ZeroTableBytes.bits.length := by
    rw [Ssz.Proofs.Reference.ZeroTable.bits_length]; exact hi
  rw [List.getElem?_eq_getElem hl]
  rfl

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
        rfl, fun h => by revert h; decide,
        fun _ => ⟨by rw [fields_one]; decide, [⟨1, 0, 0, 0⟩], field_zero,
          fun f hf => by simp at hf; subst hf; rw [nodes_two]; decide, rfl⟩,
        fun h => by revert h; decide, fun _ => by decide, fun _ h => absurd h (by decide)⟩
    · exact ⟨n1, ⟨1, 1, 1, 1, 1, 72, 1, []⟩, node_one, info_one, rfl, rfl, rfl, rfl, rfl,
        rfl, fun h => by revert h; decide, fun h => by revert h; decide,
        fun h => by revert h; decide, fun _ => by decide, fun h => absurd h (by decide)⟩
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

theorem L_eq : L m args = valueLevel (D m args) m 0 ⟨0x200400, 0x200400, 0⟩ := by decide +kernel

theorem span (p : Address) (hp : slotSpan (D m args) m 0 ⟨0x200400, 0x200400, 0⟩ p) :
    0x200400 ≤ p.toNat ∧ p.toNat < 0x200401 := by
  have hn : (D m args).node? 0 = some n0 := node_zero
  simp only [slotSpan, hn, Option.getD_some, Within, n0] at hp
  simpa [formPlace] using hp

theorem entry : spec.entry m args := by
  refine ⟨⟨dvalid, ctxFor⟩, ⟨slotValid, Or.inl L_eq⟩, by decide, by unfold Fits; decide, by decide,
    by unfold Fits; decide, by decide +kernel, by decide +kernel, by decide, by unfold Fits; decide,
    by unfold Apart levelSize; decide, by unfold Apart levelSize; decide, ?_, ?_, ?_, ?_⟩
  · show Apart child levelSize desc (descriptorAt m desc).size ∧ Apart child levelSize ctx 64 ∧
      Apart child levelSize (ctxSha m ctx) 88 ∧ Apart child levelSize (ctxZero m ctx) (65 * 32)
    rw [size_eq, sha_eq, zero_eq]; unfold Apart levelSize child desc ctx zero; decide
  · show Apart level levelSize desc (descriptorAt m desc).size ∧ Apart level levelSize ctx 64 ∧
      Apart level levelSize (ctxSha m ctx) 88 ∧ Apart level levelSize (ctxZero m ctx) (65 * 32)
    rw [size_eq, sha_eq, zero_eq]; unfold Apart levelSize level desc ctx zero; decide
  · intro p hp w
    have := span p hp
    simp only [Within, levelSize, args, child] at w
    omega
  · intro p hp w
    have := span p hp
    simp only [Within, levelSize, args, level] at w
    omega

theorem rsp_eq : env.cpu.regs.get .rsp = rsp := rfl

theorem stack_nat (p : Address) : stack env p ↔ 0x7ffeffa8 ≤ p.toNat ∧ p.toNat < 0x7fff0010 := by
  unfold stack
  rw [show stackLow env = BitVec.ofNat 64 0x7ffeffa8 from rfl, ssz_hash_pair.sub_lt_iff _ _ _ (by decide)]
  rw [show (BitVec.ofNat 64 0x7ffeffa8).toNat = 0x7ffeffa8 from rfl, show env.bound = 104 from rfl]

theorem code_nat (p : Address) (h : code link p) :
    (0x400000 ≤ p.toNat ∧ p.toNat < 0x400000 + textSize) ∨ (0x404000 ≤ p.toNat ∧ p.toNat < 0x404000 + 1200) := by
  rcases h with h | h
  · left; rwa [ssz_hash_pair.sub_lt_iff _ _ _ (by decide)] at h
  · right; rw [ssz_hash_pair.Witness.image_size, ssz_hash_pair.sub_lt_iff _ _ _ (by decide)] at h; exact h

theorem return_zero : mem.readSize .q rsp = 0 := by
  rw [load_congr mem dataT _ (fun j hj => ?_)]
  · rw [load_congr dataT data _ (fun j hj => ?_)]
    · decide
    · unfold dataT
      apply writeSeg_outside
      rw [delta_toNat, show (BitVec.ofNat 64 zero).toNat = 0x210000 from rfl, BitVec.toNat_add,
        toNat_ofNat_lt (by omega)]
      show 2080 ≤ (2 ^ 64 - 0x210000 + (0x7fff0008 + j) % 2 ^ 64) % 2 ^ 64
      omega
  · unfold mem linkedMem
    have v : (rsp + BitVec.ofNat 64 j).toNat = 0x7fff0008 + j := by
      rw [BitVec.toNat_add, toNat_ofNat_lt (by omega)]; show (0x7fff0008 + j) % 2 ^ 64 = _; omega
    have ts : textSize = 0x2e40 := rfl
    rw [writeSeg_outside _ _ _ _ _ (ssz_hash_pair.le_sub_of_outside _ _ _
        (by rw [ssz_hash_pair.Witness.image_size]; decide)
        (by rw [v, ssz_hash_pair.Witness.image_size]; right; show 0x404000 + 1200 ≤ _; omega)),
      writeSeg_outside _ _ _ _ _ (ssz_hash_pair.le_sub_of_outside _ _ _ (by rw [ts]; decide) (by
        rw [v, ts]; right; show 0x400000 + 0x2e40 ≤ _; omega))]

theorem data_range (p : Address) (hp : readable m args p ∨ writable m args p) :
    0x200000 ≤ p.toNat ∧ p.toNat < 0x210820 := by
  rcases hp with r | w
  · rcases r with sh | sl | ix | sp
    · simp only [sharedReads, descriptorBytes, args] at sh
      rw [size_eq, sha_eq, zero_eq] at sh
      simp only [Within, desc, ctx, zero] at sh
      omega
    · simp only [Within, args, level, levelSize] at sl; omega
    · simp only [Within, args, index] at ix; omega
    · have := span p sp; omega
  · rcases w with c | wb
    · simp only [Within, args, child, levelSize] at c; omega
    · simp only [walkBytes, Within, args, level] at wb; omega

theorem admissible : machine.admissible env m args := by
  refine ⟨{
    valid := ssz_hash_pair.Witness.valid
    loaded := linked_loaded link ssz_hash_pair.Witness.valid dataT
    live := rfl
    pc := rfl
    memory := mem_m
    argCount := by decide
    argFit := by decide
    argValues := ?argValues
    direction := rfl
    aligned := by decide
    stackFits := by decide
    returnCanonical := by rw [show env.cpu.mem = mem from rfl, rsp_eq, return_zero]; decide
    stackApart := ?stackApart
    dataApart := ?dataApart
    codePerm := fun _ _ => ⟨trivial, trivial⟩
    stackPerm := fun _ _ => ⟨trivial, trivial⟩
    readPerm := fun _ _ => trivial
    writePerm := fun _ _ => ⟨trivial, trivial⟩ }, rfl⟩
  case argValues =>
    intro i hi
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
    | 3, _ => rfl
  case stackApart =>
    intro p hp
    rw [stack_nat] at hp
    refine ⟨fun c => ?_, fun r => ?_, fun w => ?_⟩
    · have ts : textSize = 0x2e40 := rfl
      rcases code_nat p c with c | c <;> omega
    · have := data_range p (Or.inl r); omega
    · have := data_range p (Or.inr w); omega
  case dataApart =>
    intro p hp c
    have ts : textSize = 0x2e40 := rfl
    have c := code_nat p c
    have := data_range p (Or.inr hp)
    rcases c with c | c <;> omega

/-- Non-vacuity: an entry exists that meets the entry conditions and the admissible
assumptions of the x86-64 machine of `ssz_child_level`. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨env, m, args, entry, admissible⟩

end Witness

end Ssz.X86_64.ssz_child_level
