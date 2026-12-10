import SszProofs.X86_64.ssz_get_generalized_index.Public
import SszProofs.X86_64.ssz_hash_pair.Witness

/-! Non-vacuity of the `ssz_get_generalized_index` contract on x86-64: one concrete
entry meets the contract's entry conditions and the admissible assumptions of
`machine`.

Placement: the asm-ssz text at 0x400000, the SHA-256 image at 0x404000, a
descriptor of one `Boolean` node at 0x200000 (120 bytes), an empty `Path` at
0x200100, `gindex` at 0x200200, RSP = 0x7fff0008 with a 96 byte stack region. -/
namespace Ssz.X86_64.ssz_get_generalized_index
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.GetGeneralizedIndex

namespace Witness

def desc : Nat := 0x200000
def path : Nat := 0x200100
def gindex : Nat := 0x200200
def rsp : Val := 0x7fff0008

def link : Link := ⟨0x400000, 0x404000⟩

/-- The descriptor (size 120, nodes at 48, one node, fields at 120, no fields, root 0;
node 0 is a `Boolean` of size 1) and the `Path` header (size 24, steps at 24, no step). -/
def data : Mem :=
  { bytes := [(0x200000, 120), (0x200008, 48), (0x200010, 1), (0x200018, 120), (0x200030, 2), (0x200048, 1),
      (0x200050, 1), (0x200058, 1), (0x200060, 1), (0x200068, 1), (0x200070, 0x48), (0x200071, 1),
      (0x200100, 24), (0x200108, 24)] }

def mem : Mem := linkedMem link data

/-- The contract memory: the data bytes below the code, the machine memory above. -/
def m : Bytes := fun p => if p.toNat < 0x400000 then data.read p else mem.read p

def regs : Regs :=
  (((({} : Regs).set .rdi (BitVec.ofNat 64 desc)).set .rsi (BitVec.ofNat 64 path)).set .rdx
    (BitVec.ofNat 64 gindex)).set .rsp rsp

def cpu : Cpu := { regs := regs, rip := link.base + BitVec.ofNat 64 gi.offset, mem := mem }

def env : Env := ⟨link, cpu, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 96⟩

def args : Args := ⟨desc, path, gindex⟩

theorem data_read (p : Val) (hp : p.toNat < 0x400000) : mem.read p = data.read p := by
  unfold mem linkedMem
  have := p.isLt
  rw [writeSeg_outside _ _ _ _ _ ?_, writeSeg_outside _ _ _ _ _ ?_]
  · rw [delta_toNat, show link.base.toNat = 0x400000 from rfl, Nat.mod_eq_of_lt (by omega)]
    unfold textSize; omega
  · rw [delta_toNat, show link.sha.toNat = 0x404000 from rfl, Nat.mod_eq_of_lt (by omega),
      ssz_hash_pair.Witness.image_size]
    omega

theorem mem_m (p : Val) : mem.read p = m p := by
  unfold m
  split_ifs with hp
  · exact data_read p hp
  · rfl

theorem nodes_one : (descriptorAt m desc).nodesCount = 1 := by decide +kernel

theorem node_zero : (descriptorAt m desc).node? 0 = some ⟨2, 0, 0, 1, 1, 1, 1, 1, 328⟩ := by decide +kernel

theorem node_only (i : Nat) (n : TypeNode) (hn : (descriptorAt m desc).node? i = some n) :
    n = ⟨2, 0, 0, 1, 1, 1, 1, 1, 328⟩ := by
  have hi : i < 1 := by
    unfold Descriptor.node? at hn
    split at hn
    · rename_i h; rw [nodes_one] at h; exact h
    · cases hn
  have : i = 0 := by omega
  subst this
  rw [node_zero] at hn; cases hn; rfl

theorem info_zero : Builder.info (descriptorAt m desc) (descriptorAt m desc).fuel 0 = some ⟨1, 1, 1, 1, 1, 72, 1, []⟩ := by
  decide +kernel

theorem size_eq : (descriptorAt m desc).size = 120 := by decide +kernel
theorem offset_eq : pathOffset m path = 24 := by decide +kernel
theorem count_eq : pathCount m path = 0 := by decide +kernel
theorem psize_eq : pathSize m path = 24 := by decide +kernel

theorem dvalid : DescriptorValid m desc := by
  unfold DescriptorValid
  refine ⟨by decide, by unfold Fits; decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [nodes_one] at hi
    have : i = 0 := by omega
    subst this
    exact ⟨⟨2, 0, 0, 1, 1, 1, 1, 1, 328⟩, ⟨1, 1, 1, 1, 1, 72, 1, []⟩, node_zero, info_zero, rfl, rfl, rfl, rfl, rfl,
      rfl, fun h => by revert h; decide, fun h => by revert h; decide, fun h => by revert h; decide,
      fun _ => by decide, fun h => absurd h (by decide)⟩
  · exact ⟨⟨1, 1, 1, 1, 1, 72, 1, []⟩, info_zero, by decide⟩
  · exact ⟨.bool, by rfl, rfl⟩
  · refine ⟨?_, ?_⟩
    · intro i _ n hn hk
      have e := node_only i n hn; subst e; revert hk; decide
    · intro i n hn hk
      have e := node_only i n hn; subst e; revert hk; decide

theorem entry : spec.entry m args := by
  refine ⟨dvalid, ?_, ?_, ?_, ?_⟩
  · show PathHeader m path
    unfold PathHeader
    rw [offset_eq, count_eq, psize_eq]
    unfold Fits path; decide
  · show GindexBuffer gindex
    unfold GindexBuffer Fits gindex; decide
  · show Apart gindex 8 desc (descriptorAt m desc).size
    rw [size_eq]; unfold Apart gindex desc; decide
  · show Apart gindex 8 path (pathSize m path)
    rw [psize_eq]; unfold Apart gindex path; decide

theorem rsp_eq : env.cpu.regs.get .rsp = rsp := rfl

theorem stack_nat (p : Address) : stack env p ↔ 0x7ffeffb0 ≤ p.toNat ∧ p.toNat < 0x7fff0010 := by
  unfold stack
  rw [show stackLow env = BitVec.ofNat 64 0x7ffeffb0 from rfl, ssz_hash_pair.sub_lt_iff _ _ _ (by decide)]
  rw [show (BitVec.ofNat 64 0x7ffeffb0).toNat = 0x7ffeffb0 from rfl, show env.bound = 96 from rfl]

theorem code_nat (p : Address) (h : code link p) :
    (0x400000 ≤ p.toNat ∧ p.toNat < 0x400000 + textSize) ∨ (0x404000 ≤ p.toNat ∧ p.toNat < 0x404000 + 1200) := by
  rcases h with h | h
  · left; rwa [ssz_hash_pair.sub_lt_iff _ _ _ (by decide)] at h
  · right; rw [ssz_hash_pair.Witness.image_size, ssz_hash_pair.sub_lt_iff _ _ _ (by decide)] at h; exact h

theorem return_zero : mem.readSize .q rsp = 0 := by
  rw [load_congr mem data _ (fun j hj => ?_)]
  · decide
  · unfold mem linkedMem
    have v : (rsp + BitVec.ofNat 64 j).toNat = 0x7fff0008 + j := by
      rw [BitVec.toNat_add, toNat_ofNat_lt (by omega)]; show (0x7fff0008 + j) % 2 ^ 64 = _; omega
    have ts : textSize = 0x2e40 := rfl
    rw [writeSeg_outside _ _ _ _ _ (ssz_hash_pair.le_sub_of_outside _ _ _
        (by rw [ssz_hash_pair.Witness.image_size]; decide)
        (by rw [v, ssz_hash_pair.Witness.image_size]; right; show 0x404000 + 1200 ≤ _; omega)),
      writeSeg_outside _ _ _ _ _ (ssz_hash_pair.le_sub_of_outside _ _ _ (by rw [ts]; decide) (by
        rw [v, ts]; right; show 0x400000 + 0x2e40 ≤ _; omega))]

/-- The readable and writable bytes of the witness lie in `[0x200000, 0x200208)`. -/
theorem data_range (p : Address) (hp : readable m args p ∨ writable m args p) :
    0x200000 ≤ p.toNat ∧ p.toNat < 0x200208 := by
  rcases hp with r | w
  · simp only [readable, descriptorBytes, args] at r
    rw [size_eq, offset_eq, count_eq] at r
    simp only [Within, desc, path] at r
    omega
  · simp only [writable, Within, args, gindex] at w; omega

theorem admissible : machine.admissible env m args := by
  have ts : textSize = 0x2e40 := rfl
  refine ⟨{
    valid := ssz_hash_pair.Witness.valid
    loaded := linked_loaded link ssz_hash_pair.Witness.valid data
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
  case stackApart =>
    intro p hp
    rw [stack_nat] at hp
    refine ⟨fun c => ?_, fun r => ?_, fun w => ?_⟩
    · rcases code_nat p c with c | c <;> omega
    · have := data_range p (Or.inl r); omega
    · have := data_range p (Or.inr w); omega
  case dataApart =>
    intro p hp c
    have c := code_nat p c
    have := data_range p (Or.inr hp)
    rcases c with c | c <;> omega

/-- Non-vacuity: an entry exists that meets the entry conditions and the admissible
assumptions of the x86-64 machine of `ssz_get_generalized_index`. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨env, m, args, entry, admissible⟩

end Witness

end Ssz.X86_64.ssz_get_generalized_index
