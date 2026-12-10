import SszProofs.X86_64.ssz_deserialize_size.Entry
import SszProofs.X86_64.ssz_level_root.Witness

/-! A concrete x86-64 entry with a one-field Boolean container and its one-byte encoding. -/
namespace Ssz.X86_64.DeSer.Witness

open X86 Ssz.Layout Ssz.Contract.DeserializeSize Ssz.Contract.L2 Ssz.X86_64.Machine
open Ssz.X86_64.ssz_level_root.Witness (desc rsp link code_nat work size_eq)

set_option maxRecDepth 100000

def size : Nat := 0x200a00
def serialized : Nat := 0x200a10
abbrev scratch : Nat := work

def header : List (Val × BitVec 8) :=
  [(BitVec.ofNat 64 serialized, 32), (BitVec.ofNat 64 (serialized + 8), 24),
    (BitVec.ofNat 64 (serialized + 16), 1)]

def data : Mem := { bytes := header ++ ssz_level_root.Witness.data.bytes }
def dataT : Mem := { bytes := header ++ ssz_level_root.Witness.dataT.bytes }
def mem : Mem := linkedMem link dataT
def m : Bytes := fun p => if p.toNat < 0x200b00 then data.read p else mem.read p

def regs : Regs :=
  (((((({} : Regs).set .rdi (BitVec.ofNat 64 desc)).set .rsi (BitVec.ofNat 64 serialized)).set .rdx
    (BitVec.ofNat 64 scratch)).set .rcx (BitVec.ofNat 64 size)).set .rsp rsp)

def cpu : Cpu := { regs := regs, rip := link.base + BitVec.ofNat 64 dsz.offset, mem := mem }
def env : Env := ⟨link, cpu, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 4000⟩
def a0 : Args := ⟨desc, serialized, scratch, size⟩

theorem bytes_header (p : Val) (hp : p.toNat < serialized) :
    header.find? (fun x => x.1 == p) = none := by
  unfold header
  have nd (k : Nat) (hk : k ≤ 16) : (BitVec.ofNat 64 (serialized + k) == p) = false := by
    apply beq_eq_false_iff_ne.mpr
    intro h
    have eq := congrArg BitVec.toNat h
    rw [toNat_ofNat_lt (by unfold serialized; omega)] at eq
    omega
  have h0 : (BitVec.ofNat 64 serialized == p) = false := by
    simpa only [Nat.add_zero] using nd 0 (by decide)
  simp [h0, nd 8 (by decide), nd 16 (by decide)]

theorem descriptor_agree :
    Ssz.Proofs.Reference.Frame.AgreeOn (descriptorBytes ssz_level_root.Witness.m desc)
      ssz_level_root.Witness.m m := by
  intro p hp
  have hs : Within desc (descriptorAt ssz_level_root.Witness.m desc).size p := hp
  rw [size_eq] at hs
  unfold Within desc at hs
  symm
  change (if p.toNat < 0x200b00 then ssz_level_root.Witness.data.read p else
    ssz_level_root.Witness.mem.read p) = _
  rw [if_pos (by omega), m, if_pos (by omega)]
  unfold data Mem.read
  rw [List.find?_append, bytes_header p (by unfold serialized; omega)]
  rfl

theorem ds_eq : (descriptorAt m desc).size = 224 := by decide +kernel
theorem ss_eq : scratchSize m scratch = 512 := by decide +kernel
theorem header_eq :
    byteListSize m serialized = 32 ∧ byteListOffset m serialized = 24 ∧ byteListCount m serialized = 1 := by
  decide +kernel

theorem entry : spec.entry m a0 := by
  refine ⟨Ssz.Proofs.Reference.Frame.descriptorValid_frame ssz_level_root.Witness.dvalid descriptor_agree,
    ?_, ?_, by decide, by unfold Fits; decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show ByteListHeader m serialized
    unfold ByteListHeader Fits
    rw [header_eq.1, header_eq.2.1, header_eq.2.2]
    decide
  · show ScratchBuffer m scratch
    unfold ScratchBuffer Fits
    rw [ss_eq]
    decide
  · show Apart size 8 scratch (scratchSize m scratch)
    rw [ss_eq]; unfold Apart; decide
  · show Apart size 8 desc (descriptorAt m desc).size
    rw [ds_eq]; unfold Apart; decide
  · show Apart size 8 serialized (byteListSize m serialized)
    rw [header_eq.1]; unfold Apart; decide
  · show Apart scratch (scratchSize m scratch) desc (descriptorAt m desc).size
    rw [ss_eq, ds_eq]; unfold Apart; decide
  · show Apart scratch (scratchSize m scratch) serialized (byteListSize m serialized)
    rw [ss_eq, header_eq.1]; unfold Apart; decide
  · show serialized + byteListOffset m serialized + byteListCount m serialized ≤ 2 ^ 56
    rw [header_eq.2.1, header_eq.2.2]; decide
  · show desc + (descriptorAt m desc).size < 2 ^ 64
    rw [ds_eq]; decide

theorem rsp_eq : env.cpu.regs.get .rsp = rsp := rfl

theorem stack_nat (p : Address) : stack env p ↔ 0x7ffef070 ≤ p.toNat ∧ p.toNat < 0x7fff0010 := by
  unfold stack
  rw [show stackLow env = BitVec.ofNat 64 0x7ffef070 from rfl, ssz_hash_pair.sub_lt_iff _ _ _ (by decide)]
  rw [show (BitVec.ofNat 64 0x7ffef070).toNat = 0x7ffef070 from rfl, show env.bound = 4000 from rfl]

theorem data_range (p : Address) (hp : readable m a0 p ∨ writable m a0 p) :
    0x200000 ≤ p.toNat ∧ p.toNat < 0x200b00 := by
  rcases hp with (d | h | s | q) | (w | w)
  · change Within desc (descriptorAt m desc).size p at d
    rw [ds_eq] at d
    unfold Within desc at d
    omega
  · simp only [Within, a0, serialized] at h
    omega
  · change Within (serialized + byteListOffset m serialized) (byteListCount m serialized) p at s
    rw [header_eq.2.1, header_eq.2.2] at s
    unfold Within serialized at s
    omega
  · simp only [Within, a0, scratch, work] at q
    omega
  · simp only [Within, a0, size] at w
    omega
  · change Within scratch (scratchSize m scratch) p at w
    rw [ss_eq] at w
    unfold Within scratch work at w
    omega

theorem mem_m (p : Val) : mem.read p = m p := by
  unfold m
  split_ifs with hp
  · unfold mem linkedMem
    have := p.isLt
    rw [writeSeg_outside _ _ _ _ _ ?_, writeSeg_outside _ _ _ _ _ ?_]
    · unfold data dataT Mem.read
      rw [List.find?_append, List.find?_append]
      cases header.find? (fun x => x.1 == p) with
      | none =>
        exact (ssz_level_root.Witness.images_read p (by omega)).symm.trans
          (ssz_level_root.Witness.data_read p hp)
      | some x => rfl
    · rw [delta_toNat, show link.base.toNat = 0x400000 from rfl, Nat.mod_eq_of_lt (by omega)]
      unfold textSize
      omega
    · rw [delta_toNat, show link.sha.toNat = 0x404000 from rfl, Nat.mod_eq_of_lt (by omega),
        ssz_hash_pair.Witness.image_size]
      omega
  · rfl

theorem return_zero : mem.readSize .q rsp = 0 := by decide +kernel

theorem admissible : machine.admissible env m a0 := by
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
assumptions of `machine`, the x86-64 machine of `ssz_deserialize_size`. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨env, m, a0, entry, admissible⟩


end Ssz.X86_64.DeSer.Witness
