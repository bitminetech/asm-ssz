import SszProofs.X86_64.ssz_verify_merkle_proof.Equal
import SszProofs.X86_64.ssz_hash_pair.Witness

/-! Non-vacuity of the `ssz_verify_merkle_proof` contract on x86-64: one concrete
entry (generalized index 2, a branch of one node) meets the contract's entry
conditions and the admissible assumptions of `machine`. -/
namespace Ssz.X86_64.ssz_verify_merkle_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.VerifyMerkleProof

namespace Witness

def leaf : Nat := 0x10000
def root : Nat := 0x10020
def gindex : Nat := 0x10040
def branch : Nat := 0x20000
def valid : Nat := 0x30000
def rsp : Val := 0x7fff0008

def link : Link := ⟨0x400000, 0x404000⟩

def data : Mem :=
  (((Mem.empty.writeSize .q (BitVec.ofNat 64 gindex) 2).writeSize .q (BitVec.ofNat 64 branch) 56).writeSize .q
    (BitVec.ofNat 64 (branch + 8)) 24).writeSize .q (BitVec.ofNat 64 (branch + 16)) 1

def mem : Mem := linkedMem link data

def regs : Regs :=
  ((((((({} : Regs).set .rdi (BitVec.ofNat 64 leaf)).set .rsi (BitVec.ofNat 64 branch)).set .rdx
    (BitVec.ofNat 64 gindex)).set .rcx (BitVec.ofNat 64 root)).set .r8 (BitVec.ofNat 64 valid)).set .rsp rsp)

def cpu : Cpu := { regs := regs, rip := link.base + BitVec.ofNat 64 verify_merkle_proof.offset, mem := mem }

def env : Env := ⟨link, cpu, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 704⟩

def m : Bytes := mem.read

def args : Args := ⟨leaf, branch, gindex, root, valid⟩

theorem valid_link : link.Valid := ssz_hash_pair.Witness.valid

theorem data_read (p : Val) (hp : p.toNat < 0x400000) : mem.read p = data.read p := by
  unfold mem linkedMem
  have := p.isLt
  rw [writeSeg_outside _ _ _ _ _ ?_, writeSeg_outside _ _ _ _ _ ?_]
  · rw [delta_toNat, show link.base.toNat = 0x400000 from rfl, Nat.mod_eq_of_lt (by omega)]
    unfold textSize; omega
  · rw [delta_toNat, show link.sha.toNat = 0x404000 from rfl, Nat.mod_eq_of_lt (by omega),
      ssz_hash_pair.Witness.image_size]
    omega

theorem u64_data (x : Nat) (hx : x + 8 ≤ 0x400000) : u64At m x = (data.readSize .q (BitVec.ofNat 64 x)).toNat := by
  have r := u64_read m mem (fun _ => rfl) x
  rw [load_congr mem data _ (fun j hj => by
    rw [← BitVec.ofNat_add]; exact data_read _ (by rw [toNat_ofNat_lt (by omega)]; omega))] at r
  rw [r, toNat_ofNat_lt]
  exact ssz_hash_pair.readLE_lt m x 8

theorem offset_eq : branchOffset m branch = 24 := by
  unfold branchOffset; rw [u64_data _ (by decide)]; decide
theorem count_eq : branchCount m branch = 1 := by
  unfold branchCount; rw [u64_data _ (by decide)]; decide
theorem size_eq' : branchSize m branch = 56 := by
  unfold branchSize; rw [u64_data _ (by decide)]; decide

theorem entry : spec.entry m args := by
  have o := offset_eq
  have c := count_eq
  have s := size_eq'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_4 =>
    show BranchHeader m branch
    unfold BranchHeader; rw [o, c, s]; try (unfold Fits branch; decide)
  case refine_10 =>
    show Apart valid 8 branch (branchSize m branch)
    rw [s]; unfold Apart valid branch; decide
  all_goals (simp only [Fits, RootBuffer, GindexBuffer, Apart, args, leaf, root, gindex, valid]; try decide)

theorem rsp_eq : env.cpu.regs.get .rsp = rsp := rfl

theorem stack_nat (p : Address) : stack env p ↔ 0x7ffefd50 ≤ p.toNat ∧ p.toNat < 0x7fff0010 := by
  unfold stack
  rw [show stackLow env = BitVec.ofNat 64 0x7ffefd50 from rfl, ssz_hash_pair.sub_lt_iff _ _ _ (by decide)]
  rw [show (BitVec.ofNat 64 0x7ffefd50).toNat = 0x7ffefd50 from rfl, show env.bound = 704 from rfl]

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
    rw [writeSeg_outside _ _ _ _ _ (ssz_hash_pair.le_sub_of_outside _ _ _ (by rw [ssz_hash_pair.Witness.image_size]; decide)
        (by rw [v, ssz_hash_pair.Witness.image_size]; right; show 0x404000 + 1200 ≤ _; omega)),
      writeSeg_outside _ _ _ _ _ (ssz_hash_pair.le_sub_of_outside _ _ _ (by rw [ts]; decide) (by
        rw [v, ts]; right; show 0x400000 + 0x2e40 ≤ _; omega))]

/-- The readable and writable bytes of the witness lie in `[0x10000, 0x30008)`. -/
theorem data_range (p : Address) (hp : readable m args p ∨ writable m args p) :
    0x10000 ≤ p.toNat ∧ p.toNat < 0x30008 := by
  rcases hp with r | w
  · simp only [readable, branchBytes, args] at r
    rw [offset_eq, count_eq] at r
    simp only [Within, leaf, root, gindex, branch] at r
    omega
  · simp only [writable, Within, args, valid] at w; omega

theorem admissible : machine.admissible env m args := by
  have ts : textSize = 0x2e40 := rfl
  refine ⟨{
    valid := valid_link
    loaded := linked_loaded link valid_link data
    live := rfl
    pc := rfl
    memory := fun _ => rfl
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
    | 4, _ => rfl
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
assumptions of the x86-64 machine of `ssz_verify_merkle_proof`. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨env, m, args, entry, admissible⟩

end Witness

end Ssz.X86_64.ssz_verify_merkle_proof
