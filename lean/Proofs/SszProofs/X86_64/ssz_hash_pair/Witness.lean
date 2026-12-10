import SszProofs.X86_64.Witness
import SszProofs.X86_64.ssz_hash_pair.Equal

/-! Non-vacuity of the `ssz_hash_pair` contract on x86-64: one concrete entry meets
the contract's entry conditions and the admissible assumptions of `machine`. -/
namespace Ssz.X86_64.ssz_hash_pair
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.HashPair

theorem sub_lt_iff (p c : Val) (n : Nat) (h : c.toNat + n ≤ 2 ^ 64) :
    (p - c).toNat < n ↔ c.toNat ≤ p.toNat ∧ p.toNat < c.toNat + n := by
  rw [delta_toNat]
  have := p.isLt
  constructor
  · intro d
    by_cases lo : c.toNat ≤ p.toNat
    · rw [show 2 ^ 64 - c.toNat + p.toNat = (p.toNat - c.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)] at d
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at d
      omega
  · intro ⟨lo, hi⟩
    rw [show 2 ^ 64 - c.toNat + p.toNat = (p.toNat - c.toNat) + 2 ^ 64 by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
    omega

theorem le_sub_of_outside (p c : Val) (n : Nat) (h : c.toNat + n ≤ 2 ^ 64)
    (out : p.toNat < c.toNat ∨ c.toNat + n ≤ p.toNat) : n ≤ (p - c).toNat := by
  by_contra d
  have := (sub_lt_iff p c n h).mp (by omega)
  omega

theorem readLE_lt (m : Bytes) : ∀ (a n : Nat), readLE m a n < 256 ^ n
  | _, 0 => by simp [readLE]
  | a, n + 1 => by
    have := readLE_lt m (a + 1) n
    have b : (byteAt m a).toNat < 256 := (byteAt m a).toNat_lt
    rw [readLE, Nat.pow_succ]
    omega

namespace Witness

def ctx : Nat := 0x10000
def shaAddr : Nat := 0x20000
def left : Nat := 0x30000
def right : Nat := 0x30020
def out : Nat := 0x30040
def rsp : Val := 0x7fff0008

def link : Link := ⟨0x400000, 0x404000⟩

def data : Mem :=
  (((Mem.empty.writeSize .q (BitVec.ofNat 64 (ctx + 32)) (BitVec.ofNat 64 shaAddr)).writeSize .q
    (BitVec.ofNat 64 shaAddr) 88).writeSize .q (BitVec.ofNat 64 (shaAddr + 8)) 24).writeSize .q
    (BitVec.ofNat 64 (shaAddr + 16)) 64

def mem : Mem := linkedMem link data

def regs : Regs :=
  (((((({} : Regs).set .rdi (BitVec.ofNat 64 ctx)).set .rsi (BitVec.ofNat 64 left)).set .rdx
    (BitVec.ofNat 64 right)).set .rcx (BitVec.ofNat 64 out)).set .rsp rsp)

def cpu : Cpu := { regs := regs, rip := link.base + BitVec.ofNat 64 hash_pair.offset, mem := mem }

def env : Env := ⟨link, cpu, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 576⟩

def m : Bytes := mem.read

def args : Args := ⟨ctx, left, right, out⟩

theorem image_size : Crypto.X86_64.image.size = 1200 := by decide +kernel

theorem valid : link.Valid where
  text := by decide
  sha := by rw [image_size]; decide
  apart := by left; decide
  canonicalText j hj := canonical_of_lt _ (by
    rw [BitVec.toNat_add, toNat_ofNat_lt (by unfold textSize at hj; omega)]
    unfold textSize at hj
    show (0x400000 + j) % 2 ^ 64 < 2 ^ 47
    omega)
  canonicalSha j hj := canonical_of_lt _ (by
    rw [image_size] at hj
    rw [BitVec.toNat_add, toNat_ofNat_lt (by omega)]
    show (0x404000 + j) % 2 ^ 64 < 2 ^ 47
    omega)
  reach := by decide

/-- A data byte below the code reads from the data memory. -/
theorem data_read (p : Val) (hp : p.toNat < 0x400000) : mem.read p = data.read p := by
  unfold mem linkedMem
  have := p.isLt
  rw [writeSeg_outside _ _ _ _ _ ?_, writeSeg_outside _ _ _ _ _ ?_]
  · rw [delta_toNat, show link.base.toNat = 0x400000 from rfl, Nat.mod_eq_of_lt (by omega)]
    unfold textSize; omega
  · rw [delta_toNat, show link.sha.toNat = 0x404000 from rfl, Nat.mod_eq_of_lt (by omega), image_size]
    omega

theorem u64_data (x : Nat) (hx : x + 8 ≤ 0x400000) : u64At m x = (data.readSize .q (BitVec.ofNat 64 x)).toNat := by
  have r := u64_read m mem (fun _ => rfl) x
  rw [load_congr mem data _ (fun j hj => by
    rw [← BitVec.ofNat_add]; exact data_read _ (by rw [toNat_ofNat_lt (by omega)]; omega))] at r
  rw [r, toNat_ofNat_lt]
  have := readLE_lt m x 8
  exact this

theorem sha_eq : sha m args = shaAddr := by
  unfold sha ctxSha
  rw [u64_data _ (by decide)]
  decide

theorem entry : spec.entry m args := by
  have s := sha_eq
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_2 =>
    rw [s]
    refine ⟨by decide, by unfold Fits; decide, ?_, ?_, ?_⟩
    · rw [u64_data _ (by decide)]; decide
    · rw [u64_data _ (by decide)]; decide
    · rw [u64_data _ (by decide)]; decide
  all_goals (try rw [s]); (simp only [Fits, RootBuffer, Apart, args, ctx, left, right, out, shaAddr]; decide)

theorem rsp_eq : env.cpu.regs.get .rsp = rsp := rfl

/-- The stack region of the witness in numbers. -/
theorem stack_nat (p : Address) : stack env p ↔ 0x7ffefdd0 ≤ p.toNat ∧ p.toNat < 0x7fff0010 := by
  unfold stack
  rw [show stackLow env = BitVec.ofNat 64 0x7ffefdd0 from rfl, sub_lt_iff _ _ _ (by decide)]
  rw [show (BitVec.ofNat 64 0x7ffefdd0).toNat = 0x7ffefdd0 from rfl, show env.bound = 576 from rfl]

theorem code_nat (p : Address) (h : code link p) :
    (0x400000 ≤ p.toNat ∧ p.toNat < 0x400000 + textSize) ∨ (0x404000 ≤ p.toNat ∧ p.toNat < 0x404000 + 1200) := by
  rcases h with h | h
  · left; rwa [sub_lt_iff _ _ _ (by decide)] at h
  · right; rw [image_size, sub_lt_iff _ _ _ (by decide)] at h; exact h

theorem return_zero : mem.readSize .q rsp = 0 := by
  rw [load_congr mem data _ (fun j hj => ?_)]
  · decide
  · unfold mem linkedMem
    have v : (rsp + BitVec.ofNat 64 j).toNat = 0x7fff0008 + j := by
      rw [BitVec.toNat_add, toNat_ofNat_lt (by omega)]; show (0x7fff0008 + j) % 2 ^ 64 = _; omega
    have ts : textSize = 0x2e40 := rfl
    rw [writeSeg_outside _ _ _ _ _ (le_sub_of_outside _ _ _ (by rw [image_size]; decide) (by
        rw [v, image_size]; right; show 0x404000 + 1200 ≤ _; omega)),
      writeSeg_outside _ _ _ _ _ (le_sub_of_outside _ _ _ (by rw [ts]; decide) (by
        rw [v, ts]; right; show 0x400000 + 0x2e40 ≤ _; omega))]

theorem admissible : machine.admissible env m args := by
  have s := sha_eq
  have ts : textSize = 0x2e40 := rfl
  refine ⟨{
    valid := valid
    loaded := linked_loaded link valid data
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
  case stackApart =>
    intro p hp
    rw [stack_nat] at hp
    refine ⟨fun c => ?_, fun r => ?_, fun w => ?_⟩
    · rcases code_nat p c with c | c <;> omega
    · simp only [readable, s] at r; simp only [Within, args, ctx, left, right, shaAddr] at r; omega
    · simp only [writable, s] at w; simp only [Within, args, out, shaAddr] at w; omega
  case dataApart =>
    intro p w c
    have c := code_nat p c
    simp only [writable, s] at w; simp only [Within, args, out, shaAddr] at w
    rcases c with c | c <;> omega

/-- Non-vacuity: an entry exists that meets the entry conditions and the admissible
assumptions of the x86-64 machine of `ssz_hash_pair`. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ machine.admissible e m a :=
  ⟨env, m, args, entry, admissible⟩

end Witness

end Ssz.X86_64.ssz_hash_pair
