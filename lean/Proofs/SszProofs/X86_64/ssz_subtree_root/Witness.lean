import SszProofs.X86_64.ssz_level_root.Witness

/-! Non-vacuity of the `ssz_subtree_root` contract on x86-64: one concrete entry meets the
contract's entry conditions and the admissible assumptions of the contract machine
`Sub.machineAt (spec.stackBound .x86_64)`.

The memory and placement are those of `ssz_level_root.Witness` (descriptor of a container
with one `Boolean` field at 0x200000, `Ctx` at 0x200200, `sha` header at 0x200300, the value
at 0x200400, `level` at 0x200500, work area at 0x200800 with size word 512, `out` at
0x200a00, the 65 zero roots at 0x210000); the `Range` at 0x200600 holds lo 0 and depth 0.
RSP = 0x7fff0008 with the 5760-byte stack region. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 Ssz.Reference MerkleRec

namespace Witness

open Ssz.X86_64.ssz_level_root.Witness (desc ctx level work out zero rsp link data dataT mem m mem_m zeroTable
  dvalid ctxFor sha_eq zero_eq info_zero ws_eq code_nat return_zero)

def range : Nat := 0x200600

def regs : Regs :=
  (((((({} : Regs).set .rdi (BitVec.ofNat 64 ctx)).set .rsi (BitVec.ofNat 64 level)).set .rdx
    (BitVec.ofNat 64 range)).set .rcx (BitVec.ofNat 64 work)).set .r8 (BitVec.ofNat 64 out)).set .rsp rsp

def cpu : Cpu := { regs := regs, rip := link.base + BitVec.ofNat 64 subtree_root.offset, mem := mem }

def env : Env := ⟨link, cpu, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 5760⟩

def args : Args := ⟨ctx, level, range, work, out, desc, 0, ⟨0x200400, 0x200400, 0⟩⟩

theorem slotValid : SlotValid (D m args) m 0 ⟨0x200400, 0x200400, 0⟩ :=
  ssz_level_root.Witness.slotValid

theorem L_eq : L m args = valueLevel (D m args) m 0 ⟨0x200400, 0x200400, 0⟩ :=
  ssz_level_root.Witness.L_eq

theorem span (p : Address) (hp : slotSpan (D m args) m 0 ⟨0x200400, 0x200400, 0⟩ p) :
    0x200400 ≤ p.toNat ∧ p.toNat < 0x200401 :=
  ssz_level_root.Witness.span p hp

theorem need_le : workNeed (D m args) 0 ≤ 512 := ssz_level_root.Witness.need_le

theorem depth_zero : depth m args = 0 := by decide +kernel
theorem lo_zero : lo m args = 0 := by decide +kernel

theorem entry : spec.entry m args := by
  have shared : ∀ w n, (w + n ≤ 0x200000 ∨ 0x210820 ≤ w) ∨ (0x200100 ≤ w ∧ w + n ≤ 0x200200) ∨
      (0x200400 ≤ w ∧ w + n ≤ 0x210000 ∧ (w + n ≤ 0x200300 ∨ 0x200358 ≤ w)) ∨ (0x200240 ≤ w ∧ w + n ≤ 0x200300) →
      ApartFromShared m ctx desc w n := by
    intro w n h
    show Apart w n desc (descriptorAt m desc).size ∧ Apart w n ctx 64 ∧
      Apart w n (ctxSha m ctx) 88 ∧ Apart w n (ctxZero m ctx) (65 * 32)
    rw [ssz_level_root.Witness.size_eq, sha_eq, zero_eq]; unfold Apart desc ctx zero; omega
  refine ⟨⟨dvalid, ctxFor⟩, ⟨slotValid, Or.inl L_eq⟩, by decide, by unfold Fits; decide, by decide,
    by show range + 16 ≤ 2 ^ 64; decide, by rw [depth_zero]; exact Nat.zero_le _, Or.inl (by rw [lo_zero]; exact Nat.zero_mod _),
    ⟨by decide, by show workNeed (D m args) 0 ≤ workSize m work; rw [ws_eq]; exact need_le,
      by show Fits work (workSize m work); rw [ws_eq]; unfold Fits work; decide⟩,
    by show RootBuffer out; unfold RootBuffer Fits out; decide, ?_, ?_, by unfold Apart levelSize; decide, ?_,
    by show Apart out 32 range 16; unfold Apart out range; decide, ?_,
    shared out 32 (by unfold out; omega), shared level levelSize (by unfold level levelSize; omega), ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show Apart work (workSize m work) out 32
    rw [ws_eq]; unfold Apart work out; decide
  · show Apart work (workSize m work) level levelSize
    rw [ws_eq]; unfold Apart work level levelSize; decide
  · show Apart work (workSize m work) range 16
    rw [ws_eq]; unfold Apart work range; decide
  · show ApartFromShared m ctx desc work (workSize m work)
    rw [ws_eq]; exact shared _ _ (by unfold work; omega)
  · intro p hp w
    have := span p hp
    simp only [Within, args] at w; rw [ws_eq] at w; unfold work at w
    omega
  · intro p hp w
    have := span p hp
    simp only [Within, args, out] at w
    omega
  · intro p hp w
    have := span p hp
    simp only [Within, levelSize, args, level] at w
    omega
  · show Apart ctx 64 (ctxSha m ctx) 88
    rw [sha_eq]; unfold Apart ctx; decide
  · show ctxZero m ctx % 8 = 0
    rw [zero_eq]; decide
  · show Apart (ctxZero m ctx) (65 * 32) (ctxSha m ctx) 88
    rw [zero_eq, sha_eq]; unfold Apart zero; decide
  · show (Option.map (fun x => x.levels) (Builder.info (descriptorAt m desc) (descriptorAt m desc).fuel 0)).getD 0 ≤
      Builder.maxLevels
    rw [info_zero]; decide
  · show Apart desc (descriptorAt m desc).size (ctxSha m ctx) 88
    rw [ssz_level_root.Witness.size_eq, sha_eq]; unfold Apart desc; decide
  · intro p hp w
    have := span p hp
    simp only [Within] at w; rw [show ctxSha m args.ctx = 0x200300 from sha_eq] at w
    omega
  · show work + workSize m work < 2 ^ 64
    rw [ws_eq]; unfold work; decide

theorem rsp_eq : env.cpu.regs.get .rsp = rsp := rfl

theorem stack_nat (p : Address) : stack env p ↔ 0x7ffee990 ≤ p.toNat ∧ p.toNat < 0x7fff0010 := by
  unfold stack
  rw [show stackLow env = BitVec.ofNat 64 0x7ffee990 from rfl, ssz_hash_pair.sub_lt_iff _ _ _ (by decide)]
  rw [show (BitVec.ofNat 64 0x7ffee990).toNat = 0x7ffee990 from rfl, show env.bound = 5760 from rfl]

theorem data_range (p : Address) (hp : readable m args p ∨ writable m args p) :
    0x200000 ≤ p.toNat ∧ p.toNat < 0x210820 := by
  rcases hp with r | w
  · rcases r with sh | sl | rg | sp
    · simp only [sharedReads, descriptorBytes, args] at sh
      rw [ssz_level_root.Witness.size_eq, sha_eq, zero_eq] at sh
      simp only [Within, desc, ctx, zero] at sh
      omega
    · simp only [Within, args, level, levelSize] at sl; omega
    · simp only [Within, args, range] at rg; omega
    · have := span p sp; omega
  · rcases w with c | wk | wb | sh
    · simp only [Within, args, out] at c; omega
    · simp only [Within, args] at wk; rw [ws_eq] at wk; unfold work at wk; omega
    · simp only [walkBytes, Within, args, level] at wb; omega
    · simp only [shaInput, Within, args] at sh; rw [sha_eq] at sh; omega

theorem admissible : (Sub.machineAt (spec.stackBound .x86_64)).admissible env m args := by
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
    writePerm := fun _ _ => ⟨trivial, trivial⟩ }, by decide⟩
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
assumptions of the x86-64 contract machine of `ssz_subtree_root`. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ (Sub.machineAt (spec.stackBound .x86_64)).admissible e m a :=
  ⟨env, m, args, entry, admissible⟩

end Witness

end Ssz.X86_64.ssz_subtree_root
