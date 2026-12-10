import SszProofs.X86_64.ssz_progressive_root.WitnessMem

/-! Non-vacuity of the `ssz_progressive_root` contract on x86-64: one concrete entry (a progressive
`BitList` value of one bit, its level at depth 64, the range (lo 0, depth 0) at 0x200600; memory in
`WitnessMem`) meets the contract's entry conditions and the admissible assumptions of the contract
machine `Prog.machineAt (spec.stackBound .x86_64)`. RSP = 0x7fff0008 with the 5760-byte stack region. -/
namespace Ssz.X86_64.ssz_progressive_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ProgressiveRoot Ssz.Contract.L0 Ssz.Reference MerkleRec

namespace Witness

theorem depth_zero : depth m args = 0 := by decide +kernel
theorem lo_eq : lo m args = spineLo 0 := by decide +kernel

theorem entry : spec.entry m args := by
  refine ⟨⟨dvalid, ctxFor⟩, ⟨slotValid, Or.inl L_eq⟩, by decide, by unfold Fits; decide, by decide,
    by show range + 16 ≤ 2 ^ 64; decide, by decide +kernel, ⟨0, Nat.zero_le _, depth_zero, lo_eq⟩,
    ⟨by decide, by show workNeed (descriptorAt m desc) 0 ≤ workSize m work; rw [ws_eq]; exact need_le,
      by show Fits work (workSize m work); rw [ws_eq]; unfold Fits work; decide⟩,
    by show RootBuffer out; unfold RootBuffer Fits out; decide, ?_, ?_, by unfold Ssz.Layout.Apart levelSize; decide,
    ?_, by unfold Ssz.Layout.Apart; decide,
    ?_, shared out 32 (by unfold out; omega), shared level levelSize (by unfold level levelSize; omega),
    ?_, value_apart out 32 (by unfold out; omega), value_apart level levelSize (by unfold level; omega),
    ?_, ?_, ?_, levels_le, ?_, ?_, ?_⟩
  · show Ssz.Layout.Apart work (workSize m work) out 32
    rw [ws_eq]; unfold Ssz.Layout.Apart work out; decide
  · show Ssz.Layout.Apart work (workSize m work) level levelSize
    rw [ws_eq]; unfold Ssz.Layout.Apart work level levelSize; decide
  · show Ssz.Layout.Apart work (workSize m work) range 16
    rw [ws_eq]; unfold Ssz.Layout.Apart work range; decide
  · show ApartFromShared m ctx desc work (workSize m work)
    rw [ws_eq]; exact shared _ _ (by unfold work; omega)
  · show ApartFromValue (descriptorAt m desc) m 0 slot0 work (workSize m work)
    rw [ws_eq]; exact value_apart _ _ (by unfold work; omega)
  · show Ssz.Layout.Apart ctx 64 (ctxSha m ctx) 88
    rw [sha_eq]; unfold Ssz.Layout.Apart ctx; decide
  · show ctxZero m ctx % 8 = 0
    rw [zero_eq]; decide
  · show Ssz.Layout.Apart (ctxZero m ctx) (65 * 32) (ctxSha m ctx) 88
    rw [zero_eq, sha_eq]; unfold Ssz.Layout.Apart zero; decide
  · show Ssz.Layout.Apart desc (descriptorAt m desc).size (ctxSha m ctx) 88
    rw [size_eq, sha_eq]; unfold Ssz.Layout.Apart desc; decide
  · show ApartFromValue (descriptorAt m desc) m 0 slot0 (ctxSha m ctx) 88
    rw [sha_eq]; exact value_apart _ _ (by omega)
  · show work + workSize m work < 2 ^ 64
    rw [ws_eq]; unfold work; decide

theorem rsp_eq : env.cpu.regs.get .rsp = rsp := rfl

theorem stack_nat (p : Address) : stack env p ↔ 0x7ffee990 ≤ p.toNat ∧ p.toNat < 0x7fff0010 := by
  unfold stack
  rw [show stackLow env = BitVec.ofNat 64 0x7ffee990 from rfl, ssz_hash_pair.sub_lt_iff _ _ _ (by decide)]
  rw [show (BitVec.ofNat 64 0x7ffee990).toNat = 0x7ffee990 from rfl, show env.bound = 5760 from rfl]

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
  · rcases r with sh | sl | rg | sp
    · exact shared_range p sh
    · simp only [Ssz.Layout.Within, args, level, levelSize] at sl; omega
    · simp only [Ssz.Layout.Within, args, range] at rg; omega
    · have := span p sp; omega
  · rcases w with c | wk | wb | sh
    · simp only [Ssz.Layout.Within, args, out] at c; omega
    · simp only [Ssz.Layout.Within, args] at wk; rw [ws_eq] at wk; unfold work at wk; omega
    · simp only [walkBytes, Ssz.Layout.Within, args, level] at wb; omega
    · exact sha_range p sh

theorem admissible : (Prog.machineAt (spec.stackBound .x86_64)).admissible env m args := by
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
assumptions of the x86-64 contract machine of `ssz_progressive_root`. -/
theorem nonvacuous : ∃ e m a, spec.entry m a ∧ (Prog.machineAt (spec.stackBound .x86_64)).admissible e m a :=
  ⟨env, m, args, entry, admissible⟩

end Witness

end Ssz.X86_64.ssz_progressive_root
