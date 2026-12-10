import SszProofs.X86_64.ssz_level_root.Witness
import SszProofs.X86_64.ssz_progressive_root.Code

/-! The concrete memory of the x86-64 witness of `ssz_progressive_root` (copy of the ARM64 design).

Placement as in `ssz_level_root.Witness`, with a progressive `BitList` instead of a container: the
descriptor (one node, kind BitList, `chunks` = `chunksSpine`, 120 bytes) at 0x200000, the `Ctx` at
0x200200, the `sha` header at 0x200300, the value at 0x200400 (a `PartRef` (offset 16, count 1) and
the part byte 1 at 0x200410), `level` at 0x200500 as `ssz_value_level` writes it (packed, one leaf,
depth 64, mixin length), the range (0, 0) at 0x200600, the work area at 0x200800 with size word
2120, `out` at 0x201100, the 65 zero roots at 0x210000. RSP = 0x7fff0008. -/
namespace Ssz.X86_64.ssz_progressive_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ProgressiveRoot Ssz.Contract.L0 Ssz.Reference MerkleRec

namespace Witness

def desc : Nat := 0x200000
def ctx : Nat := 0x200200
def level : Nat := 0x200500
def range : Nat := 0x200600
def work : Nat := 0x200800
def out : Nat := 0x201100
def zero : Nat := 0x210000
def rsp : Val := 0x7fff0008

def link : Link := ⟨0x400000, 0x404000⟩

def data : Mem :=
  { bytes := [(0x200000, 0x78), (0x200008, 48), (0x200010, 1), (0x200018, 0x78), (0x200030, 6),
      (0x200038, 0xf8), (0x200039, 0xff), (0x20003a, 0xff), (0x20003b, 0xff), (0x20003c, 0xff), (0x20003d, 0xff),
      (0x20003e, 0xff), (0x20003f, 0xff),
      (0x200050, 16), (0x200058, 8), (0x200060, 24),
      (0x200068, 0xff), (0x200069, 0xff), (0x20006a, 0xff), (0x20006b, 0xff), (0x20006c, 0xff), (0x20006d, 0xff),
      (0x20006e, 0xff), (0x20006f, 0xff),
      (0x200070, 0x48), (0x200071, 0x09),
      (0x200200, 0x30), (0x200202, 0x20), (0x200208, 0x78), (0x20020a, 0x20), (0x200221, 0x03), (0x200222, 0x20),
      (0x20022a, 0x21),
      (0x200300, 88), (0x200308, 24), (0x200310, 64),
      (0x200400, 16), (0x200408, 1), (0x200410, 1),
      (0x200500, 0), (0x200508, 1), (0x200510, 0x10), (0x200511, 0x04), (0x200512, 0x20), (0x200518, 1),
      (0x200528, 64), (0x200530, 1), (0x200538, 1),
      (0x200800, 0x48), (0x200801, 0x08)] }

def dataT : Mem := writeSeg data (BitVec.ofNat 64 zero) ssz_value_level.Witness.tbl 2080

def mem : Mem := linkedMem link dataT

def m : Bytes := fun p => if p.toNat < 0x201200 then data.read p else mem.read p

def regs : Regs :=
  (((((({} : Regs).set .rdi (BitVec.ofNat 64 ctx)).set .rsi (BitVec.ofNat 64 level)).set .rdx
    (BitVec.ofNat 64 range)).set .rcx (BitVec.ofNat 64 work)).set .r8 (BitVec.ofNat 64 out)).set .rsp rsp

def cpu : Cpu := { regs := regs, rip := link.base + BitVec.ofNat 64 pr.offset, mem := mem }

def env : Env := ⟨link, cpu, ⟨fun _ => True, fun _ => True, fun _ => True⟩, 5760⟩

def args : Args := ⟨ctx, level, range, work, out, desc, 0, ⟨0x200400, 0x200400, 0⟩⟩

theorem images_read (p : Val) (hp : p.toNat < 0x400000) : mem.read p = dataT.read p := by
  unfold mem linkedMem
  have := p.isLt
  rw [writeSeg_outside _ _ _ _ _ ?_, writeSeg_outside _ _ _ _ _ ?_]
  · rw [delta_toNat, show link.base.toNat = 0x400000 from rfl, Nat.mod_eq_of_lt (by omega)]
    unfold textSize; omega
  · rw [delta_toNat, show link.sha.toNat = 0x404000 from rfl, Nat.mod_eq_of_lt (by omega),
      ssz_hash_pair.Witness.image_size]
    omega

theorem data_read (p : Val) (hp : p.toNat < 0x201200) : mem.read p = data.read p := by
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

def n0 : TypeNode := ⟨6, 2 ^ 64 - 8, 0, 0, 16, 8, 24, 2 ^ 64 - 1, 2376⟩

def i0 : Builder.Info := ⟨0, 16, 8, 24, 2 ^ 64 - 1, 2120, 1, []⟩

theorem nodes_one : (descriptorAt m desc).nodesCount = 1 := by decide +kernel
theorem fields_zero : (descriptorAt m desc).fieldsCount = 0 := by decide +kernel
theorem node_zero : (descriptorAt m desc).node? 0 = some n0 := by decide +kernel

theorem node_cases (i : Nat) (n : TypeNode) (hn : (descriptorAt m desc).node? i = some n) : n = n0 := by
  have hi : i < 1 := by
    unfold Descriptor.node? at hn
    split at hn
    · rename_i h; rw [nodes_one] at h; exact h
    · cases hn
  rcases (show i = 0 by omega) with rfl
  rw [node_zero] at hn; cases hn; rfl

theorem info_zero : Builder.info (descriptorAt m desc) (descriptorAt m desc).fuel 0 = some i0 := by
  decide +kernel

theorem size_eq : (descriptorAt m desc).size = 120 := by decide +kernel

theorem dvalid : DescriptorValid m desc := by
  unfold DescriptorValid
  refine ⟨by decide, by unfold Fits; decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide +kernel, by decide +kernel, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [nodes_one] at hi
    rcases (show i = 0 by omega) with rfl
    exact ⟨n0, i0, node_zero, info_zero, rfl, rfl, rfl, rfl, rfl,
      rfl, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => Or.inr (Or.inl ⟨rfl, rfl⟩), fun h => absurd rfl h, fun h => absurd h (by decide)⟩
  · exact ⟨i0, info_zero, by decide⟩
  · have hs : (descriptorAt m desc).rootDesc.isSome = true := by decide +kernel
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hs
    exact ⟨d, hd, by
      have : (descriptorAt m desc).rootDesc.map (fun d => decide (d.wellFormed = .ok ())) = some true := by
        decide +kernel
      rw [hd] at this
      simpa using this⟩
  · refine ⟨?_, ?_⟩
    · intro i _ n hn hk
      obtain rfl := node_cases i n hn; revert hk; decide
    · intro i n hn hk
      obtain rfl := node_cases i n hn; revert hk; decide

theorem zero_eq : ctxZero m ctx = zero := by decide +kernel
theorem sha_eq : ctxSha m ctx = 0x200300 := by decide +kernel

theorem ctxFor : CtxFor m ctx desc := by
  refine ⟨by decide, by unfold Fits ctx; decide, by decide +kernel, by decide +kernel, ?_, ?_, by decide +kernel⟩
  · rw [sha_eq]; refine ⟨by decide, by unfold Fits; decide, by decide +kernel, by decide +kernel, by decide +kernel⟩
  · rw [zero_eq]; exact zeroTable

def slot0 : SlotRef := ⟨0x200400, 0x200400, 0⟩

theorem part_off : 0x200400 + partOffset m 0x200400 = 0x200410 := by decide +kernel
theorem part_used : partUsed (descriptorAt m desc) m 0 0x200410 (partCount m 0x200400) = 1 := by decide +kernel

theorem slotValid : SlotValid (descriptorAt m desc) m 0 slot0 := by
  have hn : (descriptorAt m desc).node? 0 = some n0 := node_zero
  refine ⟨by show 0 < (descriptorAt m desc).nodesCount; rw [nodes_one]; decide, by decide +kernel, ?_, ?_⟩
  · simp only [SlotAligned, hn, Option.getD_some, n0, slot0, formPlace]
    refine ⟨by decide, by decide, fun _ => ?_⟩
    decide +kernel
  · simp only [SlotFits, hn, Option.getD_some, n0, slot0, formPlace, part_off, part_used]
    simp only [Fits]
    decide

theorem L_eq : levelAt m level = valueLevel (descriptorAt m desc) m 0 slot0 := by decide +kernel

theorem span (p : Address) (hp : slotSpan (descriptorAt m desc) m 0 slot0 p) :
    0x200400 ≤ p.toNat ∧ p.toNat < 0x200411 := by
  have hn : (descriptorAt m desc).node? 0 = some n0 := node_zero
  have h2 : slotSpan (descriptorAt m desc) m 0 slot0 p ↔
      (Ssz.Layout.Within 0x200400 16 p ∨ Ssz.Layout.Within 0x200410 1 p) := by
    unfold slotSpan
    simp only [hn, Option.getD_some, n0, slot0, formPlace, part_off, part_used]
    simp
  rw [h2] at hp
  simp only [Ssz.Layout.Within] at hp
  omega

theorem ws_eq : workSize m work = 2120 := by decide +kernel

theorem levels_le : ((Builder.info (descriptorAt m desc) (descriptorAt m desc).fuel 0).map (·.levels)).getD 0 ≤
    Builder.maxLevels := by
  rw [info_zero]; decide

theorem shared (w n : Nat) (h : 0x200400 ≤ w ∧ w + n ≤ 0x210000 ∧ (w + n ≤ 0x200300 ∨ 0x200358 ≤ w)) :
    ApartFromShared m ctx desc w n := by
  show Ssz.Layout.Apart w n desc (descriptorAt m desc).size ∧ Ssz.Layout.Apart w n ctx 64 ∧
    Ssz.Layout.Apart w n (ctxSha m ctx) 88 ∧ Ssz.Layout.Apart w n (ctxZero m ctx) (65 * 32)
  rw [size_eq, sha_eq, zero_eq]; unfold Ssz.Layout.Apart desc ctx zero at *; omega

theorem value_apart (w n : Nat) (h : 0x200411 ≤ w ∨ w + n ≤ 0x200400) :
    ApartFromValue (descriptorAt m desc) m 0 slot0 w n := by
  intro p hp hw
  have := span p hp
  unfold Ssz.Layout.Within at hw
  omega

theorem shared_range (p : Address) (h : sharedReads m ctx desc p) :
    0x200000 ≤ p.toNat ∧ p.toNat < 0x210820 := by
  simp only [sharedReads, descriptorBytes] at h
  rw [size_eq, sha_eq, zero_eq] at h
  simp only [Ssz.Layout.Within, desc, ctx, zero] at h
  omega

theorem sha_range (p : Address) (h : shaInput m ctx p) : 0x200000 ≤ p.toNat ∧ p.toNat < 0x210820 := by
  simp only [shaInput, Ssz.Layout.Within] at h; rw [sha_eq] at h; omega

theorem need_le : workNeed (descriptorAt m desc) 0 ≤ 2120 := by decide +kernel

end Witness

end Ssz.X86_64.ssz_progressive_root
