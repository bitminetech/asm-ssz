import SszProofs.X86_64.ssz_hash_pair.Pre
import SszProofs.X86_64.ShaRun

/-! `ssz_hash_pair` at its `call crypto_sha256`: the memory at the call, the call
step, and the asm-crypto `CallerEntry` of the callee. -/
namespace Ssz.X86_64.ssz_hash_pair
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.HashPair Ssz.X86_64.hash_pair

theorem bodyMem_eq (mem : Mem) (S L Rt : Nat) :
    bodyMem mem (BitVec.ofNat 64 S) (BitVec.ofNat 64 L) (BitVec.ofNat 64 Rt) =
      copy4 (copy4 mem mem (S + 24) L) (copy4 mem mem (S + 24) L) (S + 56) Rt := by
  simp only [bodyMem, copy4, ofNat_add_lit, Nat.add_assoc]

theorem pair_size (m : Bytes) (l r : Nat) : (rootAt m l ++ rootAt m r).size = 64 := by
  simp [rootAt, bytesAt, ByteArray.size]

theorem pair_left (m : Bytes) (l r i : Nat) (hi : i < 32) : (rootAt m l ++ rootAt m r).get! i = byteAt m (l + i) := by
  change ((rootAt m l ++ rootAt m r).data)[i]! = _
  rw [ByteArray.data_append]
  simp only [rootAt, bytesAt]
  rw [getElem!_pos _ i (by simp; omega), Array.getElem_append_left (by simp; omega)]
  simp

theorem pair_right (m : Bytes) (l r i : Nat) (hi : i < 32) :
    (rootAt m l ++ rootAt m r).get! (32 + i) = byteAt m (r + i) := by
  change ((rootAt m l ++ rootAt m r).data)[32 + i]! = _
  rw [ByteArray.data_append]
  simp only [rootAt, bytesAt]
  rw [getElem!_pos _ (32 + i) (by simp; omega), Array.getElem_append_right (by simp)]
  simp

/-- The message `crypto_sha256` hashes: the 88-byte `sha` ByteList with `left || right`. -/
def msg (m : Bytes) (a : Args) : Crypto.Reference.ByteList := ⟨88, 24, rootAt m a.left ++ rootAt m a.right⟩

theorem call_instr (link : Link) : instrAt link hash_pair callOffset = some (call link) := by
  obtain ⟨i, dec, len⟩ : ∃ i, decodeAt hash_pair.bytes callOffset = some i ∧ i.len = 5 := by
    have := call_decodes
    revert this
    cases decodeAt hash_pair.bytes callOffset with
    | none => simp
    | some i => intro h; exact ⟨i, rfl, by simpa using h⟩
  unfold instrAt
  rw [dec]
  simp [call_field, call, len]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- At the call, a byte outside ENTER's pushes and the 64 input bytes is as at entry. -/
theorem t1_out (p : Val) (hs : p.toNat < (e.cpu.regs.get .rsp).toNat - 48 ∨ (e.cpu.regs.get .rsp).toNat ≤ p.toNat)
    (hw : p.toNat < sha m a + 24 ∨ sha m a + 88 ≤ p.toNat) : (T1 (e := e)).mem.read p = e.cpu.mem.read p := by
  have f := h.shaFits
  rw [h.t1_facts.2.2.2.2.2.2, bodyMem_eq, copy4_outside _ _ _ _ (by omega) _ (by omega),
    copy4_outside _ _ _ _ (by omega) _ (by omega), pushMem_outside _ _ _ h.rsp_ge _ hs]

/-- At the call, the 64 input bytes of the `sha` ByteList are `left` then `right`. -/
theorem t1_left (i : Nat) (hi : i < 32) :
    (T1 (e := e)).mem.read (BitVec.ofNat 64 (sha m a + 24 + i)) = m (BitVec.ofNat 64 (a.left + i)) := by
  have f := h.shaFits
  have l := h.leftFits
  have lv : (BitVec.ofNat 64 (a.left + i)).toNat = a.left + i := toNat_ofNat_lt (by omega)
  have ap : Apart a.left 32 (sha m a) 88 := h.entry.2.2.2.2.2.2.2.2.1
  unfold Apart at ap
  rw [h.t1_facts.2.2.2.2.2.2, bodyMem_eq, copy4_outside _ _ _ _ (by omega) _ (by rw [toNat_ofNat_lt (by omega)]; omega),
    copy4_inside _ _ _ _ (by omega) _ hi, pushMem_outside _ _ _ h.rsp_ge _ (by
      have := h.off_stack (BitVec.ofNat 64 (a.left + i)) (Or.inl (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))); omega),
    h.adm.memory]

theorem t1_right (i : Nat) (hi : i < 32) :
    (T1 (e := e)).mem.read (BitVec.ofNat 64 (sha m a + 56 + i)) = m (BitVec.ofNat 64 (a.right + i)) := by
  have f := h.shaFits
  have l := h.rightFits
  have lv : (BitVec.ofNat 64 (a.right + i)).toNat = a.right + i := toNat_ofNat_lt (by omega)
  have ap : Apart a.right 32 (sha m a) 88 := h.entry.2.2.2.2.2.2.2.2.2.1
  unfold Apart at ap
  rw [h.t1_facts.2.2.2.2.2.2, bodyMem_eq, copy4_inside _ _ _ _ (by omega) _ hi,
    copy4_outside _ _ _ _ (by omega) _ (by omega), pushMem_outside _ _ _ h.rsp_ge _ (by
      have := h.off_stack (BitVec.ofNat 64 (a.right + i)) (Or.inl (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))); omega),
    h.adm.memory]

theorem text_t1 : TextLoaded e.link (T1 (e := e)).mem := by
  apply h.textLoaded.frame
  intro p hp
  have nc : code e.link p := Or.inl hp
  have ns : p.toNat < (e.cpu.regs.get .rsp).toNat - 568 ∨ (e.cpu.regs.get .rsp).toNat + 8 ≤ p.toNat := by
    by_contra c; exact h.stack_not_code p (by omega) nc
  have nw : p.toNat < sha m a + 24 ∨ sha m a + 88 ≤ p.toNat := by
    by_contra c
    exact h.data_not_code p (Or.inr ⟨by omega, by omega⟩) nc
  exact h.t1_out p (by have := h.room; omega) nw

/-- The state after the call instruction. -/
abbrev T2 : Cpu := X86.step (call e.link) (T1 (e := e))

theorem call_target : (T1 (e := e)).rip + BitVec.ofNat 64 5 +
    (fieldValue e.link (hash_pair.offset + callOffset + 1)).signExtend 64 = e.link.sha := by
  rw [h.adm.valid.reach _ call_field, h.t1_facts.2.1]
  simp only [callOffset, BitVec.ofNat_add]
  generalize e.link.base = b
  generalize e.link.sha = c
  generalize BitVec.ofNat 64 hash_pair.offset = o
  bv_omega

theorem t2_facts :
    (T2 (e := e)).ms = none ∧ (T2 (e := e)).rip = e.link.sha ∧
    (T2 (e := e)).regs.get .rsp = e.cpu.regs.get .rsp - 64 ∧
    (∀ g, g ≠ .rsp → (T2 (e := e)).regs.get g = (T1 (e := e)).regs.get g) ∧
    (T2 (e := e)).mem = (T1 (e := e)).mem.writeSize .q (e.cpu.regs.get .rsp - 64)
      (e.link.base + BitVec.ofNat 64 (hash_pair.offset + 0x61)) := by
  have can : canonical ((T1 (e := e)).rip + BitVec.ofNat 64 5 +
      (fieldValue e.link (hash_pair.offset + callOffset + 1)).signExtend 64) = true := by
    rw [h.call_target]
    have := h.adm.valid.canonicalSha 0 (by decide +kernel)
    simpa using this
  obtain ⟨l1, p1, -, -, r1, -, -⟩ := h.t1_facts
  have st : (T2 (e := e)) = _ := call_step (T1 (e := e)) l1 _ 5 can
  refine ⟨by rw [st]; exact l1, by rw [st]; exact h.call_target, ?_, ?_, ?_⟩
  · rw [st]
    show (T1 (e := e)).regs.get .rsp - 8 = _
    rw [r1, BitVec.sub_sub]; rfl
  · intro g hg; rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  · rw [st]
    show (T1 (e := e)).mem.writeSize .q ((T1 (e := e)).regs.get .rsp - 8) ((T1 (e := e)).rip + BitVec.ofNat 64 5) = _
    rw [r1, p1, BitVec.sub_sub, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_assoc]
    rfl

theorem t2_read (p : Val) (hp : p.toNat < (e.cpu.regs.get .rsp).toNat - 64 ∨ (e.cpu.regs.get .rsp).toNat - 56 ≤ p.toNat) :
    (T2 (e := e)).mem.read p = (T1 (e := e)).mem.read p := by
  rw [h.t2_facts.2.2.2.2, show (64 : Val) = BitVec.ofNat 64 64 from rfl, h.rsp_sub 64 (by omega)]
  have := h.room
  exact store_nat_outside _ _ (by omega) _ _ (by omega)

/-- At the call, a byte outside the stack region and the 64 input bytes is the contract byte. -/
theorem t2_data (p : Val) (hs : p.toNat < (e.cpu.regs.get .rsp).toNat - 568 ∨ (e.cpu.regs.get .rsp).toNat + 8 ≤ p.toNat)
    (hw : p.toNat < sha m a + 24 ∨ sha m a + 88 ≤ p.toNat) : (T2 (e := e)).mem.read p = m p := by
  have := h.room
  rw [h.t2_read p (by omega), h.t1_out p (by omega) hw, h.adm.memory]

theorem t2_rdi : (T2 (e := e)).regs.get .rdi = BitVec.ofNat 64 (sha m a) :=
  (h.t2_facts.2.2.2.1 .rdi (by decide)).trans h.t1_facts.2.2.1
theorem t2_rsi : (T2 (e := e)).regs.get .rsi = BitVec.ofNat 64 a.out :=
  (h.t2_facts.2.2.2.1 .rsi (by decide)).trans h.t1_facts.2.2.2.1

theorem sha_word (k : Nat) (hk : k + 8 ≤ 24) :
    (T2 (e := e)).mem.readSize .q (BitVec.ofNat 64 (sha m a + k)) = BitVec.ofNat 64 (u64At m (sha m a + k)) := by
  have f := h.shaFits
  apply u64_read_local
  intro j hj
  have lv : (BitVec.ofNat 64 (sha m a + k + j)).toNat = sha m a + k + j := toNat_ofNat_lt (by omega)
  apply h.t2_data _ ?_ (by omega)
  have := h.off_stack (BitVec.ofNat 64 (sha m a + k + j)) (Or.inl (Or.inr (Or.inl ⟨by omega, by omega⟩)))
  omega

theorem t2_rsp_nat : ((T2 (e := e)).regs.get .rsp).toNat = (e.cpu.regs.get .rsp).toNat - 64 := by
  rw [h.t2_facts.2.2.1, show (64 : Val) = BitVec.ofNat 64 64 from rfl, h.rsp_sub 64 (by omega),
    toNat_ofNat_lt (by have := (e.cpu.regs.get .rsp).isLt; omega)]

theorem frame_nat : (Crypto.X86_64.frameBase (T2 (e := e))).toNat = (e.cpu.regs.get .rsp).toNat - 568 := by
  unfold Crypto.X86_64.frameBase
  rw [BitVec.toNat_sub, h.t2_rsp_nat]
  have := h.room
  rw [show (504 : Val).toNat = 504 from rfl]
  omega

/-- A byte of the SHA-256 image is not in the stack region and not an input byte. -/
theorem image_off (p : Val) (hp : (p - e.link.sha).toNat < Crypto.X86_64.image.size) :
    (p.toNat < (e.cpu.regs.get .rsp).toNat - 568 ∨ (e.cpu.regs.get .rsp).toNat + 8 ≤ p.toNat) ∧
    (p.toNat < sha m a + 24 ∨ sha m a + 88 ≤ p.toNat) := by
  have nc : code e.link p := Or.inr hp
  refine ⟨?_, ?_⟩
  · by_contra c; exact h.stack_not_code p (by omega) nc
  · by_contra c; exact h.data_not_code p (Or.inr ⟨by omega, by omega⟩) nc

theorem caller_entry : Crypto.X86_64.CallerEntry e.link.sha (T2 (e := e)) (msg m a) 88 := by
  obtain ⟨l2, p2, r2, g2, m2⟩ := h.t2_facts
  have room := h.room
  have f := h.shaFits
  have fo := h.outFits
  have rdi := h.t2_rdi
  have rsi := h.t2_rsi
  have sv : (BitVec.ofNat 64 (sha m a)).toNat = sha m a := toNat_ofNat_lt (by omega)
  have ov : (BitVec.ofNat 64 a.out).toNat = a.out := toNat_ofNat_lt (by omega)
  have rs := h.t2_rsp_nat
  have fb := h.frame_nat
  have sizeEq : (rootAt m a.left ++ rootAt m a.right).size = 64 := pair_size m a.left a.right
  have apartOut : Apart a.out 32 a.ctx 64 ∧ Apart a.out 32 (sha m a) 88 := ⟨h.entry.2.2.2.2.2.2.1, h.entry.2.2.2.2.2.2.2.1⟩
  unfold Apart at apartOut
  have sv' := h.adm.valid.sha
  have ms : (msg m a).size = 88 := rfl
  have mo : (msg m a).offset = 24 := rfl
  have mb : (msg m a).bytes.size = 64 := sizeEq
  have ib : Crypto.X86_64.image.size = 1200 := by decide +kernel
  refine {
    live := l2, pc := p2, layout := ?layout, size64 := by rw [ms]; decide, accessible := by rw [ms],
    bound := by rw [mb]; decide,
    loaded := ?loaded, stackAligned := ?stackAligned, inputAligned := ?inputAligned, inputValid := ?inputValid,
    outputValid := ?outputValid, stackValid := ?stackValid, imageValid := sv', inputStack := ?inputStack,
    imageStack := ?imageStack, stackOutput := ?stackOutput, imageOutput := ?imageOutput,
    inputOutput := ?inputOutput, imageCanonical := ?imageCanonical, returnCanonical := ?returnCanonical,
    sizeWord := ?sizeWord, offsetWord := ?offsetWord, countWord := ?countWord, bytes := ?bytes }
  case layout =>
    refine ⟨by rw [mo], by rw [mo], by rw [mo, ms]; decide, ?_⟩
    rw [mb, ms, mo]
  case loaded =>
    intro i hi
    have hp : (e.link.sha + BitVec.ofNat 64 i - e.link.sha).toNat < Crypto.X86_64.image.size := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel, toNat_ofNat_lt (by omega)]; exact hi
    obtain ⟨hs, hw⟩ := h.image_off _ hp
    rw [h.t2_read _ (by omega), h.t1_out _ (by omega) hw]
    exact h.adm.loaded.sha i hi
  case stackAligned => rw [rs]; have := h.aligned; omega
  case inputAligned => rw [rdi, sv]; exact h.shaAligned
  case inputValid =>
    unfold Crypto.X86_64.inputRegion Crypto.Baseline.Region.Valid; rw [rdi, sv]; exact f
  case outputValid =>
    unfold Crypto.X86_64.outputRegion Crypto.Baseline.Region.Valid; rw [rsi, ov]; exact fo
  case stackValid =>
    show (Crypto.X86_64.frameBase (T2 (e := e))).toNat + 512 ≤ 2 ^ 64
    rw [fb]; omega
  case inputStack =>
    intro p ⟨⟨lo, hi⟩, ⟨lo', hi'⟩⟩
    simp only [Crypto.X86_64.inputRegion, Crypto.X86_64.stackRegion, rdi] at lo hi lo' hi'
    rw [sv] at lo hi
    rw [fb] at lo' hi'
    have := h.off_stack p (Or.inl (Or.inr (Or.inl ⟨lo, hi⟩)))
    omega
  case imageStack =>
    intro p ⟨⟨lo, hi⟩, ⟨lo', hi'⟩⟩
    simp only [Crypto.X86_64.imageRegion, Crypto.X86_64.stackRegion, fb] at lo hi lo' hi'
    have hp : (p - e.link.sha).toNat < Crypto.X86_64.image.size := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]; omega
    have := (h.image_off p hp).1
    omega
  case stackOutput =>
    intro p ⟨⟨lo, hi⟩, ⟨lo', hi'⟩⟩
    simp only [Crypto.X86_64.outputRegion, Crypto.X86_64.stackRegion, rsi, ov, fb] at lo hi lo' hi'
    have := h.off_stack p (Or.inr (Or.inl ⟨lo', hi'⟩))
    omega
  case imageOutput =>
    intro p ⟨⟨lo, hi⟩, ⟨lo', hi'⟩⟩
    simp only [Crypto.X86_64.imageRegion, Crypto.X86_64.outputRegion, rsi, ov] at lo hi lo' hi'
    have hp : (p - e.link.sha).toNat < Crypto.X86_64.image.size := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]; omega
    exact h.data_not_code p (Or.inl ⟨lo', hi'⟩) (Or.inr hp)
  case inputOutput =>
    intro p ⟨⟨lo, hi⟩, ⟨lo', hi'⟩⟩
    simp only [Crypto.X86_64.inputRegion, Crypto.X86_64.outputRegion, rsi, ov, rdi, sv] at lo hi lo' hi'
    omega
  case imageCanonical =>
    intro p ⟨lo, hi⟩
    simp only [Crypto.X86_64.imageRegion] at lo hi
    have d : (p - e.link.sha).toNat < Crypto.X86_64.image.size := by
      rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; omega)]; omega
    have := h.adm.valid.canonicalSha _ d
    rwa [Crypto.ARM64.Imported.address_reconstruct] at this
  case returnCanonical =>
    rw [m2, r2, load_store]
    exact h.adm.valid.canonicalText _ (by decide +kernel)
  case sizeWord =>
    rw [rdi, ms]
    have := h.sha_word 0 (by omega)
    rw [Nat.add_zero] at this
    rw [this, h.shaList.2.2.1]
  case offsetWord =>
    unfold Crypto.X86_64.headerOffset
    rw [rdi, mo, ofNat_add_lit, h.sha_word 8 (by omega), h.shaList.2.2.2.1]
  case countWord =>
    unfold Crypto.X86_64.headerLength
    rw [rdi, mb, ofNat_add_lit, h.sha_word 16 (by omega), h.shaList.2.2.2.2]
    rfl
  case bytes =>
    intro ⟨i, hi⟩
    rw [mb] at hi
    simp only [rdi, mo]
    rw [← BitVec.ofNat_add, ← Nat.add_assoc]
    have lv : (BitVec.ofNat 64 (sha m a + 24 + i)).toNat = sha m a + 24 + i := toNat_ofNat_lt (by omega)
    have off := h.off_stack (BitVec.ofNat 64 (sha m a + 24 + i)) (Or.inr (Or.inr ⟨by omega, by omega⟩))
    rw [h.t2_read _ (by omega)]
    rcases Nat.lt_or_ge i 32 with c | c
    · rw [h.t1_left i c, show (msg m a).bytes = rootAt m a.left ++ rootAt m a.right from rfl, pair_left _ _ _ _ c]
      rfl
    · obtain ⟨j, rfl⟩ : ∃ j, i = 32 + j := ⟨i - 32, by omega⟩
      rw [show sha m a + 24 + (32 + j) = sha m a + 56 + j by omega, h.t1_right j (by omega),
        show (msg m a).bytes = rootAt m a.left ++ rootAt m a.right from rfl, pair_right _ _ _ _ (by omega)]
      rfl

end Setup

end Ssz.X86_64.ssz_hash_pair
