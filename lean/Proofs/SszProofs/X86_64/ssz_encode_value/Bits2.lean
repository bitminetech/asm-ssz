import SszProofs.X86_64.ssz_encode_value.Bits

/-! A `BitList` part from offset 0xf0 to the delimiter test at 0x11f. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody InSpan PartAt partBody)
open Crypto.ARM64.Imported (DataAccess)

theorem l_p248 : pathListed [(248, i248), (251, i251), (255, i255)] = true := by decide +kernel
theorem l_p283 : pathListed [(283, i283), (288, i288), (292, i292)] = true := by decide +kernel

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem bit_fit {r b : Nat} (hrb : PartAt (slotRef m a) (nd m a) r b) (hk : (nd m a).kind = kindBitList) :
    partCount m r + 7 < 2 ^ 64 := by
  have hn := h.node_some
  have hle := Ssz.Proofs.Reference.MerkleWalkBounds.bitList_level_le (D m a) h.allValid m _ _ h.slotValid _ hn hk
  rw [Ssz.Proofs.Reference.CallSite.EncodeChild.part_level hn hrb,
    Ssz.Proofs.Reference.MerkleWalkBounds.partLevel_bitList_length _ _ _ _ _ _ hn hk] at hle
  exact (Ssz.Proofs.Reference.MerkleWalkBounds.bits_nowrap _
    (Ssz.Proofs.Reference.MerkleWalkBounds.bitLengthFits_of_valid m a.desc h.dv) _ _ hn (Or.inr hk) _ hle).1

theorem w0_bits {r b : Nat} (hrb : PartAt (slotRef m a) (nd m a) r b) (k6 : (nd m a).kind = kindBitList) :
    W0 m a = markDelimiter (ByteArray.empty ++ bytesAt m (b + partOffset m r) ((partCount m r + 7) / 8))
      (partCount m r) := by
  rw [(h.w0_part hrb).1]
  unfold encPart
  simp only [k6, show kindBitList ≠ kindContainer by decide, show kindBitList ≠ kindByteList by decide,
    if_false, if_true]

set_option maxHeartbeats 8000000 in
/-- The copy of a `BitList`'s bytes and the delimiter's bit position. -/
theorem bits_copy {u : Cpu} {r b : Nat} (hrb : PartAt (slotRef m a) (nd m a) r b) (k6 : (nd m a).kind = kindBitList)
    (P : AtP e m a u 248 r b) :
    ∃ tr t, Piece e m a u t tr (6 + if writes m a then (partCount m r + 7) / 8 + 7 else 5) ∧ Base e m a t ∧
      t.rip = pcAt e.link 295 ∧ t.regs.get .rdi = nv (out m a + (partCount m r + 7) / 8) ∧
      t.regs.get .rcx = nv (partCount m r % 8) ∧
      Cc.ne.eval t.flags = !(nv (partCount m r % 8) == 0) ∧
      Out m a t.mem (ByteArray.empty ++ bytesAt m (b + partOffset m r) ((partCount m r + 7) / 8)) := by
  have hb := P.base
  have dsp := h.depth_sub 136 (by decide)
  have hw := h.w0_bits hrb k6
  have dl := Ssz.Proofs.Reference.CallSite.EncodeChild.delim_size (ByteArray.empty ++ bytesAt m (b + partOffset m r) ((partCount m r + 7) / 8)) (partCount m r)
  rw [← hw, ByteArray.size_append, Ssz.Layout.bytesAt_size, ByteArray.size_empty, Nat.zero_add] at dl
  have c7 : partCount m r + 7 < 2 ^ 64 := h.bit_fit hrb k6
  have pA : PathOk e m a [(248, i248), (251, i251), (255, i255)] u := by
    ev_path [hb.live, P.rip, hb.rsp, dsp, SP, h.text_of hb.mem]
  obtain ⟨trA, qA⟩ := path_piece _ u l_p248 pA
  set ua := runPath [(248, i248), (251, i251), (255, i255)] u with hua
  have fa : ua.rip = pcAt e.link 259 ∧ ua.ms = none ∧ ua.flags.df = false ∧ ua.mem = u.mem ∧
      ua.regs.get .rsp = u.regs.get .rsp ∧ ua.regs.get .rbx = u.regs.get .rbx ∧
      ua.regs.get .r12 = u.regs.get .r12 ∧ ua.regs.get .r13 = u.regs.get .r13 ∧
      ua.regs.get .rsi = nv (b + partOffset m r) ∧ ua.regs.get .rdx = nv ((partCount m r + 7) / 8) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [hua, hb.live, P.rip, hb.df, df_add, df_shift, P.rax, P.rdx, shr3 _ c7]
  have hba := h.base_regs hb fa.2.1 fa.2.2.1 fa.2.2.2.1 fa.2.2.2.2.1 fa.2.2.2.2.2.1 fa.2.2.2.2.2.2.1 fa.2.2.2.2.2.2.2.1
  have sp := Ssz.Proofs.Reference.CallSite.EncodeChild.part_bitList h.allValid h.slotValid hrb k6
  have room : (ByteArray.empty).size + (partCount m r + 7) / 8 ≤ encodedLength m a := by
    rw [h.len_eq, ByteArray.size_empty]; omega
  obtain ⟨trB, t1, pB, hb1, pc1, out1, _, loc1⟩ := h.copy_out (c := 259) (Or.inr (Or.inr (Or.inl rfl))) ua hba fa.1
    (b + partOffset m r) ((partCount m r + 7) / 8) ByteArray.empty fa.2.2.2.2.2.2.2.2.1 fa.2.2.2.2.2.2.2.2.2
    (by rw [fa.2.2.2.1]; exact P.out0) room (h.inspan_src sp) sp.1
  have C40 : t1.mem.readSize .q (nv (R e - 136 + 40)) = nv (partCount m r) := by
    rw [h.local_read _ 40 (by decide), loc1 40 (by decide), fa.2.2.2.1, P.cnt]
  have o1s : (ByteArray.empty ++ bytesAt m (b + partOffset m r) ((partCount m r + 7) / 8)).size =
      (partCount m r + 7) / 8 := by
    rw [ByteArray.size_append, Ssz.Layout.bytesAt_size, ByteArray.size_empty, Nat.zero_add]
  have CR : t1.mem.readSize .q (nv a.cursor) = nv (out m a + (partCount m r + 7) / 8) := by
    rw [h.cursor_read, out1.1, o1s]
  have pC : PathOk e m a [(283, i283), (288, i288), (292, i292)] t1 := by
    ev_path [hb1.live, pc1, hb1.rsp, hb1.r13, dsp, SP, h.text_of hb1.mem, C40, CR]
    exact ⟨h.safe_frame false 40 8 (by decide), h.cursor_safe_r⟩
  obtain ⟨trC, qC⟩ := path_piece _ t1 l_p283 pC
  set uc := runPath [(283, i283), (288, i288), (292, i292)] t1 with huc
  have fc : uc.rip = pcAt e.link 295 ∧ uc.ms = none ∧ uc.flags.df = false ∧ uc.mem = t1.mem ∧
      uc.regs.get .rsp = t1.regs.get .rsp ∧ uc.regs.get .rbx = t1.regs.get .rbx ∧
      uc.regs.get .r12 = t1.regs.get .r12 ∧ uc.regs.get .r13 = t1.regs.get .r13 ∧
      uc.regs.get .rdi = nv (out m a + (partCount m r + 7) / 8) ∧ uc.regs.get .rcx = nv (partCount m r % 8) ∧
      Cc.ne.eval uc.flags = !(nv (partCount m r % 8) == 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [huc, hb1.live, pc1, hb1.df, df_logic, hb1.rsp, hb1.r13, SP, C40, CR, and7, ne_logic_d]
  have hbc := h.base_regs hb1 fc.2.1 fc.2.2.1 fc.2.2.2.1 fc.2.2.2.2.1 fc.2.2.2.2.2.1 fc.2.2.2.2.2.2.1 fc.2.2.2.2.2.2.2.1
  refine ⟨_, _, ((qA.append pB).append qC).congr rfl (by simp only [List.length_cons, List.length_nil]; omega),
    hbc, fc.1, fc.2.2.2.2.2.2.2.2.1, fc.2.2.2.2.2.2.2.2.2.1, fc.2.2.2.2.2.2.2.2.2.2, by rw [fc.2.2.2.1]; exact out1⟩

end Setup

end Ssz.X86_64.ssz_encode_value
