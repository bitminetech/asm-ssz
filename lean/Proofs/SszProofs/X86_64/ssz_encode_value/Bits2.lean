import SszProofs.X86_64.ssz_encode_value.Bits
import SszProofs.Reference.MerkleWalkBits

/-! A `BitList` part from offset 0xf0 to the delimiter test at 0x11f. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody InSpan PartAt partBody)
open Crypto.ARM64.Imported (DataAccess)

theorem l_p248 : pathListed [(248, i248), (251, i251), (255, i255)] = true := by decide +kernel
theorem l_p283 : pathListed [(283, i283), (288, i288), (292, i292)] = true := by decide +kernel

/-- The state at the start of a `BitList` copy. -/
structure AtBitCopy (e : Env) (m : Bytes) (a : Args) (s : Cpu) (r b : Nat) : Prop where
  base : Base e m a s
  rip : s.rip = pcAt e.link 259
  src : s.regs.get .rsi = nv (b + partOffset m r)
  count : s.regs.get .rdx = nv ((partCount m r + 7) / 8)
  bits : u64At s.mem.read (R e - 136 + 40) = partCount m r
  out0 : Out m a s.mem ByteArray.empty

/-- The state at offset 0x11f: the bytes `o` copied, `cursor.out` in RDI, `count mod 8` in RCX. -/
structure AtDelim (e : Env) (m : Bytes) (a : Args) (u : Cpu) (o : ByteArray) (c : Nat) : Prop where
  base : Base e m a u
  rip : u.rip = pcAt e.link 295
  rdi : u.regs.get .rdi = nv (out m a + o.size)
  rcx : u.regs.get .rcx = nv (c % 8)
  fl : Cc.ne.eval u.flags = !(nv (c % 8) == 0)
  out : Out m a u.mem o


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
/-- Prepare the copy addresses and byte count of the bit part. -/
theorem bits_pre {u : Cpu} {r b : Nat} (hrb : PartAt (slotRef m a) (nd m a) r b)
    (k6 : (nd m a).kind = kindBitList) (P : AtP e m a u 248 r b) :
    PathOk e m a [(248, i248), (251, i251), (255, i255)] u ∧
      AtBitCopy e m a (runPath [(248, i248), (251, i251), (255, i255)] u) r b := by
  have hb := P.base
  have dsp := h.depth_sub 136 (by decide)
  have c7 : partCount m r + 7 < 2 ^ 64 := h.bit_fit hrb k6
  have pA : PathOk e m a [(248, i248), (251, i251), (255, i255)] u := by
    ev_path [hb.live, P.rip, hb.rsp, dsp, SP, h.text_of hb.mem]
  set ua := runPath [(248, i248), (251, i251), (255, i255)] u with hua
  have fa : ua.rip = pcAt e.link 259 ∧ ua.ms = none ∧ ua.flags.df = false ∧ ua.mem = u.mem ∧
      ua.regs.get .rsp = u.regs.get .rsp ∧ ua.regs.get .rbx = u.regs.get .rbx ∧
      ua.regs.get .r12 = u.regs.get .r12 ∧ ua.regs.get .r13 = u.regs.get .r13 ∧
      ua.regs.get .rsi = nv (b + partOffset m r) ∧ ua.regs.get .rdx = nv ((partCount m r + 7) / 8) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [hua, hb.live, P.rip, hb.df, df_add, df_shift, P.rax, P.rdx, shr3 _ c7]
  have hba := h.base_regs hb fa.2.1 fa.2.2.1 fa.2.2.2.1 fa.2.2.2.2.1 fa.2.2.2.2.2.1 fa.2.2.2.2.2.2.1 fa.2.2.2.2.2.2.2.1
  exact ⟨pA, hba, fa.1, fa.2.2.2.2.2.2.2.2.1, fa.2.2.2.2.2.2.2.2.2,
    by rw [fa.2.2.2.1]; exact P.cnt, by rw [fa.2.2.2.1]; exact P.out0⟩

set_option maxHeartbeats 8000000 in
/-- Recover the delimiter bit after the copy. -/
theorem bits_post {u : Cpu} {r b : Nat} (hb1 : Base e m a u) (pc1 : u.rip = pcAt e.link 283)
    (bits : u64At u.mem.read (R e - 136 + 40) = partCount m r)
    (out1 : Out m a u.mem (ByteArray.empty ++ bytesAt m (b + partOffset m r) ((partCount m r + 7) / 8))) :
    PathOk e m a [(283, i283), (288, i288), (292, i292)] u ∧
      AtDelim e m a (runPath [(283, i283), (288, i288), (292, i292)] u)
        (ByteArray.empty ++ bytesAt m (b + partOffset m r) ((partCount m r + 7) / 8)) (partCount m r) := by
  have dsp := h.depth_sub 136 (by decide)
  have C40 : u.mem.readSize .q (nv (R e - 136 + 40)) = nv (partCount m r) := by
    rw [h.local_read _ 40 (by decide), bits]
  have o1s : (ByteArray.empty ++ bytesAt m (b + partOffset m r) ((partCount m r + 7) / 8)).size =
      (partCount m r + 7) / 8 := by
    rw [ByteArray.size_append, Ssz.Layout.bytesAt_size, ByteArray.size_empty, Nat.zero_add]
  have CR : u.mem.readSize .q (nv a.cursor) = nv (out m a + (partCount m r + 7) / 8) := by
    rw [h.cursor_read, out1.1, o1s]
  have pC : PathOk e m a [(283, i283), (288, i288), (292, i292)] u := by
    ev_path [hb1.live, pc1, hb1.rsp, hb1.r13, dsp, SP, h.text_of hb1.mem, C40, CR]
    exact ⟨h.safe_frame false 40 8 (by decide), h.cursor_safe_r⟩
  set uc := runPath [(283, i283), (288, i288), (292, i292)] u with huc
  have fc : uc.rip = pcAt e.link 295 ∧ uc.ms = none ∧ uc.flags.df = false ∧ uc.mem = u.mem ∧
      uc.regs.get .rsp = u.regs.get .rsp ∧ uc.regs.get .rbx = u.regs.get .rbx ∧
      uc.regs.get .r12 = u.regs.get .r12 ∧ uc.regs.get .r13 = u.regs.get .r13 ∧
      uc.regs.get .rdi = nv (out m a + (partCount m r + 7) / 8) ∧ uc.regs.get .rcx = nv (partCount m r % 8) ∧
      Cc.ne.eval uc.flags = !(nv (partCount m r % 8) == 0) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [huc, hb1.live, pc1, hb1.df, df_logic, hb1.rsp, hb1.r13, SP, C40, CR, and7, ne_logic_d]
  have hbc := h.base_regs hb1 fc.2.1 fc.2.2.1 fc.2.2.2.1 fc.2.2.2.2.1 fc.2.2.2.2.2.1 fc.2.2.2.2.2.2.1 fc.2.2.2.2.2.2.2.1
  refine ⟨pC, hbc, fc.1, ?_, fc.2.2.2.2.2.2.2.2.2.1, fc.2.2.2.2.2.2.2.2.2.2, ?_⟩
  · rw [o1s]; exact fc.2.2.2.2.2.2.2.2.1
  · rw [fc.2.2.2.1]; exact out1

set_option maxHeartbeats 8000000 in
/-- The copy of a `BitList`'s bytes and the delimiter's bit position. -/
theorem bits_copy {u : Cpu} {r b : Nat} (hrb : PartAt (slotRef m a) (nd m a) r b) (k6 : (nd m a).kind = kindBitList)
    (P : AtP e m a u 248 r b) :
    ∃ tr t, Piece e m a u t tr (6 + if writes m a then (partCount m r + 7) / 8 + 7 else 5) ∧ Base e m a t ∧
      t.rip = pcAt e.link 295 ∧ t.regs.get .rdi = nv (out m a + (partCount m r + 7) / 8) ∧
      t.regs.get .rcx = nv (partCount m r % 8) ∧
      Cc.ne.eval t.flags = !(nv (partCount m r % 8) == 0) ∧
      Out m a t.mem (ByteArray.empty ++ bytesAt m (b + partOffset m r) ((partCount m r + 7) / 8)) := by
  obtain ⟨path, B⟩ := h.bits_pre hrb k6 P
  obtain ⟨trA, qA⟩ := path_piece _ u l_p248 path
  have w := h.w0_bits hrb k6
  have dl := Ssz.Proofs.Reference.CallSite.EncodeChild.delim_size
    (ByteArray.empty ++ bytesAt m (b + partOffset m r) ((partCount m r + 7) / 8)) (partCount m r)
  rw [← w, ByteArray.size_append, Ssz.Layout.bytesAt_size, ByteArray.size_empty, Nat.zero_add] at dl
  have room : ByteArray.empty.size + (partCount m r + 7) / 8 ≤ encodedLength m a := by
    rw [h.len_eq, ByteArray.size_empty]; omega
  have sp := Ssz.Proofs.Reference.CallSite.EncodeChild.part_bitList h.allValid h.slotValid hrb k6
  obtain ⟨trB, uB, pB, hbB, pcB, outB, _, locB⟩ := h.copy_out (c := 259) (Or.inr (Or.inr (Or.inl rfl))) _ B.base B.rip
    (b + partOffset m r) ((partCount m r + 7) / 8) .empty B.src B.count B.out0 room (h.inspan_src sp) sp.1
  have bits : u64At uB.mem.read (R e - 136 + 40) = partCount m r := (locB 40 (by decide)).trans B.bits
  obtain ⟨pC, D⟩ := h.bits_post hbB pcB bits outB
  obtain ⟨trC, qC⟩ := path_piece _ uB l_p283 pC
  refine ⟨_, _, ((qA.append pB).append qC).congr rfl (by simp only [List.length_cons, List.length_nil]; omega),
    D.base, D.rip, ?_, D.rcx, D.fl, D.out⟩
  rw [D.rdi, ByteArray.size_append, Ssz.Layout.bytesAt_size, ByteArray.size_empty, Nat.zero_add]

end Setup

end Ssz.X86_64.ssz_encode_value
