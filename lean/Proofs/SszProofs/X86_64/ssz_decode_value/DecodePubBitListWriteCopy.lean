import SszProofs.X86_64.ssz_decode_value.DecodePubBitListWritePrefix
import SszProofs.X86_64.ssz_decode_value.DecodePubWriteSteps
import SszProofs.X86_64.ssz_decode_value.DecodePubCopy
import SszProofs.X86_64.ssz_decode_value.PathB15

/-! The bit-list output stores before its optional delimiter clear. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_level_leaf (copyAcc movsbI)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)
open Crypto.ARM64.Imported (DataAccess)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def bitData (m : Bytes) (a : Args) (s : DState) : Nat := (bitLength m a s + 7) / 8

def bitClearedByte (m : Bytes) (a : Args) (s : DState) : Nat × ByteArray :=
  (s.next + bitData m a s - 1, ⟨#[byteAt m (s.pos + bitData m a s - 1) &&&
    ~~~((1 : UInt8) <<< UInt8.ofNat (Nat.log2 (lastB m a s)))]⟩)

def bitWriteState (m : Bytes) (a : Args) (r b : Nat) (s : DState) : DState :=
  (({s with pos := s.pos + scope m a}.store (partRefWrite r s.next b (bitLength m a s))).store
    (s.next, bytesAt m s.pos (bitData m a s)))

def bitWriteCode (count : Nat) : List Instr :=
  [i704, i709, i713, i717, i721, i726, i730, i735, i740, i742, i745, i748, i751, i755, i760, i765,
    i767, i770, i773] ++ List.replicate (count + 1) movsbI

def bitWriteAccess (e : Env) (a : Args) (r src dst count : Nat) : List DataAccess :=
  [⟨true, SP e + 0x48#64, 8⟩, ⟨true, nv a.cursor + 0#64, 8⟩, ⟨true, SP e + 0x50#64, 8⟩,
    ⟨false, nv a.cursor + 8#64, 8⟩, ⟨false, SP e + 0x48#64, 8⟩, ⟨false, nv a.ctx + 0x10#64, 8⟩,
    ⟨true, nv r + 0#64, 8⟩, ⟨true, nv r + 8#64, 8⟩, ⟨false, SP e + 0x50#64, 8⟩,
    ⟨false, nv a.ctx + 0x10#64, 8⟩] ++ copyAcc (nv src) (nv dst) count

theorem bit_written_stores {m : Bytes} {a : Args} {r b : Nat} {s : DState} :
    (bsSt m a r b s (Nat.log2 (lastB m a s))).writes = (bitWriteState m a r b s).writes ++
      (if Nat.log2 (lastB m a s) = 0 then [] else [bitClearedByte m a s]) := by
  unfold bsSt bitWriteState bitClearedByte bitData bitLength
  split <;> simp [DState.store, *]

theorem bit_write_copy {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu} {r b : Nat} {s : DState}
    (L : BitSizeState e m a u s 704) (dest : u.regs.get .r14 = nv r) (base : u.regs.get .r15 = nv b)
    (src : u.regs.get .rsi = nv s.pos)
    (part : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b s)
    (span : ¬endAddr m a < s.pos + scope m a) (nonempty : scope m a ≠ 0)
    (step : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok (bsSt m a r b s (Nat.log2 (lastB m a s))))) (wr : writes m a = true) :
    ∃ t v, DPiece e m a u v t (bitData m a s + 20) ∧
      BitStoreEnd e m a v (bitWriteState m a r b s) (Nat.log2 (lastB m a s)) 778 ∧
      v.regs.get .r8 = nv s.next ∧ lw e v 0x50 = nv (bitData m a s) ∧
      t.map Prod.snd = bitWriteCode (bitData m a s) ∧
      accessList (observe u (t.map Prod.snd)) = bitWriteAccess e a r s.pos s.next (bitData m a s) := by
  obtain ⟨empty, initPos, baseFits⟩ := partAt_facts h.entry part
  have mode : ctxWrite m a.ctx ≠ 0 := by rw [(writes_iff _ _).mp wr]; decide
  have endFit := e56_of_entry h.entry
  have fit : s.pos + scope m a < 2 ^ 64 := by omega
  have nFit : s.next + roundUp8 (bitData m a s) < 2 ^ 64 := h.next_lt step
  have less := le_rnd8 (bitData m a s)
  have n64 : s.next < 2 ^ 64 := by omega
  have dlt : Nat.log2 (lastB m a s) < 8 := by
    by_cases z : lastB m a s = 0
    · simp [z]
    · exact (Nat.log2_lt z).2 (show lastB m a s < 2 ^ 8 from (byteAt m (s.pos + scope m a - 1)).toBitVec.isLt)
  have size : bitData m a s ≤ scope m a := by unfold bitData bitLength; omega
  have szFit : bitLength m a s < 2 ^ 64 := by unfold bitLength; omega
  have dataFit : bitData m a s < 2 ^ 64 := by omega
  obtain ⟨fin, hfin, suffix, stores⟩ := h.fin_of_step step
  let tail := if Nat.log2 (lastB m a s) = 0 then [] else [bitClearedByte m a s]
  have stores' : fin.writes = [partRefWrite r s.next b (bitLength m a s), (s.next, bytesAt m s.pos (bitData m a s))] ++
      tail ++ suffix := by
    rw [stores, bit_written_stores]
    simp [bitWriteState, DState.store, empty, tail]
  have refStored : partRefWrite r s.next b (bitLength m a s) ∈ fin.writes := by rw [stores']; simp
  have dataStored : (s.next, bytesAt m s.pos (bitData m a s)) ∈ fin.writes := by rw [stores']; simp
  obtain ⟨t0, v0, p0, B, saved, r80, r90, w50, i0, a0⟩ := bit_write_prefix h L (by omega)
  obtain ⟨t1, v1, p1, c1, q1, m1, g1, i1, a1⟩ := mode_write_fall h B.core B.cursor B.pc mode (d := 13) i735_l i740_l
  obtain ⟨t2, v2, p2, c2, q2, m2, g2, i2, a2⟩ := mov_piece3 h c1 i742_l q1 (by decide)
  obtain ⟨t3, v3, p3, c3, q3, m3, g3, i3, a3⟩ := sub_piece3 h c2 i745_l q2 (by decide)
  have regs3 (g : GPR) (ne : g ≠ .rdx) : v3.regs.get g = v0.regs.get g := by
    rw [g3, Regs.get_set_ne _ _ _ _ ne.symm, g2, Regs.get_set_ne _ _ _ _ ne.symm, g1]
  have dest3 : v3.regs.get .r14 = nv r := (regs3 _ (by decide)).trans ((saved _ (by decide) (by decide) (by decide)).trans dest)
  have base0 : v0.regs.get .r15 = nv b := (saved _ (by decide) (by decide) (by decide)).trans base
  have src0 : v0.regs.get .rsi = nv s.pos := (saved _ (by decide) (by decide) (by decide)).trans src
  have delta : v3.regs.get .rdx = nv (s.next - b) := by
    rw [g3, Regs.get_set_same, g2, Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide), g1, r80, base0,
      nv_sub baseFits n64]
  have mem3 := m3.trans (m2.trans m1)
  have cu3 := CurAt.same B.cursor mem3
  obtain ⟨t4, v4, p4, c4, cu4, q4, i4, a4, g4, k4⟩ :=
    h.pr2_piece c3 cu3 i748_l i751_l q3 dest3 delta ((regs3 _ (by decide)).trans r90) baseFits n64 szFit wr hfin refStored
      ⟨[(s.next, bytesAt m s.pos (bitData m a s))] ++ tail ++ suffix, by rw [stores']; simp [DState.store, empty]⟩
  obtain ⟨t5, v5, p5, c5, q5, m5, g5, i5, a5⟩ := write_stack_load h c4 (d := 0x50) (by decide) (by decide) i755_l q4
  have r95 : v5.regs.get .r9 = nv (bitData m a s) := by
    rw [g5, Regs.get_set_same, lw, h.loc_keep k4 0x50 (by decide), mem3]
    exact w50
  obtain ⟨t6, v6, p6, c6, q6, m6, g6, i6, a6⟩ := mode_write_fall h c5 (CurAt.same cu4 m5) q5 mode (d := 11) i760_l i765_l
  obtain ⟨t7, v7, p7, c7, q7, m7, g7, i7, a7⟩ := mov_piece3 h c6 i767_l q6 (by decide)
  obtain ⟨t8, v8, p8, c8, q8, m8, g8, i8, a8⟩ := mov_piece3 h c7 i770_l q7 (by decide)
  obtain ⟨t9, v9, p9, c9, q9, m9, g9, i9, a9⟩ := mov_piece3 h c8 i773_l q8 (by decide)
  have si9 : v9.regs.get .rsi = nv s.pos := by
    rw [g9, Regs.get_set_ne _ _ _ _ (by decide), g8, Regs.get_set_ne _ _ _ _ (by decide), g7, Regs.get_set_same,
      g6, g5, Regs.get_set_ne _ _ _ _ (by decide), g4, regs3 _ (by decide), src0]
  have di9 : v9.regs.get .rdi = nv s.next := by
    rw [g9, Regs.get_set_ne _ _ _ _ (by decide), g8, Regs.get_set_same, g7, Regs.get_set_ne _ _ _ _ (by decide),
      g6, g5, Regs.get_set_ne _ _ _ _ (by decide), g4, regs3 _ (by decide), r80]
  have cx9 : v9.regs.get .rcx = nv (bitData m a s) := by
    rw [g9, Regs.get_set_same, g8, Regs.get_set_ne _ _ _ _ (by decide), g7, Regs.get_set_ne _ _ _ _ (by decide), g6, r95]
  have mem9 := m9.trans (m8.trans (m7.trans (m6.trans m5)))
  obtain ⟨t10, v10, p10, c10, cu10, q10, _, g10, k10⟩ :=
    h.value_copy_piece c9 (CurAt.same cu4 mem9) i776_l q9 si9 di9 cx9 dataFit (by omega) (by omega)
      (fun q lo hi => by unfold Within addr; rw [toNat_ofNat_lt (by omega)]; omega) wr hfin dataStored
      ⟨tail ++ suffix, by rw [stores']; simp [DState.store, empty, List.append_assoc]⟩
  have dst : ∀ k < bitData m a s, writableW m a (nv (s.next + k)) :=
    fun k hk => h.fin_writable wr hfin dataStored k (by simpa [bytesAt_size] using hk)
  obtain ⟨i10, a10⟩ := h.copy_observe i776_l p10 c9.fr.live q9 c9.fr.df si9 di9 cx9 dataFit c9.fr.text dst
  have r8' : v10.regs.get .r8 = nv s.next := by
    rw [g10 _ (by decide) (by decide) (by decide), g9, Regs.get_set_ne _ _ _ _ (by decide), g8,
      Regs.get_set_ne _ _ _ _ (by decide), g7, Regs.get_set_ne _ _ _ _ (by decide), g6, g5,
      Regs.get_set_ne _ _ _ _ (by decide), g4, regs3 _ (by decide), r80]
  have wkeep (c : Nat) (hc : c + 8 ≤ 168) : lw e v10 c = lw e v0 c := by
    rw [lw, h.loc_keep k10 c hc, mem9, h.loc_keep k4 c hc, mem3]
  let p01 := p0.append p1
  let p02 := p01.append p2
  let p03 := p02.append p3
  let p04 := p03.append p4
  let p05 := p04.append p5
  let p06 := p05.append p6
  let p07 := p06.append p7
  let p08 := p07.append p8
  let p09 := p08.append p9
  refine ⟨_, v10, (p09.append p10).congr rfl (by omega), ⟨c10, q10, cu10, ?_⟩, r8', (wkeep _ (by decide)).trans w50, ?_, ?_⟩
  · exact (wkeep 0x60 (by decide)).trans B.delimiter
  · simp [bitWriteCode, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, i10]
  · have a01 := piece_access_append p0 p1 a0 a1
    have a02 := piece_access_append p01 p2 a01 a2
    have a03 := piece_access_append p02 p3 a02 a3
    have a04 := piece_access_append p03 p4 a03 a4
    have a05 := piece_access_append p04 p5 a04 a5
    have a06 := piece_access_append p05 p6 a05 a6
    have a07 := piece_access_append p06 p7 a06 a7
    have a08 := piece_access_append p07 p8 a07 a8
    have a09 := piece_access_append p08 p9 a08 a9
    simpa only [bitWriteAccess, List.append_nil, List.nil_append, List.cons_append] using piece_access_append p09 p10 a09 a10

end Ssz.X86_64.ssz_decode_value.DecodePub
