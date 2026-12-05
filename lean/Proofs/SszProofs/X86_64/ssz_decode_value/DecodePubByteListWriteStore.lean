import SszProofs.X86_64.ssz_decode_value.DecodePubWriteSteps
import SszProofs.X86_64.ssz_decode_value.DecodePubCopy
import SszProofs.X86_64.ssz_decode_value.PathB5

/-! The write pass stores the ByteList PartRef and copies the public byte span. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_level_leaf (copyAcc movsbI)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)
open Crypto.ARM64.Imported (DataAccess)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem byte_store_prefix {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {r b : Nat} {s : DState} (C : PartLabel e m a u r b s 529)
    (rsi : u.regs.get .rsi = nv s.pos) (fit : s.pos + scope m a < 2 ^ 64) :
    ∃ t v, DPiece e m a u v t 3 ∧ Core e m a v ∧ v.rip = pcOf dv e.link 541 ∧
      CurAt e m a v {s with pos := s.pos + scope m a} ∧ Rk v r b (scope m a) ∧
      v.regs.get .rsi = nv s.pos ∧ v.regs.get .r8 = nv s.next ∧
      t.map Prod.snd = [i529, i533, i537] ∧
      accessList (observe u (t.map Prod.snd)) =
        [⟨true, nv a.cursor + 0#64, 8⟩, ⟨false, nv a.cursor + 8#64, 8⟩] := by
  have step := ssz_get_generalized_index.leaIdx_step u C.core.fr.live .rax .rsi .rbp 0#64 4
  obtain ⟨t₁, v₁, p₁, c₁, m₁, pc₁, g₁, _⟩ := h.pa_regstep C.core i529_l C.pc rfl rfl
    (accessOf_lea u 4 .rax _) (len := 4) (dst := .rax) (by decide) (v := nv (s.pos + scope m a))
    (by rw [step]; show u.regs.set .rax (u.regs.get .rsi + u.regs.get .rbp * 1 + 0x0#64) = _
        rw [rsi, C.scope, pa_lea_val])
    (by rw [step]; show u.rip + _ = _; rw [C.pc, pcOf_next])
    (by rw [step]) (by rw [step]; exact C.core.fr.live)
  have i₁ := mapped_one p₁ C.core C.pc i529_l
  obtain ⟨t₂, v₂, p₂, c₂, pc₂, g₂, m₂⟩ := h.pa_store_cur (d := 0) c₁ (Or.inl rfl) i533_l pc₁
  have i₂ := mapped_one p₂ c₁ pc₁ i533_l
  have posMem : v₂.mem = v₁.mem.writeSize .q (nv a.cursor) (nv (s.pos + scope m a)) := by
    simpa only [Nat.add_zero, g₁, Regs.get_set_same] using m₂
  have cu₂ := cursor_pos_after h (CurAt.same C.cursor m₁) posMem
  rw [toNat_ofNat_lt fit] at cu₂
  have w8 : v₂.mem.readSize .q (nv (a.cursor + 8)) = nv s.next := by
    rw [show nv (a.cursor + 8) = nv a.cursor + 8#64 by rw [← BitVec.ofNat_add]]
    simpa only [c₂.fr.r13] using h.cur8_word c₂ cu₂
  obtain ⟨t₃, v₃, p₃, c₃, m₃, pc₃, g₃⟩ := h.pa_load (X := a.cursor) (k := 8) (V := s.next)
    c₂ i537_l pc₂ (by decide) c₂.fr.r13
    (fun i hi => allowed_rd (Or.inl (h.cursor_readable _ (h.cur_within 8 i (Or.inr rfl) hi)))) w8
  have i₃ := mapped_one p₃ c₂ pc₂ i537_l
  have keep (g : GPR) (h8 : g ≠ .r8) (ha : g ≠ .rax) : v₃.regs.get g = u.regs.get g := by
    rw [g₃, Regs.get_set_ne _ _ _ _ (Ne.symm h8), g₂, g₁, Regs.get_set_ne _ _ _ _ (Ne.symm ha)]
  have o₁ : accessList (observe u (t₁.map Prod.snd)) = [] := by simp [i₁, observe, accessList, accessOf_lea]
  have o₂ : accessList (observe v₁ (t₂.map Prod.snd)) = [⟨true, nv a.cursor + 0#64, 8⟩] := by
    simp [i₂, observe, accessList, accessOf_store, c₁.fr.r13]
  have o₃ : accessList (observe v₂ (t₃.map Prod.snd)) = [⟨false, nv a.cursor + 8#64, 8⟩] := by
    simp [i₃, observe, accessList, accessOf_load, c₂.fr.r13]
  have p₁₂ := p₁.append p₂
  refine ⟨_, v₃, p₁₂.append p₃, c₃, pc₃, CurAt.same cu₂ m₃,
    ⟨(keep _ (by decide) (by decide)).trans C.dest, (keep _ (by decide) (by decide)).trans C.base,
      (keep _ (by decide) (by decide)).trans C.scope⟩,
    (keep _ (by decide) (by decide)).trans rsi, by rw [g₃, Regs.get_set_same], ?_, ?_⟩
  · simp [i₁, i₂, i₃]
  · exact piece_access_append p₁₂ p₃ (piece_access_append p₁ p₂ o₁ o₂) o₃

def byteWriteCode (count : Nat) : List Instr :=
  [i529, i533, i537, i541, i546, i548, i551, i554, i557, i561, i566, i568, i571, i574] ++
    List.replicate (count + 1) movsbI

def byteWriteAccess (a : Args) (r src dst count : Nat) : List DataAccess :=
  [⟨true, nv a.cursor + 0#64, 8⟩, ⟨false, nv a.cursor + 8#64, 8⟩, ⟨false, nv a.ctx + 16#64, 8⟩,
    ⟨true, nv r + 0#64, 8⟩, ⟨true, nv r + 8#64, 8⟩, ⟨false, nv a.ctx + 16#64, 8⟩] ++
    copyAcc (nv src) (nv dst) count

/-- The write path from the accepted span check to the rounded-cursor update. -/
theorem byte_list_write_store {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {r b : Nat} {s : DState} (C : PartLabel e m a u r b s 529) (rsi : u.regs.get .rsi = nv s.pos)
    (at_ : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b s)
    (kind : (nd m a).kind = kindByteList) (limit : ¬(nd m a).length < scope m a)
    (fits : ¬endAddr m a < s.pos + scope m a) (wr : writes m a = true) :
    ∃ t v s', DPiece e m a u v t (scope m a + 15) ∧ Core e m a v ∧ v.rip = pcOf dv e.link 579 ∧
      CurAt e m a v s' ∧ t.map Prod.snd = byteWriteCode (scope m a) ∧
      accessList (observe u (t.map Prod.snd)) = byteWriteAccess a r s.pos s.next (scope m a) := by
  obtain ⟨empty, initPos, baseFits⟩ := partAt_facts h.entry at_
  have mode : ctxWrite m a.ctx ≠ 0 := by rw [(writes_iff _ _).mp wr]; decide
  have step : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok (blSt m a r b s)) := by rw [step_bl at_ kind, if_neg limit, if_neg fits]
  have nextFit : s.next + roundUp8 (scope m a) < 2 ^ 64 := h.next_lt step
  have n64 : s.next < 2 ^ 64 := by omega
  have countFit := scope_lt64 m a
  have endFit := e56_of_entry h.entry
  have rounded := le_rnd8 (scope m a)
  have inputFit : s.pos + scope m a < 2 ^ 64 := by omega
  obtain ⟨fin, hfin, suffix, stores⟩ := h.fin_of_step step
  have refStored : partRefWrite r s.next b (scope m a) ∈ fin.writes := by
    rw [stores]
    simp [blSt, DState.store, empty]
  have dataStored : (s.next, bytesAt m s.pos (scope m a)) ∈ fin.writes := by
    rw [stores]
    simp [blSt, DState.store, empty]
  obtain ⟨t0, v0, p0, c0, q0, cu0, rk, si0, r80, i0, a0⟩ := byte_store_prefix h C rsi inputFit
  obtain ⟨t1, v1, p1, c1, q1, m1, g1, i1, a1⟩ := mode_write_fall h c0 cu0 q0 mode (d := 13) i541_l i546_l
  obtain ⟨t2, v2, p2, c2, q2, m2, g2, i2, a2⟩ := mov_piece3 h c1 i548_l q1 (by decide)
  obtain ⟨t3, v3, p3, c3, q3, m3, g3, i3, a3⟩ := sub_piece3 h c2 i551_l q2 (by decide)
  have regs3 (g : GPR) (ne : g ≠ .rdx) : v3.regs.get g = v0.regs.get g := by
    rw [g3, Regs.get_set_ne _ _ _ _ (Ne.symm ne), g2, Regs.get_set_ne _ _ _ _ (Ne.symm ne), g1]
  have delta : v3.regs.get .rdx = nv (s.next - b) := by
    rw [g3, Regs.get_set_same, g2, Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide), g1, r80, rk.2.1,
      nv_sub baseFits n64]
  have cur3 := CurAt.same cu0 (m3.trans (m2.trans m1))
  obtain ⟨t4, v4, p4, c4, cu4, q4, i4, a4, g4, _⟩ :=
    h.pr2_piece c3 cur3 i554_l i557_l q3 ((regs3 _ (by decide)).trans rk.1) delta
      ((regs3 _ (by decide)).trans rk.2.2) baseFits n64 countFit wr hfin refStored
      ⟨[(s.next, bytesAt m s.pos (scope m a))] ++ suffix, by rw [stores]; simp [blSt, DState.store, empty]⟩
  obtain ⟨t5, v5, p5, c5, q5, m5, g5, i5, a5⟩ := mode_write_fall h c4 cu4 q4 mode (d := 11) i561_l i566_l
  obtain ⟨t6, v6, p6, c6, q6, m6, g6, i6, a6⟩ := mov_piece3 h c5 i568_l q5 (by decide)
  obtain ⟨t7, v7, p7, c7, q7, m7, g7, i7, a7⟩ := mov_piece3 h c6 i571_l q6 (by decide)
  obtain ⟨t8, v8, p8, c8, q8, m8, g8, i8, a8⟩ := mov_piece3 h c7 i574_l q7 (by decide)
  have si8 : v8.regs.get .rsi = nv s.pos := by
    rw [g8, Regs.get_set_ne _ _ _ _ (by decide), g7, Regs.get_set_ne _ _ _ _ (by decide), g6, Regs.get_set_same, g5, g4]
    exact (regs3 _ (by decide)).trans si0
  have di8 : v8.regs.get .rdi = nv s.next := by
    rw [g8, Regs.get_set_ne _ _ _ _ (by decide), g7, Regs.get_set_same, g6, Regs.get_set_ne _ _ _ _ (by decide), g5, g4]
    exact (regs3 _ (by decide)).trans r80
  have cx8 : v8.regs.get .rcx = nv (scope m a) := by
    rw [g8, Regs.get_set_same, g7, Regs.get_set_ne _ _ _ _ (by decide), g6, Regs.get_set_ne _ _ _ _ (by decide), g5, g4]
    exact (regs3 _ (by decide)).trans rk.2.2
  have cu8 := CurAt.same cu4 (m8.trans (m7.trans (m6.trans m5)))
  obtain ⟨t9, v9, p9, c9, cu9, q9, _, _, _⟩ :=
    h.value_copy_piece c8 cu8 i577_l q8 si8 di8 cx8 countFit (by omega) (by omega)
      (fun q lo hi => by unfold Within addr; rw [toNat_ofNat_lt (by omega)]; omega)
      wr hfin dataStored ⟨suffix, by rw [stores]; simp [blSt, DState.store, empty]⟩
  have dst : ∀ k < scope m a, writableW m a (nv (s.next + k)) :=
    fun k hk => h.fin_writable wr hfin dataStored k (by simpa [bytesAt_size] using hk)
  obtain ⟨i9, a9⟩ := h.copy_observe i577_l p9 c8.fr.live q8 c8.fr.df si8 di8 cx8 countFit c8.fr.text dst
  let p01 := p0.append p1
  let p02 := p01.append p2
  let p03 := p02.append p3
  let p04 := p03.append p4
  let p05 := p04.append p5
  let p06 := p05.append p6
  let p07 := p06.append p7
  let p08 := p07.append p8
  refine ⟨_, v9, _, (p08.append p9).congr rfl (by omega), c9, q9, cu9, ?_, ?_⟩
  · simp [byteWriteCode, i0, i1, i2, i3, i4, i5, i6, i7, i8, i9, List.append_assoc]
  · have a01 := piece_access_append p0 p1 a0 a1
    have a02 := piece_access_append p01 p2 a01 a2
    have a03 := piece_access_append p02 p3 a02 a3
    have a04 := piece_access_append p03 p4 a03 a4
    have a05 := piece_access_append p04 p5 a04 a5
    have a06 := piece_access_append p05 p6 a05 a6
    have a07 := piece_access_append p06 p7 a06 a7
    have a08 := piece_access_append p07 p8 a07 a8
    simpa [byteWriteAccess] using piece_access_append p08 p9 a08 a9

end Ssz.X86_64.ssz_decode_value.DecodePub
