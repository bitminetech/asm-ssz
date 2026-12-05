import SszProofs.X86_64.ssz_deserialize.Tail6
import SszProofs.X86_64.ssz_deserialize.WriteCall

namespace Ssz.X86_64.ssz_deserialize

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.Deserialize Ssz.Reference MerkleRec
open Ssz.X86_64.DeSer (dsr testRR jcc8 jmp8 cmpRI subRR movImmD l_fixE2_r l_fixT2_r l_varE2_r l_varT2_r l_end2_r size_r curN)
open Ssz.X86_64.ssz_level_root (nv ld zeroD)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def writeDoneInstr : List Instr := [zeroD, jmp8 5]
def writeTrailingInstr : List Instr := [ld .rcx .rsp 0x20 5, movImmD 6, endCmp, jcc8 .ne 2]
def writeFixedTailInstr : List Instr :=
  [testRR .rax, jcc8 .ne 0x5c, ld .rax .r12 0x20 5, Ssz.X86_64.ssz_level_root.stR .rsp .rax 0x30 5, jmp8 0x3e] ++
    writeTrailingInstr ++ writeDoneInstr
def writeVarTailInstr (kind : Nat) : List Instr :=
  [testRR .rax, jcc8 .ne 0x2f, ld .rax .rsp 0x28 5, subRR .rax .r15,
    Ssz.X86_64.ssz_level_root.stR .rsp .rax 0x30 5, ld .rcx .r12 0 4, cmpRI .rcx 4, jcc8 .e 0x16] ++
  (if kind = 4 then [] else
    [cmpRI .rcx 6, jcc8 .e 0x10] ++ if kind = 6 then [] else writeTrailingInstr) ++ writeDoneInstr

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h
variable {X : Address → Prop}

/-- The second pass's common successful exit: clear the status and jump past the refusal. -/
theorem write_done {w : Cpu} (hu : PS e m a 1 X 0x2b8 w) :
    ∃ tr f, SPiece e m a w f tr 2 ∧ Exit e 0x2c1 f ∧ f.regs.get .rax = 0 ∧ f.mem = w.mem ∧ tr.map Prod.snd = writeDoneInstr := by
  have lz : listed dsr 0x2b8 [zeroD] = true := by decide +kernel
  have lj : listed dsr 0x2ba [jmp8 5] = true := by decide +kernel
  obtain ⟨_, u, p, q, ret, um, _, i1⟩ := h.ps_zero hu lz
  obtain ⟨_, f, j, v, regs, mem, i2⟩ := h.ps_jmp q 5 2 0x2c1 (by rw [size_r]; decide) lj (by decide)
  exact ⟨_, f, p.append j, ⟨v.live, h.ps_text v, v.df, v.rip, v.rsp, v.mm.saved⟩,
    by rw [regs, ret], mem.trans um, by rw [List.map_append, i1, i2]; rfl⟩

omit h in
private theorem psWrite {j j' size form : Nat} {dc : Val} {w f : Cpu} {st : DState}
    (c : AtCall dsr e m a 1 X a.value j' form w)
    (R : WriteReturned dsr e m a X j' size dc w f st) (hj : j = j' + 5) :
    PS e m a 1 X j f :=
  ⟨R.live, R.df, by rw [R.rip, hj], R.rsp, by rw [R.regs _ (by simp [calleeSaved]), c.rbx],
    by rw [R.regs _ (by simp [calleeSaved]), c.r12], by rw [R.regs _ (by simp [calleeSaved]), c.r14],
    by rw [R.regs _ (by simp [calleeSaved]), c.r15]; rfl, R.mm, R.fin,
    by rw [R.regs _ (by simp [calleeSaved]), c.r13], by rw [R.regs _ (by simp [calleeSaved]), c.rbp]⟩

theorem write_trailing (hb : Big m a) {w : Cpu} {pos : Nat} (hu : PS e m a 1 X 0x2a8 w)
    (posW : w.mem.readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 120 + 0x20)) = nv pos)
    (heq : pos = startOf m a + countOf m a) :
    ∃ tr g, SPiece e m a w g tr 4 ∧ PS e m a 1 X 0x2b8 g ∧ g.mem = w.mem ∧ tr.map Prod.snd = writeTrailingInstr := by
  have spv : SP e = nv ((e.cpu.regs.get .rsp).toNat - 120) := rfl
  obtain ⟨a1, h1⟩ := listed_cons2 l_end2_r (j' := 0x2ad) (by show _ + 5 = _; omega)
  obtain ⟨a2, h2⟩ := listed_cons2 h1 (j' := 0x2b2) (by show _ + 5 = _; omega)
  obtain ⟨a3, h3⟩ := listed_cons2 h2 (j' := 0x2b6) (by show _ + 4 = _; omega)
  obtain ⟨_, s1, p1, u1, rcx1, m1, _, i1⟩ := h.ps_ld hu .rcx .rsp 0x20 5 (Or.inr rfl) a1
    (h.safe_frame 0x20 (by omega) w hu.rsp false)
  have rcx1' : s1.regs.get .rcx = nv pos := by rw [rcx1, hu.rsp, spv, ofNat_add_lit]; exact posW
  obtain ⟨_, s2, p2, u2, _, m2, k2, i2⟩ := h.ps_movd u1 6 a2
  have rcx2 : s2.regs.get .rcx = nv pos := by rw [k2 _ (by decide)]; exact rcx1'
  have hy : s2.mem.readSize .q (s2.regs.get .rbx + 0x18) = nv (startOf m a + countOf m a) := by
    rw [u2.rbx, ofNat_add_lit, show a.scratch + 96 + 24 = a.scratch + 120 by omega]; exact u2.fin
  have hF : (Flags.sub .q (s2.regs.get .rcx) (s2.mem.readSize .q (s2.regs.get .rbx + 0x18)) s2.flags).df = false := by
    rw [Ssz.X86_64.df_sub]; exact u2.df
  have fall : Cc.ne.eval (Flags.sub .q (s2.regs.get .rcx) (s2.mem.readSize .q (s2.regs.get .rbx + 0x18)) s2.flags) = false := by
    rw [rcx2, hy, heq, ssz_value_level.ne_sub]
    simp
  have sf := h.scratch_fits
  have big := h.scr_big hb
  obtain ⟨trC, pC, i3⟩ := cmp_jcc (m := m) (a := a) (by simp [routines]) h.adm.valid 0x2b2 0x2b6 0x2b8
    endCmp .ne 2 2 0x2ba (by show _ + 4 = _; omega) (by omega) (by rw [size_r]; decide)
    a3 h3 rfl rfl (by decide) s2 u2.rip u2.live (h.ps_text u2) _
    (MerkleSteps.cmpRM_step s2 u2.live .rcx .rbx 0x18 4)
    (by
      rw [show accessOf endCmp s2 = _ from acc_cmpRM .rcx .rbx 0x18 4 s2]
      intro acc ha k hk
      obtain rfl := List.mem_singleton.mp ha
      have hk8 : k < 8 := hk
      right; right; simp only [Allowed, Bool.false_eq_true, ite_false]
      rw [u2.rbx]
      simp only [ofNat_add_lit, nv_nv]
      exact Or.inr (Or.inl (h.scr_w _ (by omega) (by omega))))
    (by rw [u2.rsp]; exact h.dsp)
  rw [fall] at pC
  simp only [Bool.false_eq_true, ite_false] at pC
  exact ⟨_, _, (p1.append p2).append pC, h.ps_flag u2 0x2b8 _ hF, m2.trans m1, by rw [List.map_append, List.map_append, i1, i2, i3]; rfl⟩

theorem writeFixedTailObserved (hb : Big m a) {w f : Cpu} {size : Nat} {st : DState}
    (hz : (rootNode m a.type).sszSize ≠ 0)
    (c : AtCall dsr e m a 1 X a.value 0x254 0 w)
    (R : WriteReturned dsr e m a X 0x254 size 0xfffffffffffff387 w f st)
    (ends : st.pos = startOf m a + countOf m a) :
    ∃ tr g, SPiece e m a f g tr 11 ∧ Exit e 0x2c1 g ∧ g.regs.get .rax = 0 ∧
      (∀ p : Val, ¬stack e p → g.mem.read p = f.mem.read p) ∧ tr.map Prod.snd = writeFixedTailInstr := by
  have q := psWrite c R (j := 0x259) rfl
  obtain ⟨t1, t2⟩ := listed_cons2 l_fixE2_r (j' := 0x25c) (by show _ + 3 = _; omega)
  obtain ⟨_, g, p1, gl, gm, gr, gd, gz, _, it1⟩ := testjne (m := m) (a := a) (by simp [routines])
    h.adm.valid 0x259 0x5c 0x2ba (by rw [size_r]; decide) t1 t2 (by decide) q.live (h.ps_text q)
    q.rip (by rw [q.rsp]; exact h.dsp)
  have u1 : PS e m a 1 X 0x25e g := h.ps_of_eq q gl gm gr gd (gz R.status)
  obtain ⟨b1, i1⟩ := listed_cons2 l_fixT2_r (j' := 0x263) (by show _ + 5 = _; omega)
  obtain ⟨b2, i2⟩ := listed_cons2 i1 (j' := 0x268) (by show _ + 5 = _; omega)
  obtain ⟨_, s1, p3, u3, _, m3, _, it3⟩ := h.ps_ld u1 .rax .r12 0x20 5 (Or.inl rfl) b1
    (h.safe_root 0x20 (by omega) g u1.r12)
  obtain ⟨_, s2, p4, u4, _, mm4, it4⟩ := h.ps_st48 hb u3 .rax 5 b2
  obtain ⟨_, s3, p5, u5, _, m5, it5⟩ := h.ps_jmp u4 0x3e 2 0x2a8 (by rw [size_r]; decide) i2 (by decide)
  have posW : s3.mem.readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 120 + 0x20)) = nv st.pos := by
    rw [m5, mm4, h.rd_store48 _ _ 0x20 (by omega) (by omega), m3, gm]; exact h.pos_read R.pos
  obtain ⟨_, s, p6, e6, m6, it6⟩ := h.write_trailing hb u5 posW ends
  obtain ⟨_, done, p7, exit, ax, mem, it7⟩ := h.write_done e6
  have outside : ∀ p : Val, ¬stack e p → done.mem.read p = f.mem.read p := by
    intro p ns
    have hr := (h.stack_iff p).not.mp ns
    rw [mem, m6, m5, mm4, store_nat_outside _ _ (by have := h.room; omega) _ _ (by have := h.room; omega), m3, gm]
  exact ⟨_, done, (((((p1.append p3).append p4).append p5).append p6).append p7), exit, ax, outside, by simp [List.map_append, it1, it3, it4, it5, it6, it7, writeFixedTailInstr, jmp8]⟩

theorem writeVariableTailObserved (hb : Big m a) {w f : Cpu} {size : Nat} {st : DState}
    (hz : (rootNode m a.type).sszSize = 0)
    (c : AtCall dsr e m a 1 X a.value 0x281 2 w)
    (R : WriteReturned dsr e m a X 0x281 size 0xfffffffffffff35a w f st)
    (ends : ((rootNode m a.type).kind ≠ kindByteList ∧ (rootNode m a.type).kind ≠ kindBitList) →
      st.pos = startOf m a + countOf m a) :
    ∃ tr g n, n ≤ 16 ∧ SPiece e m a f g tr n ∧ Exit e 0x2c1 g ∧ g.regs.get .rax = 0 ∧
      (∀ p : Val, ¬stack e p → g.mem.read p = f.mem.read p) ∧
      tr.map Prod.snd = writeVarTailInstr (rootNode m a.type).kind := by
  have rm := h.room
  have kl := h.kind_lt
  have q := psWrite c R (j := 0x286) rfl
  obtain ⟨t1, t2⟩ := listed_cons2 l_varE2_r (j' := 0x289) (by show _ + 3 = _; omega)
  obtain ⟨_, g, p1, gl, gm, gr, gd, gz, _, it1⟩ := testjne (m := m) (a := a) (by simp [routines])
    h.adm.valid 0x286 0x2f 0x2ba (by rw [size_r]; decide) t1 t2 (by decide) q.live (h.ps_text q)
    q.rip (by rw [q.rsp]; exact h.dsp)
  have u1 : PS e m a 1 X 0x28b g := h.ps_of_eq q gl gm gr gd (gz R.status)
  obtain ⟨A1, R1⟩ := listed_cons2 l_varT2_r (j' := 0x290) (by show _ + 5 = _; omega)
  obtain ⟨A2, R2⟩ := listed_cons2 R1 (j' := 0x293) (by show _ + 3 = _; omega)
  obtain ⟨A3, R3⟩ := listed_cons2 R2 (j' := 0x298) (by show _ + 5 = _; omega)
  obtain ⟨A4, R4⟩ := listed_cons2 R3 (j' := 0x29c) (by show _ + 4 = _; omega)
  obtain ⟨A5, R5⟩ := listed_cons2 R4 (j' := 0x2a0) (by show _ + 4 = _; omega)
  obtain ⟨A6, R6⟩ := listed_cons2 R5 (j' := 0x2a2) (by show _ + 2 = _; omega)
  obtain ⟨A7, R7⟩ := listed_cons2 R6 (j' := 0x2a6) (by show _ + 4 = _; omega)
  obtain ⟨_, s1, p3, u3, _, m3, _, it3⟩ := h.ps_ld u1 .rax .rsp 0x28 5 (Or.inl rfl) A1
    (h.safe_frame 0x28 (by omega) g u1.rsp false)
  obtain ⟨_, s2, p4, u4, _, m4, it4⟩ := h.ps_sub u3 A2
  obtain ⟨_, s3, p5, u5, _, mm5, it5⟩ := h.ps_st48 hb u4 .rax 5 A3
  obtain ⟨_, s4, p6, u6, rcx6, m6, _, it6⟩ := h.ps_ld u5 .rcx .r12 0 4 (Or.inr rfl) A4
    (h.safe_root 0 (by omega) s3 u5.r12)
  have rcx6' : s4.regs.get .rcx = nv (rootNode m a.type).kind := by
    have addZero : s3.regs.get .r12 + (0 : Val) = s3.regs.get .r12 := BitVec.add_zero _
    rw [rcx6, addZero, u5.r12]
    change s3.mem.readSize .q (nv (rootAddr m a + 0)) = _
    rw [h.root_word u5.mm 0 (by omega), h.rootNode_eq]
    rfl
  have same (p : Val) (ns : ¬stack e p) : s4.mem.read p = f.mem.read p := by
    have off := (h.stack_iff p).not.mp ns
    rw [m6, mm5, store_nat_outside _ _ (by omega) _ _ (by omega), m4, m3, gm]
  obtain ⟨_, w1, p7, reg1, mem1, y1, n1, it7⟩ := h.ps_cmpj u6 4 (by decide) _ kl rcx6' .e 0x16 0x2b8
    (by rw [size_r]; decide) (j := 0x29c) (j2 := 0x2a0) (j3 := 0x2a2) rfl rfl A5 A6 (by decide)
    (decide ((rootNode m a.type).kind = 4)) (h.eq9 _ kl 4 (by decide) _)
  have prefix1 := ((((p1.append p3).append p4).append p5).append p6).append p7
  by_cases hk4 : (rootNode m a.type).kind = 4
  · obtain ⟨_, t, tail, exit, ax, tm, itEnd⟩ := h.write_done (y1 (by simp [hk4]))
    exact ⟨_, t, _, by decide, prefix1.append tail, exit, ax, fun p ns => by rw [tm, mem1, same p ns],
      by simp [prefix1, List.map_append, it1, it3, it4, it5, it6, it7, itEnd, writeVarTailInstr, hk4]⟩
  have u7 := n1 (by simp [hk4])
  obtain ⟨_, w2, p8, reg2, mem2, y2, n2, it8⟩ := h.ps_cmpj u7 6 (by decide) _ kl (by rw [reg1]; exact rcx6') .e 0x10 0x2b8
    (by rw [size_r]; decide) (j := 0x2a2) (j2 := 0x2a6) (j3 := 0x2a8) rfl rfl A7 R7 (by decide)
    (decide ((rootNode m a.type).kind = 6)) (h.eq9 _ kl 6 (by decide) _)
  have prefix2 := prefix1.append p8
  by_cases hk6 : (rootNode m a.type).kind = 6
  · obtain ⟨_, t, tail, exit, ax, tm, itEnd⟩ := h.write_done (y2 (by simp [hk6]))
    exact ⟨_, t, _, by decide, prefix2.append tail, exit, ax, fun p ns => by rw [tm, mem2, mem1, same p ns],
      by simp [prefix2, prefix1, List.map_append, it1, it3, it4, it5, it6, it7, it8, itEnd, writeVarTailInstr, hk4, hk6]⟩
  have u8 := n2 (by simp [hk6])
  have posW : w2.mem.readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 120 + 0x20)) = nv st.pos := by
    rw [mem2, mem1, m6, mm5, h.rd_store48 _ _ 0x20 (by omega) (by omega), m4, m3, gm]
    exact h.pos_read R.pos
  obtain ⟨_, t, trailing, T, sameT, itTrailing⟩ :=
    h.write_trailing hb u8 posW (ends ⟨by simpa [kindByteList] using hk4, by simpa [kindBitList] using hk6⟩)
  obtain ⟨_, done, tail, exit, ax, mem, itEnd⟩ := h.write_done T
  exact ⟨_, done, _, by decide, (prefix2.append trailing).append tail, exit, ax,
    fun p ns => by rw [mem, sameT, mem2, mem1, same p ns],
    by simp [prefix2, prefix1, List.map_append, it1, it3, it4, it5, it6, it7, it8, itEnd, itTrailing, writeVarTailInstr, hk4, hk6]⟩


theorem write_fixed_tail (hb : Big m a) {w f : Cpu} {size : Nat} {st : DState}
    (hz : (rootNode m a.type).sszSize ≠ 0)
    (c : AtCall dsr e m a 1 X a.value 0x254 0 w)
    (R : WriteReturned dsr e m a X 0x254 size 0xfffffffffffff387 w f st)
    (ends : st.pos = startOf m a + countOf m a) :
    ∃ tr g, SPiece e m a f g tr 11 ∧ Exit e 0x2c1 g ∧ g.regs.get .rax = 0 ∧
      ∀ p : Val, ¬stack e p → g.mem.read p = f.mem.read p := by
  obtain ⟨tr, g, run, out, ax, same, _⟩ := h.writeFixedTailObserved hb hz c R ends
  exact ⟨tr, g, run, out, ax, same⟩

theorem write_variable_tail (hb : Big m a) {w f : Cpu} {size : Nat} {st : DState}
    (hz : (rootNode m a.type).sszSize = 0)
    (c : AtCall dsr e m a 1 X a.value 0x281 2 w)
    (R : WriteReturned dsr e m a X 0x281 size 0xfffffffffffff35a w f st)
    (ends : ((rootNode m a.type).kind ≠ kindByteList ∧ (rootNode m a.type).kind ≠ kindBitList) →
      st.pos = startOf m a + countOf m a) :
    ∃ tr g n, n ≤ 16 ∧ SPiece e m a f g tr n ∧ Exit e 0x2c1 g ∧ g.regs.get .rax = 0 ∧
      ∀ p : Val, ¬stack e p → g.mem.read p = f.mem.read p := by
  obtain ⟨tr, g, n, bound, run, out, ax, same, _⟩ := h.writeVariableTailObserved hb hz c R ends
  exact ⟨tr, g, n, bound, run, out, ax, same⟩

end Setup
end Ssz.X86_64.ssz_deserialize
