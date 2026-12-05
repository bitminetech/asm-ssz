import SszProofs.X86_64.ssz_deserialize.Chk

/-! The fixed size checks as one piece (`chk_piece`). -/
namespace Ssz.X86_64.ssz_deserialize
open Ssz.X86_64.DeSer (dsr jcc8 jcc32 jmp8 jmp32 cmpRI cmpRR testRR movImmD subRR fixChk
  l_end_r l_fixE_r l_fixT_r l_varE_r l_varT_r l_zero_r size_r)
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 Ssz.Contract.Deserialize MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI)

/-- The instructions executed on a failed fixed-size check. -/
def chkErrInstr (kind : Nat) : List Instr :=
  [movImmD 5, cmpRI .rcx 3, jcc32 .ne 0x94] ++
    (if kind = 3 then [movImmD 0x1c, jmp32 0x8a] else [])

/-- The fixed-size check stops at the first matching case. -/
def chkInstr (kind count size : Nat) : List Instr :=
  [cmpRI .rcx 9, jcc8 .e 0x24] ++
    if kind = 9 then [] else
      [cmpRI .rcx 7, jcc8 .e 0x1e] ++
        if kind = 7 then [] else
          [cmpRR .rdx .rax, jcc8 .e 0x19] ++
            if count = size then [] else chkErrInstr kind

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h
variable {r : Routine} {o wr v : Nat} {X : Address → Prop}

/-- From `mov $5, %eax` (0xd0): the byte vector test and the two error exits. At most 5 instructions. -/
theorem chk_err (S : ChkSite r o) {w : Cpu} (hu : TOut r e m a wr X v (0xd0 + o) w) :
    ∃ tr w' n, n ≤ 5 ∧ SPiece e m a w w' tr n ∧
      ErrSt r e m a wr X (0x173 + o)
        (if (rootNode m a.type).kind = kindByteVector then Status.COUNT else Status.TRUNCATED) w' ∧ tr.map Prod.snd = chkErrInstr (rootNode m a.type).kind := by
  obtain ⟨-, -, -, -, -, -, c7, c8⟩ := S.parts
  obtain ⟨d1, d2⟩ := S.parts2
  have kl := h.kind_lt
  have dsp := h.dsp
  have text := h.mm_text hu.mm
  have five : ((5 : Val) &&& Size.d.mask &&& Size.d.mask) = nv 5 := by decide
  have pB := one_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) r S.member (0xd0 + o) (movImmD 5) c7 w hu.rip
    hu.live text rfl rfl (by simp [movImmD, accessOf_movImmD, safeAcc_nil]) (by rw [hu.rsp]; exact dsp)
  rw [show X86.step (movImmD 5) w = {w with regs := w.regs.set .rax ((5 : Val) &&& Size.d.mask &&& Size.d.mask), rip := w.rip + BitVec.ofNat 64 5} from ssz_get_generalized_index.movImmD_step w hu.live .rax 5 5, five] at pB
  generalize hw4 : ({w with regs := w.regs.set .rax (nv 5), rip := w.rip + BitVec.ofNat 64 5} : Cpu) = w4 at pB
  have l4 : w4.ms = none := by rw [← hw4]; exact hu.live
  have pc4 : w4.rip = pcOf r e.link (0xd5 + o) := by
    rw [← hw4]; show w.rip + _ = _; rw [hu.rip, pcOf_next, show 0xd0 + o + 5 = 0xd5 + o by omega]
  have rs4 : w4.regs = w.regs.set .rax (nv 5) := by rw [← hw4]
  have m4 : w4.mem = w.mem := by rw [← hw4]
  have fl4 : w4.flags = w.flags := by rw [← hw4]
  have rcx4 : w4.regs.get .rcx = nv (rootNode m a.type).kind := by
    rw [rs4, Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.rcx
  have rsp4 : w4.regs.get .rsp = SP e := by
    rw [rs4, Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.rsp
  have rax4 : w4.regs.get .rax = nv 5 := by rw [rs4, Regs.get_set_same]
  have hF4 : (Flags.sub .q (w4.regs.get .rcx) 3 w4.flags).df = false := by
    rw [Ssz.X86_64.df_sub, fl4]; exact hu.df
  have ev : Cc.ne.eval (Flags.sub .q (w4.regs.get .rcx) 3 w4.flags) =
      !decide ((rootNode m a.type).kind = 3) := by
    rw [rcx4]; exact h.ne9 _ kl 3 (by decide) _
  obtain ⟨trC, pC, eC⟩ := cmp_jcc (m := m) (a := a) S.member h.adm.valid (0xd5 + o) (0xd9 + o) (0xdf + o) (cmpRI .rcx 3) .ne
    0x94 6 (0x173 + o) (by show _ + 4 = _; omega) (by omega) S.bound c8 S.l_jne5 rfl rfl S.t_ne w4 pc4 l4
    (by rw [m4]; exact text) _ (cmpRegImm_step w4 l4 .rcx 3 4) (by simp [cmpRI, accessOf_binRegImm, safeAcc_nil])
    (by rw [rsp4]; exact dsp)
  have ek : kindByteVector = 3 := rfl
  by_cases hk : (rootNode m a.type).kind = 3
  · -- a byte vector: `mov $0x1c, %eax`, `jmp`
    have hc : Cc.ne.eval (Flags.sub .q (w4.regs.get .rcx) 3 w4.flags) = false := by rw [ev]; simp [hk]
    rw [hc] at pC
    simp only [Bool.false_eq_true, if_false] at pC
    generalize hw5 : ({w4 with rip := pcOf r e.link (0xdf + o), flags := Flags.sub .q (w4.regs.get .rcx) 3 w4.flags} : Cpu) = w5 at pC
    have l5 : w5.ms = none := by rw [← hw5]; exact l4
    have pc5 : w5.rip = pcOf r e.link (0xdf + o) := by rw [← hw5]
    have rs5 : w5.regs = w4.regs := by rw [← hw5]
    have m5 : w5.mem = w4.mem := by rw [← hw5]
    have fl5 : w5.flags.df = false := by rw [← hw5]; exact hF4
    have t5 : TextLoaded e.link w5.mem := by rw [m5, m4]; exact text
    have x1c : ((0x1c : Val) &&& Size.d.mask &&& Size.d.mask) = nv 0x1c := by decide
    have pD := one_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) r S.member (0xdf + o) (movImmD 0x1c) d1 w5 pc5
      l5 t5 rfl rfl (by simp [movImmD, accessOf_movImmD, safeAcc_nil]) (by rw [rs5, rsp4]; exact dsp)
    rw [show X86.step (movImmD 0x1c) w5 = {w5 with regs := w5.regs.set .rax ((0x1c : Val) &&& Size.d.mask &&& Size.d.mask), rip := w5.rip + BitVec.ofNat 64 5} from ssz_get_generalized_index.movImmD_step w5 l5 .rax 0x1c 5, x1c] at pD
    generalize hw6 : ({w5 with regs := w5.regs.set .rax (nv 0x1c), rip := w5.rip + BitVec.ofNat 64 5} : Cpu) = w6 at pD
    have l6 : w6.ms = none := by rw [← hw6]; exact l5
    have pc6 : w6.rip = pcOf r e.link (0xe4 + o) := by
      rw [← hw6]; show w5.rip + _ = _; rw [pc5, pcOf_next, show 0xdf + o + 5 = 0xe4 + o by omega]
    have rs6 : w6.regs = w5.regs.set .rax (nv 0x1c) := by rw [← hw6]
    have m6 : w6.mem = w5.mem := by rw [← hw6]
    have fl6 : w6.flags.df = false := by rw [← hw6]; exact fl5
    have t6 : TextLoaded e.link w6.mem := by rw [m6]; exact t5
    have rsp6 : w6.regs.get .rsp = SP e := by
      rw [rs6, Regs.get_set_ne _ _ _ _ (by decide), rs5]; exact rsp4
    have pE := one_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) r S.member (0xe4 + o) (jmp32 0x8a) d2 w6 pc6
      l6 t6 rfl rfl (by simp [jmp32, accessOf_jmp, safeAcc_nil]) (by rw [rsp6]; exact dsp)
    have cn : canonical (w6.rip + BitVec.ofNat 64 5 + 0x8a) = true := by
      rw [pc6, pcOf_jump r e.link (0xe4 + o) 5 (0x173 + o) 0x8a S.t_jmp]
      exact pcOf_canonical r S.member e.link h.adm.valid _ S.bound
    rw [show X86.step (jmp32 0x8a) w6 = {w6 with rip := w6.rip + BitVec.ofNat 64 5 + 0x8a} from jmp_step w6 l6 0x8a 5 cn] at pE
    refine ⟨_, _, 5, by omega, (((pB.append pC).append pD).append pE).congr rfl rfl, ?_, ?_⟩
    · rw [if_pos (by rw [ek]; exact hk)]
      refine ⟨l6, fl6, ?_, rsp6, ?_, ?_⟩
      · show w6.rip + BitVec.ofNat 64 5 + 0x8a = _
        rw [pc6, pcOf_jump r e.link (0xe4 + o) 5 (0x173 + o) 0x8a S.t_jmp]
      · show (w6.regs).get .rax = _
        rw [rs6, Regs.get_set_same]; rfl
      · show Mm e m a wr X w6.mem
        rw [m6, m5, m4]; exact hu.mm
    · simp [chkErrInstr, hk, eC, jcc32]
  · have hc : Cc.ne.eval (Flags.sub .q (w4.regs.get .rcx) 3 w4.flags) = true := by rw [ev]; simp [hk]
    rw [hc] at pC
    simp only [if_true] at pC
    refine ⟨_, _, 3, by omega, (pB.append pC).congr rfl rfl, ?_, ?_⟩
    · rw [if_neg (by rw [ek]; exact hk)]
      refine ⟨l4, hF4, rfl, rsp4, rax4, ?_⟩
      show Mm e m a wr X w4.mem
      rw [m4]; exact hu.mm
    · simp [chkErrInstr, hk, eC, jcc32]

/-- The fixed size checks of the contract's reference pass. -/
def FixPass (m : Bytes) (a : Args) : Prop :=
  (rootNode m a.type).kind = kindContainer ∨ (rootNode m a.type).kind = kindVector ∨
    countOf m a = (rootNode m a.type).sszSize

/-- The error code of the fixed size checks. -/
def FixCode (m : Bytes) (a : Args) : Nat :=
  if (rootNode m a.type).kind = kindByteVector then Status.COUNT else Status.TRUNCATED

/-- The checks (0xbf): to the call setup when they pass, else to the error label (0x173). -/
theorem chk_pieceMem (S : ChkSite r o) {w : Cpu} (hu : TOut r e m a wr X v (0xbf + o) w) :
    ∃ tr w' n, n ≤ 11 ∧ SPiece e m a w w' tr n ∧
      (FixPass m a → TOut r e m a wr X v (0xe9 + o) w') ∧
      (¬FixPass m a → ErrSt r e m a wr X (0x173 + o) (FixCode m a) w') ∧
      tr.map Prod.snd = chkInstr (rootNode m a.type).kind (countOf m a) (rootNode m a.type).sszSize ∧
      (FixPass m a → w'.mem = w.mem) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := S.parts
  have kl := h.kind_lt
  have sl := h.ssz_lt
  have cl := h.count_lt
  have bnd : 0xe9 + o < r.bytes.size := by have := S.bound; omega
  have k9 : kindContainer = 9 := rfl
  have k7 : kindVector = 7 := rfl
  have F1 : (Flags.sub .q (w.regs.get .rcx) 9 w.flags).df = false := by rw [Ssz.X86_64.df_sub]; exact hu.df
  obtain ⟨tr1, w1, p1, y1, n1, i1, m1⟩ := h.cmpj_tout S.member (0xbf + o) (0xc3 + o) (0xc5 + o) (cmpRI .rcx 9) .e 0x24 2
    (0xe9 + o) (by show _ + 4 = _; omega) (by omega) bnd c1 c2 rfl rfl S.t_9 hu _ F1
    (cmpRegImm_step w hu.live .rcx 9 4) (by simp [cmpRI, accessOf_binRegImm])
    (decide ((rootNode m a.type).kind = 9)) (by rw [hu.rcx, show (9 : Val) = nv 9 from rfl]; exact h.eq9 _ kl 9 (by decide) _)
  by_cases k1 : (rootNode m a.type).kind = 9
  · refine ⟨_, w1, _, ?_, p1, fun _ => y1 (by simp [k1]), fun hn => absurd (Or.inl (by rw [k9]; exact k1)) hn, ?_, fun _ => m1⟩
    · omega
    · simpa [chkInstr, k1, jcc8] using i1
  have hu1 := n1 (by simp [k1])
  have F2 : (Flags.sub .q (w1.regs.get .rcx) 7 w1.flags).df = false := by rw [Ssz.X86_64.df_sub]; exact hu1.df
  obtain ⟨tr2, w2, p2, y2, n2, i2, m2⟩ := h.cmpj_tout S.member (0xc5 + o) (0xc9 + o) (0xcb + o) (cmpRI .rcx 7) .e 0x1e 2
    (0xe9 + o) (by show _ + 4 = _; omega) (by omega) bnd c3 c4 rfl rfl S.t_7 hu1 _ F2
    (cmpRegImm_step w1 hu1.live .rcx 7 4) (by simp [cmpRI, accessOf_binRegImm])
    (decide ((rootNode m a.type).kind = 7)) (by
      rw [hu1.rcx, show (7 : Val) = nv 7 from rfl]; exact h.eq9 _ kl 7 (by decide) _)
  by_cases k2 : (rootNode m a.type).kind = 7
  · refine ⟨_, w2, _, ?_, p1.append p2, fun _ => y2 (by simp [k2]),
      fun hn => absurd (Or.inr (Or.inl (by rw [k7]; exact k2))) hn, ?_, fun _ => m2.trans m1⟩
    · omega
    · simp [chkInstr, k1, k2, i1, i2, jcc8]
  have hu2 := n2 (by simp [k2])
  have F3 : (Flags.sub .q (w2.regs.get .rdx) (w2.regs.get .rax) w2.flags).df = false := by
    rw [Ssz.X86_64.df_sub]; exact hu2.df
  obtain ⟨tr3, w3, p3, y3, n3, i3, m3⟩ := h.cmpj_tout S.member (0xcb + o) (0xce + o) (0xd0 + o) (cmpRR .rdx .rax) .e 0x19 2
    (0xe9 + o) (by show _ + 3 = _; omega) (by omega) bnd c5 c6 rfl rfl S.t_n hu2 _ F3
    (cmpRegReg_step w2 hu2.live .rdx .rax 3) (by simp [cmpRR, accessOf_binRegReg])
    (decide (countOf m a = (rootNode m a.type).sszSize)) (by rw [hu2.rdx, hu2.rax]; exact h.eq9 _ cl _ sl _)
  by_cases k3 : countOf m a = (rootNode m a.type).sszSize
  · refine ⟨_, w3, _, ?_, (p1.append p2).append p3, fun _ => y3 (by simp [k3]),
      fun hn => absurd (Or.inr (Or.inr k3)) hn, ?_, fun _ => m3.trans (m2.trans m1)⟩
    · omega
    · simp [chkInstr, k1, k2, k3, i1, i2, i3, jcc8]
  have hu3 := n3 (by simp [k3])
  obtain ⟨tr4, w4, n4, hn4, p4, e4, i4⟩ := h.chk_err S hu3
  refine ⟨_, w4, _, ?_, ((p1.append p2).append p3).append p4, fun hp => ?_, fun _ => e4, ?_, ?_⟩
  · omega
  · rcases hp with q | q | q
    · exact absurd (k9 ▸ q) k1
    · exact absurd (k7 ▸ q) k2
    · exact absurd q k3
  · simp [chkInstr, k1, k2, k3, i1, i2, i3, i4, jcc8]

  · intro yes
    exact False.elim (yes.elim (fun q => k1 (k9 ▸ q)) (fun q => q.elim (fun q => k2 (k7 ▸ q)) k3))

theorem chk_piece (S : ChkSite r o) {w : Cpu} (hu : TOut r e m a wr X v (0xbf + o) w) :
    ∃ tr w' n, n ≤ 11 ∧ SPiece e m a w w' tr n ∧
      (FixPass m a → TOut r e m a wr X v (0xe9 + o) w') ∧
      (¬FixPass m a → ErrSt r e m a wr X (0x173 + o) (FixCode m a) w') ∧
      tr.map Prod.snd = chkInstr (rootNode m a.type).kind (countOf m a) (rootNode m a.type).sszSize := by
  obtain ⟨tr, w, n, bound, piece, yes, no, obs, _⟩ := h.chk_pieceMem S hu
  exact ⟨tr, w, n, bound, piece, yes, no, obs⟩

end Setup

end Ssz.X86_64.ssz_deserialize
