import SszProofs.X86_64.ssz_deserialize.Tail5
import SszProofs.Reference.DecodeRequests2

/-! The tail, part 5: `fix_tail` (0x112) and `var_tail` (0x13f), from the state after the call
to the exit state at LEAVE. -/
namespace Ssz.X86_64.ssz_deserialize
open Ssz.X86_64.DeSer (dsr jcc8 jcc32 jmp8 cmpRI testRR movImmD subRR
  l_end_r l_fixE_r l_fixT_r l_varE_r l_varT_r l_zero_r size_r curN read_of_holds MVerdict)
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 Ssz.Contract.Deserialize MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI ld stR zeroD retI)
open Ssz.X86_64.ssz_hash_tree_root (rd_over u64_of_read read_same movE)

open Setup (endInstr)

def fixedTailInstr (walk : Except Nat Ssz.Reference.DState) (fin : Nat) : List Instr :=
  [testRR .rax, jcc8 .ne 0x5c] ++
    match walk with
    | .error _ => errInstr
    | .ok st => [ld .rax .r12 0x20 5, stR .rsp .rax 0x30 5, jmp8 0x3e] ++ endInstr (decide (st.pos = fin))

def variableTailInstr (walk : Except Nat Ssz.Reference.DState) (kind fin : Nat) : List Instr :=
  [testRR .rax, jcc8 .ne 0x2f] ++
    match walk with
    | .error _ => errInstr
    | .ok st =>
      [ld .rax .rsp 0x28 5, subRR .rax .r15, stR .rsp .rax 0x30 5, ld .rcx .r12 0 4,
        cmpRI .rcx 4, jcc8 .e 0x16] ++
        if kind = 4 then okInstr else
          [cmpRI .rcx 6, jcc8 .e 0x10] ++
            if kind = 6 then okInstr else endInstr (decide (st.pos = fin))

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h
variable {wr : Nat} {X : Address → Prop}

theorem ps_sub {j : Nat} {w : Cpu} (hu : PS e m a wr X j w) (l : listed dsr j [subRR .rax .r15] = true) :
    ∃ tr s1, SPiece e m a w s1 tr 1 ∧ PS e m a wr X (j + 3) s1 ∧ s1.regs.get .rax = w.regs.get .rax - nv (if wr = 0 then 0 else a.value) ∧
      s1.mem = w.mem ∧ tr.map Prod.snd = [subRR .rax .r15] := by
  have p := one_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) dsr (by simp [routines]) j (subRR .rax .r15) l w
    hu.rip hu.live (h.ps_text hu) (by simp [subRR, Crypto.X86_64.isReturn]) (by simp [subRR, isCall])
    (by simp [subRR, accessOf_binRegReg, safeAcc_nil]) (by rw [hu.rsp]; exact h.dsp)
  rw [show X86.step (subRR .rax .r15) w = _ from subRR_stepD w hu.live .rax .r15 3, hu.r15] at p
  have ne : ∀ g, g ≠ .rax → ({w with regs := w.regs.set .rax (w.regs.get .rax - nv (if wr = 0 then 0 else a.value)), rip := w.rip + BitVec.ofNat 64 3, flags := Flags.sub .q (w.regs.get .rax) (nv (if wr = 0 then 0 else a.value)) w.flags} : Cpu).regs.get g = w.regs.get g := fun g hg => by
    show (w.regs.set .rax _).get g = _; rw [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  refine ⟨_, _, p, ⟨hu.live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hu.mm, hu.fin, by rw [ne _ (by decide)]; exact hu.r13, by rw [ne _ (by decide)]; exact hu.rbp⟩, ?_, rfl, rfl⟩
  · show (Flags.sub .q _ _ _).df = false; rw [Ssz.X86_64.df_sub]; exact hu.df
  · show w.rip + _ = _; rw [hu.rip, pcOf_next]
  · rw [ne _ (by decide)]; exact hu.rsp
  · rw [ne _ (by decide)]; exact hu.rbx
  · rw [ne _ (by decide)]; exact hu.r12
  · rw [ne _ (by decide)]; exact hu.r14
  · rw [ne _ (by decide)]; exact hu.r15
  · show (w.regs.set .rax _).get .rax = _; rw [Regs.get_set_same]

theorem mem_lt : (rootNode m a.type).memSize < 2 ^ 64 := by
  rw [h.rootNode_eq]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _

theorem pos_read {f : Cpu} {p : Nat} (hp : HoldsU64 (fun q => f.mem.read q) (curN e) p) :
    f.mem.readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 120 + 0x20)) = nv p := by
  have := read_of_holds f.mem (curN e) p hp
  rwa [show (e.cpu.regs.get .rsp).toNat - 120 + 0x20 = curN e by unfold curN; have := h.room; omega]

theorem next_read {f : Cpu} {p : Nat} (hp : HoldsU64 (fun q => f.mem.read q) (curN e + 8) p) :
    f.mem.readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 120 + 0x28)) = nv p := by
  have := read_of_holds f.mem (curN e + 8) p hp
  rwa [show (e.cpu.regs.get .rsp).toNat - 120 + 0x28 = curN e + 8 by unfold curN; have := h.room; omega]

/-- The tail of a fixed size root: from the state after the call at 0x10d. -/
theorem fix_tail (hb : Big m a) {w f : Cpu} (c : AtCall dsr e m a 0 X 0 0x10d 0 w)
    (hf : AfterCall dsr e m a 0 X 0x10d w f) :
    ∃ tr g n, n ≤ 16 ∧ SPiece e m a f g tr n ∧
      (∀ c', mwalk m a = .error c' → DExit e m a X g c' 0) ∧
      (∀ st, mwalk m a = .ok st → st.pos ≠ startOf m a + countOf m a → DExit e m a X g 6 0) ∧
      (∀ st, mwalk m a = .ok st → st.pos = startOf m a + countOf m a →
        DExit e m a X g 0 (rootNode m a.type).memSize) ∧
      tr.map Prod.snd = fixedTailInstr (mwalk m a) (startOf m a + countOf m a) := by
  have rm := h.room
  have spv : SP e = nv ((e.cpu.regs.get .rsp).toNat - 120) := rfl
  have u : PS e m a 0 X 0x112 f := PS.of_after c hf rfl
  obtain ⟨t1, t2⟩ := listed_cons2 l_fixE_r (j' := 0x112 + 3) (by show _ + 3 = _; omega)
  obtain ⟨tr1, g, p1, gl, gm, gr, gd, gz, gnz, i₁⟩ := testjne (m := m) (a := a) (by simp [routines]) h.adm.valid 0x112 0x5c
    0x173 (by rw [size_r]; decide) t1 t2 (by decide) u.live (h.ps_text u) u.rip (by rw [u.rsp]; exact h.dsp)
  have hv := hf.ver
  rcases hW : mwalk m a with c' | st
  · rw [hW] at hv
    unfold MVerdict at hv
    have hne := Ssz.Proofs.Reference.DecodeRequests2.walk_err_ne0 _ _ _ _ _ _ _ _ _ (show _ from hW)
    have hc64 : c' < 2 ^ 64 := by rw [← hv]; exact (f.regs.get .rax).isLt
    have hax : f.regs.get .rax = nv c' := by
      apply BitVec.eq_of_toNat_eq; rw [toNat_ofNat_lt hc64]; exact hv
    have nz : f.regs.get .rax ≠ 0 := by rw [hax]; exact fun q => hne ((nv_eq_zero c' hc64).mp q)
    obtain ⟨tr2, g2, p2, d2, i₂⟩ := h.err_exit (w := g) (code := c')
      ⟨gl, by rw [gd]; exact u.df, gnz nz, by rw [gr]; exact u.rsp, by rw [gr]; exact hax, by rw [gm]; exact u.mm⟩
      hne hc64
    refine ⟨_, g2, _, ?_, p1.append p2, fun c'' hc'' => ?_, fun st hst => ?_, fun st hst => ?_, ?_⟩
    · omega
    · cases hc''; exact d2
    · cases hst
    · cases hst
    · simp [fixedTailInstr, hW, i₁, i₂]
  · rw [hW] at hv
    unfold MVerdict at hv
    obtain ⟨hv0, hpos, hnext⟩ := hv
    have hax0 : f.regs.get .rax = 0 := BitVec.eq_of_toNat_eq (by rw [hv0]; rfl)
    have u1 : PS e m a 0 X 0x117 g := h.ps_of_eq u gl gm gr gd (gz hax0)
    obtain ⟨b1, i1⟩ := listed_cons2 l_fixT_r (j' := 0x11c) (by show _ + 5 = _; omega)
    obtain ⟨b2, i2⟩ := listed_cons2 i1 (j' := 0x121) (by show _ + 5 = _; omega)
    obtain ⟨tr3, s1, p3, u3, rax3, m3, _, i₃⟩ := h.ps_ld u1 .rax .r12 0x20 5 (Or.inl rfl) b1
      (h.safe_root 0x20 (by omega) g u1.r12)
    have rax3' : s1.regs.get .rax = nv (rootNode m a.type).memSize := by
      rw [rax3, u1.r12, ofNat_add_lit, h.root_word u1.mm 32 (by omega), h.rootNode_eq]; rfl
    obtain ⟨tr4, s2, p4, u4, r4, mm4, i₄⟩ := h.ps_st48 hb u3 .rax 5 b2
    obtain ⟨tr5, s3, p5, u5, r5, m5, i₅⟩ := h.ps_jmp u4 0x3e 2 0x161 (by rw [size_r]; decide) i2 (by decide)
    have posW : s3.mem.readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 120 + 0x20)) = nv st.pos := by
      rw [m5, mm4, h.rd_store48 _ _ 0x20 (by omega) (by omega), m3, gm]; exact h.pos_read hpos
    have szW : s3.mem.readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 120 + 0x30)) = nv (rootNode m a.type).memSize := by
      rw [m5, mm4, load_store, rax3']
    obtain ⟨tr6, g3, n6, hn6, p6, e1, e2, i₆⟩ := h.end_stage hb u5 posW szW hpos.1 h.mem_lt
    refine ⟨_, g3, _, ?_, ((((p1.append p3).append p4).append p5).append p6), fun c'' hc'' => ?_,
      fun st' hst' => ?_, fun st' hst' => ?_, ?_⟩
    · omega
    · cases hc''
    · cases hst'; exact e1
    · cases hst'; exact e2
    · simp [fixedTailInstr, hW, i₁, i₃, i₄, i₅, i₆, jmp8]

set_option maxHeartbeats 2000000 in
/-- The tail of a variable size root: from the state after the call at 0x13a. -/
theorem var_tail (hb : Big m a) {w f : Cpu} (c : AtCall dsr e m a 0 X 0 0x13a 2 w)
    (hf : AfterCall dsr e m a 0 X 0x13a w f) :
    ∃ tr g n, n ≤ 22 ∧ SPiece e m a f g tr n ∧
      (∀ c', mwalk m a = .error c' → DExit e m a X g c' 0) ∧
      (∀ st, mwalk m a = .ok st → ((rootNode m a.type).kind = kindByteList ∨ (rootNode m a.type).kind = kindBitList) →
        DExit e m a X g 0 st.next) ∧
      (∀ st, mwalk m a = .ok st → ¬((rootNode m a.type).kind = kindByteList ∨ (rootNode m a.type).kind = kindBitList) →
        st.pos ≠ startOf m a + countOf m a → DExit e m a X g 6 0) ∧
      (∀ st, mwalk m a = .ok st → ¬((rootNode m a.type).kind = kindByteList ∨ (rootNode m a.type).kind = kindBitList) →
        st.pos = startOf m a + countOf m a → DExit e m a X g 0 st.next) ∧
      tr.map Prod.snd = variableTailInstr (mwalk m a) (rootNode m a.type).kind (startOf m a + countOf m a) := by
  have rm := h.room
  have kl := h.kind_lt
  have spv : SP e = nv ((e.cpu.regs.get .rsp).toNat - 120) := rfl
  have u : PS e m a 0 X 0x13f f := PS.of_after c hf rfl
  obtain ⟨t1, t2⟩ := listed_cons2 l_varE_r (j' := 0x13f + 3) (by show _ + 3 = _; omega)
  obtain ⟨tr1, g, p1, gl, gm, gr, gd, gz, gnz, i₁⟩ := testjne (m := m) (a := a) (by simp [routines]) h.adm.valid 0x13f 0x2f
    0x173 (by rw [size_r]; decide) t1 t2 (by decide) u.live (h.ps_text u) u.rip (by rw [u.rsp]; exact h.dsp)
  have hv := hf.ver
  rcases hW : mwalk m a with c' | st
  · rw [hW] at hv
    unfold MVerdict at hv
    have hne := Ssz.Proofs.Reference.DecodeRequests2.walk_err_ne0 _ _ _ _ _ _ _ _ _ (show _ from hW)
    have hc64 : c' < 2 ^ 64 := by rw [← hv]; exact (f.regs.get .rax).isLt
    have hax : f.regs.get .rax = nv c' := by
      apply BitVec.eq_of_toNat_eq; rw [toNat_ofNat_lt hc64]; exact hv
    have nz : f.regs.get .rax ≠ 0 := by rw [hax]; exact fun q => hne ((nv_eq_zero c' hc64).mp q)
    obtain ⟨tr2, g2, p2, d2, i₂⟩ := h.err_exit (w := g) (code := c')
      ⟨gl, by rw [gd]; exact u.df, gnz nz, by rw [gr]; exact u.rsp, by rw [gr]; exact hax, by rw [gm]; exact u.mm⟩
      hne hc64
    refine ⟨_, g2, _, ?_, p1.append p2, fun c'' hc'' => ?_, fun st hst => ?_, fun st hst => ?_, fun st hst => ?_, ?_⟩
    · omega
    · cases hc''; exact d2
    · cases hst
    · cases hst
    · cases hst
    · simp [variableTailInstr, hW, i₁, i₂]
  · rw [hW] at hv
    unfold MVerdict at hv
    obtain ⟨hv0, hpos, hnext⟩ := hv
    have hax0 : f.regs.get .rax = 0 := BitVec.eq_of_toNat_eq (by rw [hv0]; rfl)
    have u1 : PS e m a 0 X 0x144 g := h.ps_of_eq u gl gm gr gd (gz hax0)
    obtain ⟨A1, R1⟩ := listed_cons2 l_varT_r (j' := 0x149) (by show _ + 5 = _; omega)
    obtain ⟨A2, R2⟩ := listed_cons2 R1 (j' := 0x14c) (by show _ + 3 = _; omega)
    obtain ⟨A3, R3⟩ := listed_cons2 R2 (j' := 0x151) (by show _ + 5 = _; omega)
    obtain ⟨A4, R4⟩ := listed_cons2 R3 (j' := 0x155) (by show _ + 4 = _; omega)
    obtain ⟨A5, R5⟩ := listed_cons2 R4 (j' := 0x159) (by show _ + 4 = _; omega)
    obtain ⟨A6, R6⟩ := listed_cons2 R5 (j' := 0x15b) (by show _ + 2 = _; omega)
    obtain ⟨A7, R7⟩ := listed_cons2 R6 (j' := 0x15f) (by show _ + 4 = _; omega)
    obtain ⟨tr3, s1, p3, u3, rax3, m3, _, i₃⟩ := h.ps_ld u1 .rax .rsp 0x28 5 (Or.inl rfl) A1
      (h.safe_frame 0x28 (by omega) g u1.rsp false)
    have rax3' : s1.regs.get .rax = nv st.next := by
      rw [rax3, u1.rsp, spv, ofNat_add_lit, gm]; exact h.next_read hnext
    obtain ⟨tr4, s2, p4, u4, rax4, m4, i₄⟩ := h.ps_sub u3 A2
    have rax4' : s2.regs.get .rax = nv st.next := by
      rw [rax4, rax3']
      exact BitVec.sub_zero _
    obtain ⟨tr5, s3, p5, u5, r5, mm5, i₅⟩ := h.ps_st48 hb u4 .rax 5 A3
    have szW : s3.mem.readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 120 + 0x30)) = nv st.next := by
      rw [mm5, load_store, rax4']
    obtain ⟨tr6, s4, p6, u6, rcx6, m6, _, i₆⟩ := h.ps_ld u5 .rcx .r12 0 4 (Or.inr rfl) A4
      (h.safe_root 0 (by omega) s3 u5.r12)
    have rcx6' : s4.regs.get .rcx = nv (rootNode m a.type).kind := by
      have addZero : s3.regs.get .r12 + (0 : BitVec 64) = s3.regs.get .r12 := BitVec.add_zero _
      rw [rcx6, addZero, u5.r12]
      change s3.mem.readSize .q (nv (rootAddr m a + 0)) = _
      rw [h.root_word u5.mm 0 (by omega), h.rootNode_eq]
      rfl
    have hn64 := hnext.1
    have kb : kindByteList = 4 := rfl
    have kc : kindBitList = 6 := rfl
    obtain ⟨tr7, w1, p7, rg1, mem1, y1, n1, i₇⟩ := h.ps_cmpj u6 4 (by decide) _ kl rcx6' .e 0x16 0x171
      (by rw [size_r]; decide) (j := 0x155) (j2 := 0x159) (j3 := 0x15b) rfl rfl A5 A6 (by decide)
      (decide ((rootNode m a.type).kind = 4)) (h.eq9 _ kl 4 (by decide) _)
    have szW1 : w1.mem.readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 120 + 0x30)) = nv st.next := by
      rw [mem1, m6]; exact szW
    by_cases hk4 : (rootNode m a.type).kind = 4
    · obtain ⟨tr8, g8, p8, d8, i₈⟩ := h.ok_exit (y1 (by simp [hk4])) st.next szW1
      refine ⟨_, g8, _, ?_, ((((((p1.append p3).append p4).append p5).append p6).append p7).append p8),
        fun c'' hc'' => ?_, fun st' hst' _ => ?_, fun st' hst' hn => ?_, fun st' hst' hn => ?_, ?_⟩
      · omega
      · cases hc''
      · cases hst'; exact d8
      · exact absurd (Or.inl (by rw [kb]; exact hk4)) hn
      · exact absurd (Or.inl (by rw [kb]; exact hk4)) hn
      · simp [variableTailInstr, hW, i₁, i₃, i₄, i₅, i₆, i₇, i₈, hk4, nv]
    have u7 := n1 (by simp [hk4])
    obtain ⟨tr8, w2, p8, rg2, mem2, y2, n2, i₈⟩ := h.ps_cmpj u7 6 (by decide) _ kl (by rw [rg1]; exact rcx6') .e 0x10 0x171
      (by rw [size_r]; decide) (j := 0x15b) (j2 := 0x15f) (j3 := 0x161) rfl rfl A7 R7 (by decide)
      (decide ((rootNode m a.type).kind = 6)) (h.eq9 _ kl 6 (by decide) _)
    have szW2 : w2.mem.readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 120 + 0x30)) = nv st.next := by
      rw [mem2]; exact szW1
    by_cases hk6 : (rootNode m a.type).kind = 6
    · obtain ⟨tr9, g9, p9, d9, i₉⟩ := h.ok_exit (y2 (by simp [hk6])) st.next szW2
      refine ⟨_, g9, _, ?_, (((((((p1.append p3).append p4).append p5).append p6).append p7).append p8).append p9),
        fun c'' hc'' => ?_, fun st' hst' _ => ?_, fun st' hst' hn => ?_, fun st' hst' hn => ?_, ?_⟩
      · omega
      · cases hc''
      · cases hst'; exact d9
      · exact absurd (Or.inr (by rw [kc]; exact hk6)) hn
      · exact absurd (Or.inr (by rw [kc]; exact hk6)) hn
      · simp [variableTailInstr, hW, i₁, i₃, i₄, i₅, i₆, i₇, i₈, i₉, hk4, hk6, nv]
    have u8 := n2 (by simp [hk6])
    have posW : w2.mem.readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 120 + 0x20)) = nv st.pos := by
      rw [mem2, mem1, m6, mm5, h.rd_store48 _ _ 0x20 (by omega) (by omega), m4, m3, gm]; exact h.pos_read hpos
    obtain ⟨tr9, g9, n9, hn9, p9, e1, e2, i₉⟩ := h.end_stage hb u8 posW szW2 hpos.1 hn64
    refine ⟨_, g9, _, ?_, (((((((p1.append p3).append p4).append p5).append p6).append p7).append p8).append p9),
      fun c'' hc'' => ?_, fun st' hst' hn => ?_, fun st' hst' hn h2 => ?_, fun st' hst' hn h2 => ?_, ?_⟩
    · omega
    · cases hc''
    · exfalso
      rcases hn with q | q
      · exact hk4 (by rw [← kb]; exact q)
      · exact hk6 (by rw [← kc]; exact q)
    · cases hst'; exact e1 h2
    · cases hst'; exact e2 h2
    · simp [variableTailInstr, hW, i₁, i₃, i₄, i₅, i₆, i₇, i₈, i₉, hk4, hk6, nv]

end Setup

end Ssz.X86_64.ssz_deserialize
