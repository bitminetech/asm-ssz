import SszProofs.RISCV64.ssz_subtree_root.Close3

/-! `ssz_subtree_root`: the other closing steps (`closeB`: bit 1, pending; `closeC`: bit 0, pending;
`closeD`: bit 0, not pending). -/

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.Reference (Frontier leafLoop closeRun hashPair)
open Ssz.RISCV64 (localAt Alu)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_subtree_root.Listed
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.Mem (writes)
open Ssz.Proofs.Reference.CallSite.SubtreeCall (Node HashSetup zero_root)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

def viewB2 (e : Env) (m : Bytes) (a : Args) (j : Nat) : Regs :=
  regsOf (cv e m a ++ [(24, ofN j), (10, ofN a.ctx), (11, ofN (a.work + 8) + ofN j <<< (5 : BitVec 6).toNat),
    (12, ofN (hN m a)), (13, ofN (hN m a))])

/-- **Bit 1, pending.** -/
theorem closeB (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 576 ≤ b) (hlt : lo m a < cnt m a)
    {F1 : Frontier} {c0 : Bool × ByteArray} {j : Nat} {u : CPU} (h : AtC b e m a F1 c0 j true u) (hj : j < dp m a)
    (hbit : mm m a / 2 ^ j % 2 = 1) :
    ∃ v A n cs, Seg e.base e.cpu.mem u 0 v 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      n ≤ 19 + ssz_hash_pair.steps ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧ AtC b e m a F1 c0 (j + 1) true v := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have spA := adm.spAligned
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have d64 := depth_le64 ent
  have hmm := mm_lt ent
  obtain ⟨A1, R1⟩ := closeTest (b := b) (u := u) ent hj
  have st0 : St Tr e.base u 0x5c0 [] (regsOf (cv e m a ++ [(24, ofN j)])) u := stOf h.pc (cvk_holds h.regs h.j24)
  have B : RQ Tr e.base u (Q b e m a) 0x5cc [] (viewX e m a j) 0x5d0 [] (viewX e m a j)
      [.fetch (e.base + ofN 0x5cc) 4] 1 :=
    q1 hf (brF (c := .eq) (vx := Alu.eval .srl (ofN (mm m a)) (ofN j) &&& 0x1) (vy := 0) at_11c (by imgS) (by decide)
      rfl rfl (by rw [bitv hmm (by omega), tk_eq0 (bit_lt _ j)]; exact decide_eq_false (by omega)))
  have C := ((((((B.trans (q1 hf (slliR at_120 (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (addR at_124 (by imgS) (by decide) rfl (by decide) rfl rfl))).trans
    (q2 hf (load at_128 (by imgS) (by decide) rfl (by decide) rfl (loc_al spA big 0x8 (by decide) (by decide))
      (loc_perm adm (by omega) h.mem.auth 0x8 (by decide)).1 h.pslot) (loc_q adm (by omega) 0x8 (by decide)).1)).trans
    (q1 hf (brT (c := .ne) (vx := pw true) (vy := 0) at_12a (by imgS) (by decide) rfl rfl (by decide)
      (T := 0x5e8) (by decide)))).trans
    (q1 hf (mvR at_138 (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_13a (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_13c (by imgS) (by decide) rfl (by decide) rfl))
  have R := R1.trans (RQ.weaken C (by unfold viewB2 cv; wkr) : RQ Tr e.base u (Q b e m a) 0x5cc [] (viewX e m a j)
    0x5ee [] (viewB2 e m a j) _ _)
  obtain ⟨s, g1, st⟩ := R.1 (placed_of_chg adm h.mem.auth h.mem.chg) u st0
  have st' : St Tr e.base u 0x5ee [] (regsOf (cv e m a ++ [(24, ofN j), (10, ofN a.ctx),
      (11, ofN (a.work + 8) + ofN j <<< (5 : BitVec 6).toNat), (12, ofN (hN m a)), (13, ofN (hN m a))])) s := st
  have hsm : s.mem = u.mem := st'.mem
  have hjd : j ≤ dp m a := by omega
  obtain ⟨out, A3, n3, cs3, g3, q3, hn3, hc3, P⟩ := closeCall ent adm hb hlt (F1 := F1) (c0 := c0) (N := 0x5ee)
    (p := true) st'.pc at_13e (by imgS) (by decide) (by decide) (Regs9.ofSt st' rfl rfl h.regs) (by rw [hsm]; exact h.mem)
    (st'.known 24 _ rfl) hj (by rw [hsm]; exact h.pslot) (by rw [hsm]; exact h.front) (left := fr a j)
    (right := hN m a) (Or.inl ⟨j, hjd, rfl⟩) (Or.inr (Or.inl rfl)) (st'.known 10 _ rfl)
    ((st'.known 11 _ rfl).trans (frv' ent hjd)) (st'.known 12 _ rfl) (st'.known 13 _ rfl) (by
      have hF : rootAt (fun q => s.mem.read8 q) (fr a j) = F1 j := by rw [← h.front, Fm_at hjd, hsm]
      rw [hF]
      have hi := h.inv
      rw [closeRun_step hj, if_pos ((testBit_iff _ _).mpr hbit), if_pos rfl] at hi
      rw [hsm]; exact hi)
  obtain ⟨w, A4, g4, q4, P4, -⟩ := closeJump adm P
  obtain ⟨v, A5, g5, q5, P5, -⟩ := closeTail adm P4
  refine ⟨v, _, _, _, ((Seg.lift h.mem.auth g1).trans g3).trans (g4.trans g5), ?_, ?_, ?_, P5⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact R.2 x hx
      · exact q3 x hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact q4 x hx
      · exact q5 x hx
  · omega
  · intro c hc
    simp only [List.nil_append, List.append_nil] at hc
    exact hc3 c hc

def viewC2 (e : Env) (m : Bytes) (a : Args) (j : Nat) : Regs :=
  regsOf (cv e m a ++ [(24, ofN j), (10, ofN a.ctx), (11, ofN (hN m a)),
    (12, ofN (ctxZero m a.ctx) + ofN j <<< (5 : BitVec 6).toNat), (13, ofN (hN m a))])

/-- **Bit 0, pending.** -/
theorem closeC (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 576 ≤ b) (hlt : lo m a < cnt m a)
    {F1 : Frontier} {c0 : Bool × ByteArray} {j : Nat} {u : CPU} (h : AtC b e m a F1 c0 j true u) (hj : j < dp m a)
    (hbit : mm m a / 2 ^ j % 2 = 0) :
    ∃ v A n cs, Seg e.base e.cpu.mem u 0 v 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      n ≤ 19 + ssz_hash_pair.steps ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧ AtC b e m a F1 c0 (j + 1) true v := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have spA := adm.spAligned
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have d64 := depth_le64 ent
  have hmm := mm_lt ent
  have hx := ent.1
  have c40 := ctx_rd ent (o := 40) (by omega)
  have e40 : (ofN a.ctx + 0x28 : Addr) = ofN (a.ctx + 40) := by rw [BitVec.ofNat_add]; rfl
  obtain ⟨A1, R1⟩ := closeTest (b := b) (u := u) ent hj
  have st0 : St Tr e.base u 0x5c0 [] (regsOf (cv e m a ++ [(24, ofN j)])) u := stOf h.pc (cvk_holds h.regs h.j24)
  have rvz : (writes u.mem []).read64 (ofN a.ctx + 0x28) = ofN (ctxZero m a.ctx) := zero_rd ent adm h.mem.chg
  have B : RQ Tr e.base u (Q b e m a) 0x5cc [] (viewX e m a j) 0x5f4 [] (viewX e m a j)
      [.fetch (e.base + ofN 0x5cc) 4] 1 :=
    q1 hf (brT (c := .eq) (vx := Alu.eval .srl (ofN (mm m a)) (ofN j) &&& 0x1) (vy := 0) at_11c (by imgS) (by decide)
      rfl rfl (by rw [bitv hmm (by omega), tk_eq0 (bit_lt _ j)]; exact decide_eq_true hbit) (by decide))
  have C := ((((((B.trans
    (q2 hf (load at_144 (by imgS) (by decide) rfl (by decide) rfl (loc_al spA big 0x8 (by decide) (by decide))
      (loc_perm adm (by omega) h.mem.auth 0x8 (by decide)).1 h.pslot) (loc_q adm (by omega) 0x8 (by decide)).1)).trans
    (q1 hf (brF (c := .eq) (vx := pw true) (vy := 0) at_146 (by imgS) (by decide) rfl rfl (by decide)))).trans
    (q1 hf (mvR at_14a (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_14c (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q2 hf (load at_14e (by imgS) (by decide) rfl (by decide) rfl
      (by rw [e40]; exact al8 (by have := hx.2.1; omega) (by have := hx.2.2.1; unfold Fits at this; omega))
      (by rw [e40]; exact h.mem.auth.read _ _ (rd_perm adm c40)) rvz) (by rw [e40]; exact rd_q c40))).trans
    (q1 hf (slliR at_150 (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (addR at_154 (by imgS) (by decide) rfl (by decide) rfl rfl))
  have C2 := C.trans (q1 hf (mvR at_156 (by imgS) (by decide) rfl (by decide) rfl))
  have R := R1.trans (RQ.weaken C2 (by unfold viewC2 cv; wkr) : RQ Tr e.base u (Q b e m a) 0x5cc [] (viewX e m a j)
    0x608 [] (viewC2 e m a j) _ _)
  obtain ⟨s, g1, st⟩ := R.1 (placed_of_chg adm h.mem.auth h.mem.chg) u st0
  have st' : St Tr e.base u 0x608 [] (regsOf (cv e m a ++ [(24, ofN j), (10, ofN a.ctx), (11, ofN (hN m a)),
      (12, ofN (ctxZero m a.ctx) + ofN j <<< (5 : BitVec 6).toNat), (13, ofN (hN m a))])) s := st
  have hsm : s.mem = u.mem := st'.mem
  have hjd : j ≤ dp m a := by omega
  have Ms : MemOk b e m a s.mem := by rw [hsm]; exact h.mem
  have hZ : rootAt (fun q => s.mem.read8 q) (ctxZero m a.ctx + 32 * j) = EthLib.Serialization.Ssz.zeroSubtree j :=
    zero_root ent ⟨l0agree ent adm Ms.chg⟩ j (by omega)
  obtain ⟨out, A3, n3, cs3, g3, q3, hn3, hc3, P⟩ := closeCall ent adm hb hlt (F1 := F1) (c0 := c0) (N := 0x608)
    (p := true) st'.pc at_158 (by imgS) (by decide) (by decide) (Regs9.ofSt st' rfl rfl h.regs) Ms
    (st'.known 24 _ rfl) hj (by rw [hsm]; exact h.pslot) (by rw [hsm]; exact h.front) (left := hN m a)
    (right := ctxZero m a.ctx + 32 * j) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr ⟨j, by omega, rfl⟩))
    (st'.known 10 _ rfl) (st'.known 11 _ rfl) ((st'.known 12 _ rfl).trans (zero_addr ent (by omega)))
    (st'.known 13 _ rfl) (by
      rw [hZ]
      have hi := h.inv
      have hb0 : (mm m a).testBit j = false := by
        cases hh : (mm m a).testBit j
        · rfl
        · have := (testBit_iff _ _).mp hh; omega
      rw [closeRun_step hj, hb0, if_neg (by decide), if_pos rfl] at hi
      rw [hsm]; exact hi)
  obtain ⟨v, A5, g5, q5, P5, -⟩ := closeTail adm P
  refine ⟨v, _, _, _, ((Seg.lift h.mem.auth g1).trans g3).trans g5, ?_, ?_, ?_, P5⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact R.2 x hx
      · exact q3 x hx
    · exact q5 x hx
  · omega
  · intro c hc
    simp only [List.nil_append, List.append_nil] at hc
    exact hc3 c hc

/-- **Bit 0, not pending.** -/
theorem closeD (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b)
    {F1 : Frontier} {c0 : Bool × ByteArray} {j : Nat} {u : CPU} (h : AtC b e m a F1 c0 j false u) (hj : j < dp m a)
    (hbit : mm m a / 2 ^ j % 2 = 0) :
    ∃ v A, Seg e.base e.cpu.mem u 0 v 0 A 8 [] ∧ (∀ x ∈ A, Q b e m a x) ∧ AtC b e m a F1 c0 (j + 1) false v ∧
      v.mem = u.mem := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have spA := adm.spAligned
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have hmm := mm_lt ent
  have d64 := depth_le64 ent
  obtain ⟨A1, R1⟩ := closeTest (b := b) (u := u) ent hj
  have st0 : St Tr e.base u 0x5c0 [] (regsOf (cv e m a ++ [(24, ofN j)])) u := stOf h.pc (cvk_holds h.regs h.j24)
  have B : RQ Tr e.base u (Q b e m a) 0x5cc [] (viewX e m a j) 0x5f4 [] (viewX e m a j)
      [.fetch (e.base + ofN 0x5cc) 4] 1 :=
    q1 hf (brT (c := .eq) (vx := Alu.eval .srl (ofN (mm m a)) (ofN j) &&& 0x1) (vy := 0) at_11c (by imgS) (by decide)
      rfl rfl (by rw [bitv hmm (by omega), tk_eq0 (bit_lt _ j)]; exact decide_eq_true hbit) (by decide))
  have C := (B.trans
    (q2 hf (load at_144 (by imgS) (by decide) rfl (by decide) rfl (loc_al spA big 0x8 (by decide) (by decide))
      (loc_perm adm hb h.mem.auth 0x8 (by decide)).1 h.pslot) (loc_q adm hb 0x8 (by decide)).1)).trans
    (q1 hf (brT (c := .eq) (vx := pw false) (vy := 0) at_146 (by imgS) (by decide) rfl rfl (by decide)
      (T := 0x60c) (by decide)))
  have R := R1.trans (RQ.weaken C (by unfold cv; wkr) : RQ Tr e.base u (Q b e m a) 0x5cc [] (viewX e m a j)
    0x60c [] (regsOf (cv e m a ++ [(24, ofN j)])) _ _)
  obtain ⟨s, g1, st⟩ := R.1 (placed_of_chg adm h.mem.auth h.mem.chg) u st0
  have hsm : s.mem = u.mem := st.mem
  have hq : AtCq b e m a F1 c0 j false 0x60c s := by
    refine ⟨st.pc, Regs9.ofSt st rfl rfl h.regs, st.known 24 _ rfl, by rw [hsm]; exact h.mem, hj,
      by rw [hsm]; exact h.pslot, by rw [hsm]; exact h.front, ?_⟩
    have hi := h.inv
    have hb0 : (mm m a).testBit j = false := by
      cases hh : (mm m a).testBit j
      · rfl
      · have := (testBit_iff _ _).mp hh; omega
    rw [closeRun_step hj, hb0, if_neg (by decide), if_neg (by decide)] at hi
    rw [hsm]; exact hi
  obtain ⟨v, A5, g5, q5, P5, M5⟩ := closeTail adm hq
  refine ⟨v, _, ((Seg.lift h.mem.auth g1).trans g5).cast rfl (by rfl) rfl, ?_, P5, M5.trans hsm⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact R.2 x hx
  · exact q5 x hx

end

end Ssz.RISCV64.ssz_subtree_root
