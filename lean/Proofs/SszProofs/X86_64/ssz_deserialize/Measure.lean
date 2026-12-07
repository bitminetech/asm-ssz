import SszProofs.X86_64.ssz_decode_value.Main
import SszProofs.X86_64.ssz_deserialize.Tail6
import SszProofs.X86_64.ssz_deserialize.Site
import SszProofs.X86_64.ssz_deserialize.WriteReference
import SszProofs.X86_64.ssz_deserialize_size.Final

namespace Ssz.X86_64.ssz_deserialize

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.Deserialize Ssz.Reference MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.DeSer (dsr DecSite testRR size_r l_chk_r l_jne5_r l_c28_r l_chk2_r l_jne52_r l_c282_r
  l_fixCall_r l_varCall_r l_fixCall2_r l_varCall2_r MVerdict)
open Ssz.Proofs.Reference.CallSite.DecodeTop (deSlot deState deSlot_fixed deSlot_var)

set_option maxRecDepth 100000
set_option maxHeartbeats 3500000

def checkSite1 : ChkSite dsr 0 where
  member := by simp [routines]
  l_chk := l_chk_r
  l_jne5 := l_jne5_r
  l_c28 := l_c28_r
  bound := by rw [size_r]; decide
  t_9 := by decide
  t_7 := by decide
  t_n := by decide
  t_ne := by decide
  t_jmp := by decide

def checkSite2 : ChkSite dsr 0x147 where
  member := by simp [routines]
  l_chk := l_chk2_r
  l_jne5 := l_jne52_r
  l_c28 := l_c282_r
  bound := by rw [size_r]; decide
  t_9 := by decide
  t_7 := by decide
  t_n := by decide
  t_ne := by decide
  t_jmp := by decide

def measureFixedSite : DecSite dsr 0x10d where
  member := by simp [routines]
  dc := 0xfffffffffffff4ce
  nxt := testRR .rax
  l_call := l_fixCall_r
  l_nxt := by decide +kernel
  nr := rfl
  tgt := by rw [ssz_decode_value.offset_eq]; decide
  lt := by rw [size_r]; decide

def measureVariableSite : DecSite dsr 0x13a where
  member := by simp [routines]
  dc := 0xfffffffffffff4a1
  nxt := testRR .rax
  l_call := l_varCall_r
  l_nxt := by decide +kernel
  nr := rfl
  tgt := by rw [ssz_decode_value.offset_eq]; decide
  lt := by rw [size_r]; decide

def writeFixedSite : DecSite dsr 0x254 where
  member := by simp [routines]
  dc := 0xfffffffffffff387
  nxt := testRR .rax
  l_call := l_fixCall2_r
  l_nxt := by decide +kernel
  nr := rfl
  tgt := by rw [ssz_decode_value.offset_eq]; decide
  lt := by rw [size_r]; decide

def writeVariableSite : DecSite dsr 0x281 where
  member := by simp [routines]
  dc := 0xfffffffffffff35a
  nxt := testRR .rax
  l_call := l_varCall2_r
  l_nxt := by decide +kernel
  nr := rfl
  tgt := by rw [ssz_decode_value.offset_eq]; decide
  lt := by rw [size_r]; decide

theorem decoderFrame : Ssz.X86_64.DeSer.DecodeFrame ssz_decode_value.stepBound :=
  Ssz.X86_64.DeSer.equalB_of_W ssz_decode_value.storesIn
    (ssz_decode_value.equalW_of_body (ssz_decode_value.body_of_paths ssz_decode_value.paths))

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem measure_fixed (hz : (rootNode m a.type).sszSize ≠ 0) (go : FixPass m a) :
    measureWalk m a = (mwalk m a).bind fun st =>
      if st.pos ≠ startOf m a + countOf m a then .error Status.TRAILING_BYTES
      else .ok (st, (rootNode m a.type).memSize) := by
  have nr := h.nodeRec_root
  have hz' : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 := by rwa [nr]
  have bad : ¬((rootNode m a.type).kind ≠ kindContainer ∧ (rootNode m a.type).kind ≠ kindVector ∧
      countOf m a ≠ (rootNode m a.type).sszSize) := by
    rintro ⟨h1, h2, h3⟩
    exact go.elim h1 (fun q => q.elim h2 h3)
  have form := deSlot_fixed (descriptorAt m a.type) 0 (startOf m a) hz'
  unfold measureWalk deTopWalk mwalk
  rw [if_pos hz', nr, if_neg bad, form.1, form.2, nr]
  cases hw : decWalk _ _ _ _ _ _ _ _ <;> simp [hw, Except.bind]

theorem measure_variable (hz : (rootNode m a.type).sszSize = 0) :
    measureWalk m a = (mwalk m a).bind fun st =>
      if ((rootNode m a.type).kind = kindByteList ∨ (rootNode m a.type).kind = kindBitList) then .ok (st, st.next)
      else if st.pos ≠ startOf m a + countOf m a then .error Status.TRAILING_BYTES else .ok (st, st.next) := by
  have nr := h.nodeRec_root
  have hz' : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize = 0 := by rwa [nr]
  have form := deSlot_var (descriptorAt m a.type) 0 (startOf m a) hz'
  unfold measureWalk deTopWalk mwalk
  rw [if_neg (not_not_intro hz'), nr, form.1, form.2]
  cases hw : decWalk _ _ _ _ _ _ _ _ <;> simp [hw, Except.bind, kindByteList, kindBitList]

theorem measure_badLength (hz : (rootNode m a.type).sszSize ≠ 0) (no : ¬FixPass m a) :
    measureWalk m a = .error (FixCode m a) := by
  have nr := h.nodeRec_root
  have hz' : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 := by rwa [nr]
  have bad : (rootNode m a.type).kind ≠ kindContainer ∧ (rootNode m a.type).kind ≠ kindVector ∧
      countOf m a ≠ (rootNode m a.type).sszSize := by
    unfold FixPass at no
    push Not at no
    exact no
  unfold measureWalk deTopWalk FixCode
  rw [if_pos hz', nr, if_pos bad]

def Measured (u : Cpu) : Prop :=
  (∃ code, code < 2 ^ 64 ∧ code ≠ 0 ∧ measureWalk m a = .error code ∧ DExit e m a (CtxBytes a) u code 0) ∨
    ∃ st sz, measureWalk m a = .ok (st, sz) ∧ sz < 2 ^ 64 ∧
      ZS e m a (CtxBytes a) sz 0x17c (u.regs.get .rdi) u

theorem measureTop {u : Cpu} (hu : TIn dsr e m a 0 0 (CtxBytes a) 0 u) (hb : Big m a) :
    ∃ tr t n, n ≤ 65 + 2 ^ (72 * 23) ∧ SPiece e m a u t tr n ∧ Measured (e := e) (m := m) (a := a) t := by
  obtain ⟨_, g, p0, F, V⟩ := h.top_piece topSite1 hu hb
  have nr := h.nodeRec_root
  by_cases hz : (rootNode m a.type).sszSize = 0
  · have hz' : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize = 0 := by rwa [nr]
    obtain ⟨_, w, pre, C⟩ := h.var_pre preSite1 (V hz) hb hz
    obtain ⟨_, out, k, hk, run, O⟩ := h.call_run measureVariableSite hb w C
      (by rw [(deSlot_var _ 0 0 hz').1]; rfl) decoderFrame Ssz.X86_64.DeSer.decode_step_bound
    obtain ⟨_, t, nt, hnt, tail, err, skip, extra, ok, _⟩ := h.var_tail hb C O
    refine ⟨_, t, _, by omega, ((p0.append pre).append run).append tail, ?_⟩
    have rel := h.measure_variable hz
    rcases hw : mwalk m a with c | st
    · have bv := O.ver
      rw [hw] at bv
      unfold MVerdict at bv
      have c64 : c < 2 ^ 64 := bv ▸ (out.regs.get .rax).isLt
      have nz := Ssz.Proofs.Reference.DecodeRequests2.walk_err_ne0 _ _ _ _ _ _ _ _ _ hw
      exact Or.inl ⟨c, c64, nz, by rw [rel, hw]; rfl, err c hw⟩
    · have bv := O.ver
      rw [hw] at bv
      unfold MVerdict at bv
      have n64 := bv.2.2.1
      by_cases ks : (rootNode m a.type).kind = kindByteList ∨ (rootNode m a.type).kind = kindBitList
      · exact Or.inr ⟨st, st.next, by simp [rel, hw, ks, Except.bind], n64, (skip st hw ks).good rfl⟩
      · by_cases pos : st.pos = startOf m a + countOf m a
        · exact Or.inr ⟨st, st.next, by simp [rel, hw, ks, pos, Except.bind], n64, (ok st hw ks pos).good rfl⟩
        · exact Or.inl ⟨6, by decide, by decide, by simp [rel, hw, ks, pos, Except.bind, Status.TRAILING_BYTES], extra st hw ks pos⟩
  · have hz' : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 := by rwa [nr]
    obtain ⟨_, g', n, hn, pre, yes, no, _⟩ := h.chk_piece checkSite1 (F hz)
    by_cases go : FixPass m a
    · obtain ⟨_, w, pre2, C⟩ := h.fix_pre preSite1 (yes go) hb hz
      obtain ⟨_, out, k, hk, run, O⟩ := h.call_run measureFixedSite hb w C
        (by rw [(deSlot_fixed _ 0 0 hz').1]; rfl) decoderFrame Ssz.X86_64.DeSer.decode_step_bound
      obtain ⟨_, t, nt, hnt, tail, err, extra, ok, _⟩ := h.fix_tail hb C O
      refine ⟨_, t, _, by omega, (((p0.append pre).append pre2).append run).append tail, ?_⟩
      have rel := h.measure_fixed hz go
      rcases hw : mwalk m a with c | st
      · have bv := O.ver
        rw [hw] at bv
        unfold MVerdict at bv
        have c64 : c < 2 ^ 64 := bv ▸ (out.regs.get .rax).isLt
        have nz := Ssz.Proofs.Reference.DecodeRequests2.walk_err_ne0 _ _ _ _ _ _ _ _ _ hw
        exact Or.inl ⟨c, c64, nz, by rw [rel, hw]; rfl, err c hw⟩
      · by_cases pos : st.pos = startOf m a + countOf m a
        · exact Or.inr ⟨st, _, by simp [rel, hw, pos, Except.bind], h.mem_lt, (ok st hw pos).good rfl⟩
        · exact Or.inl ⟨6, by decide, by decide, by simp [rel, hw, pos, Except.bind, Status.TRAILING_BYTES], extra st hw pos⟩
    · have nz : FixCode m a ≠ 0 := by unfold FixCode; split <;> decide
      have fit : FixCode m a < 2 ^ 64 := by unfold FixCode; split <;> decide
      obtain ⟨_, t, tail, err, _⟩ := h.err_exit (no go) nz fit
      exact ⟨_, t, _, by omega, (p0.append pre).append tail, Or.inl ⟨_, fit, nz, h.measure_badLength hz go, err⟩⟩

theorem measuredSize_min {e : Env} {m : Bytes} {a : Args}
    (g : Setup e m a) (hvar : (rootNode m a.type).sszSize = 0) {walk : DState} {size : Nat}
    (h : measureWalk m a = .ok (walk, size)) : 8 ≤ size := by
  have hvar' : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize = 0 := by
    rw [g.nodeRec_root]
    exact hvar
  have hv := g.entry.1
  have hN := Ssz.Proofs.Reference.DecodeComposes.allValid_of m a.type hv
  have hE := Ssz.Proofs.Reference.DecodeComposes.noEmpty_of m a.type hv
  have hCount : countOf m a < 2 ^ 64 := g.count_lt
  have hEnd : startOf m a + countOf m a ≤ 2 ^ 56 := g.end56
  have hco := Ssz.Proofs.Reference.DecodeEntry2.top_callOk m a.type 0 (startOf m a) (countOf m a) hv hCount hEnd
  have hp := g.measure_variable hvar
  rw [h] at hp
  cases hw : mwalk m a with
  | error c =>
    rw [hw] at hp
    cases hp
  | ok st =>
    rw [hw] at hp
    simp only [Except.bind] at hp
    have hsize : size = st.next := by
      split at hp
      · exact (Prod.mk.inj (Except.ok.inj hp)).2
      · split at hp
        · cases hp
        · exact (Prod.mk.inj (Except.ok.inj hp)).2
    have H := Ssz.Proofs.Reference.CallSite.DecodeTop.deSlot_var (descriptorAt m a.type) 0 (startOf m a) hvar'
    unfold mwalk at hw
    rw [H.1, H.2] at hw
    dsimp only at hco
    simp only [ite_eq_right (not_not_intro hvar')] at hco
    obtain ⟨h1, h2⟩ := Ssz.Proofs.Reference.DecodeRequests.nonplace_vf hN hE _ _ _ _ _ st hco (by decide) hw
    omega


end Setup
end Ssz.X86_64.ssz_deserialize
