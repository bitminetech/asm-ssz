import SszProofs.X86_64.ssz_decode_value.PathA6
import SszProofs.X86_64.ssz_decode_value.DecodePubCopy

/-! Group (a) on x86-64, part 7: the end of the fixed size leaf (offsets 223 to 245): the
cursor store, the `ctx.write` test, the copy, and `J1967`.

- `Setup.pa_leaf`: `JLeaf3` from `J1967` (every step bound of at least 2^72). -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_level_leaf (copyAcc movsbI)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore finish_ok)
open Crypto.ARM64.Imported (DataAccess)

theorem pa_curAt_store_meas {e : Env} {m : Bytes} {a : Args} {u : Cpu} {st : DState} (c : CurAt e m a u st)
    (hw : writes m a = false) (w : Nat × ByteArray) : CurAt e m a u (st.store w) :=
  ⟨c.pos, c.next, fun h' => (by rw [hw] at h'; cases h'),
    fun p ns nc _ => c.keep p ns nc (fun h' => (by rw [hw] at h'; cases h')), fun h' => (by rw [hw] at h'; cases h')⟩

def leafTailCode (m : Bytes) (a : Args) : List Instr :=
  [i223, i227, i232] ++
    (if ctxWrite m a.ctx = 0 then [] else
      [i234, i237, i240] ++ List.replicate ((nd m a).sszSize + 1) movsbI) ++ [i245]

def leafTailAccess (m : Bytes) (a : Args) : List DataAccess :=
  [⟨true, nv a.cursor + 0, 8⟩, ⟨false, nv a.ctx + 16, 8⟩] ++
    if ctxWrite m a.ctx = 0 then [] else copyAcc (nv (pos m a)) (nv (slotRef m a).p) (nd m a).sszSize

theorem leafTailLength (m : Bytes) (a : Args) :
    (leafTailCode m a).length = if ctxWrite m a.ctx = 0 then 4 else (nd m a).sszSize + 8 := by
  unfold leafTailCode
  split <;> simp <;> omega

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 12000000 in
/-- An accepted fixed leaf reaches the common success tail with its exact native observations. -/
theorem pa_leaf_path {u : Cpu} (core : Core e m a u) (pc : u.rip = pcOf dv e.link 223)
    (hpl : (slotRef m a).form = formPlace) (hz : (nd m a).sszSize ≠ 0)
    (hk9 : (nd m a).kind ≠ kindContainer) (hk7 : (nd m a).kind ≠ kindVector)
    (hsc : scope m a = (nd m a).sszSize) (hfit : pos m a + (nd m a).sszSize ≤ endAddr m a)
    (nb1 : ¬((nd m a).kind = kindBoolean ∧ 1 < (byteAt m (pos m a)).toNat))
    (nb2 : ¬((nd m a).kind = kindBitVector ∧ (nd m a).length % 8 ≠ 0 ∧
      (byteAt m (pos m a + (nd m a).sszSize - 1)).toNat >>> ((nd m a).length % 8) ≠ 0))
    (LR : LRegs m a u) (cur : CurAt e m a u (st0 m a)) :
    ∃ v tr st, DPiece e m a u v tr (leafTailCode m a).length ∧
      Core e m a v ∧ v.rip = pcOf dv e.link 1994 ∧ CurAt e m a v st ∧
      decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
        decFinish (slotRef m a) (.ok st) ∧
      tr.map Prod.snd = leafTailCode m a ∧ accessList (observe u (tr.map Prod.snd)) = leafTailAccess m a := by
  have he := h.entry
  have cf := h.cursor_fits
  have pe : pos m a ≤ endAddr m a := he.2.2.2.2.2.2.1
  have e56 : endAddr m a ≤ 2 ^ 56 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h16, _⟩ := he; exact h16
  have hP64 : pos m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have hE64 : endAddr m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have hz64 : (nd m a).sszSize < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have hw64 : ctxWrite m a.ctx < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have hp64 : (slotRef m a).p < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have hszpos : 0 < (nd m a).sszSize := Nat.pos_of_ne_zero hz
  obtain ⟨stF, hstF⟩ : ∃ stF : DState, stF = ({ st0 m a with pos := pos m a + (nd m a).sszSize }).store
      ((slotRef m a).p, bytesAt m (pos m a) (nd m a).sszSize) := ⟨_, rfl⟩
  have hdec : decLeaf m (nd m a) (slotRef m a).p (scope m a) (endAddr m a) (st0 m a) = .ok stF := by
    rw [hstF]; unfold decLeaf
    rw [if_neg (fun hh => hh hsc),
      if_neg (show ¬ (endAddr m a < (st0 m a).pos + (nd m a).sszSize) by show ¬ (endAddr m a < pos m a + _); omega),
      if_neg (show ¬((nd m a).kind = kindBoolean ∧ 1 < (byteAt m (st0 m a).pos).toNat) from nb1),
      if_neg (show ¬((nd m a).kind = kindBitVector ∧ (nd m a).length % 8 ≠ 0 ∧
        (byteAt m ((st0 m a).pos + (nd m a).sszSize - 1)).toNat >>> ((nd m a).length % 8) ≠ 0) from nb2)]
    rfl
  have hstep : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok stF) := by
    rw [pa_step_leaf hpl hz hk9 hk7, hdec]
  have hN : ¬ (slotRef m a).form = formNested := by rw [hpl]; decide
  have hwkF : walk m a = .ok stF := by rw [walk_step, hstep, finish_ok, if_neg hN]
  have hmem : ((slotRef m a).p, bytesAt m (pos m a) (nd m a).sszSize) ∈ stF.writes := by
    rw [hstF]; exact List.mem_append_right _ (List.mem_singleton_self _)
  -- 223: cursor.pos := rdi
  obtain ⟨tr1, s1, P1, C1, rp1, g1, m1⟩ := h.pa_store_cur (d := 0) core (Or.inl rfl) i223_l pc
  have l1 := C1.fr.live
  have hm1 : s1.mem = u.mem.writeSize .q (nv (a.cursor + 0)) (nv (pos m a + (nd m a).sszSize)) := by
    rw [m1, LR.rdi]
  have cur1 : CurAt e m a s1 { st0 m a with pos := pos m a + (nd m a).sszSize } :=
    h.pa_cur_pos cur (by omega) hm1
  have LR1 : LRegs m a s1 := LR.eq g1
  -- 227: cmpq $0, 0x10(%rbx); 232: je 245
  have st227 := Ssz.X86_64.ssz_get_generalized_index.cmpMI_step s1 l1 .rbx 0x10#64 0x0#64 5
  have b1 : s1.regs.get .rbx = nv a.ctx := by rw [g1]; exact core.rbx
  have hrd : s1.mem.readSize .q (s1.regs.get .rbx + 0x10#64) = nv (ctxWrite m a.ctx) := by
    rw [b1, show nv a.ctx + 0x10#64 = nv a.ctx + 0x10 from rfl]; exact h.ctx_write_word cur1
  have safe227 : SafeAcc e (Allowed m a) (accessOf i227 s1) := by
    rw [show accessOf i227 s1 = _ from accessOf_cmpMI .rbx 0x10#64 0x0#64 5 s1]
    intro acc hacc i hi'
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    subst hacc
    right; right
    simp only at hi' ⊢
    rw [b1, show nv a.ctx + 0x10#64 = nv (a.ctx + 16) by rw [← BitVec.ofNat_add]]
    exact h.pa_ctx_allowed 16 (by omega) i hi'
  have hcE : Cc.e.eval (Flags.sub .q (s1.mem.readSize .q (s1.regs.get .rbx + 0x10#64)) 0x0#64 s1.flags) =
      decide (ctxWrite m a.ctx = 0) := by
    rw [hrd, pa_e_cmp hw64 (by decide : 0 < 2 ^ 64)]
  have code1 : tr1.map Prod.snd = [i223] := by
    obtain rfl := DeSer.piece_trace_eq P1 (one_run dv member e.link 223 i223 i223_l u pc core.fr.live core.fr.text) rfl
    rfl
  have obs1 : accessList (observe u (tr1.map Prod.snd)) = [⟨true, nv a.cursor + 0, 8⟩] := by
    rw [code1]
    simp [observe, accessList, accessOf_store, core.fr.r13]
  have tests := (one_run dv member e.link 227 i227 i227_l s1 rp1 C1.fr.live C1.fr.text).append
    (one_run dv member e.link 232 i232 i232_l (X86.step i227 s1)
      (by rw [st227]; show s1.rip + _ = _; rw [rp1, pcOf_next])
      (by rw [st227]; exact C1.fr.live) (by rw [st227]; exact C1.fr.text))
  have accessTests : accessList (observe s1 [i227, i232]) = [⟨false, nv a.ctx + 16, 8⟩] := by
    simp [observe, accessList, accessOf_cmpMI, accessOf_jcc, C1.rbx]
  have appendObs {u v : Cpu} {L R : List (Val × Instr)} {N : Nat}
      (p : DPiece e m a u v L N) :
      accessList (observe u ((L ++ R).map Prod.snd)) =
        accessList (observe u (L.map Prod.snd)) ++ accessList (observe v (R.map Prod.snd)) := by
    rw [List.map_append, observe_append, Run.final p.run, accessList_append]
  have hZ56 : (nd m a).sszSize ≤ 2 ^ 56 := by omega
  by_cases hw0 : ctxWrite m a.ctx = 0
  · ---------------------------------------------------------------- measure mode
    have hmeas : writes m a = false := by unfold writes; simp [hw0]
    obtain ⟨tr2, s2, P2, C2, m2, g2, rp2⟩ := h.pa_cjs_taken C1 i227_l rp1 rfl rfl safe227 st227 i232_l 245
      (by decide) (by rw [offset_eq]; rfl) (by rw [hcE]; exact decide_eq_true hw0)
    obtain ⟨tr3, s3, P3, C3, m3, g3, rp3⟩ := h.pa_jmp C2 i245_l rp2 1994 (by decide) (by rw [offset_eq]; rfl)
    have cur3 : CurAt e m a s3 stF := by
      rw [hstF]
      exact pa_curAt_store_meas (CurAt.same cur1 (by rw [m3, m2])) hmeas _
    have code2 : tr2.map Prod.snd = [i227, i232] := by
      obtain rfl := DeSer.piece_trace_eq P2 tests rfl
      rfl
    have code3 : tr3.map Prod.snd = [i245] := by
      obtain rfl := DeSer.piece_trace_eq P3 (one_run dv member e.link 245 i245 i245_l s2 rp2 C2.fr.live C2.fr.text) rfl
      rfl
    have obs3 : accessList (observe s2 (tr3.map Prod.snd)) = [] := by
      simp [code3, observe, accessList, accessOf_jmp]
    refine ⟨s3, _, stF, ((P1.append P2).append P3).congr rfl (by rw [leafTailLength, if_pos hw0]), C3, rp3,
      cur3, hstep, by simp [leafTailCode, hw0, code1, code2, code3], ?_⟩
    rw [appendObs (P1.append P2), obs3, List.append_nil, appendObs P1, obs1, code2, accessTests]
    simp [leafTailAccess, hw0]
  · ---------------------------------------------------------------- write mode
    have hw1c : ctxWrite m a.ctx = 1 := h.write_cases.resolve_left hw0
    have hw1 : writes m a = true := (writes_iff m a).mpr hw1c
    obtain ⟨tr2, s2, P2, C2, m2, g2, rp2⟩ := h.pa_cjs_fall C1 i227_l rp1 rfl rfl safe227 st227 i232_l
      (by rw [hcE]; exact decide_eq_false hw0)
    have l2 := C2.fr.live
    have LR2 : LRegs m a s2 := LR1.eq g2
    -- 234: rsi := rsi
    have st234 := movReg_step s2 l2 .rsi .rsi 3
    obtain ⟨tr3, s3, P3, C3, m3, rp3, g3, -⟩ := h.pa_regstep C2 i234_l rp2 rfl rfl
      (Machine.accessOf_movReg s2 3 .rsi .rsi) (len := 3) (dst := .rsi) (by decide) (v := nv (pos m a))
      (by rw [st234]; show s2.regs.set .rsi (s2.regs.get .rsi) = _; rw [LR2.rsi])
      (by rw [st234]; show s2.rip + _ = _; rw [rp2, pcOf_next]) (by rw [st234]) (by rw [st234]; exact l2)
    have l3 := C3.fr.live
    have LR3 : LRegs m a s3 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [g3] <;> simp [Regs.get_set_ne, LR2.r14, LR2.rsi, LR2.rdi, LR2.rdx]
    -- 237: rdi := r14
    have st237 := movReg_step s3 l3 .rdi .r14 3
    obtain ⟨tr4, s4, P4, C4, m4, rp4, g4, -⟩ := h.pa_regstep C3 i237_l rp3 rfl rfl
      (Machine.accessOf_movReg s3 3 .rdi .r14) (len := 3) (dst := .rdi) (by decide) (v := nv (slotRef m a).p)
      (by rw [st237]; show s3.regs.set .rdi (s3.regs.get .r14) = _; rw [LR3.r14])
      (by rw [st237]; show s3.rip + _ = _; rw [rp3, pcOf_next]) (by rw [st237]) (by rw [st237]; exact l3)
    have l4 := C4.fr.live
    have rsi4 : s4.regs.get .rsi = nv (pos m a) := by
      rw [g4, Regs.get_set_ne _ _ _ _ (by decide)]; exact LR3.rsi
    have rdi4 : s4.regs.get .rdi = nv (slotRef m a).p := by rw [g4]; exact Regs.get_set_same _ _ _
    have rdx4 : s4.regs.get .rdx = nv (nd m a).sszSize := by
      rw [g4, Regs.get_set_ne _ _ _ _ (by decide)]; exact LR3.rdx
    -- 240: rcx := rdx
    have st240 := movReg_step s4 l4 .rcx .rdx 3
    obtain ⟨tr5, s5, P5, C5, m5, rp5, g5, -⟩ := h.pa_regstep C4 i240_l rp4 rfl rfl
      (Machine.accessOf_movReg s4 3 .rcx .rdx) (len := 3) (dst := .rcx) (by decide) (v := nv (nd m a).sszSize)
      (by rw [st240]; show s4.regs.set .rcx (s4.regs.get .rdx) = _; rw [rdx4])
      (by rw [st240]; show s4.rip + _ = _; rw [rp4, pcOf_next]) (by rw [st240]) (by rw [st240]; exact l4)
    have l5 := C5.fr.live
    have rsi5 : s5.regs.get .rsi = nv (pos m a) := by
      rw [g5, Regs.get_set_ne _ _ _ _ (by decide)]; exact rsi4
    have rdi5 : s5.regs.get .rdi = nv (slotRef m a).p := by
      rw [g5, Regs.get_set_ne _ _ _ _ (by decide)]; exact rdi4
    have rcx5 : s5.regs.get .rcx = nv (nd m a).sszSize := by rw [g5]; exact Regs.get_set_same _ _ _
    have mm5 : s5.mem = s1.mem := by rw [m5, m4, m3, m2]
    -- the destination
    have wr : ∀ k < (nd m a).sszSize, writableW m a (nv ((slotRef m a).p + k)) := fun k hk =>
      (h.pa_dest hw1 hwkF hmem k (by simpa [bytesAt_size] using hk)).2.1
    have hdreg : ∀ k < (nd m a).sszSize, InRegion m a (nv ((slotRef m a).p + k)) := fun k hk =>
      (h.pa_dest hw1 hwkF hmem k (by simpa [bytesAt_size] using hk)).2.2
    have hp' : (slotRef m a).p + (nd m a).sszSize ≤ 2 ^ 64 := by
      have := (h.pa_dest hw1 hwkF hmem ((nd m a).sszSize - 1) (by simp [bytesAt_size]; omega)).1
      simp only at this; omega
    have hP' : pos m a + (nd m a).sszSize ≤ 2 ^ 64 := by omega
    have hdisj : pos m a + (nd m a).sszSize ≤ (slotRef m a).p ∨ (slotRef m a).p + (nd m a).sszSize ≤ pos m a := by
      by_contra hc'
      simp only [not_or] at hc'
      obtain ⟨c1, c2⟩ := hc'
      replace c1 : ¬ _ := c1
      replace c2 : ¬ _ := c2
      have c1' := Nat.lt_of_not_le c1
      have c2' := Nat.lt_of_not_le c2
      have key : ∃ k < (nd m a).sszSize, pos m a ≤ (slotRef m a).p + k ∧ (slotRef m a).p + k < endAddr m a := by
        by_cases hpp : (slotRef m a).p ≤ pos m a
        · exact ⟨pos m a - (slotRef m a).p, by omega, by omega, by omega⟩
        · exact ⟨0, by omega, by omega, by omega⟩
      obtain ⟨k, hk, k1, k2⟩ := key
      apply (region_apart' he hw1 _ (hdreg k hk)).2.2.1
      unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
    have hdest : ∀ q : Address, (slotRef m a).p ≤ q.toNat → q.toNat < (slotRef m a).p + (nd m a).sszSize →
        InRegion m a q := by
      intro q q1 q2
      have := hdreg (q.toNat - (slotRef m a).p) (by omega)
      rwa [show (slotRef m a).p + (q.toNat - (slotRef m a).p) = q.toNat by omega, show nv q.toNat = q by simp] at this
    -- 243: rep movsb
    obtain ⟨tr6, t, P6, lt, pt, ft, mt, cxt, others⟩ := h.pa_copy (M0 := s1.mem) C1.fr.text (nd m a).sszSize s5 (pos m a)
      (slotRef m a).p l5 rp5 C5.fr.df C5.fr.rsp (fun q _ => by rw [mm5]) rsi5 rdi5 rcx5 hz64
      (fun k hk => h.pa_enc_allowed (x := pos m a + k) (by omega) (by omega) hE64) wr hP' hp'
    have hinv : PaInv m a s1.mem t.mem := by
      rw [mt, mm5]
      exact pa_copyInv h _ _ (pos m a) (slotRef m a).p (fun q _ => rfl) hp' wr
    have C6 : Core e m a t := by
      refine h.pa_core_inv C5 (by rw [mm5]; exact hinv) lt (by rw [ft]; exact C5.fr.df) ?_ ?_ ?_ ?_
      · exact others .rsp (by decide) (by decide) (by decide)
      · exact others .r13 (by decide) (by decide) (by decide)
      · exact others .rbx (by decide) (by decide) (by decide)
      · exact others .r12 (by decide) (by decide) (by decide)
    -- 245: jmp 1994
    obtain ⟨tr7, s7, P7, C7, m7, g7, rp7⟩ := h.pa_jmp C6 i245_l pt 1994 (by decide) (by rw [offset_eq]; rfl)
    have out : ∀ q : Address, ((slotRef m a).p > q.toNat ∨ q.toNat ≥ (slotRef m a).p + (nd m a).sszSize) →
        t.mem.read q = s1.mem.read q := by
      intro q hq
      have : q = nv q.toNat := by simp
      rw [this, mt, mm5, pa_copyMem_nat (nd m a).sszSize s1.mem (pos m a) (slotRef m a).p hP' hp' hdisj q.toNat q.isLt,
        if_neg (by omega)]
    have curOut : ∀ q : Address, Within a.cursor 16 q →
        ((slotRef m a).p > q.toNat ∨ q.toNat ≥ (slotRef m a).p + (nd m a).sszSize) := by
      intro q hq
      by_contra hc'
      exact (region_apart' he hw1 q (hdest q (by omega) (by omega))).1 hq
    have mm7 : s7.mem = t.mem := m7
    have holds : HoldsStores s7.mem.read stF.writes := by
      have hw' : stF.writes = [((slotRef m a).p, bytesAt m (pos m a) (nd m a).sszSize)] := by
        rw [hstF]; simp [DState.store, st0]
      rw [hw']
      intro x y hl
      rw [Ssz.Proofs.Reference.DecodeStores.lastStore_single, bytesAt_size] at hl
      by_cases hin : (slotRef m a).p ≤ x ∧ x < (slotRef m a).p + (nd m a).sszSize
      · rw [if_pos hin] at hl
        simp only [Option.some.injEq] at hl
        subst hl
        rw [pa_bget _ _ _ _ (by omega)]
        have hx64 : x < 2 ^ 64 := by omega
        have e1 : s7.mem.read (addr x) = m (addr (pos m a + (x - (slotRef m a).p))) := by
          rw [mm7, mt, mm5]
          have := pa_copyMem_nat (nd m a).sszSize s1.mem (pos m a) (slotRef m a).p hP' hp' hdisj x hx64
          rw [show addr x = nv x from rfl, this, if_pos hin]
          apply h.enc_byte cur1
          unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
        unfold byteAt
        rw [e1]
      · rw [if_neg hin] at hl; cases hl
    have hpos : stF.pos = pos m a + (nd m a).sszSize := by rw [hstF]; rfl
    have hnext : stF.next = next m a := by rw [hstF]; rfl
    have cur7 : CurAt e m a s7 stF := by
      refine ⟨?_, ?_, fun _ => holds, fun q ns nc hs => ?_, ?_⟩
      · show u64At s7.mem.read a.cursor = stF.pos
        rw [hpos, u64At_congr' (M' := s1.mem.read) a.cursor (fun j hj => by
          rw [mm7]; exact out _ (curOut _ (by unfold Within addr; rw [toNat_ofNat_lt (by omega)]; omega)))]
        exact cur1.pos
      · show u64At s7.mem.read (a.cursor + 8) = stF.next % 2 ^ 64
        rw [hnext, u64At_congr' (M' := s1.mem.read) (a.cursor + 8) (fun j hj => by
          rw [mm7]; exact out _ (curOut _ (by unfold Within addr; rw [toNat_ofNat_lt (by omega)]; omega)))]
        exact cur1.next
      · have hq : (slotRef m a).p > q.toNat ∨ q.toNat ≥ (slotRef m a).p + (nd m a).sszSize := by
          by_contra hc'
          apply hs hw1
          refine ⟨_, hmem, ?_, ?_⟩
          · simp only; omega
          · simp only [bytesAt_size]; omega
        rw [mm7, out q hq]
        exact cur1.keep q ns nc (fun _ ⟨w, hwm, _⟩ => by simp [st0] at hwm)
      · exact Ssz.Proofs.Reference.DecodeRequests.walkStoresIn_prefix m a he hw1 stF (walk_ok_eq hwkF) stF []
          (by simp)
    have code2 : tr2.map Prod.snd = [i227, i232] := by
      obtain rfl := DeSer.piece_trace_eq P2 tests rfl
      rfl
    have code3 : tr3.map Prod.snd = [i234] := by
      obtain rfl := DeSer.piece_trace_eq P3 (one_run dv member e.link 234 i234 i234_l s2 rp2 C2.fr.live C2.fr.text) rfl
      rfl
    have code4 : tr4.map Prod.snd = [i237] := by
      obtain rfl := DeSer.piece_trace_eq P4 (one_run dv member e.link 237 i237 i237_l s3 rp3 C3.fr.live C3.fr.text) rfl
      rfl
    have code5 : tr5.map Prod.snd = [i240] := by
      obtain rfl := DeSer.piece_trace_eq P5 (one_run dv member e.link 240 i240 i240_l s4 rp4 C4.fr.live C4.fr.text) rfl
      rfl
    obtain ⟨code6, obs6⟩ := h.copy_observe i243_l P6 l5 rp5 C5.fr.df rsi5 rdi5 rcx5 hz64 C5.fr.text wr
    have code7 : tr7.map Prod.snd = [i245] := by
      obtain rfl := DeSer.piece_trace_eq P7 (one_run dv member e.link 245 i245 i245_l t pt C6.fr.live C6.fr.text) rfl
      rfl
    have obs3 : accessList (observe s2 (tr3.map Prod.snd)) = [] := by
      simp [code3, observe, accessList, accessOf_movReg]
    have obs4 : accessList (observe s3 (tr4.map Prod.snd)) = [] := by
      simp [code4, observe, accessList, accessOf_movReg]
    have obs5 : accessList (observe s4 (tr5.map Prod.snd)) = [] := by
      simp [code5, observe, accessList, accessOf_movReg]
    have obs7 : accessList (observe t (tr7.map Prod.snd)) = [] := by
      simp [code7, observe, accessList, accessOf_jmp]
    let pre2 := P1.append P2
    let pre3 := pre2.append P3
    let pre4 := pre3.append P4
    let pre5 := pre4.append P5
    let pre6 := pre5.append P6
    refine ⟨s7, _, stF, (pre6.append P7).congr rfl (by rw [leafTailLength, if_neg hw0]; omega), C7, rp7,
      cur7, hstep, by simp [leafTailCode, hw0, code1, code2, code3, code4, code5, code6, code7, List.append_assoc], ?_⟩
    rw [appendObs pre6, obs7, List.append_nil, appendObs pre5, obs6, appendObs pre4, obs5, List.append_nil,
      appendObs pre3, obs4, List.append_nil, appendObs pre2, obs3, List.append_nil, appendObs P1, obs1, code2, accessTests]
    simp [leafTailAccess, hw0]

set_option maxHeartbeats 4000000 in
theorem pa_leaf {SB : Bytes → Args → Nat} (big : ∀ m a, 2 ^ 72 ≤ SB m a) (j1967 : J1967 SB e m a) :
    JLeaf3 SB e m a := by
  intro u n R hn core pc hpl hz hk9 hk7 hsc hfit nb1 nb2 LR cur
  obtain ⟨v, tr, st, piece, core', pc', cur', result, _, _⟩ :=
    h.pa_leaf_path core pc hpl hz hk9 hk7 hsc hfit nb1 nb2 LR cur
  refine j1967 v _ st (R.append piece) ?_ core' pc' result cur'
  have bound := big m a
  have fit : endAddr m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  rw [leafTailLength]
  split <;> omega

end Setup

end Ssz.X86_64.ssz_decode_value
