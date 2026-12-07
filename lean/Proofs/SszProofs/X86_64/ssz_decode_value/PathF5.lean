import SszProofs.X86_64.ssz_decode_value.PathF4

/-! Group (f) on x86-64: refusals, the store of `cursor.pos`, the state of pass 1 and one
variable field of pass 1 (offsets 895 to 956 and 1028, 1034).

- `Setup.pf_ref`: a refusal block (`mov $code, %eax; jmp 2131`) as `Fin`.
- `Setup.pf_curStore`, `pf_stCur`: the store `mov %rax, (%r13)` of `cursor.pos`.
- `P41`: the state at 895 after `k` fields of pass 1.
- `Setup.pf_f41_head`: 895 to 911 (the loop test and the flag test) for a field `k < length`.
- `Setup.pf_iter_var`: a variable field of pass 1: 4 offset bytes within `ctx.end` (else
  `TRUNCATED`), `cursor.pos` past them, the first variable field's record in the local 0x60. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_decode_value.PF
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt)
open Ssz.Proofs.Reference.EncodeComposes (fw)
open Crypto.ARM64.Imported (DataAccess)

set_option maxRecDepth 100000

/-- The state at 895 (label 41) after `k` fields of pass 1 from `stf`, in walk state `st`. -/
structure P41 (e : Env) (m : Bytes) (a : Args) (u : Cpu) (V : Nat → Val) (v : Nat) (stf : DState) (k : Nat)
    (st : DState) : Prop where
  fs : FSt e m a u V st
  rip : u.rip = pcOf dv e.link 895
  hF : FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf
  hk : k ≤ (nd m a).length
  pass : decFixedPass (D m a) (kid m a) v (endAddr m a) ((fsl m a).take k) stf = .ok st
  pos : st.pos = stf.pos + (((fsl m a).take k).map (fw (D m a))).sum
  pe : st.pos ≤ endAddr m a
  r14 : u.regs.get .r14 = nv v
  rbp : u.regs.get .rbp = nv (scope m a)
  l48 : V 0x48 = nv (fa m a k)
  l58 : V 0x58 = nv stf.pos
  l60 : V 0x60 = nv (fv m a k)
  l68 : V 0x68 = nv (fa m a (nd m a).length)

theorem PF.and_mask32 (y : Nat) (hy : y < 2 ^ 32) : nv y &&& Size.d.mask = nv y := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, toNat_ofNat_lt (show y < 2 ^ 64 by omega)]
  show y &&& (2 ^ 32 - 1) = y
  exact Nat.and_two_pow_sub_one_of_lt_two_pow hy

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- A refusal block at `j` (`mov $c, %eax`, then `jmp 2131`) as `Fin`. -/
theorem pf_ref {SB : Bytes → Args → Nat} {u : Cpu} {V : Nat → Val} {st : DState} (hs : FSt e m a u V st) {n : Nat}
    (hr : Reach e m a u n) (hn : n + 14 ≤ SB m a) {j c : Nat} {d : Val}
    (hl1 : listed dv j [⟨.mov .d (.reg .rax) (.imm (BitVec.ofNat 64 c)), 5⟩] = true)
    (hl2 : listed dv (j + 5) [⟨.jmp (.rel d), 2⟩] = true)
    (tgt : BitVec.ofNat 64 (dv.offset + (j + 5)) + BitVec.ofNat 64 2 + d = BitVec.ofNat 64 (dv.offset + 2131))
    (pc : u.rip = pcOf dv e.link j) (hc : c < 2 ^ 64) (hx : BitVec.ofNat 64 c &&& Size.d.mask &&& Size.d.mask = nv c)
    (hwk : walk m a = .error c) : Fin SB e m a := by
  obtain ⟨tr1, s1, p1, F1, rp1, rg1, fl1, mm1⟩ := h.pf_op hs (j := j) hl1 pc rfl rfl
    (PF.safe_nil (accessOf_movImmD u 5 (BitVec.ofNat 64 c)))
    (ssz_get_generalized_index.movImmD_step u hs.core.fr.live .rax (BitVec.ofNat 64 c) 5) (rk (R := u.regs) (by decide))
  obtain ⟨tr2, s2, p2, F2, rp2, rg2, fl2, mm2⟩ := h.pf_jm F1 hl2 (by decide) tgt rp1
  have R2 := (hr.append p1).append p2
  have hrax : s2.regs.get .rax = nv c := by rw [rg2, rg1, Regs.get_set_same, hx]
  exact refuse_fin h R2 (by omega) F2.core.fr rp2 (F2.cur.keepM (h.pf_measure hwk)) hc hrax hwk

-- `valueRegion` unfolds the slot form test here: more heartbeats.
set_option maxHeartbeats 4000000 in
/-- The store of a cursor word `pos`: `CurAt` for `{st with pos := x}`. -/
theorem pf_curStore (rs : RegionOffStack e m a) {u v : Cpu} {st : DState} {x : Nat} (hx : x < 2 ^ 64)
    (cur : CurAt e m a u st) (hm : v.mem = u.mem.writeSize .q (nv a.cursor) (nv x)) :
    CurAt e m a v {st with pos := x} := by
  have cf := h.cursor_fits
  have out : ∀ p : Address, ¬Within a.cursor 8 p → v.mem.read p = u.mem.read p := by
    intro p hp; rw [hm]
    exact store_nat_outside _ _ (by omega) _ _ (by unfold Within at hp; omega)
  refine ⟨?_, ?_, fun hw p y hl => ?_, fun p ns nc hs => ?_, cur.inR⟩
  · have e1 : v.mem.readSize .q (nv a.cursor) = nv x := by rw [hm]; exact load_store _ _ _
    have e2 := u64_read v.mem.read v.mem (fun _ => rfl) a.cursor
    rw [e1] at e2
    have := congrArg BitVec.toNat e2
    rw [toNat_ofNat_lt hx, toNat_ofNat_lt (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _)] at this
    exact this.symm
  · show u64At v.mem.read (a.cursor + 8) = st.next % 2 ^ 64
    rw [← cur.next]
    apply u64At_congr'
    intro j hj
    apply out
    unfold Within addr; rw [toNat_ofNat_lt (by omega)]; omega
  · obtain ⟨_, hreg⟩ := cur.inR hw p y hl
    have hI : InRegion m a (addr p) := (inRegion_iff m a (addr p)).mpr hreg
    have ns := rs hw (addr p) hI
    obtain ⟨c1, _, _, _⟩ := region_apart' h.entry hw (addr p) hI
    have := cur.stores hw p y hl
    unfold byteAt at this ⊢
    rw [out _ (fun w => c1 (by unfold Within at w ⊢; omega))]; exact this
  · rw [out p (fun w => nc (by unfold Within at w ⊢; omega))]
    exact cur.keep p ns nc hs

/-- `mov %rax, (%r13)`: the store of `cursor.pos`. -/
theorem pf_stCur (rs : RegionOffStack e m a) {u : Cpu} {V : Nat → Val} {st : DState} (hs : FSt e m a u V st)
    {j len : Nat}
    (hl : listed dv j [⟨.mov .q (.mem {base := some .r13, disp := 0x0#64}) (.reg .rax), len⟩] = true)
    (pc : u.rip = pcOf dv e.link j) {x : Nat} (hx : x < 2 ^ 64) (hrax : u.regs.get .rax = nv x) :
    ∃ tr s1, DPiece e m a u s1 tr 1 ∧ FSt e m a s1 V {st with pos := x} ∧
      s1.rip = pcOf dv e.link (j + len) ∧ s1.regs = u.regs ∧ s1.flags = u.flags := by
  have cf := h.cursor_fits
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  have hc := hs.core
  have ad : u.regs.get .r13 + 0x0#64 = nv a.cursor := by rw [hc.fr.r13, BitVec.add_zero]
  have L := movStore_step u hc.fr.live .rax .r13 0x0#64 len
  rw [ad, hrax] at L
  have p := h.pf_piece hc hl pc rfl rfl
    (h.pf_safe_of (accessOf_store u len .r13 .rax 0x0#64) (fun k hk => by
      rw [ad]; right; apply allowed_wr; left
      have := h.pf_curIn 0 (by omega) k hk
      rwa [Nat.add_zero] at this))
  rw [L] at p
  have hm : (X86.step ⟨.mov .q (.mem {base := some .r13, disp := 0x0#64}) (.reg .rax), len⟩ u).mem =
      u.mem.writeSize .q (nv a.cursor) (nv x) := by
    rw [movStore_step u hc.fr.live .rax .r13 0x0#64 len, ad, hrax]
  have cur' := h.pf_curStore rs hx hs.cur (v := {u with mem := u.mem.writeSize .q (nv a.cursor) (nv x), rip := u.rip + BitVec.ofNat 64 len}) rfl
  refine ⟨_, _, p, ⟨?_, cur', ?_⟩, ?_, rfl, rfl⟩
  · refine h.core_keep hc hc.fr.live (by rw [p.run.df]; exact hc.fr.df) rfl rfl rfl rfl ?_ ?_ ?_
    · show TextLoaded e.link (u.mem.writeSize .q (nv a.cursor) (nv x))
      have : TextLoaded e.link (u.mem.writeSize .q (nv (a.cursor + 0)) (nv x)) :=
        (textLoaded_store (h.cur_textApart 0 (by omega))).mpr hc.fr.text
      rwa [Nat.add_zero] at this
    · intro c hc'
      show (u.mem.writeSize .q (nv a.cursor) (nv x)).readSize .q (nv (rE e - 168 + c)) = _
      have := h.local_after_store u.mem 0 (by omega) (nv x) c (by rcases hc' with rfl | rfl | rfl | rfl | rfl <;> omega)
      rw [Nat.add_zero] at this
      rw [h.sp_add] at this
      exact this
    · intro q hq hq'
      show (u.mem.writeSize .q (nv a.cursor) (nv x)).read q = u.mem.read q
      apply store_nat_outside _ _ (by omega)
      have sq : stack e q := by
        have : q = nv q.toNat := by simp
        rw [this]; exact h.stack_nat _ (by omega) hq'
      exact (h.off_cursor q sq).imp id (fun y => by omega)
  · intro d hd
    show (u.mem.writeSize .q (nv a.cursor) (nv x)).readSize .q (nv (rE e - 168 + d)) = _
    have hd8 : d + 8 ≤ 168 := by rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have := h.local_after_store u.mem 0 (by omega) (nv x) d hd8
    rw [Nat.add_zero, h.sp_add] at this
    rw [this]; exact hs.loc d hd
  · show u.rip + _ = _
    rw [pc, pcOf_next]

/-! ## One variable field of pass 1 -/

set_option maxHeartbeats 4000000 in
/-- 895 to 911: the loop test and the flag test of field `k < length`: at 919 with RCX = the
record and the flags of `testq $1, 0x18(%rcx)`. -/
theorem pf_f41_head_observed (hk : (nd m a).kind = kindContainer) {u : Cpu} {V : Nat → Val} {v : Nat} {stf st : DState}
    {k : Nat} (P : P41 e m a u V v stf k st) (hkl : k < (fsl m a).length) :
    ∃ tr s, DPiece e m a u s tr 4 ∧ FSt e m a s V st ∧ s.rip = pcOf dv e.link 919 ∧
      s.regs.get .rcx = nv (fa m a k) ∧ (∀ g, g ≠ .rcx → s.regs.get g = u.regs.get g) ∧
      Cc.e.eval s.flags = decide ((fsl m a)[k].flags % 2 = 0) ∧
      tr.map Prod.snd = [i895, i900, i905, i911] ∧
      accessList (observe u (tr.map Prod.snd)) =
        [⟨false, SP e + 0x48#64, 8⟩, ⟨false, SP e + 0x68#64, 8⟩,
          ⟨false, nv (fa m a k) + 0x18#64, 8⟩] := by
  have he := h.entry
  obtain ⟨fe1, fe2, fe3, fe4⟩ := PF.fend he hk
  have hkl2 : k < (nd m a).length := by rw [← PF.fsl_len]; exact hkl
  have hlt := PF.fa_lt_end he hk hkl2
  -- 895: rcx := [SP + 0x48]
  obtain ⟨tr1, s1, p1, F1, rp1, x1, o1, fl1, mm1⟩ := h.pf_ldL P.fs (j := 895) (len := 5) (d := 0x48) (by decide)
    (dst := .rcx) (by decide) i895_l P.rip
  rw [P.l48] at x1
  -- 900: cmp rcx, [SP + 0x68]
  have ha2 := h.pf_addr F1.core 0x68
  obtain ⟨tr2, s2, p2, F2, rp2, rg2, fl2, mm2⟩ := h.pf_op F1 (j := 900) i900_l rp1 rfl rfl
    (h.pf_safe_of (accessOf_binRM s1 5 .cmp .rcx .rsp 0x68#64)
      (fun k hk => by rw [ha2]; exact h.pf_safeLoc F1.core 0x68 (by omega) false k hk))
    (MerkleSteps.cmpRM_step s1 F1.core.fr.live .rcx .rsp 0x68#64 5) (fun _ _ => rfl)
  -- 905: jae 1039 not taken
  have hold3 : Cc.ae.eval s2.flags = false := by
    rw [fl2, ae_sub, ha2, F1.loc 0x68 (by decide), P.l68, x1, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    simp only [decide_eq_false_iff_not]; omega
  obtain ⟨tr3, s3, p3, F3, rp3, rg3, fl3, mm3⟩ := h.pf_jf F2 (j := 905) i905_l rp2 hold3
  have x3 : s3.regs.get .rcx = nv (fa m a k) := by rw [rg3, rg2, x1]
  -- 911: testq $1, 0x18(%rcx)
  have w4 := h.pf_recWord F3.cur hk hkl2 24 (by omega)
  obtain ⟨tr4, s4, p4, F4, rp4, rg4, fl4, mm4⟩ := h.pf_op F3 (j := 911) i911_l rp3 rfl rfl
    (h.pf_safe_of (accessOf_testMI s3 8 .rcx 0x18#64 1#64) (fun k hk => Or.inr (by
      rw [x3, PF.nv_addl]; exact w4.2 k hk)))
    (testMI_step s3 F3.core.fr.live .rcx 0x18#64 1#64 8) (fun _ _ => rfl)
  have I1 := PF.mapped_piece p1 P.fs.core P.rip i895_l
  have I2 := PF.mapped_piece p2 F1.core rp1 i900_l
  have I3 := PF.mapped_piece p3 F2.core rp2 i905_l
  have I4 := PF.mapped_piece p4 F3.core rp3 i911_l
  have A1 : accessList (observe u (tr1.map Prod.snd)) = [⟨false, SP e + 0x48#64, 8⟩] := by
    simp [I1, observe, accessList, accessOf_load, P.fs.core.fr.rsp]
  have A2 : accessList (observe s1 (tr2.map Prod.snd)) = [⟨false, SP e + 0x68#64, 8⟩] := by
    simp [I2, observe, accessList, accessOf_binRM, F1.core.fr.rsp]
  have A3 : accessList (observe s2 (tr3.map Prod.snd)) = [] := by
    simp [I3, observe, accessList, accessOf_jcc]
  have A4 : accessList (observe s3 (tr4.map Prod.snd)) = [⟨false, nv (fa m a k) + 0x18#64, 8⟩] := by
    simp [I4, observe, accessList, accessOf_testMI, x3]
  have start := p1.append p2
  have front := start.append p3
  have A12 := piece_access_append p1 p2 A1 A2
  have A123 := piece_access_append start p3 A12 A3
  have observations := piece_access_append front p4 A123 A4
  refine ⟨_, s4, front.append p4, F4, rp4, by rw [rg4, x3],
    fun g hg => by rw [rg4, rg3, rg2, o1 g hg], ?_, ?_, ?_⟩
  · rw [fl4, ssz_value_level.e_logic, x3, PF.nv_addl, w4.1]
    have hf : (fsl m a)[k].flags = u64At m (fa m a k + 24) := by rw [PF.fsl_get hkl]; rfl
    rw [hf]
    exact decide_eq_decide.mpr (PF.and1 _)
  · change (((tr1 ++ tr2) ++ tr3) ++ tr4).map Prod.snd = _
    simp only [List.map_append, I1, I2, I3, I4, List.cons_append, List.nil_append]
  · simpa only [List.append_nil, List.cons_append, List.nil_append] using observations

theorem pf_f41_head (hk : (nd m a).kind = kindContainer) {u : Cpu} {V : Nat → Val} {v : Nat} {stf st : DState}
    {k : Nat} (P : P41 e m a u V v stf k st) (hkl : k < (fsl m a).length) :
    ∃ tr s, DPiece e m a u s tr 4 ∧ FSt e m a s V st ∧ s.rip = pcOf dv e.link 919 ∧
      s.regs.get .rcx = nv (fa m a k) ∧ (∀ g, g ≠ .rcx → s.regs.get g = u.regs.get g) ∧
      Cc.e.eval s.flags = decide ((fsl m a)[k].flags % 2 = 0) := by
  obtain ⟨tr, s, D, F, pc, rcx, regs, flag, _, _⟩ := h.pf_f41_head_observed hk P hkl
  exact ⟨tr, s, D, F, pc, rcx, regs, flag⟩

end Setup

end Ssz.X86_64.ssz_decode_value
