import SszProofs.RISCV64.ssz_build_proof.Level2
import SszProofs.RISCV64.ssz_build_proof.CallP

/-! `ssz_build_proof`: the right turn at a mixin level in pass 1 with no bit left (`mixRight1`,
label 31 to label 70 through the call of `ssz_subtree_root` with the range `(0, depth)`), and the
test of the mixin word when it is 0 (`r31tree`). -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_build_proof.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)
open Ssz.Reference (valueLevel idxBit proofSpineRoot)
open EthLib.Serialization.Ssz (lengthWord)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {u : CPU}

set_option maxRecDepth 100000 in
/-- The mixin word is 0: label 31 to label 35. -/
theorem r31tree (ent : entry m a) (adm : Adm b e m a) (h : Cr b e m a P lv w i s used acc u) (ht : dD m a - used ≠ 0)
    (hmx : (refL m a i s).mixin = 0) :
    ∃ A, RQ Tr e.base u (Q b e m a) 0xbec [] (viewK m a e lv w used) 0xc78 []
      (Function.update (view31 m a e lv w used) 6 (some (ofN (refL m a i s).mixin))) A 4 := by
  obtain ⟨A0, R0⟩ := r31mix ent adm h ht
  have ml := (refL_lt h.st).2.1
  exact ⟨_, R0.trans (q1 hfq (brT (T := 0xc78) at_e8 (by imgB) (by decide) rfl rfl
    (by rw [ssz_value_level.tk_eq' ml]; exact decide_eq_true (by rw [hmx]; rfl)) (by decide)))⟩

set_option maxHeartbeats 4000000 in
/-- The right turn with no bit left in pass 1: the node is the subtree root of `(0, depth)`. -/
theorem mixRight1 (ent : entry m a) (adm : Adm b e m a) (hb : 6688 ≤ b) (hbig : ¬scr m a < nScr m a)
    (h : Cr b e m a 1 lv w i s used acc u) (pc : u.pc = e.base + ofN 0xbec) (hl : acc.length = used)
    (hu : used < dD m a) (hmx : (refL m a i s).mixin ≠ 0) (hbit : bitM m a used = 1) (hl1 : dD m a - used - 1 = 0)
    (hd : (refL m a i s).depth ≠ depthSpine) :
    Reach b e m a 1 acc (.ok [sibR m a i s 0 (refL m a i s).depth]) (28 + sub12) u := by
  have hs : 144 ≤ scr m a := by have := big_scr ent.1.1 hbig; omega
  have big : 208 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  obtain ⟨A0, R, R0, hR, r10, r11, r12, r13, r14⟩ := mixR1 ent adm (by omega) h hu hmx hbit hl1 hd
  obtain ⟨v, g0, st⟩ := R0.1 h.placed u (h.start pc)
  have cr := h.frame ent adm (by omega) hs st (used' := used + 1) hR (fun y hy => by
      simp only [rangeW, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact ⟨32, by omega, by omega, by omega, rfl⟩
      · exact ⟨40, by omega, by omega, by omega, rfl⟩)
    (by omega) (fun _ => by omega)
  have AS : AtS b e m a lv w i s used acc 0 (refL m a i s).depth 0xc6a v :=
    ⟨cr, st.pc, st.known 10 _ r10, st.known 11 _ r11, st.known 12 _ r12, st.known 13 _ r13, st.known 14 _ r14,
      by rw [st.mem]; unfold rangeW
         rw [snoc_miss _ _ (fr_sepL big (y := sp1 e + 32) (x := sp1 e + 40) (j := 40) (k := 32) rfl rfl (by decide)
           (by decide) (by decide) (by decide) (by decide)), snoc_hit],
      by rw [st.mem]; unfold rangeW; rw [snoc_hit],
      Nat.two_pow_pos 64, le_refl _, Or.inl (Nat.zero_mod _), hl⟩
  obtain ⟨out, A1, n1, cs1, g1, q1', hn1, hc1, opc, cr1, -⟩ := callS ent adm hb hbig AS at_15a (by imgB) (by decide)
    (by decide)
  have opc' : out.pc = e.base + ofN 0xc6e := by
    rw [opc, AS.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  have R2 : RQ Tr e.base out (Q b e m a) 0xc6e [] (viewK m a e lv w (used + 1)) 0xe1c []
      (viewK m a e lv w (used + 1)) [.fetch (e.base + ofN 0xc6e) 2] 1 :=
    q1 hfq (jumpR at_15e (by imgB) (by decide) (T := 0xe1c) (by decide))
  obtain ⟨t, g2, q2', st2, cr2⟩ := cr1.run ent adm (by omega) hs opc' R2 (fun _ _ h => h)
    (fun y hy => absurd hy List.not_mem_nil)
  refine ⟨t, A0 ++ A1 ++ _, _, [] ++ cs1 ++ [], ((Seg.lift h.auth g0).trans g1).trans g2, ?_, ?_, ?_,
    st2.pc, ⟨lv, w, i, s, by rw [show used + 1 = dD m a by omega] at cr2; exact cr2⟩,
    fun _ => by rw [List.length_append, List.length_singleton, hl]; omega⟩
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact R0.2 x hx
    · exact q1' x hx
    · exact q2' x hx
  · omega
  · intro c hc
    simp only [List.nil_append, List.append_nil] at hc
    exact hc1 c hc


set_option maxHeartbeats 4000000 in
/-- The right turn with no bit left in pass 1: the node is the subtree root of `(0, depth)`. -/
theorem mixRight1p (ent : entry m a) (adm : Adm b e m a) (hb : 6688 ≤ b) (hbig : ¬scr m a < nScr m a)
    (h : Cr b e m a 1 lv w i s used acc u) (pc : u.pc = e.base + ofN 0xbec) (hl : acc.length = used)
    (hu : used < dD m a) (hmx : (refL m a i s).mixin ≠ 0) (hbit : bitM m a used = 1) (hl1 : dD m a - used - 1 = 0)
    (hd : (refL m a i s).depth = depthSpine) :
    Reach b e m a 1 acc (.ok [proofSpineRoot (descriptorAt m a.type) m (refL m a i s) 0 0]) (28 + sub12) u := by
  have hs : 144 ≤ scr m a := by have := big_scr ent.1.1 hbig; omega
  have big : 208 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  obtain ⟨A0, R, R0, hR, r10, r11, r12, r13, r14⟩ := mixR1p ent adm (by omega) h hu hmx hbit hl1 hd
  obtain ⟨v, g0, st⟩ := R0.1 h.placed u (h.start pc)
  have cr := h.frame ent adm (by omega) hs st (used' := used + 1) hR (fun y hy => by
      simp only [rangeW, List.nil_append, List.cons_append, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with rfl | rfl
      · exact ⟨32, by omega, by omega, by omega, rfl⟩
      · exact ⟨40, by omega, by omega, by omega, rfl⟩)
    (by omega) (fun _ => by omega)
  have AS : AtP b e m a lv w i s used acc 0 0 0xc72 v :=
    ⟨cr, st.pc, st.known 10 _ r10, st.known 11 _ r11, st.known 12 _ r12, st.known 13 _ r13, st.known 14 _ r14,
      by rw [st.mem]; unfold rangeW
         rw [snoc_miss _ _ (fr_sepL big (y := sp1 e + 32) (x := sp1 e + 40) (j := 40) (k := 32) rfl rfl (by decide)
           (by decide) (by decide) (by decide) (by decide)), snoc_hit],
      by rw [st.mem]; unfold rangeW; rw [snoc_hit],
      Nat.two_pow_pos 64, hd, ⟨0, Nat.zero_le _, rfl, Ssz.Reference.spineLo_zero.symm⟩, hl⟩
  obtain ⟨out, A1, n1, cs1, g1, q1', hn1, hc1, opc, cr1, -⟩ := callP ent adm hb hbig AS at_162 (by imgB) (by decide)
    (by decide)
  have opc' : out.pc = e.base + ofN 0xc76 := by
    rw [opc, AS.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  have R2 : RQ Tr e.base out (Q b e m a) 0xc76 [] (viewK m a e lv w (used + 1)) 0xe1c []
      (viewK m a e lv w (used + 1)) [.fetch (e.base + ofN 0xc76) 2] 1 :=
    q1 hfq (jumpR at_166 (by imgB) (by decide) (T := 0xe1c) (by decide))
  obtain ⟨t, g2, q2', st2, cr2⟩ := cr1.run ent adm (by omega) hs opc' R2 (fun _ _ h => h)
    (fun y hy => absurd hy List.not_mem_nil)
  refine ⟨t, A0 ++ A1 ++ _, _, [] ++ cs1 ++ [], ((Seg.lift h.auth g0).trans g1).trans g2, ?_, ?_, ?_,
    st2.pc, ⟨lv, w, i, s, by rw [show used + 1 = dD m a by omega] at cr2; exact cr2⟩,
    fun _ => by rw [List.length_append, List.length_singleton, hl]; omega⟩
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact R0.2 x hx
    · exact q1' x hx
    · exact q2' x hx
  · omega
  · intro c hc
    simp only [List.nil_append, List.append_nil] at hc
    exact hc1 c hc

end

end Ssz.RISCV64.ssz_build_proof
