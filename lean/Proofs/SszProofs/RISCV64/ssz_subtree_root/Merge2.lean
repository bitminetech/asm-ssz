import SszProofs.RISCV64.ssz_subtree_root.Merge

/-! `ssz_subtree_root`: the merge step with bit `j` of `k` equal to 1 (`mergeHash`):
`h := hash_pair(frontier[j], h)`, `j += 1`, back to label 21. -/

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.Reference (Frontier leafLoop leafTurn mergeRun subtreeLeaves hashPair)
open Ssz.RISCV64 (localAt Alu)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_subtree_root.Listed
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Mem (writes)
open Ssz.Proofs.Reference.CallSite.SubtreeCall (Node)

local notation "ofN" => BitVec.ofNat 64

theorem one_eq : (0x1 : Addr) = 1#64 := rfl

theorem bitv {k j : Nat} (hk : k < 2 ^ 64) (hj : j < 64) :
    (Alu.eval .srl (ofN k) (ofN j) &&& 0x1 : Addr) = ofN (k / 2 ^ j % 2) := by
  rw [one_eq]; exact bit_and hk hj

theorem bit_j_lt {k j : Nat} (hk : k < 2 ^ 64) (hb : k / 2 ^ j % 2 = 1) : j < 64 := by
  have h1 : 0 < k / 2 ^ j := by
    generalize k / 2 ^ j = q at hb ⊢; omega
  have h2 : 2 ^ j ≤ k := by
    rcases Nat.lt_or_ge k (2 ^ j) with h | h
    · rw [Nat.div_eq_of_lt h] at h1; omega
    · exact h
  have : 2 ^ j < 2 ^ 64 := by omega
  exact (Nat.pow_lt_pow_iff_right (by omega)).mp this

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The view at a merge hash call. -/
def viewH (e : Env) (m : Bytes) (a : Args) (k j : Nat) : Regs :=
  regsOf (cv e m a ++ [(24, ofN k), (10, ofN a.ctx), (11, ofN (a.work + 8) + ofN j <<< (5 : BitVec 6).toNat),
    (12, ofN (hN m a)), (13, ofN (hN m a))])

theorem toMergeCall (hb : 128 ≤ b) {u : CPU} {k j : Nat} (hk : k < 2 ^ 64) (hj64 : j < 64)
    (hbit : k / 2 ^ j % 2 = 1) :
    ∃ A, RQ Tr e.base u (Q b e m a) 0x14d4 [] (viewT e m a k j) 0x14e6 [] (viewH e m a k j) A 6 := by
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have B : RQ Tr e.base u (Q b e m a) 0x14d4 [] (viewT e m a k j) 0x14d8 [] (viewT e m a k j)
      [.fetch (e.base + ofN 0x14d4) 4] 1 :=
    q1 hf (brF (c := .eq) (vx := Alu.eval .srl (ofN k) (ofN j) &&& 0x1) (vy := 0) at_c4 (by imgS) (by decide) rfl rfl
      (by rw [bitv hk hj64, tk_eq0 (bit_lt k j)]; exact decide_eq_false (by omega)))
  have C := ((((B.trans (q1 hf (mvR at_c8 (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (slliR at_ca (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (addR at_ce (by imgS) (by decide) rfl (by decide) rfl rfl))).trans
    (q1 hf (mvR at_d2 (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_d4 (by imgS) (by decide) rfl (by decide) rfl))
  refine ⟨_, RQ.weaken C ?_⟩
  unfold viewH viewT cv; wkr

/-- **A merge step with a hash.** -/
theorem mergeHash (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 576 ≤ b) (hlt : lo m a < cnt m a)
    {r0 : Frontier × ByteArray} {k j : Nat} {Fk : Frontier} {u : CPU} (h : AtM b e m a r0 k j Fk u)
    (hbit : k / 2 ^ j % 2 = 1) :
    ∃ v A n cs, Seg e.base e.cpu.mem u 0 v 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      n ≤ 14 + ssz_hash_pair.steps ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧ j < 64 ∧ AtM b e m a r0 k (j + 1) Fk v := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have spA := adm.spAligned
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have hk : k < 2 ^ 64 := by have := mm_lt ent; have := h.hk; omega
  have hj64 := bit_j_lt hk hbit
  have hjd := jle ent h.hj h.hk
  obtain ⟨A1, R1⟩ := mergeTest (k := k) adm (by omega) h.mem h.jslot
  obtain ⟨A2, R2⟩ := toMergeCall (e := e) (m := m) (a := a) (u := u) (b := b) (by omega) hk hj64 hbit
  have R := R1.trans R2
  have st0 : St Tr e.base u 0x14ca [] (regsOf (cv e m a ++ [(24, ofN k)])) u := stOf h.pc (cvk_holds h.regs h.k24)
  obtain ⟨s, g1, st⟩ := R.1 (placed_of_chg adm h.mem.auth h.mem.chg) u st0
  have st' : St Tr e.base u 0x14e6 [] (regsOf (cv e m a ++ [(24, ofN k), (10, ofN a.ctx),
      (11, ofN (a.work + 8) + ofN j <<< (5 : BitVec 6).toNat), (12, ofN (hN m a)), (13, ofN (hN m a))])) s := st
  have hsm : s.mem = u.mem := st.mem
  have Ms : MemOk b e m a s.mem := by rw [hsm]; exact h.mem
  have R9s := Regs9.ofSt st' rfl rfl h.regs
  have r11 : s.reg 11 = ofN (fr a j) := by
    have e1 : fr a j = a.work + 8 + 32 * j := rfl
    have eS : sz m a = workSize m a.work := rfl
    rw [e1, st'.known 11 _ rfl, shl5 (by omega), add_ofN (by have := fr_in ent hjd; have := (lay ent).2.2.2.2; omega)]
  obtain ⟨out, A3, n3, cs3, g3, qa3, hn3, hc3, P, hroot⟩ := hashCall ent adm hb hlt st.pc at_d6 (by imgS) (by decide)
    (by decide) R9s Ms (left := fr a j) (right := hN m a) (Or.inl ⟨j, hjd, rfl⟩) (Or.inr (Or.inl rfl))
    (st'.known 10 _ rfl) r11 (st'.known 12 _ rfl) (st'.known 13 _ rfl)
  have k24 : out.reg 24 = ofN k := (P.saved 24 (by decide)).trans (st'.known 24 _ rfl)
  have st1 : St Tr e.base out 0x14ea [] (regsOf (cv e m a ++ [(24, ofN k)])) out :=
    stOf (pc4 P.pc st.pc) (cvk_holds P.regs k24)
  have jo : out.mem.read64 (sp1 e + 0x18) = ofN j := by
    rw [← h.jslot, ← hsm]
    exact Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => P.frame _ (loc_frame big 0x18 (by decide) hi))
  have B : RQ Tr e.base out (Q b e m a) 0x14ea [] (regsOf (cv e m a ++ [(24, ofN k)])) 0x14ec []
      (Function.update (regsOf (cv e m a ++ [(24, ofN k)])) 6 (some (ofN j)))
      [.fetch (e.base + ofN 0x14ea) 2, .read (sp1 e + 0x18) .double] 1 :=
    q2 hf (load at_da (by imgS) (by decide) rfl (by decide) rfl (loc_al spA big 0x18 (by decide) (by decide))
      (loc_perm adm (by omega) P.mem.auth 0x18 (by decide)).1 jo) (loc_q adm (by omega) 0x18 (by decide)).1
  have C := ((B.trans (q1 hf (addiR at_dc (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q2 hf (store at_de (by imgS) (by decide) rfl rfl (loc_al spA big 0x18 (by decide) (by decide))
      (loc_perm adm (by omega) P.mem.auth 0x18 (by decide)).2) (loc_q adm (by omega) 0x18 (by decide)).2)).trans
    (q1 hf (jumpR at_e0 (by imgS) (by decide) (T := 0x14ca) (by decide)))
  obtain ⟨v, g4, stv⟩ := C.1 (placed_of_chg adm P.mem.auth P.mem.chg) out st1
  have stv' : St Tr e.base out 0x14ca [(sp1 e + 0x18, ofN j + 0x1)] _ v := stv
  have Mv : MemOk b e m a v.mem := by
    have au := LocalCallL.Auth.trans P.mem.auth stv'.auth
    rw [stv'.mem] at au ⊢
    exact memOk_loc ent hlt adm (by omega) P.mem 0x18 (by decide) (by decide) (by decide) _ au
  have hFv : Fm m a v.mem = Fk := by
    rw [stv'.mem, Fm_keepS ent adm (locW adm (by omega) 0x18 _ (by decide)), Fm_congr P.front, hsm, h.front]
  have hHv : Hm m a v.mem = hashPair (Fk j) (Hm m a u.mem) := by
    rw [stv'.mem, Hm_keepS ent adm (locW adm (by omega) 0x18 _ (by decide))]
    show rootAt _ (hN m a) = _
    rw [hroot, ← h.front, hsm]
    unfold Fm; rw [if_pos hjd]; rfl
  have hR : Regs9 e m a v := ⟨stv'.known 2 _ rfl, (stv'.frame 8 rfl).trans P.regs.r8,
    (stv'.frame 27 rfl).trans P.regs.r27, stv'.known 9 _ rfl, stv'.known 18 _ rfl, stv'.known 19 _ rfl,
    stv'.known 20 _ rfl, stv'.known 21 _ rfl, stv'.known 22 _ rfl, stv'.known 23 _ rfl, stv'.known 25 _ rfl,
    stv'.known 26 _ rfl⟩
  refine ⟨v, _, _, _, (Seg.lift h.mem.auth g1).trans (g3.trans (Seg.lift P.mem.auth g4)), ?_, by omega, ?_, hj64,
    ⟨stv'.pc, hR, ?_, Mv, h.hk, ?_, ?_, hFv, ?_, h.turn⟩⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact R1.2 x hx
      · exact R2.2 x hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact qa3 x hx
      · exact C.2 x hx
  · intro c hc
    simp only [List.nil_append, List.append_nil] at hc
    exact hc3 c hc
  · exact (stv'.known 24 _ rfl)
  · rw [stv'.mem]
    exact (Ssz.RISCV64.Mem.writes_read64_at out.mem [] [] _ _ (fun w hw => absurd hw List.not_mem_nil)).trans
      (by rw [BitVec.ofNat_add]; rfl)
  · exact Ssz.Proofs.Reference.SubtreeArith.low_step k j h.hj hbit
  · rw [hHv, ← h.inv]
    conv => rhs; rw [mergeRun]
    rw [dif_pos ((testBit_iff k j).mpr hbit)]

end

end Ssz.RISCV64.ssz_subtree_root
