import SszProofs.RISCV64.ssz_subtree_root.Merge3

/-! `ssz_subtree_root`: the end of a merge (`mergeEnd`): `frontier[j] := h`, `k += 1`, to the loop
head. -/

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.Reference (Frontier leafLoop leafTurn mergeRun subtreeLeaves hashPair setSlot)
open Ssz.RISCV64 (localAt Alu)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_subtree_root.Listed
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Mem (writes)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

theorem Regs9.copy {s t : CPU} (h : Regs9 e m a s) (ht : ∀ x, x ≠ 16 → x ≠ 17 → t.reg x = s.reg x) : Regs9 e m a t :=
  ⟨(ht 2 (by decide) (by decide)).trans h.sp, (ht 8 (by decide) (by decide)).trans h.r8,
    (ht 27 (by decide) (by decide)).trans h.r27, (ht 9 (by decide) (by decide)).trans h.s1,
    (ht 18 (by decide) (by decide)).trans h.s2, (ht 19 (by decide) (by decide)).trans h.s3,
    (ht 20 (by decide) (by decide)).trans h.s4, (ht 21 (by decide) (by decide)).trans h.s5,
    (ht 22 (by decide) (by decide)).trans h.s6, (ht 23 (by decide) (by decide)).trans h.s7,
    (ht 25 (by decide) (by decide)).trans h.s9, (ht 26 (by decide) (by decide)).trans h.s10⟩

theorem j_lt64 {k j : Nat} (hj : k % 2 ^ j = 2 ^ j - 1) (hk : k + 1 < 2 ^ 64) : j < 64 :=
  Ssz.Proofs.Reference.MerkleWalkBounds.merge_j_lt k j hj hk

/-- **The end of a merge.** -/
theorem mergeEnd (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (hlt : lo m a < cnt m a)
    {r0 : Frontier × ByteArray} {k j : Nat} {Fk : Frontier} {u : CPU} (h : AtM b e m a r0 k j Fk u)
    (hbit : k / 2 ^ j % 2 = 0) :
    ∃ v A n, Seg e.base e.cpu.mem u 0 v 0 A n [] ∧ (∀ x ∈ A, Q b e m a x) ∧ n ≤ 17 ∧ AtL b e m a r0 (k + 1) v := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have hmm := mm_lt ent
  have hk : k < 2 ^ 64 := by have := h.hk; omega
  have hj64 : j < 64 := j_lt64 h.hj (by have := h.hk; omega)
  have hjd := jle ent h.hj h.hk
  have LY := lay ent
  have eS : sz m a = workSize m a.work := rfl
  have e1 : fr a j = a.work + 8 + 32 * j := rfl
  obtain ⟨A1, R1⟩ := mergeTest (k := k) adm hb h.mem h.jslot
  obtain ⟨A2, R2⟩ := toStore ent adm hb h.mem h.jslot hk hj64 hjd hbit
  have R := R1.trans R2
  have st0 : St Tr e.base u 0x14ca [] (regsOf (cv e m a ++ [(24, ofN k)])) u := stOf h.pc (cvk_holds h.regs h.k24)
  obtain ⟨s, g1, st⟩ := R.1 (placed_of_chg adm h.mem.auth h.mem.chg) u st0
  have hsm : s.mem = u.mem := st.mem
  have R9s : Regs9 e m a s := Regs9.ofSt' st (by unfold viewS cv; wkr) rfl rfl h.regs
  have r6 : s.reg 6 = ofN (fr a j) := (st.known 6 _ rfl).trans (frv ent hjd)
  have hN8 : hN m a % 8 = 0 := by have := (facts ent adm).w8; omega
  obtain ⟨t, A3, g3, q3, tpc, treg, tau, tchg, tkeep, troot⟩ := copyStep adm st.pc (by imgS) (by decide)
    (src := 26) (dst := 6) (by decide) (by decide) at_e8 at_ec at_f0 at_f4 at_f8 at_fc at_100 at_104 R9s.s10 r6
    (by omega) (by omega) hN8 (by have := (facts ent adm).w8; omega) (Or.inr (by omega))
    (fun p hp => Or.inr (inWork ent (hN_in ent).1 (hN_in ent).2 hp))
    (fun p hp => inWork ent (fr_in ent hjd).1 (fr_in ent hjd).2 hp)
    (LocalCallL.Auth.trans h.mem.auth st.auth) (by rw [hsm]; exact h.mem.chg)
  have R9t := Regs9.copy R9s treg
  have k24t : t.reg 24 = ofN k := (treg 24 (by decide) (by decide)).trans (st.known 24 _ rfl)
  have st1 : St Tr e.base t (0x14f8 + 32) [] (regsOf (cv e m a ++ [(24, ofN k)])) t := stOf tpc (cvk_holds R9t k24t)
  have B : RQ Tr e.base t (Q b e m a) (0x14f8 + 32) [] (regsOf (cv e m a ++ [(24, ofN k)])) (0x14f8 + 32 + 2) []
      (Function.update (regsOf (cv e m a ++ [(24, ofN k)])) 24 (some (ofN k + 0x1)))
      [.fetch (e.base + ofN (0x14f8 + 32)) 2] 1 :=
    q1 hf (addiR at_108 (by imgS) (by decide) rfl (by decide) rfl)
  have C := B.trans
    (q1 hf (jumpR at_10a (by imgS) (by decide) (T := 0x14b0) (by decide)))
  have hpl := placed_of_chg adm tau tchg
  obtain ⟨v, g4, stv⟩ := C.1 hpl t st1
  have hvm : v.mem = t.mem := stv.mem
  have hFv : Fm m a v.mem = setSlot Fk j (Hm m a u.mem) := by
    rw [hvm, ← h.front]
    apply Fm_set hjd
    · rw [troot, hsm]; rfl
    · intro i hi hij
      apply Ssz.Proofs.Reference.Frame.rootAt_same
      intro q hq
      have ei : fr a i = a.work + 8 + 32 * i := rfl
      show t.mem.read8 _ = u.mem.read8 _
      rw [tkeep _ (fun hw => by
        have hp : (addr (fr a i + q)).toNat = fr a i + q := toNat_of (by have := (fr_in ent hi).2; omega)
        unfold Within at hw; rw [hp] at hw
        rcases Nat.lt_or_gt_of_ne hij with hl | hl <;> omega), hsm]
  have hHv : Hm m a v.mem = Hm m a u.mem := by
    rw [hvm]
    apply Ssz.Proofs.Reference.Frame.rootAt_same
    intro q hq
    show t.mem.read8 _ = u.mem.read8 _
    rw [tkeep _ (fun hw => by
      have hp : (addr (hN m a + q)).toNat = hN m a + q := toNat_of (by omega)
      unfold Within at hw; rw [hp] at hw; omega), hsm]
  refine ⟨v, _, _, (Seg.lift h.mem.auth g1).trans (g3.trans (Seg.lift tau g4)), ?_, by omega,
    ⟨stv.pc, Regs9.ofSt' stv (by unfold cv; wkr) rfl rfl R9t, ?_, ?_, h.hk, ?_⟩⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact R.2 x hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact q3 x hx
      · exact C.2 x hx
  · rw [stv.known 24 _ rfl, BitVec.ofNat_add]; rfl
  · have au : Auth e.cpu.mem v.mem := by rw [hvm]; exact tau
    exact memOk_fr ent hlt adm hb h.mem hjd au (by rw [hvm]; exact tchg)
      (fun p hp => by rw [hvm, tkeep p hp, hsm])
  · have ht := h.turn
    have hm0 : mergeRun Fk k 0 (leafF m a (lo m a + k)) = (j, Hm m a u.mem) := by
      rw [← h.inv, mergeRun, dif_neg (by rw [testBit_iff]; omega)]
    unfold leafTurn at ht
    simp only [hm0] at ht
    rw [hFv, hHv]
    exact ht

end

end Ssz.RISCV64.ssz_subtree_root
