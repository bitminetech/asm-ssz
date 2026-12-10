import SszProofs.RISCV64.ssz_build_proof.MixB3
import SszProofs.RISCV64.ssz_build_proof.Tree4
import SszProofs.RISCV64.Copy32

/-! `ssz_build_proof`: the zero copy of a tree sibling that falls past the data (label 46): the COPY32
of a zero table entry into the branch node (`copyZ`), the state after a node write (`Cr.nodeZ`), a
load of a scratch word after stack stores (`ldSW`), the reference of a sibling range past the count
(`sibR_zero`) and the range start of a sibling (`rs_sib`). -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_build_proof.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Copy32 (copyAcc copyWrites Apart32)
open Ssz.Reference (idxBit valueLevel subtreeRoot)

local notation "ofN" => BitVec.ofNat 64

theorem cz_addr3 {S : Nat} (hS : S + 32 ≤ 2 ^ 64) (k : Addr) (hk : k.toNat ≤ 24) {i : Nat} (hi : i < 8) :
    (ofN S + k + ofN i).toNat = S + k.toNat + i := by
  rw [BitVec.toNat_add, BitVec.toNat_add, toNat_of (by omega), toNat_of (by omega)]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem cz_addr2 {S : Nat} (hS : S + 32 ≤ 2 ^ 64) {i : Nat} (hi : i < 32) : (ofN S + ofN i).toNat = S + i := by
  rw [BitVec.toNat_add, toNat_of (by omega), toNat_of (by omega), Nat.mod_eq_of_lt (by omega)]

/-- A sibling range past the count is the zero root of its depth. -/
theorem sibR_zero {m : Bytes} {a : Args} {i : Nat} {s : SlotRef} {lo dp : Nat}
    (h : (refL m a i s).count ≤ lo) : sibR m a i s lo dp = EthLib.Serialization.Ssz.zeroSubtree dp := by
  unfold sibR subtreeRoot
  cases dp <;> simp [Ssz.Reference.subtreeWith, h]

/-- The range start of a sibling of a tree: the tree starts at `base` with depth `TD`. -/
theorem rs_sib {D base TD step x : Nat} (rs : Ssz.Contract.L0.RangeStart D base TD)
    (hx : x < 2 ^ (step + 1)) (hs : step + 1 ≤ TD) :
    Ssz.Contract.L0.RangeStart D (base + (x <<< (TD - (step + 1)))) (TD - (step + 1)) := by
  have e : 2 ^ (step + 1) * 2 ^ (TD - (step + 1)) = 2 ^ TD := by
    rw [← Nat.pow_add]; congr 1; omega
  have hdvd : 2 ^ (TD - (step + 1)) ∣ 2 ^ TD := Nat.pow_dvd_pow 2 (by omega)
  rw [Nat.shiftLeft_eq]
  unfold Ssz.Contract.L0.RangeStart at rs ⊢
  rcases rs with h | ⟨hD, k, hk1, hk2, hk3, hk4, hk5⟩
  · left
    apply Nat.mod_eq_zero_of_dvd
    exact Nat.dvd_add (Nat.dvd_trans hdvd (Nat.dvd_of_mod_eq_zero h)) (Nat.dvd_mul_left _ _)
  · right
    refine ⟨hD, k, hk1, by omega, by omega, ?_, ?_⟩
    · have h2 : (x + 1) * 2 ^ (TD - (step + 1)) ≤ 2 ^ (step + 1) * 2 ^ (TD - (step + 1)) :=
        Nat.mul_le_mul_right _ hx
      rw [Nat.add_mul, Nat.one_mul, e] at h2
      omega
    · have e2 : base + x * 2 ^ (TD - (step + 1)) - Ssz.Reference.spineLo k =
          (base - Ssz.Reference.spineLo k) + x * 2 ^ (TD - (step + 1)) := by omega
      rw [e2]
      apply Nat.mod_eq_zero_of_dvd
      exact Nat.dvd_add (Nat.dvd_trans hdvd (Nat.dvd_of_mod_eq_zero hk5)) (Nat.dvd_mul_left _ _)

/-- The stores of a COPY32 lie in the destination. -/
theorem copyW_in (M : Memory) (S D : Nat) (hD : D + 32 ≤ 2 ^ 64) :
    ∀ y ∈ copyWrites M (ofN S) (ofN D), ∀ j < 8, Within D 32 (y.1 + ofN j) := by
  intro y hy j hj
  have key : ∀ c : Addr, c.toNat ≤ 24 → Within D 32 (ofN D + c + ofN j) := by
    intro c hc; unfold Within; rw [cz_addr3 hD c hc hj]; omega
  simp only [copyWrites, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl | rfl
  · exact key 0 (by decide)
  · exact key 8 (by decide)
  · exact key 16 (by decide)
  · exact key 24 (by decide)

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {u : CPU}

/-- A load of a scratch word after stack stores. -/
theorem ldSW (ent : entry m a) (adm : Adm b e m a) {M : Memory} (au : Auth e.cpu.mem M) {x : Nat}
    (hx : (a.scratch ≤ x ∧ x + 8 ≤ a.scratch + scratchSize m a.scratch) ∨
      (a.branch ≤ x ∧ x + 8 ≤ a.branch + branchSize m a.branch)) (h8 : x % 8 = 0) {W : List (Addr × Addr)}
    (hW : ∀ w ∈ W, ∀ i < 8, Machine.stack b e (w.1 + ofN i)) {ad : Addr} (hd : ad = ofN x) :
    ad.toNat % 8 = 0 ∧ M.canRead ad 8 = true ∧ (writes M W).read64 ad = ofN (u64At (fun p => M.read8 p) x) ∧
      Q b e m a (.read ad .double) := by
  obtain ⟨l, c, v, q⟩ := ldS ent adm au hx h8 hd
  refine ⟨l, c, ?_, q⟩
  have hw := wr_range ent hx
  have away : Away W ad := by
    apply away_of (Machine.stack b e) hW
    intro j hj hc
    subst hd
    rw [← BitVec.ofNat_add] at hc
    exact (adm.stackApart _ hc).2.2 (hw j hj)
  rw [Ssz.RISCV64.Mem.writes_read64_outside _ _ _ away]
  exact v

set_option maxHeartbeats 2000000 in
/-- After a node write of turn `k` in pass 1 (`W` inside the node, all registers but a6 and a7 kept). -/
theorem Cr.nodeZ (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a) {k : Nat}
    (h : Cr b e m a 1 lv w i s (k + 1) acc u) (hl : acc.length = k) (hk : k < dD m a)
    {W : List (Addr × Addr)} {t : CPU} (hm : t.mem = writes u.mem W)
    (hin : ∀ y ∈ W, ∀ j < 8, Within (nodeAt m a k) 32 (y.1 + ofN j))
    (hreg : ∀ x, x ≠ 16 → x ≠ 17 → t.reg x = u.reg x) (auth : Auth e.cpu.mem t.mem) (d : ByteArray)
    (hd : rootAt (fun p => t.mem.read8 p) (nodeAt m a k) = d) :
    Cr b e m a 1 lv w i s (k + 1) (acc ++ [d]) t := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  obtain ⟨-, -, hbr⟩ := h.head rfl
  obtain ⟨o1, o2, o8⟩ := node_fits ent hk hbr
  have bF := (facts ent adm).bF
  have hx : nodeAt m a k + 32 ≤ 2 ^ 64 := by unfold nodeAt at o2 ⊢; omega
  have cw : ∀ y ∈ W, ∀ j < 8, CallW m a (y.1 + ofN j) :=
    fun y hy j hj => callW_br ent hs o1 o2 (hin y hy j hj)
  have keep : ∀ p, ¬Within (nodeAt m a k) 32 p → t.mem.read8 p = u.mem.read8 p := by
    intro p hp
    rw [hm]
    exact writes_read8_keep fun y hy j hj he => hp (he ▸ hin y hy j hj)
  obtain ⟨-, -, ⟨-, s8, -⟩, ⟨-, b24, -⟩, hBS, -⟩ := id ent
  have chg : Chg b e (writable m a) m t.mem := by
    rw [hm]; exact Chg.writesW h.chg fun y hy j hj => Or.inr (cw y hy j hj).1
  have K : ∀ x, x ≠ 16 → x ≠ 17 → t.reg x = u.reg x := hreg
  refine ⟨(K 2 (by decide) (by decide)).trans h.r2, (K 9 (by decide) (by decide)).trans h.r9,
    (K 18 (by decide) (by decide)).trans h.r18, (K 19 (by decide) (by decide)).trans h.r19,
    (K 20 (by decide) (by decide)).trans h.r20, (K 21 (by decide) (by decide)).trans h.r21,
    (K 22 (by decide) (by decide)).trans h.r22, (K 23 (by decide) (by decide)).trans h.r23,
    (K 24 (by decide) (by decide)).trans h.r24, (K 25 (by decide) (by decide)).trans h.r25,
    (K 26 (by decide) (by decide)).trans h.r26, (K 8 (by decide) (by decide)).trans h.r8,
    (K 27 (by decide) (by decide)).trans h.r27, ?_, ?_, h.p01, fun hP => ?_, auth,
    placed_of_chg adm auth chg, chg, ?_, h.usedLe, fun _ => by rw [List.length_append, List.length_singleton, hl]; omega,
    fun _ => ?_⟩
  · rw [hm]; exact h.inv.writes ent adm hb hs fun y hy j hj => Or.inr (cw y hy j hj)
  · exact (Ssz.RISCV64.Bytes.read64_eq u.mem t.mem _ (fun j hj => keep _ fun hw =>
      (adm.stackApart _ (fr_stack hb big (k := 56) (by omega) hj)).2.2 (callW_br ent hs o1 o2 hw).1)).trans h.pass
  · obtain ⟨e1, e2, e3⟩ := h.head hP
    have hd' : ∀ j, j + 8 ≤ 24 → u64At (fun p => t.mem.read8 p) (a.branch + j) =
        u64At (fun p => u.mem.read8 p) (a.branch + j) := fun j hj =>
      Ssz.Proofs.Reference.Frame.u64At_same fun c hc => keep _ (by
        unfold Within addr; rw [toNat_of (by omega)]; unfold nodeAt at o1 ⊢; omega)
    exact ⟨(hd' 8 (by omega)).trans e1, (hd' 16 (by omega)).trans e2, e3⟩
  · exact st_sameS ent h.st fun p hp => keep p fun hn => by
      unfold Within at hp hn; unfold Apart at hBS; omega
  · intro j hj
    rw [List.length_append, List.length_singleton] at hj
    by_cases hjk : j < acc.length
    · rw [List.getElem_append_left hjk, ← h.nodes rfl j hjk]
      apply Ssz.Proofs.Reference.Frame.rootAt_same
      intro c hc
      refine keep _ ?_
      unfold Within addr; rw [toNat_of (by unfold nodeAt at o1 o2 ⊢; omega)]
      have : 32 * (dD m a - 1 - j) = 32 * (dD m a - 1 - k) + 32 * (k - j) := by omega
      have : 32 * (dD m a - 1 - j) + 32 ≤ 32 * dD m a := by omega
      unfold nodeAt at o1 o2 ⊢; omega
    · have hjk' : j = acc.length := by omega
      subst hjk'
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self, List.getElem_singleton]
      rw [hl]; exact hd

/-- **The zero copy.** A COPY32 from an image table entry at `S` into the node at `D`. -/
theorem copyZ (adm : Adm b e m a) {s : CPU} {N : Nat} (pc : s.pc = e.base + ofN N) (hN : N + 32 ≤ imageSpan)
    (even : N % 2 = 0)
    (l0 : localAt N = some (.base (.scalar ⟨.load .double 16 6 0, 4⟩)))
    (l1 : localAt (N + 4) = some (.base (.scalar ⟨.load .double 17 6 8, 4⟩)))
    (l2 : localAt (N + 8) = some (.base (.scalar ⟨.store .double 16 14 0, 4⟩)))
    (l3 : localAt (N + 12) = some (.base (.scalar ⟨.store .double 17 14 8, 4⟩)))
    (l4 : localAt (N + 16) = some (.base (.scalar ⟨.load .double 16 6 16, 4⟩)))
    (l5 : localAt (N + 20) = some (.base (.scalar ⟨.load .double 17 6 24, 4⟩)))
    (l6 : localAt (N + 24) = some (.base (.scalar ⟨.store .double 16 14 16, 4⟩)))
    (l7 : localAt (N + 28) = some (.base (.scalar ⟨.store .double 17 14 24, 4⟩)))
    {S D : Nat} (rs : s.reg 6 = ofN S) (rd : s.reg 14 = ofN D) (sF : S + 32 ≤ 2 ^ 64) (dF : D + 32 ≤ 2 ^ 64)
    (sA : S % 8 = 0) (dA : D % 8 = 0) (ap : S + 32 ≤ D ∨ D + 32 ≤ S)
    (hS : ∀ p, Within S 32 p → Machine.image e p) (hD : ∀ p, Within D 32 p → writable m a p)
    (au : Auth e.cpu.mem s.mem) :
    ∃ t A, Seg e.base e.cpu.mem s 0 t 0 A 8 [] ∧ (∀ x ∈ A, Q b e m a x) ∧ t.pc = e.base + ofN (N + 32) ∧
      (∀ x, x ≠ 16 → x ≠ 17 → t.reg x = s.reg x) ∧ Auth e.cpu.mem t.mem ∧
      t.mem = writes s.mem (copyWrites s.mem (ofN S) (ofN D)) ∧
      (∀ p, ¬Within D 32 p → t.mem.read8 p = s.mem.read8 p) ∧
      rootAt (fun p => t.mem.read8 p) D = rootAt (fun p => s.mem.read8 p) S := by
  have inS : ∀ (k : Addr), k.toNat ≤ 24 → ∀ i < 8, Within S 32 (ofN S + k + ofN i) := by
    intro k hk i hi; unfold Within; rw [cz_addr3 sF k hk hi]; omega
  have inD : ∀ (k : Addr), k.toNat ≤ 24 → ∀ i < 8, Within D 32 (ofN D + k + ofN i) := by
    intro k hk i hi; unfold Within; rw [cz_addr3 dF k hk hi]; omega
  have ap32 : Apart32 (s.reg 6) (s.reg 14) := by
    rw [rs, rd]; unfold Apart32; rw [toNat_of (by omega), toNat_of (by omega)]; omega
  have canR : ∀ i < 32, e.cpu.mem.canRead (s.reg 6 + ofN i) 1 = true := by
    intro i hi
    have hw : Within S 32 (ofN S + ofN i) := by unfold Within; rw [cz_addr2 sF hi]; omega
    rw [rs]
    have h1 := hS _ hw
    unfold Machine.image at h1
    have := Ssz.RISCV64.Mem.canRead_byte _ e.base imageSpan adm.imageRead _ h1
    rwa [show e.base + ofN (ofN S + ofN i - e.base).toNat = ofN S + ofN i by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega] at this
  have canW : ∀ i < 32, e.cpu.mem.canWrite (s.reg 14 + ofN i) 1 = true := by
    intro i hi
    have hw : Within D 32 (ofN D + ofN i) := by unfold Within; rw [cz_addr2 dF hi]; omega
    rw [rd]; exact (adm.writePerm _ (hD _ hw)).2
  obtain ⟨t, g, tpc, treg, tmem⟩ := Ssz.RISCV64.Copy32.copy32 0 adm.placed au pc hN even
    (by decide) (by decide) l0 l1 l2 l3 l4 l5 l6 l7 ap32
    (by rw [rs, toNat_of (by omega)]; exact sA) (by rw [rd, toNat_of (by omega)]; exact dA) canR canW
  rw [rs, rd] at g tmem
  refine ⟨t, _, g, ?_, tpc, treg, g.auth, tmem, ?_, ?_⟩
  · intro x hx
    simp only [copyAcc, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals first
      | exact Footprint.ok_fetch _ _
      | (apply Footprint.ok_read; intro i hi _ himg; exact absurd (hS _ (inS _ (by decide) i hi)) himg)
      | (apply Footprint.ok_write; intro i hi _ _; exact hD _ (inD _ (by decide) i hi))
  · intro p hp
    rw [tmem]
    apply Ssz.RISCV64.Copy32.copy_read8_out _ _ _ _ (by rw [toNat_of (by omega)]; omega)
    rw [toNat_of (by omega)]
    exact hp
  · rw [Ssz.RISCV64.MerkleRec.rootAt_eq_of (f := fun t => byteAt (fun p => s.mem.read8 p) (S + t)) (fun i hi => ?_)]
    · exact (Ssz.RISCV64.MerkleRec.rootAt_eq_of (fun _ _ => rfl)).symm
    · unfold byteAt addr
      simp only [BitVec.ofNat_add]
      rw [tmem, Ssz.RISCV64.Copy32.copy_read8_in _ _ _ (by rw [toNat_of (by omega)]; omega) hi]

end

end Ssz.RISCV64.ssz_build_proof
