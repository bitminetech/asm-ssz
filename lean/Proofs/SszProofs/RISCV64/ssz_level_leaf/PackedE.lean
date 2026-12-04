import SszProofs.RISCV64.ssz_level_leaf.PackedD
import SszProofs.RISCV64.MerkleRecBytes

/-! `ssz_level_leaf` on a packed level: the whole path from the mode test to 0x136a. -/

namespace Ssz.RISCV64.ssz_level_leaf

open Crypto.RISCV64
open Ssz.Contract.LevelLeaf
open Ssz.Layout
open Ssz.Reference (packedCopyCount packedLeafWalk leafWalk leafWalkFields)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

theorem out_byte {o i : Nat} (oF : o + 32 ≤ 2 ^ 64) (hi : i < 32) : Within o 32 (ofN o + ofN i) := by
  unfold Within; rw [← BitVec.ofNat_add, toNat_of (by omega)]; omega

/-- The bytes outside `out` and the stack are as at entry after the zero stores. -/
theorem wz_keep (ent : entry m a) (adm : Adm b e m a) (hb : 96 ≤ b) {p : Address} (hs : ¬Machine.stack b e p)
    (ho : ¬Within a.out 32 p) : (writes e.cpu.mem (Wz e.cpu a.out)).read8 p = m p := by
  rw [writes_read8_keep (fun w hw i hi he => by
    rcases wz_cases ent adm hb hw hi with h | h
    · exact hs (he ▸ h)
    · exact ho (he ▸ h)), adm.memory]

/-- The four zero stores. -/
def zl (out : Nat) : List (Addr × Addr) :=
  [(ofN out + 0x0, 0), (ofN out + 0x8, 0), (ofN out + 0x10, 0), (ofN out + 0x18, 0)]

theorem zl_out {o : Nat} (oF : o + 32 ≤ 2 ^ 64) {w : Addr × Addr} (hw : w ∈ zl o) {i : Nat} (hi : i < 8) :
    Within o 32 (w.1 + ofN i) := by
  simp only [zl, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · unfold Within; rw [show (ofN o + 0x0 + ofN i) = ofN o + ofN 0 + ofN i from rfl,
      word_toNat (k := 0) (by omega) hi oF]; omega
  · unfold Within; rw [show (ofN o + 0x8 + ofN i) = ofN o + ofN 8 + ofN i from rfl,
      word_toNat (k := 8) (by omega) hi oF]; omega
  · unfold Within; rw [show (ofN o + 0x10 + ofN i) = ofN o + ofN 16 + ofN i from rfl,
      word_toNat (k := 16) (by omega) hi oF]; omega
  · unfold Within; rw [show (ofN o + 0x18 + ofN i) = ofN o + ofN 24 + ofN i from rfl,
      word_toNat (k := 24) (by omega) hi oF]; omega

/-- The packed path, from the mode test. -/
theorem pathPacked (ent : entry m a) (adm : Adm b e m a) (hb : 96 ≤ b) (hp : (L m a).mode = Ssz.Layout.modePacked)
    {s0 : CPU} (st0 : St Tr e.base e.cpu 0x12f6 (enterWrites e.cpu) (viewM a (sp1 e) (L m a).mode) s0) :
    ∃ u A n, Seg e.base e.cpu.mem s0 0 u 0 A n [] ∧ (∀ x ∈ A, Q b e m a x) ∧ n ≤ 242 ∧ AtFin b e m a u := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have oF : a.out + 32 ≤ 2 ^ 64 := ent.2.2.2.2.2.2.2.2.1.2
  have hAV : Ssz.Contract.L0.ApartFromValue (D m a) m a.node a.slot a.out 32 := ent.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  obtain ⟨p1, pc32, pcb, hd⟩ := packedFacts ent hp
  obtain ⟨A1, n1, hn1, R⟩ := toLoop ent adm hb hp
  obtain ⟨t, g1, stt⟩ := R.1 adm.placed s0 st0
  have hsrc : ∀ i, i < packedCopyCount (L m a) (idx m a) → readable m a (srcOf m a + ofN i) := fun i hi => by
    rw [src_add ent hp hi]; exact Or.inr (Or.inr (Or.inr (hd i hi).2))
  have hdst : ∀ i, i < packedCopyCount (L m a) (idx m a) → writable m a (ofN a.out + ofN i) := fun i hi =>
    Or.inl (out_byte oF (by omega))
  obtain ⟨u, g2, upc, um, ureg⟩ := copyLoop adm.placed (writes e.cpu.mem (Wz e.cpu a.out)) (srcOf m a) (ofN a.out)
    (packedCopyCount (L m a) (idx m a)) pc32
    (fun i hi => adm.readPerm _ (hsrc i hi))
    (fun i hi => (adm.writePerm _ (hdst i hi)).2)
    (fun i hi i' hi' he => by
      have := (hd i hi).2
      rw [← src_add ent hp hi, he] at this
      exact hAV _ this (out_byte oF (by omega)))
    _ 0 t (by omega) stt.pc (stt.known 29 _ rfl) (by rw [stt.known 6 _ rfl]; exact (BitVec.add_zero _).symm)
    (by rw [stt.known 31 _ rfl]; exact (BitVec.add_zero _).symm) stt.mem stt.auth
  have chgM : Chg b e (writable m a) m (writes e.cpu.mem (Wz e.cpu a.out)) :=
    Chg.writesW (Chg.entry adm) (fun w hw i hi => by
      rcases wz_cases ent adm hb hw hi with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h))
  have chgU : Chg b e (writable m a) m u.mem := by
    rw [um]; exact chg_cpy chgM _ _ _ (fun i hi => hdst i hi)
  -- bytes of u outside `out`
  have keepU : ∀ p, ¬Machine.stack b e p → ¬Within a.out 32 p → u.mem.read8 p = m p := by
    intro p hs ho
    rw [um, cpy_read_keep _ _ _ _ _ (fun i hi he => by
      have hw := out_byte (o := a.out) (i := i) oF (by omega)
      rw [← he] at hw; exact ho hw), wz_keep ent adm hb hs ho]
  refine ⟨u, A1 ++ cpyAcc e.base (srcOf m a) (ofN a.out) 0 (packedCopyCount (L m a) (idx m a)),
    n1 + (7 * packedCopyCount (L m a) (idx m a) + 1), g1.trans g2, ?_, by omega,
    ⟨upc, ?_, ?_, ?_, ?_, g2.auth, placed_of_chg adm g2.auth chgU, chgU, ?_⟩⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact R.2 x hx
    · rcases cpyAcc_mem _ _ x hx with ⟨ad, k, rfl⟩ | ⟨i, _, hi, rfl | rfl⟩
      · exact Footprint.ok_fetch _ _
      · apply Footprint.ok_read
        intro j hj _ _
        have hj0 : j = 0 := by have : j < 1 := hj; omega
        subst hj0
        left; rw [BitVec.add_zero]; exact hsrc i (by omega)
      · apply Footprint.ok_write
        intro j hj _ _
        have hj0 : j = 0 := by have : j < 1 := hj; omega
        subst hj0
        rw [BitVec.add_zero]; exact hdst i (by omega)
  · rw [ureg 2 (by decide) (by decide) (by decide) (by decide)]; exact stt.known 2 _ rfl
  · rw [ureg 8 (by decide) (by decide) (by decide) (by decide)]; exact stt.frame 8 rfl
  · rw [ureg 27 (by decide) (by decide) (by decide) (by decide)]; exact stt.frame 27 rfl
  · intro k hk
    rw [← Ssz.RISCV64.FrameMacros.enter_read64 e.cpu.mem e.cpu (by omega) hk]
    refine Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => ?_)
    have hst : Machine.stack b e (slot (e.cpu.reg 2) k + ofN i) := by
      apply stack_below (96 - 8 * k - i) (by omega) (by omega) big
      unfold slot; generalize e.cpu.reg 2 = S at big; bv_omega
    have nO : ¬Within a.out 32 (slot (e.cpu.reg 2) k + ofN i) := fun h => (adm.stackApart _ hst).2.2 (Or.inl h)
    rw [um, cpy_read_keep _ _ _ _ _ (fun j hj he => by
      have hw := out_byte (o := a.out) (i := j) oF (by omega)
      rw [← he] at hw; exact nO hw)]
    have hWz : Wz e.cpu a.out = enterWrites e.cpu ++ zl a.out := by
      unfold Wz zl; simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    rw [hWz, Ssz.RISCV64.Mem.writes_append]
    exact writes_read8_keep (fun w hw j hj he => nO (by rw [he]; exact zl_out oF hw hj))
  · refine (Ssz.Proofs.Reference.LevelWalk.LevelLeaf.result_iff_walk m a _ _ ent).mpr ⟨rfl, ?_, ?_, ?_, fun hm' => absurd hp hm'⟩
    · unfold leafWalk; rw [if_pos hp]
      unfold packedLeafWalk
      refine rootAt_eq_of (fun t ht => ?_)
      unfold byteAt
      beta_reduce
      have ea : addr (a.out + t) = ofN a.out + ofN t := BitVec.ofNat_add _ _
      split
      · next hc =>
        rw [ea, um, cpy_read_at _ _ _ (show t < 2 ^ 64 by omega) _ hc (by omega), src_add ent hp hc,
          wz_keep ent adm hb (fun h => (adm.stackApart _ h).2.1 (Or.inr (Or.inr (Or.inr (hd t hc).2))))
            (fun h => hAV _ (hd t hc).2 h)]
      · next hc =>
        rw [ea, um, cpy_read_keep _ _ _ _ _ (fun j hj he => by
          have := (Ssz.RISCV64.Bytes.addr_eq_iff (ofN a.out) (show t < 2 ^ 64 by omega) (show j < 2 ^ 64 by omega)).mp he
          omega), wz_read_out e.cpu a.out ht]
        rfl
    · unfold leafWalkFields; rw [if_pos hp]
      have wl : (L m a).walkI < 2 ^ 64 := u64_lt m _
      refine ⟨wl, ?_⟩
      exact Ssz.Proofs.Reference.Frame.u64At_same (m := m) (fun i hi => by
        have lF : a.level + 96 ≤ 2 ^ 64 := ent.2.2.2.1
        have hOL : Apart a.out 32 a.level levelSize := ent.2.2.2.2.2.2.2.2.2.1
        unfold Apart levelSize at hOL
        have hw : Within a.level 96 (addr (a.level + 64 + i)) := by
          unfold Within addr; rw [toNat_of (by omega)]; omega
        exact keepU _ (fun h => (adm.stackApart _ h).2.1 (Or.inr (Or.inl hw)))
          (fun h => by unfold Within at h hw; omega))
    · unfold leafWalkFields; rw [if_pos hp]
      have wl : (L m a).walkV < 2 ^ 64 := u64_lt m _
      refine ⟨wl, ?_⟩
      exact Ssz.Proofs.Reference.Frame.u64At_same (m := m) (fun i hi => by
        have lF : a.level + 96 ≤ 2 ^ 64 := ent.2.2.2.1
        have hOL : Apart a.out 32 a.level levelSize := ent.2.2.2.2.2.2.2.2.2.1
        unfold Apart levelSize at hOL
        have hw : Within a.level 96 (addr (a.level + 72 + i)) := by
          unfold Within addr; rw [toNat_of (by omega)]; omega
        exact keepU _ (fun h => (adm.stackApart _ h).2.1 (Or.inr (Or.inl hw)))
          (fun h => by unfold Within at h hw; omega))

end

end Ssz.RISCV64.ssz_level_leaf
