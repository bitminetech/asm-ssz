import SszProofs.RISCV64.ssz_level_leaf.PackedA
import SszProofs.RISCV64.ssz_level_leaf.ChildA

/-! `ssz_level_leaf` on a packed level: from the mode test to the copy loop (0x12f6 to 0x132a):
`out` zeroed, the source `a + 32 × index`, the count `min(b − 32 × index, 32)`, the target `out`. -/

namespace Ssz.RISCV64.ssz_level_leaf

open Crypto.RISCV64
open Ssz.Contract.LevelLeaf
open Ssz.Layout
open Ssz.Reference (packedCopyCount)
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_level_leaf.Listed
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)

local notation "ofN" => BitVec.ofNat 64

/-- The zero stores of `out`. -/
def Wz (c : CPU) (out : Nat) : List (Addr × Addr) :=
  enterWrites c ++ [(ofN out + 0x0, 0)] ++ [(ofN out + 0x8, 0)] ++ [(ofN out + 0x10, 0)] ++ [(ofN out + 0x18, 0)]

/-- The view at the copy loop. -/
def viewL (a : Args) (sp : Addr) (cnt : Nat) (src : Addr) : Regs :=
  regsOf [(0, 0), (2, sp), (9, ofN a.ctx), (18, ofN a.level), (19, ofN a.index), (20, ofN a.work),
    (21, ofN a.out), (29, ofN cnt), (6, src), (31, ofN a.out)]

/-- The source address of the copy. -/
def srcOf (m : Bytes) (a : Args) : Addr := ofN (L m a).a + (ofN (idx m a) <<< (5 : BitVec 6).toNat)

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

theorem word_toNat {o k i : Nat} (hk : k + 8 ≤ 32) (hi : i < 8) (oF : o + 32 ≤ 2 ^ 64) :
    (ofN o + ofN k + ofN i).toNat = o + k + i := by
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, toNat_of (by omega)]

theorem wz_cases (ent : entry m a) (adm : Adm b e m a) (hb : 96 ≤ b) {w : Addr × Addr} (hw : w ∈ Wz e.cpu a.out)
    {i : Nat} (hi : i < 8) : Machine.stack b e (w.1 + ofN i) ∨ Within a.out 32 (w.1 + ofN i) := by
  have oF : a.out + 32 ≤ 2 ^ 64 := ent.2.2.2.2.2.2.2.2.1.2
  simp only [Wz, List.mem_append, List.mem_singleton] at hw
  rcases hw with ((((hw | rfl) | rfl) | rfl) | rfl)
  · left; exact enter_stack adm hb w hw i hi
  · right; unfold Within; rw [show (ofN a.out + 0x0 + ofN i) = ofN a.out + ofN 0 + ofN i from rfl,
      word_toNat (k := 0) (by omega) hi oF]; omega
  · right; unfold Within; rw [show (ofN a.out + 0x8 + ofN i) = ofN a.out + ofN 8 + ofN i from rfl,
      word_toNat (k := 8) (by omega) hi oF]; omega
  · right; unfold Within; rw [show (ofN a.out + 0x10 + ofN i) = ofN a.out + ofN 16 + ofN i from rfl,
      word_toNat (k := 16) (by omega) hi oF]; omega
  · right; unfold Within; rw [show (ofN a.out + 0x18 + ofN i) = ofN a.out + ofN 24 + ofN i from rfl,
      word_toNat (k := 24) (by omega) hi oF]; omega

/-- A readable word of `level` or `index` apart from `out` is away from the zero stores. -/
theorem away_wz (ent : entry m a) (adm : Adm b e m a) (hb : 96 ≤ b) {x : Nat} (hx : x + 8 ≤ 2 ^ 64)
    (hrd : ∀ i, i < 8 → readable m a (ofN (x + i))) (hout : x + 8 ≤ a.out ∨ a.out + 32 ≤ x) :
    Away (Wz e.cpu a.out) (ofN x) := by
  intro w hw i hi
  by_contra hc
  obtain ⟨j, hj, he⟩ := near (Nat.lt_of_not_le hc)
  rcases wz_cases ent adm hb hw hj with h | h
  · rw [← he] at h
    exact (adm.stackApart _ h).2.1 (by rw [← BitVec.ofNat_add]; exact hrd i hi)
  · rw [← he] at h
    unfold Within at h
    rw [← BitVec.ofNat_add, toNat_of (by omega)] at h
    omega

theorem sub_run {Tr : Reg → Bool} {base : Addr} {c0 : CPU} {N : Nat} {W : List (Addr × Addr)} {R : Regs}
    {dst x y : Reg} {vx vy : Addr}
    (listed : localAt N = some (.base (.sub dst x y))) (hN : N + 4 ≤ imageSpan) (even : N % 2 = 0)
    (hd : Tr dst = true) (hd0 : dst ≠ 0) (hx : R x = some vx) (hy : R y = some vy) :
    Run Tr base c0 N W R (N + 4) W (Function.update R dst (some (vx - vy))) [.fetch (base + BitVec.ofNat 64 N) 4] 1 :=
  Ssz.RISCV64.VL.pure listed hN even rfl (fun _ => rfl) rfl hd hd0 fun s hs => by
    show (s.advance 4).put dst (s.reg x - s.reg y) = _; rw [hs x vx hx, hs y vy hy]

/-- From the mode test to the copy loop. -/
theorem toLoop (ent : entry m a) (adm : Adm b e m a) (hb : 96 ≤ b) (hp : (L m a).mode = Ssz.Layout.modePacked) :
    ∃ A n, n ≤ 17 ∧ RQ Tr e.base e.cpu (Q b e m a) 0x12f6 (enterWrites e.cpu) (viewM a (sp1 e) (L m a).mode) 0x132a
      (Wz e.cpu a.out) (viewL a (sp1 e) (packedCopyCount (L m a) (idx m a)) (srcOf m a)) A n := by
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun _ _ => Footprint.ok_fetch _ _
  have F := facts ent adm
  have oF : a.out + 32 ≤ 2 ^ 64 := ent.2.2.2.2.2.2.2.2.1.2
  have o8 : a.out % 8 = 0 := ent.2.2.2.2.2.2.2.2.1.1
  have hOL : Apart a.out 32 a.level levelSize := ent.2.2.2.2.2.2.2.2.2.1
  have hOI : Apart a.out 32 a.index 8 := ent.2.2.2.2.2.2.2.2.2.2.1
  unfold Apart levelSize at hOL; unfold Apart at hOI
  have lF := F.lF; have iF := F.iF
  obtain ⟨p1, pc32, pcb, -⟩ := packedFacts ent hp
  have hm0 : (ofN (L m a).mode : Addr) = 0 := by rw [hp]; rfl
  -- the zero stores
  have zo : ∀ k, k + 8 ≤ 32 → k % 8 = 0 → (ofN a.out + ofN k).toNat % 8 = 0 ∧ e.cpu.mem.canWrite (ofN a.out + ofN k) 8 = true ∧
      Q b e m a (.write (ofN a.out + ofN k) .double) := by
    intro k hk hk8
    have wr : ∀ i, i < 8 → writable m a (ofN a.out + ofN k + ofN i) := fun i hi =>
      Or.inl (by unfold Within; rw [word_toNat hk hi oF]; omega)
    refine ⟨by rw [← BitVec.ofNat_add, toNat_of (by omega)]; omega,
      Ssz.RISCV64.Bytes.canWrite_of_bytes _ _ _ (fun i hi => (adm.writePerm _ (wr i hi)).2),
      Footprint.ok_write _ _ (fun i hi _ _ => wr i hi)⟩
  -- the loads
  have lw : ∀ x, x + 8 ≤ 2 ^ 64 → (∀ i, i < 8 → readable m a (ofN (x + i))) → (x + 8 ≤ a.out ∨ a.out + 32 ≤ x) →
      x % 8 = 0 → (ofN x : Addr).toNat % 8 = 0 ∧ e.cpu.mem.canRead (ofN x) 8 = true ∧
        (writes e.cpu.mem (Wz e.cpu a.out)).read64 (ofN x) = ofN (u64At m x) ∧ Q b e m a (.read (ofN x) .double) := by
    intro x hx hrd ho h8
    refine ⟨by rw [toNat_of (by omega)]; exact h8, Ssz.RISCV64.Mem.canRead_from _ _ _ (fun i hi => ?_), ?_,
      Footprint.ok_read _ _ (fun i hi _ _ => Or.inl (by rw [← BitVec.ofNat_add]; exact hrd i hi))⟩
    · rw [← BitVec.ofNat_add]; exact adm.readPerm _ (hrd i hi)
    · rw [Ssz.RISCV64.Mem.writes_read64_outside _ _ _ (away_wz ent adm hb hx hrd ho), read64_u64 adm.memory]
  have lvr : ∀ k, k + 8 ≤ 96 → ∀ i, i < 8 → readable m a (ofN (a.level + k + i)) := fun k hk i hi =>
    Or.inr (Or.inl (by unfold Within levelSize; rw [toNat_of (by omega)]; omega))
  obtain ⟨la1, la2, la3, la4⟩ := lw (a.level + 16) (by omega) (lvr 16 (by omega)) (by omega) (by have := F.lA; omega)
  obtain ⟨lb1, lb2, lb3, lb4⟩ := lw (a.level + 24) (by omega) (lvr 24 (by omega)) (by omega) (by have := F.lA; omega)
  obtain ⟨li1, li2, li3, li4⟩ := lw a.index (by omega)
    (fun i hi => Or.inr (Or.inr (Or.inl (by unfold Within; rw [toNat_of (by omega)]; omega)))) (by omega) F.iA
  have e16 : ofN a.level + 0x10 = ofN (a.level + 16) := by rw [BitVec.ofNat_add]; rfl
  have e24 : ofN a.level + 0x18 = ofN (a.level + 24) := by rw [BitVec.ofNat_add]; rfl
  have e0 : ofN a.index + 0x0 = ofN a.index := addZ _
  rw [← e16] at la1 la2 la3 la4
  rw [← e24] at lb1 lb2 lb3 lb4
  rw [← e0] at li1 li2 li3 li4
  obtain ⟨z01, z02, z03⟩ := zo 0 (by omega) rfl
  obtain ⟨z81, z82, z83⟩ := zo 8 (by omega) rfl
  obtain ⟨z161, z162, z163⟩ := zo 16 (by omega) rfl
  obtain ⟨z241, z242, z243⟩ := zo 24 (by omega) rfl
  have q0 : ofN a.out + ofN 0 = ofN a.out + 0x0 := rfl
  have q8 : ofN a.out + ofN 8 = ofN a.out + 0x8 := rfl
  have q16 : ofN a.out + ofN 16 = ofN a.out + 0x10 := rfl
  have q24 : ofN a.out + ofN 24 = ofN a.out + 0x18 := rfl
  rw [q0] at z01 z02 z03; rw [q8] at z81 z82 z83; rw [q16] at z161 z162 z163; rw [q24] at z241 z242 z243
  have B : RQ Tr e.base e.cpu (Q b e m a) 0x12f6 (enterWrites e.cpu) (viewM a (sp1 e) (L m a).mode) 0x12fa
      (enterWrites e.cpu) (viewM a (sp1 e) (L m a).mode) [.fetch (e.base + ofN 0x12f6) 4] 1 :=
    q1 hf (brF (c := .ne) (vx := ofN (L m a).mode) (vy := 0) at_26 (by imgL) (by decide) rfl rfl
      (by rw [hm0]; rfl))
  have C := ((((((((((B.trans
    (q2 hf (storeZ at_2a (by imgL) (by decide) rfl z01 z02) z03)).trans
    (q2 hf (storeZ at_2e (by imgL) (by decide) rfl z81 z82) z83)).trans
    (q2 hf (storeZ at_32 (by imgL) (by decide) rfl z161 z162) z163)).trans
    (q2 hf (storeZ at_36 (by imgL) (by decide) rfl z241 z242) z243)).trans
    (q2 hf (load at_3a (by imgL) (by decide) rfl (by decide) rfl la1 la2 la3) la4)).trans
    (q2 hf (load at_3e (by imgL) (by decide) rfl (by decide) rfl lb1 lb2 lb3) lb4)).trans
    (q2 hf (load at_42 (by imgL) (by decide) rfl (by decide) rfl li1 li2 li3) li4)).trans
    (q1 hf (slliR at_46 (by imgL) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (addR at_48 (by imgL) (by decide) rfl (by decide) rfl rfl))).trans
    (q1 hf (sub_run at_4a (by imgL) (by decide) rfl (by decide) rfl rfl))).trans
    (q1 hf (liR at_4e (by imgL) (by decide) rfl (by decide)))
  -- the count
  have iL : idx m a < 2 ^ 64 := u64_lt m _
  have bL : (L m a).b < 2 ^ 64 := u64_lt m _
  have hsh : (ofN (u64At m a.index) <<< (5 : BitVec 6).toNat : Addr).toNat = 32 * idx m a := by
    have iL' : u64At m a.index < 2 ^ 64 := iL
    rw [BitVec.toNat_shiftLeft, toNat_of iL', Nat.shiftLeft_eq]
    show u64At m a.index * 2 ^ 5 % 2 ^ 64 = 32 * u64At m a.index
    have : 32 * u64At m a.index < (L m a).b := p1
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have hsub : ofN (u64At m (a.level + 24)) - (ofN (u64At m a.index) <<< (5 : BitVec 6).toNat) =
      ofN ((L m a).b - 32 * idx m a) := by
    apply BitVec.eq_of_toNat_eq
    have bL' : u64At m (a.level + 24) < 2 ^ 64 := bL
    rw [BitVec.toNat_sub, hsh, toNat_of bL', toNat_of (by omega)]
    show (2 ^ 64 - 32 * idx m a + (L m a).b) % 2 ^ 64 = (L m a).b - 32 * idx m a
    rw [show 2 ^ 64 - 32 * idx m a + (L m a).b = 2 ^ 64 + ((L m a).b - 32 * idx m a) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
  rw [hsub] at C
  by_cases hc : (L m a).b - 32 * idx m a < 32
  · have hcnt : packedCopyCount (L m a) (idx m a) = (L m a).b - 32 * idx m a := by
      unfold packedCopyCount; rw [if_pos hc]
    have C2 := (C.trans (q1 hf (brT (c := .ltu) at_52 (by imgL) (by decide) rfl rfl
      (by simp only [Branch.taken, BitVec.ult, toNat_of (show (L m a).b - 32 * idx m a < 2 ^ 64 by omega)]
          show decide ((L m a).b - 32 * idx m a < 32) = true; simp [hc])
      (T := 0x1328) (by decide)))).trans (q1 hf (mvR at_58 (by imgL) (by decide) rfl (by decide) rfl))
    refine ⟨_, _, by omega, RQ.congrW (RQ.weaken C2 ?_) rfl⟩
    unfold viewL srcOf; rw [hcnt]; wkr
  · have hcnt : packedCopyCount (L m a) (idx m a) = 32 := by
      unfold packedCopyCount; rw [if_neg hc]
    have C2 := ((C.trans (q1 hf (brF (c := .ltu) at_52 (by imgL) (by decide) rfl rfl
      (by simp only [Branch.taken, BitVec.ult, toNat_of (show (L m a).b - 32 * idx m a < 2 ^ 64 by omega)]
          show decide ((L m a).b - 32 * idx m a < 32) = false; simp [hc])))).trans
      (q1 hf (mvR at_56 (by imgL) (by decide) rfl (by decide) rfl))).trans
      (q1 hf (mvR at_58 (by imgL) (by decide) rfl (by decide) rfl))
    refine ⟨_, _, by omega, RQ.congrW (RQ.weaken C2 ?_) rfl⟩
    unfold viewL srcOf; rw [hcnt]; wkr

end

end Ssz.RISCV64.ssz_level_leaf
