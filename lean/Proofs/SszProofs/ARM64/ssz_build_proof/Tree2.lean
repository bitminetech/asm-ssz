import SszProofs.ARM64.ssz_build_proof.Tree
import SszProofs.ARM64.ssz_build_proof.SatStep
import SszProofs.ARM64.ssz_build_proof.Code3

/-!
`ssz_build_proof`: one turn down the tree (label 36, 3844 to 4008): `step` += 1, `q` :=
2 × `q` + bit `T − step` of the index, `used` += 1; in pass 1 the node of the turn is
`ssz_subtree_root(level, ((q xor 1) << (depth − step), depth − step))` (`tree_step`).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags flags_c)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)
open Ssz.ARM64.ssz_value_level (addFlags)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem and1_bit (g : BitVec 64) (k : Nat) (hk : k < 64) :
    (g >>> ((BitVec.ofNat 64 k).toNat % 64)) &&& 1#64 = BitVec.ofNat 64 ((g.toNat >>> k) % 2) := by
  apply BitVec.eq_of_toNat_eq
  have h1 : (1#64 : BitVec 64).toNat = 1 := rfl
  have h2 : (BitVec.ofNat 64 k).toNat = k := toNat_ofNat_lt (by omega)
  have h3 : g.toNat >>> k % 2 < 2 ^ 64 := by
    have := Nat.mod_lt (g.toNat >>> k) (by norm_num : 0 < 2); omega
  rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, h1, h2, Nat.mod_eq_of_lt hk, toNat_ofNat_lt h3,
    Nat.and_one_is_mod]

theorem or_one_even (q : Nat) : (2 * q) ||| 1 = 2 * q + 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases i with
  | zero => simp [Nat.testBit_or]
  | succ j =>
    rw [Nat.testBit_or]
    simp only [Nat.testBit_add_one]
    rw [show (2 * q) / 2 = q by omega, show (2 * q + 1) / 2 = q by omega]
    simp

theorem orr_q (q b : Nat) (hb : b < 2) (hq : 2 * q + 1 < 2 ^ 64) :
    BitVec.ofNat 64 b ||| (BitVec.ofNat 64 q <<< 1) = BitVec.ofNat 64 (2 * q + b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
    toNat_ofNat_lt (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega), show q * 2 ^ 1 = 2 * q by omega]
  rcases (by omega : b = 0 ∨ b = 1) with rfl | rfl
  · simp
  · rw [Nat.or_comm, or_one_even]

theorem xor_shl (x n : Nat) (hx : x < 2 ^ 64) (hn : n < 64) (h : (x ^^^ 1) <<< n < 2 ^ 64) :
    (BitVec.ofNat 64 x ^^^ 1#64) <<< ((BitVec.ofNat 64 n).toNat % 64) = BitVec.ofNat 64 ((x ^^^ 1) <<< n) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_xor, toNat_ofNat_lt hx, toNat_ofNat_lt (by omega : n < 2 ^ 64),
    Nat.mod_eq_of_lt hn, toNat_ofNat_lt h, show (1#64 : BitVec 64).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt h

theorem shl_aligned (x n : Nat) : (x <<< n) % 2 ^ n = 0 := by
  rw [Nat.shiftLeft_eq]; exact Nat.mul_mod_left _ _

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The range of the sibling of a turn: its depth is within the level's; when its first leaf is below 2^64 it
is a valid range start (a spine level `k = 32` can have a first leaf past 2^64: the carry case). -/
theorem TreeBase.sib {ld TD base : Nat} (h : TreeBase ld TD base) (hl : ld ≤ 64) {q step : Nat}
    (hq : q < 2 ^ (step + 1)) (hs : step + 1 ≤ TD) :
    TD - (step + 1) ≤ ld ∧ (base + ((q ^^^ 1) <<< (TD - (step + 1))) < 2 ^ 64 →
      Ssz.Contract.L0.RangeStart ld (base + ((q ^^^ 1) <<< (TD - (step + 1)))) (TD - (step + 1))) := by
  have hx : q ^^^ 1 < 2 ^ (step + 1) := Nat.xor_lt_two_pow hq (by
    calc 1 < 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (step + 1) := Nat.pow_le_pow_right (by norm_num) (by omega))
  have hp : 2 ^ (step + 1) * 2 ^ (TD - (step + 1)) = 2 ^ TD := by
    rw [← Nat.pow_add]; congr 1; omega
  have hpos : 0 < 2 ^ (TD - (step + 1)) := Nat.two_pow_pos _
  rw [Nat.shiftLeft_eq]
  have h1 : (q ^^^ 1) * 2 ^ (TD - (step + 1)) + 2 ^ (TD - (step + 1)) ≤ 2 ^ TD := by
    rw [← Nat.succ_mul, ← hp]; exact Nat.mul_le_mul_right _ hx
  rcases h with ⟨hT, hb⟩ | ⟨hld, k, hk, hT, hb⟩
  · subst hb; subst hT
    refine ⟨by omega, fun _ => Or.inl ?_⟩
    rw [Nat.zero_add]; exact Nat.mul_mod_left _ _
  · subst hb
    have hs1 := Ssz.Reference.spineLo_succ k
    have p2 : 4 ^ k = 2 ^ TD := by rw [← Ssz.Reference.two_pow_two_mul]; congr 1; omega
    have hds : Ssz.Layout.depthSpine = 64 := by decide
    refine ⟨by omega, fun _ => Or.inr ⟨hld, k, by omega, by omega, by omega, by omega, ?_⟩⟩
    rw [Nat.add_sub_cancel_left]; exact Nat.mul_mod_left _ _

/-- A sibling whose first leaf is at or past the count is the zero tree. -/
theorem sibF_zero (m : Bytes) (a : Args) (i : Nat) (s : SlotRef) {lo : Nat} (d : Nat)
    (h : (refL m a i s).count ≤ lo) : sibF m a i s lo d = EthLib.Serialization.Ssz.zeroSubtree d := by
  cases d with
  | zero => unfold sibF; rw [Ssz.Reference.subtreeRoot_zero, if_pos h]
  | succ d => unfold sibF; rw [Ssz.Reference.subtreeRoot_succ, if_pos h]

/-- The state at label 48 (the carry case of a tree sibling): the node is the zero tree of depth `d`. -/
structure AtZ (e : Env) (m : Bytes) (a : Args) (lv w i : Nat) (s : SlotRef) (used : Nat)
    (acc : List ByteArray) (d : Nat) (t0 u : State) : Prop where
  cr : Cr e m a 1 lv w i s used acc t0
  ctx : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u
  pc : u.pc = e.base + BitVec.ofNat 64 3984
  rg : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 28 → j ≠ 27#5 → u.readReg64 (.gpr j) = t0.readReg64 (.gpr j)
  x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (used + 1)
  x4 : u.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (brNode m a used)
  x16 : u.readReg64 (.gpr 16#5) = BitVec.ofNat 64 d
  mem : ∀ p, Prot e m a 1 lv w used p → u.mem.read8 p = t0.mem.read8 p
  dle : d ≤ 64
  ult : used < dN m a

/-- Label 48 to the branch back to label 36: the zero tree of depth `d` is copied into the node. -/
theorem call_zero (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {d : Nat} {t0 u : State}
    (h : AtZ e m a lv w i s used acc d t0 u) :
    ∃ g, Piece e m a 7 u g ∧ Cr e m a 1 lv w i s (used + 1) (acc ++ [EthLib.Serialization.Ssz.zeroSubtree d]) g ∧
      g.pc = e.base + BitVec.ofNat 64 4008 ∧
      ∀ k, k + 8 ≤ 208 → g.mem.read64 (S0 e.state + BitVec.ofNat 64 k) = u.mem.read64 (S0 e.state + BitVec.ofNat 64 k) := by
  have r := room A
  have hf := (scr_fit he).1
  have bf := br_fit he
  have c0 := h.cr
  obtain ⟨_, _, hbig⟩ := c0.head rfl
  have ud := h.ult
  obtain ⟨l1, l2, l3⟩ := st_fit c0.st
  have wg := work_ge he c0.st
  have tb : textBytes = 11728 := rfl
  have pl : e.base.toNat + 11728 ≤ 2 ^ 64 := by have := A.placed.1; omega
  have keepU : AgreeOn (SetKeep m a (e.base.toNat + 9648)) (mC e) (fun p => u.mem.read8 p) := fun p hp => by
    show u.mem.read8 p = mC e p
    rw [h.mem p (Or.inl (Or.inl hp))]; exact c0.keep p hp
  obtain ⟨hs, hz⟩ := setup_at he A big keepU
  have stU : LevelState m (fun p => u.mem.read8 p) a lv w i s := state_same c0.st
    (sameBytes_of_agree (fun p hp => h.mem p (Or.inr (Or.inl hp))) (by omega))
    (sameBytes_of_agree (fun p hp => h.mem p (Or.inr (Or.inr hp))) (by omega))
  have x19 : u.readReg64 (.gpr 19#5) = BitVec.ofNat 64 (a.scratch + 96) := by
    rw [h.rg 19#5 (by decide) (by decide) (by decide), c0.x19, cA, reg3 A,
      show ((0x060#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 96 from rfl, ofNat_add64]
  have hw : ∀ k, k < 8 → writable m a (BitVec.ofNat 64 (a.scratch + 96 + 40 + k)) := fun k hk => by
    right; unfold scratchBytes Ssz.Layout.Within; rw [toNat_ofNat_lt (by omega)]; omega
  have hzv : u.mem.read64 (BitVec.ofNat 64 (a.scratch + 96 + 40)) = BitVec.ofNat 64 (e.base.toNat + 9648) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_ofNat_lt (by omega), ← u64At_read64 _ u.mem (fun _ => rfl)]
    exact hz
  have dle := h.dle
  -- ldr x10, [x19, #40]
  obtain ⟨u1, s1, c1, r1⟩ := hstep_ldr (ret := ret e) h.ctx h.pc (by decide) i3984 (by decide) (by decide)
    (by rw [x19, show (0x28#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, ofNat_add64]
        exact (perm8 A h.ctx (N := a.scratch + 96 + 40) hw).1)
  have v10 : u1.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (e.base.toNat + 9648) := by
    rw [r1.val, x19, show (0x28#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, ofNat_add64, hzv]
  have p1 : Piece e m a 1 u u1 := Piece.one s1 (by
    rw [x19, show (0x28#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, ofNat_add64]
    exact ok_rdw A (by omega) fun p hp => by
      right; unfold scratchBytes; unfold Ssz.Layout.Within at hp ⊢; omega)
  -- add x10, x10, x16, lsl 5
  obtain ⟨u2, s2, c2, r2⟩ := hstep_addl (ret := ret e) c1 r1.pc (by decide) i3988 (by decide) (by decide) (by decide)
  have v10b : u2.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (e.base.toNat + 9648 + 32 * d) := by
    rw [r2.val, v10, r1.other 16#5 (by decide), h.x16, shl5 (by omega), ofNat_add64]
  have v4 : u2.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (brNode m a used) := by
    rw [r2.other 4#5 (by decide), r1.other 4#5 (by decide), h.x4]
  have hn : brNode m a used = a.branch + 24 + 32 * (dN m a - 1 - used) := rfl
  have e2 : 32 * (dN m a - 1 - used) + 32 ≤ 32 * dN m a := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  have bw : ∀ k, k < 32 → writable m a (BitVec.ofNat 64 (brNode m a used + k)) := fun k hk => by
    left; unfold Ssz.Layout.Within; rw [toNat_ofNat_lt (by omega)]; omega
  have rdk : ∀ k, k < 32 → u2.mem.canRead (BitVec.ofNat 64 (e.base.toNat + 9648 + 32 * d) + BitVec.ofNat 64 k) 1 = true := by
    intro k hk
    rw [ofNat_add64]
    exact text_canRead c2.linked A.placed.1 (by
      unfold Ssz.Layout.Within; rw [toNat_ofNat_lt (by omega)]; omega)
  have wrk : ∀ k, k < 32 → u2.mem.canWrite (BitVec.ofNat 64 (brNode m a used) + BitVec.ofNat 64 k) 1 = true := by
    intro k hk
    rw [(c2.keep _).2, m0_eq, enter_canWrite, ofNat_add64]
    exact (A.writePerm _ (bw k hk)).2
  have ap : Ssz.ARM64.Apart (BitVec.ofNat 64 (brNode m a used)) 32 (BitVec.ofNat 64 (e.base.toNat + 9648 + 32 * d)) 32 := by
    have z := hs.zeroBranch
    rw [hz] at z
    apply apart_of (by omega) (by omega)
    unfold Ssz.Layout.Apart at z ⊢
    omega
  obtain ⟨u3, s3, c3, pc3, m3, o3⟩ := hcopy_seg (ret := ret e) (rs := 10#5) (rd := 4#5) c2 r2.pc (o := 3992)
    (by decide) (by decide) (by decide) (by decide) i3992 i3996 i4000 i4004 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) v10b v4 rdk wrk (fun p hp => by
      rw [within_nat_iff (by omega)] at hp
      left; left; unfold Ssz.Layout.Within at hp ⊢; omega)
  have mem21 : u2.mem = u.mem := by rw [r2.mem, r1.mem]
  have outN : ∀ p, ¬Ssz.Layout.Within (brNode m a used) 32 p →
      u3.mem.read8 p = u.mem.read8 p := fun p hp => by
    rw [m3, copyMem_outside _ _ _ _ (fun hw => hp ((within_nat_iff (by omega) p).mp hw)), mem21]
  have rdI : ∀ c, c + 8 ≤ 32 → ∀ p, Ssz.ARM64.Within (BitVec.ofNat 64 (e.base.toNat + 9648 + 32 * d) + BitVec.ofNat 64 c) 8 p →
      image e p := by
    intro c hc p hp
    rw [ofNat_add64, within_nat_iff (by omega)] at hp
    exact Or.inl (by unfold Ssz.Layout.Within at hp ⊢; omega)
  have wrI : ∀ c, c + 8 ≤ 32 → ∀ p, Ssz.ARM64.Within (BitVec.ofNat 64 (brNode m a used) + BitVec.ofNat 64 c) 8 p →
      writable m a p := by
    intro c hc p hp
    rw [ofNat_add64, within_nat_iff (by omega)] at hp
    left; unfold Ssz.Layout.Within at hp ⊢; omega
  have rd2 : ∀ c, c + 16 ≤ 32 → ∀ p, (Ssz.ARM64.Within (BitVec.ofNat 64 (e.base.toNat + 9648 + 32 * d) + BitVec.ofNat 64 c) 8 p ∨
      Ssz.ARM64.Within (BitVec.ofNat 64 (e.base.toNat + 9648 + 32 * d) + BitVec.ofNat 64 c + 8#64) 8 p) → image e p := by
    intro c hc p hp
    rcases hp with hp | hp
    · exact rdI c (by omega) p hp
    · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_lit] at hp
      exact rdI (c + 8) (by omega) p hp
  have wr2 : ∀ c, c + 16 ≤ 32 → ∀ p, (Ssz.ARM64.Within (BitVec.ofNat 64 (brNode m a used) + BitVec.ofNat 64 c) 8 p ∨
      Ssz.ARM64.Within (BitVec.ofNat 64 (brNode m a used) + BitVec.ofNat 64 c + 8#64) 8 p) → writable m a p := by
    intro c hc p hp
    rcases hp with hp | hp
    · exact wrI c (by omega) p hp
    · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_lit] at hp
      exact wrI (c + 8) (by omega) p hp
  have p3 : Piece e m a 4 u2 u3 := ⟨_, s3, good_of_own (fun ev hev => by
    simp only [copyTr, List.mem_cons, List.mem_nil_iff, or_false] at hev
    rcases hev with rfl | rfl | rfl | rfl
    · exact ownOk_pair (S0_dist A) fun p hp => Or.inr (Or.inl (rd2 0 (by omega) p hp))
    · exact ownOk_pair (S0_dist A) fun p hp => Or.inr (Or.inr ⟨fun _ => wr2 0 (by omega) p hp, fun q => absurd q (by decide)⟩)
    · exact ownOk_pair (S0_dist A) fun p hp => Or.inr (Or.inl (rd2 16 (by omega) p hp))
    · exact ownOk_pair (S0_dist A) fun p hp => Or.inr (Or.inr ⟨fun _ => wr2 16 (by omega) p hp, fun q => absurd q (by decide)⟩)),
    by simp [copyTr]⟩
  have hsP : ∀ p, Prot0 e m a 1 used p → u3.mem.read8 p = t0.mem.read8 p := by
    intro p hp
    rw [outN p (fun hw => prot0_sub he A big (c0.head rfl) ud l1 l2 (show w + workSize (fun p => u.mem.read8 p) w = _ from stU.wEnd) hp (Or.inl hw))]
    exact h.mem p (Or.inl hp)
  have kp : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → True := fun _ _ _ => trivial
  have rg3 : ∀ j : BitVec 5, 19 ≤ j.toNat → u3.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
    have n10 : j ≠ 10#5 := fun q => by subst q; simp at hj
    have n16 : j ≠ 16#5 := fun q => by subst q; simp at hj
    have n17 : j ≠ 17#5 := fun q => by subst q; simp at hj
    rw [o3 j n16 n17, r2.other j n10, r1.other j n10]
  have stG : LevelState m (fun p => u3.mem.read8 p) a lv w i s := by
    have hbs := id he
    obtain ⟨_, _, _, _, hBS, _⟩ := hbs
    unfold Ssz.Layout.Apart at hBS
    refine state_same c0.st (sameBytes_of_agree (fun p hp => ?_) (by omega))
      (sameBytes_of_agree (fun p hp => ?_) (by omega))
    · rw [outN p (fun hw => by unfold Ssz.Layout.Within at hp hw; omega)]; exact h.mem p (Or.inr (Or.inl hp))
    · rw [outN p (fun hw => by unfold Ssz.Layout.Within at hp hw; omega)]; exact h.mem p (Or.inr (Or.inr hp))
  have hroot : rootAt (fun p => u3.mem.read8 p) (brNode m a used) = EthLib.Serialization.Ssz.zeroSubtree d := by
    have zt := hs.ctx.2.2.2.2.2.1.2 d dle
    rw [hz] at zt
    rw [← zt]
    unfold Ssz.Layout.rootAt Ssz.Layout.bytesAt
    congr 2
    apply List.map_congr_left
    intro t ht
    simp only [List.mem_range] at ht
    have ad : ∀ N t, Ssz.Layout.addr (N + t) = BitVec.ofNat 64 N + BitVec.ofNat 64 t := fun N t => by
      unfold Ssz.Layout.addr; rw [BitVec.ofNat_add]
    have key : u3.mem.read8 (Ssz.Layout.addr (brNode m a used + t)) =
        u.mem.read8 (Ssz.Layout.addr (e.base.toNat + 9648 + 32 * d + t)) := by
      rw [ad, ad, m3, copyMem_bytes _ _ _ ap t ht, mem21]
    exact congrArg (fun x => (⟨x⟩ : UInt8)) key
  refine ⟨u3, ((p1.trans (Piece.one s2 (ok_pev A))).trans p3).mono (by omega), Cr.build he c0 c3
    (fun j h1 h2 _ => by
      rw [rg3 j h1]
      exact h.rg j h1 (by omega) (fun q => by subst q; simp at h2))
    (by rw [rg3 20#5 (by decide), h.rg 20#5 (by decide) (by decide) (by decide), c0.x20])
    (by rw [rg3 27#5 (by decide), h.x27])
    (by rw [rg3 28#5 (by decide), h.rg 28#5 (by decide) (by decide) (by decide), c0.x28]) hsP stG (by omega)
    (fun _ => by simp only [List.length_append, List.length_cons, List.length_nil]; rw [c0.len rfl])
    (fun _ => written_snoc he rfl hbig (c0.len rfl) c0.usedLe (c0.nodes rfl) hsP _ hroot), pc3, ?_⟩
  intro k hk
  refine read64_congr fun j hj => ?_
  rw [outN _ (fun hw => ?_)]
  have hst : stack e (S0 e.state + BitVec.ofNat 64 k + BitVec.ofNat 64 j) :=
    frame_within A hk (within_offset _ j 8 hj (by omega))
  exact notStack A (Or.inr (by left; unfold Ssz.Layout.Within at hw ⊢; omega)) hst

/-- The new `q` of a turn and the range of its node. -/
abbrev qNext (m : Bytes) (a : Args) (T step q : Nat) : Nat := 2 * q + Ssz.Reference.idxBit (index m a) (T - (step + 1))

/-- One turn down the tree. -/
theorem tree_step (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (b8 : e.base.toNat % 8 = 0) (h0 : index m a ≠ 0) {P lv w i : Nat} {s : SlotRef} {used0 : Nat}
    {acc0 : List ByteArray} {TD base T step q : Nat} {accT : List ByteArray} {t : State}
    (h : At36 e m a P lv w i s used0 acc0 TD base T step q accT t) (hs : step < T ∧ step < TD) :
    ∃ g, Piece e m a (35 + subB) t g ∧
      At36 e m a P lv w i s used0 acc0 TD base T (step + 1) (qNext m a T step q)
        (accT ++ [sibF m a i s (base + ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1))))
          (TD - (step + 1))]) g := by
  have c := h.cr
  have dl := dN_lt h0
  have hT := h.hT
  have dD := h.hb.le64 (refL_depth m a i s)
  have hf := (scr_fit he).1
  obtain ⟨l1, l2, l3⟩ := st_fit c.st
  have wg := work_ge he c.st
  have hb := Ssz.Proofs.Reference.BuildProofWalk.idxBit_lt (index m a) (T - (step + 1))
  have qq : qNext m a T step q < 2 ^ (step + 1) := Ssz.Proofs.Reference.MerkleWalkBounds.q_step_lt _ _ _ h.qlt hb
  have p63 : 2 ^ (step + 1) ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) (by omega)
  have p62 : 2 * 2 ^ step ≤ 2 ^ 64 := by rw [← Nat.pow_succ']; exact p63
  -- the loads and the two bound checks
  obtain ⟨u1, p1, c1, r1⟩ := fload A c.ctx (k := 168) (by decide) i3844 rfl (by decide) (by decide) h.pc (by omega)
  obtain ⟨u2, p2, c2, r2⟩ := fload A c1 (k := 176) (by decide) i3848 rfl (by decide) (by decide) r1.pc (by omega)
  obtain ⟨u3, p3, c3, r3⟩ := fload A c2 (k := 184) (by decide) i3852 rfl (by decide) (by decide) r2.pc (by omega)
  have v11 : u3.readReg64 (.gpr 11#5) = BitVec.ofNat 64 step := by
    rw [r3.other 11#5 (by decide), r2.other 11#5 (by decide), r1.val, h.ws]
  have v9 : u3.readReg64 (.gpr 9#5) = BitVec.ofNat 64 T := by
    rw [r3.other 9#5 (by decide), r2.val, r1.mem, h.wT]
  have v10 : u3.readReg64 (.gpr 10#5) = BitVec.ofNat 64 TD := by
    rw [r3.val, r2.mem, r1.mem, h.wD]
  have cr3 : Cr e m a P lv w i s (used0 + step) (acc0 ++ accT) u3 :=
    Cr.regOut he A (Cr.regOut he A (Cr.regOut he A c c1 r1 (by decide)) c2 r2 (by decide)) c3 r3 (by decide)
  obtain ⟨u4, s4, c4, f4⟩ := hstep_cmp (ret := ret e) c3 r3.pc (by decide) i3856
  obtain ⟨u5, s5, c5, j5⟩ := hstep_bcond_next (ret := ret e) c4 f4.pc (by decide) i3860 (by
    rw [f4.pstate, ConditionHolds, flags_c, v11, v9, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    simp; omega)
  obtain ⟨u6, s6, c6, f6⟩ := hstep_cmp (ret := ret e) c5 j5.pc (by decide) i3864
  have v11' : u5.readReg64 (.gpr 11#5) = BitVec.ofNat 64 step := by rw [j5.regs, f4.regs, v11]
  have v10' : u5.readReg64 (.gpr 10#5) = BitVec.ofNat 64 TD := by rw [j5.regs, f4.regs, v10]
  obtain ⟨u7, s7, c7, j7⟩ := hstep_bcond_next (ret := ret e) c6 f6.pc (by decide) i3868 (by
    rw [f6.pstate, ConditionHolds, flags_c, v11', v10', toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    simp; omega)
  have cr7 : Cr e m a P lv w i s (used0 + step) (acc0 ++ accT) u7 :=
    Cr.jump he A (Cr.flag he A (Cr.jump he A (Cr.flag he A cr3 c4 f4) c5 j5) c6 f6) c7 j7
  have rg7 : ∀ j, u7.readReg64 (.gpr j) = u3.readReg64 (.gpr j) := fun j => by
    rw [j7.regs, f6.regs, j5.regs, f4.regs]
  have p7 : Piece e m a 7 t u7 := (((((p1.trans p2).trans p3).trans (Piece.one s4 (ok_pev A))).trans
    (Piece.one s5 (ok_pev A))).trans (Piece.one s6 (ok_pev A))).trans (Piece.one s7 (ok_pev A))
  -- step := step + 1
  obtain ⟨u8, s8, c8, r8⟩ := hstep_addi (ret := ret e) c7 j7.pc (by decide) i3872 (by decide) (by decide)
  have v11s : u8.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (step + 1) := by
    rw [r8.val, rg7, v11, show ((0x001#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 1 from rfl, ofNat_add64]
  have cr8 := Cr.regOut he A cr7 c8 r8 (by decide)
  obtain ⟨u9, p9, cr9, pc9, m9, g9⟩ := fstore he A big cr8 (k := 168) (by decide) i3876 rfl r8.pc (by omega)
    (by omega) (by omega)
  rw [v11s] at m9
  -- the bit and the new q
  obtain ⟨u10, s10, c10, r10⟩ := hstep_subr (ret := ret e) cr9.ctx pc9 (by decide) i3880 (by decide) (by decide)
  have v12a : u10.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (T - (step + 1)) := by
    rw [r10.val, g9, g9, r8.other 9#5 (by decide), v11s, rg7, v9, ofNat_sub64 (by omega) (by omega)]
  obtain ⟨u11, s11, c11, r11⟩ := hstep_lsrv (ret := ret e) c10 r10.pc (by decide) i3884 (by decide) (by decide)
  obtain ⟨u12, s12, c12, r12⟩ := hstep_andi (ret := ret e) c11 r11.pc (by decide) i3888 (by decide) (by decide)
  have v12 : u12.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (Ssz.Reference.idxBit (index m a) (T - (step + 1))) := by
    rw [r12.val, r11.val, v12a, r10.other 24#5 (by decide), g9, r8.other 24#5 (by decide), rg7, cr3.x24,
      and1_bit _ _ (by omega), gW_val he A, toNat_ofNat_lt (index_lt m a)]
    rfl
  have cr12 : Cr e m a P lv w i s (used0 + step) (acc0 ++ accT) u12 :=
    Cr.regOut he A (Cr.regOut he A (Cr.regOut he A cr9 c10 r10 (by decide)) c11 r11 (by decide)) c12 r12 (by decide)
  obtain ⟨u13, p13, c13, r13⟩ := fload A c12 (k := 160) (by decide) i3892 rfl (by decide) (by decide) r12.pc (by omega)
  have v13a : u13.readReg64 (.gpr 13#5) = BitVec.ofNat 64 q := by
    rw [r13.val, r12.mem, r11.mem, r10.mem, m9, read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)),
      r8.mem, j7.mem, f6.mem, j5.mem, f4.mem, r3.mem, r2.mem, r1.mem, h.wq]
  obtain ⟨u14, s14, c14, r14⟩ := hstep_orr1 (ret := ret e) c13 r13.pc (by decide) i3896 (by decide) (by decide)
  have v13 : u14.readReg64 (.gpr 13#5) = BitVec.ofNat 64 (qNext m a T step q) := by
    rw [r14.val, r13.other 12#5 (by decide), v12, v13a, orr_q _ _ hb (by have := h.qlt; omega)]
  have cr14 : Cr e m a P lv w i s (used0 + step) (acc0 ++ accT) u14 :=
    Cr.regOut he A (Cr.regOut he A cr12 c13 r13 (by decide)) c14 r14 (by decide)
  obtain ⟨u15, p15, cr15, pc15, m15, g15⟩ := fstore he A big cr14 (k := 160) (by decide) i3900 rfl r14.pc (by omega)
    (by omega) (by omega)
  rw [v13] at m15
  have p15' : Piece e m a 15 t u15 := ((((((((p7.trans (Piece.one s8 (ok_pev A))).trans p9).trans
    (Piece.one s10 (ok_pev A))).trans (Piece.one s11 (ok_pev A))).trans (Piece.one s12 (ok_pev A))).trans p13).trans
    (Piece.one s14 (ok_pev A))).trans p15)
  -- the frame words at `u15`
  have w15 : ∀ k, (k = 176 ∨ k = 184 ∨ k = 192) → u15.mem.read64 (S0 e.state + BitVec.ofNat 64 k) =
      t.mem.read64 (S0 e.state + BitVec.ofNat 64 k) := by
    intro k hk
    rw [m15, read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)), r14.mem, r13.mem, r12.mem,
      r11.mem, r10.mem, m9, read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)),
      r8.mem, j7.mem, f6.mem, j5.mem, f4.mem, r3.mem, r2.mem, r1.mem]
  have wq15 : u15.mem.read64 (S0 e.state + BitVec.ofNat 64 160) = BitVec.ofNat 64 (qNext m a T step q) := by
    rw [m15, read64_write64_same]
  have ws15 : u15.mem.read64 (S0 e.state + BitVec.ofNat 64 168) = BitVec.ofNat 64 (step + 1) := by
    rw [m15, read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)), r14.mem, r13.mem, r12.mem,
      r11.mem, r10.mem, m9, read64_write64_same]
  have rg15 : ∀ j : BitVec 5, (j = 10#5 ∨ j = 11#5 ∨ j = 13#5 ∨ 19 ≤ j.toNat) →
      u15.readReg64 (.gpr j) = u14.readReg64 (.gpr j) := fun j _ => g15 j
  -- used := used + 1
  obtain ⟨u16, s16, c16, r16⟩ := hstep_addi (ret := ret e) cr15.ctx pc15 (by decide) i3904 (by decide) (by decide)
  have v27 : u16.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (used0 + step + 1) := by
    rw [r16.val, cr15.x27, show ((0x001#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 1 from rfl, ofNat_add64]
  have pass15 := cr15.pass
  obtain ⟨u17, p17, c17, r17⟩ := fload A c16 (k := 152) (by decide) i3908 rfl (by decide) (by decide) r16.pc (by omega)
  have v14 : u17.readReg64 (.gpr 14#5) = BitVec.ofNat 64 P := by rw [r17.val, r16.mem, pass15]
  have hst : step + 1 ≤ T := by omega
  -- the new label 36 state from a `Cr` at `g`
  have fin : ∀ g : State, ∀ x : ByteArray,
      Cr e m a P lv w i s (used0 + step + 1) (acc0 ++ accT ++ [x]) g → g.pc = e.base + BitVec.ofNat 64 3844 →
      (∀ k, (k = 176 ∨ k = 184 ∨ k = 192) → g.mem.read64 (S0 e.state + BitVec.ofNat 64 k) =
        t.mem.read64 (S0 e.state + BitVec.ofNat 64 k)) →
      g.mem.read64 (S0 e.state + BitVec.ofNat 64 160) = BitVec.ofNat 64 (qNext m a T step q) →
      g.mem.read64 (S0 e.state + BitVec.ofNat 64 168) = BitVec.ofNat 64 (step + 1) →
      x = sibF m a i s (base + ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1))))
        (TD - (step + 1)) →
      At36 e m a P lv w i s used0 acc0 TD base T (step + 1) (qNext m a T step q)
        (accT ++ [sibF m a i s (base + ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1))))
          (TD - (step + 1))]) g := by
    intro g x cg pg wg' wq' ws' hx
    subst hx
    refine ⟨by rw [← Nat.add_assoc, ← List.append_assoc]; exact cg, pg, by rw [wg' 176 (Or.inl rfl)]; exact h.wT,
      by rw [wg' 184 (Or.inr (Or.inl rfl))]; exact h.wD, by rw [wg' 192 (Or.inr (Or.inr rfl))]; exact h.wF, h.hb, wq', ws',
      h.hT, hst, by omega, qq, ?_⟩
    rw [← h.loop]
    conv => rhs; rw [Ssz.Reference.treeLoop]
    rw [if_pos hs]
  rcases c.p01 with rfl | rfl
  · -- pass 0: back to label 36
    obtain ⟨u18, s18, c18, j18⟩ := hstep_cbz_taken (ret := ret e) (d := 3844) c17 r17.pc (by decide) i3912 (by decide)
      (by rw [v14])
    have m18 : u18.mem = u15.mem := by rw [j18.mem, r17.mem, r16.mem]
    have rg18 : ∀ j : BitVec 5, j ≠ 14#5 → j ≠ 27#5 → u18.readReg64 (.gpr j) = u15.readReg64 (.gpr j) := by
      intro j h14 h27
      rw [j18.regs, r17.other j h14, r16.other j h27]
    have st := cr15.st
    have hm : (fun p => u18.mem.read8 p) = (fun p => u15.mem.read8 p) := by rw [m18]
    rw [← hm] at st
    have cr18 : Cr e m a 0 lv w i s (used0 + step + 1) (acc0 ++ accT ++ [sibF m a i s
        (base + ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1)))) (TD - (step + 1))]) u18 :=
      Cr.build he cr15 c18 (fun j h1 h2 _ => rg18 j (fun q => by subst q; simp at h1) (fun q => by subst q; simp at h2))
        (by rw [rg18 20#5 (by decide) (by decide), cr15.x20])
        (by rw [j18.regs, r17.other 27#5 (by decide), v27])
        (by rw [rg18 28#5 (by decide) (by decide), cr15.x28]) (fun p _ => by rw [m18]) st
        (by have := cr15.usedLe; omega) (fun q => absurd q (by decide)) (fun q => absurd q (by decide))
    refine ⟨u18, ((p15'.trans (Piece.one s16 (ok_pev A))).trans (p17.trans (Piece.one s18 (ok_pev A)))).mono
      (by omega), fin u18 _ cr18 j18.pc (fun k hk => by rw [m18]; exact w15 k hk) (by rw [m18]; exact wq15)
      (by rw [m18]; exact ws15) rfl⟩
  · -- pass 1: the node of the turn
    obtain ⟨u18, s18, c18, j18⟩ := hstep_cbz_next (ret := ret e) c17 r17.pc (by decide) i3912 (by rw [v14]; decide)
    have rg18 : ∀ j : BitVec 5, j ≠ 14#5 → j ≠ 27#5 → u18.readReg64 (.gpr j) = u15.readReg64 (.gpr j) := by
      intro j h14 h27
      rw [j18.regs, r17.other j h14, r16.other j h27]
    obtain ⟨u19, s19, c19, r19⟩ := hstep_eori (ret := ret e) c18 j18.pc (by decide) i3916 (by decide) (by decide)
    obtain ⟨u20, s20, c20, r20⟩ := hstep_subr (ret := ret e) c19 r19.pc (by decide) i3920 (by decide) (by decide)
    obtain ⟨u21, s21, c21, r21⟩ := hstep_lslv (ret := ret e) c20 r20.pc (by decide) i3924 (by decide) (by decide)
    have v16 : u20.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (TD - (step + 1)) := by
      rw [r20.val, r19.other 10#5 (by decide), rg18 10#5 (by decide) (by decide), rg15 10#5 (by decide), r14.other 10#5
        (by decide), r13.other 10#5 (by decide), r12.other 10#5 (by decide), r11.other 10#5 (by decide),
        r10.other 10#5 (by decide), g9, r8.other 10#5 (by decide), rg7, v10,
        r19.other 11#5 (by decide), rg18 11#5 (by decide) (by decide), rg15 11#5 (by decide), r14.other 11#5 (by decide),
        r13.other 11#5 (by decide), r12.other 11#5 (by decide), r11.other 11#5 (by decide), r10.other 11#5 (by decide),
        g9, v11s, ofNat_sub64 (by omega) (by omega)]
    have lo_lt := Ssz.Proofs.Reference.MerkleWalkBounds.sib_lo_lt q step TD _ h.qlt hb (by omega)
    have p2D : 2 ^ TD ≤ 2 ^ 64 := Nat.pow_le_pow_right (by decide) dD
    have v15 : u21.readReg64 (.gpr 15#5) = BitVec.ofNat 64
        ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1))) := by
      rw [r21.val, v16, r20.other 15#5 (by decide), r19.val, rg18 13#5 (by decide) (by decide), rg15 13#5 (by decide),
        v13]
      exact xor_shl _ _ (by omega) (by omega) (lt_of_lt_of_le lo_lt p2D)
    have m21 : u21.mem = u15.mem := by rw [r21.mem, r20.mem, r19.mem, j18.mem, r17.mem, r16.mem]
    have hsib := h.hb.sib (refL_depth m a i s) qq (by omega)
    obtain ⟨u21a, p21a, c21a, r21a⟩ := fload A c21 (k := 192) (by decide) i3928 rfl (by decide) (by decide) r21.pc
      (by omega)
    have ne : ∀ k : BitVec 5, k.toNat < 19 → ∀ j : BitVec 5, 19 ≤ j.toNat → j ≠ k := fun k hk j h1 q => by
      subst q; omega
    have rgA : ∀ j : BitVec 5, 19 ≤ j.toNat → j ≠ 27#5 → u21a.readReg64 (.gpr j) = u15.readReg64 (.gpr j) := by
      intro j h1 h27
      rw [r21a.other j (ne _ (by decide) j h1), r21.other j (ne _ (by decide) j h1),
        r20.other j (ne _ (by decide) j h1), r19.other j (ne _ (by decide) j h1), rg18 j (ne _ (by decide) j h1) h27]
    have v27' : u21a.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (used0 + step + 1) := by
      rw [r21a.other 27#5 (by decide), r21.other 27#5 (by decide), r20.other 27#5 (by decide),
        r19.other 27#5 (by decide), j18.regs, r17.other 27#5 (by decide), v27]
    -- the node address
    obtain ⟨u22, s22, c22, r22⟩ := hstep_subr (ret := ret e) c21a r21a.pc (by decide) i3932 (by decide) (by decide)
    have v12a : u22.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (dN m a - (used0 + step + 1)) := by
      rw [r22.val, v27', rgA 26#5 (by decide) (by decide), cr15.x26, dW_val he A h0, ofNat_sub64 (by omega) (by omega)]
    obtain ⟨u23, s23, c23, r23⟩ := hstep_addl (ret := ret e) c22 r22.pc (by decide) i3936 (by decide) (by decide)
      (by decide)
    have v12b : u23.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (a.branch + 32 * (dN m a - (used0 + step + 1))) := by
      rw [r23.val, v12a, r22.other 22#5 (by decide), rgA 22#5 (by decide) (by decide), cr15.x22, reg4 A,
        shl5 (by omega), ofNat_add64]
    obtain ⟨u24, s24, c24, r24⟩ := hstep_addi (ret := ret e) c23 r23.pc (by decide) i3940 (by decide) (by decide)
    have v4 : u24.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (brNode m a (used0 + step)) := by
      rw [r24.val, v12b, show ((0x018#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 24 from rfl, ofNat_add64,
        show a.branch + 32 * (dN m a - (used0 + step + 1)) + 24 = brNode m a (used0 + step) by unfold brNode; omega]
    -- the first leaf of the sibling: base + sibling, with the carry
    obtain ⟨u25, s25, c25, r25⟩ := hstep_adds (ret := ret e) c24 r24.pc (by decide) i3944 (by decide) (by decide)
    have x15a : u24.readReg64 (.gpr 15#5) = BitVec.ofNat 64 ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1))) := by
      rw [r24.other 15#5 (by decide), r23.other 15#5 (by decide), r22.other 15#5 (by decide), r21a.other 15#5 (by decide),
        v15]
    have x17a : u24.readReg64 (.gpr 17#5) = BitVec.ofNat 64 base := by
      rw [r24.other 17#5 (by decide), r23.other 17#5 (by decide), r22.other 17#5 (by decide), r21a.val, m21,
        w15 192 (by simp), h.wF]
    have hbl : base < 2 ^ 64 := h.hb.base_lt
    have mem21 : u25.mem = u15.mem := by rw [r25.mem, r24.mem, r23.mem, r22.mem, r21a.mem, m21]
    have clt : (refL m a i s).count < 2 ^ 64 := by
      rw [← (lv_fields cr15.st).2.1]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
    have rg25 : ∀ j : BitVec 5, 19 ≤ j.toNat → j ≠ 27#5 → u25.readReg64 (.gpr j) = u15.readReg64 (.gpr j) := by
      intro j h1 h27
      rw [r25.other j (ne _ (by decide) j h1), r24.other j (ne _ (by decide) j h1),
        r23.other j (ne _ (by decide) j h1), r22.other j (ne _ (by decide) j h1), rgA j h1 h27]
    have v27'' : u25.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (used0 + step + 1) := by
      rw [r25.other 27#5 (by decide), r24.other 27#5 (by decide), r23.other 27#5 (by decide),
        r22.other 27#5 (by decide), v27']
    have v4' : u25.readReg64 (.gpr 4#5) = BitVec.ofNat 64 (brNode m a (used0 + step)) := by
      rw [r25.other 4#5 (by decide), v4]
    have v16' : u25.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (TD - (step + 1)) := by
      rw [r25.other 16#5 (by decide), r24.other 16#5 (by decide), r23.other 16#5 (by decide),
        r22.other 16#5 (by decide), r21a.other 16#5 (by decide), r21.other 16#5 (by decide), v16]
    have hlo : (qNext m a T step q ^^^ 1) <<< (TD - (step + 1)) < 2 ^ 64 := lt_of_lt_of_le lo_lt p2D
    have hcar : (addFlags (u24.readReg64 (.gpr 15#5)) (u24.readReg64 (.gpr 17#5))).c =
        decide (2 ^ 64 ≤ ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1))) + base) := by
      rw [x15a, x17a, addFlags_c, Ssz.ARM64.Bridge.toNat_ofNat_lt hlo, Ssz.ARM64.Bridge.toNat_ofNat_lt hbl]
    have hsum : u25.readReg64 (.gpr 15#5) = BitVec.ofNat 64
        (base + ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1)))) := by
      rw [r25.val, x15a, x17a, ofNat_add64, Nat.add_comm base]
    have hdl : TD - (step + 1) ≤ 64 := by have := hsib.1; omega
    by_cases hc : base + ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1))) < 2 ^ 64
    · -- no carry: the range and the call
      obtain ⟨u26, s26, c26, j26⟩ := hstep_bcond_next (ret := ret e) c25 r25.pc (by decide) i3948 (by
        rw [r25.pstate, ConditionHolds, hcar]; simp; omega)
      obtain ⟨u27, p27, c27, pc27, m27, g27⟩ := fstoreC A c26 (k := 128) (by decide) i3952 rfl j26.pc (by omega)
        (by omega)
      obtain ⟨u28, p28, c28, pc28, m28, g28⟩ := fstoreC A c27 (k := 136) (by decide) i3956 rfl pc27 (by omega)
        (by omega)
      rw [j26.regs, hsum] at m27
      rw [g27, j26.regs, v16'] at m28
      have rg28 : ∀ j : BitVec 5, 19 ≤ j.toNat → j ≠ 27#5 → u28.readReg64 (.gpr j) = u15.readReg64 (.gpr j) := by
        intro j h1 h27
        rw [g28, g27, j26.regs, rg25 j h1 h27]
      have v27''' : u28.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (used0 + step + 1) := by
        rw [g28, g27, j26.regs, v27'']
      obtain ⟨u29, s29, c29, r29⟩ := hstep_mov (ret := ret e) c28 pc28 (by decide) i3960 (by decide) (by decide)
      obtain ⟨u30, s30, c30, r30⟩ := hstep_mov (ret := ret e) c29 r29.pc (by decide) i3964 (by decide) (by decide)
      obtain ⟨u31, s31, c31, r31⟩ := hstep_addi (ret := ret e) c30 r30.pc (by decide) i3968 (by decide) (by decide)
      obtain ⟨u32, s32, c32, r32⟩ := hstep_mov (ret := ret e) c31 r31.pc (by decide) i3972 (by decide) (by decide)
      have rg32 : ∀ j : BitVec 5, 19 ≤ j.toNat → u32.readReg64 (.gpr j) = u28.readReg64 (.gpr j) := fun j h1 => by
        rw [r32.other j (ne _ (by decide) j h1), r31.other j (ne _ (by decide) j h1),
          r30.other j (ne _ (by decide) j h1), r29.other j (ne _ (by decide) j h1)]
      have mem32 : u32.mem = u28.mem := by rw [r32.mem, r31.mem, r30.mem, r29.mem]
      have hsp30 : u30.sp = S0 e.state := c30.sp
      have hlo' : (qNext m a T step q ^^^ 1) <<< (TD - (step + 1)) < 2 ^ 64 :=
        lt_of_lt_of_le lo_lt p2D
      have at30 : AtS e m a lv w i s (used0 + step) (acc0 ++ accT)
          (base + ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1)))) (TD - (step + 1))
          u15 u32 := {
        cr := cr15
        ctx := c32
        rg := fun j h1 _ h27 => by rw [rg32 j h1, rg28 j h1 h27]
        x27 := by rw [rg32 27#5 (by decide), v27''']
        x0 := by
          rw [r32.other 0#5 (by decide), r31.other 0#5 (by decide), r30.other 0#5 (by decide), r29.val,
            rg28 19#5 (by decide) (by decide), cr15.x19]
        x1 := by
          rw [r32.other 1#5 (by decide), r31.other 1#5 (by decide), r30.val, r29.other 20#5 (by decide),
            rg28 20#5 (by decide) (by decide), cr15.x20]
        x2 := by
          rw [r32.other 2#5 (by decide), r31.val, show ((0x080#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 128 from rfl]
          show u30.sp + _ = _
          rw [hsp30]
        x3 := by
          rw [r32.val, r31.other 28#5 (by decide), r30.other 28#5 (by decide), r29.other 28#5 (by decide), rg28 28#5 (by decide) (by decide), cr15.x28]
        x4 := by
          rw [r32.other 4#5 (by decide), r31.other 4#5 (by decide), r30.other 4#5 (by decide),
            r29.other 4#5 (by decide), g28, g27, j26.regs, v4']
        mem := fun p hp => by
          rw [mem32, m28, read8_write64_out _ _ _ _ (prot_fs he A big cr15 (k := 136) (by omega) (by omega) hp), m27,
            read8_write64_out _ _ _ _ (prot_fs he A big cr15 (k := 128) (by omega) (by omega) hp), j26.mem, mem21]
        loW := by
          rw [mem32, m28, read64_write64_sep _ _ _ _ (fsep A (by omega) (by omega) (by omega)), m27,
            read64_write64_same]
        dpW := by rw [mem32, m28, read64_write64_same]
        lof := hc
        dpLe := hsib.1
        rs := hsib.2 hc
        ult := by omega }
      have p32 : Piece e m a 33 t u32 := p15'
        |>.trans (Piece.one s16 (ok_pev A))
        |>.trans p17
        |>.trans (Piece.one s18 (ok_pev A))
        |>.trans (Piece.one s19 (ok_pev A))
        |>.trans (Piece.one s20 (ok_pev A))
        |>.trans (Piece.one s21 (ok_pev A))
        |>.trans p21a
        |>.trans (Piece.one s22 (ok_pev A))
        |>.trans (Piece.one s23 (ok_pev A))
        |>.trans (Piece.one s24 (ok_pev A))
        |>.trans (Piece.one s25 (ok_pev A))
        |>.trans (Piece.one s26 (ok_pev A))
        |>.trans p27
        |>.trans p28
        |>.trans (Piece.one s29 (ok_pev A))
        |>.trans (Piece.one s30 (ok_pev A))
        |>.trans (Piece.one s31 (ok_pev A))
        |>.trans (Piece.one s32 (ok_pev A))
      obtain ⟨g, pg, cg, gpc, gfr⟩ := call_sub he A big b8 (j := 3976) (by decide) i3976 (by decide) at30 r32.pc
      obtain ⟨g2, sg2, cg2, jg2⟩ := hstep_b (ret := ret e) (d := 3844) cg.ctx gpc (by decide) i3980 (by decide)
      have fw : ∀ k, k + 8 ≤ 208 → (k + 8 ≤ 128 ∨ 144 ≤ k) →
          g2.mem.read64 (S0 e.state + BitVec.ofNat 64 k) = u15.mem.read64 (S0 e.state + BitVec.ofNat 64 k) := by
        intro k hk hk2
        rw [jg2.mem, gfr k hk, mem32, m28, read64_write64_sep _ _ _ _ (fsep A (by omega) hk (by omega)), m27,
          read64_write64_sep _ _ _ _ (fsep A (by omega) hk (by omega)), j26.mem, mem21]
      refine ⟨g2, ((p32.trans pg).trans (Piece.one sg2 (ok_pev A))).mono (by omega),
        fin g2 _ (Cr.jump he A cg cg2 jg2) jg2.pc (fun k hk => by
          rw [fw k (by omega) (by omega)]; exact w15 k hk) (by rw [fw 160 (by omega) (by omega)]; exact wq15)
          (by rw [fw 168 (by omega) (by omega)]; exact ws15) rfl⟩
    · -- carry: the sibling starts past 2^64: the zero tree
      obtain ⟨u26, s26, c26, j26⟩ := hstep_bcond_taken (ret := ret e) (d := 3984) c25 r25.pc (by decide) i3948
        (by decide) (by rw [r25.pstate, ConditionHolds, hcar]; simp; omega)
      have atz : AtZ e m a lv w i s (used0 + step) (acc0 ++ accT) (TD - (step + 1)) u15 u26 := {
        cr := cr15
        ctx := c26
        pc := j26.pc
        rg := fun j h1 _ h27 => by rw [j26.regs, rg25 j h1 h27]
        x27 := by rw [j26.regs, v27'']
        x4 := by rw [j26.regs, v4']
        x16 := by rw [j26.regs, v16']
        mem := fun p hp => by rw [j26.mem, mem21]
        dle := hdl
        ult := by omega }
      obtain ⟨g, pg, cg, gpc, gfr⟩ := call_zero he A big atz
      obtain ⟨g2, sg2, cg2, jg2⟩ := hstep_b (ret := ret e) (d := 3844) cg.ctx gpc (by decide) i4008 (by decide)
      have fw : ∀ k, k + 8 ≤ 208 →
          g2.mem.read64 (S0 e.state + BitVec.ofNat 64 k) = u15.mem.read64 (S0 e.state + BitVec.ofNat 64 k) := by
        intro k hk
        rw [jg2.mem, gfr k hk, j26.mem, mem21]
      have hz : sibF m a i s (base + ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1)))) (TD - (step + 1)) =
          EthLib.Serialization.Ssz.zeroSubtree (TD - (step + 1)) := sibF_zero m a i s _ (by omega)
      have p26 : Piece e m a 27 t u26 := p15'
        |>.trans (Piece.one s16 (ok_pev A))
        |>.trans p17
        |>.trans (Piece.one s18 (ok_pev A))
        |>.trans (Piece.one s19 (ok_pev A))
        |>.trans (Piece.one s20 (ok_pev A))
        |>.trans (Piece.one s21 (ok_pev A))
        |>.trans p21a
        |>.trans (Piece.one s22 (ok_pev A))
        |>.trans (Piece.one s23 (ok_pev A))
        |>.trans (Piece.one s24 (ok_pev A))
        |>.trans (Piece.one s25 (ok_pev A))
        |>.trans (Piece.one s26 (ok_pev A))
      refine ⟨g2, ((p26.trans pg).trans (Piece.one sg2 (ok_pev A))).mono (by omega),
        fin g2 (EthLib.Serialization.Ssz.zeroSubtree (TD - (step + 1))) (Cr.jump he A cg cg2 jg2) jg2.pc
          (fun k hk => by rw [fw k (by omega)]; exact w15 k hk) (by rw [fw 160 (by omega)]; exact wq15)
          (by rw [fw 168 (by omega)]; exact ws15) hz.symm⟩

end

end Ssz.ARM64.ssz_build_proof
