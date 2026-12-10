import SszProofs.ARM64.ssz_build_proof.PubTree35
import SszProofs.ARM64.ssz_build_proof.Tree2

/-!
`ssz_build_proof` public trace: label 48 (`call_zero_x`, a copy of `call_zero` with the exact events).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags flags_c)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The events of label 48 up to the branch. -/
def zeroTr (base : BitVec 64) (s : State) (sc d : Nat) (dst : Nat) : List Event :=
  [aev base 3984 (S0 s) false (BitVec.ofNat 64 (sc + 96) + BitVec.ofNat 64 40), pev base 3988 (S0 s)] ++
    copyTr base 3992 (S0 s) (BitVec.ofNat 64 (base.toNat + 9648 + 32 * d)) (BitVec.ofNat 64 dst)

section
variable {e : Env} {m : Bytes} {a : Args}

/-- Label 48 to the branch back to label 36: the zero tree of depth `d` is copied into the node. -/
theorem call_zero_x (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {d : Nat} {t0 u : State}
    (h : AtZ e m a lv w i s used acc d t0 u) :
    ∃ g, Seg e.base e.sha (ret e) u g (zeroTr e.base e.state a.scratch d (brNode m a used)) ∧ Cr e m a 1 lv w i s (used + 1) (acc ++ [EthLib.Serialization.Ssz.zeroSubtree d]) g ∧
      g.pc = e.base + BitVec.ofNat 64 4008 ∧
      (∀ k, k + 8 ≤ 208 → g.mem.read64 (S0 e.state + BitVec.ofNat 64 k) = u.mem.read64 (S0 e.state + BitVec.ofNat 64 k)) ∧
      LvSame lv u g := by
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
  have tt := s1.trans (s2.trans s3)
  rw [x19] at tt
  refine ⟨u3, tt, Cr.build he c0 c3
    (fun j h1 h2 _ => by
      rw [rg3 j h1]
      exact h.rg j h1 (by omega) (fun q => by subst q; simp at h2))
    (by rw [rg3 20#5 (by decide), h.rg 20#5 (by decide) (by decide) (by decide), c0.x20])
    (by rw [rg3 27#5 (by decide), h.x27])
    (by rw [rg3 28#5 (by decide), h.rg 28#5 (by decide) (by decide) (by decide), c0.x28]) hsP stG (by omega)
    (fun _ => by simp only [List.length_append, List.length_cons, List.length_nil]; rw [c0.len rfl])
    (fun _ => written_snoc he rfl hbig (c0.len rfl) c0.usedLe (c0.nodes rfl) hsP _ hroot), pc3, ?_, ?_⟩
  · intro k hk
    refine read64_congr fun j hj => ?_
    rw [outN _ (fun hw => ?_)]
    have hst : stack e (S0 e.state + BitVec.ofNat 64 k + BitVec.ofNat 64 j) :=
      frame_within A hk (within_offset _ j 8 hj (by omega))
    exact notStack A (Or.inr (by left; unfold Ssz.Layout.Within at hw ⊢; omega)) hst


  · obtain ⟨_, _, _, _, hBS, _⟩ := id he
    unfold Ssz.Layout.Apart at hBS
    intro k hk
    have hp := within_addr lv 80 k hk (by omega)
    rw [outN _ (fun hw => by unfold Ssz.Layout.Within at hp hw; omega)]

end

end Ssz.ARM64.ssz_build_proof
