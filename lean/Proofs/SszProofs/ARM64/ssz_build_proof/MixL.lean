import SszProofs.ARM64.ssz_build_proof.Mix
import SszProofs.ARM64.MerkleRecBytes

/-!
`ssz_build_proof`: the left mixin turn (3680 to 3732). In pass 0 the turn is counted; in
pass 1 the node of the turn is the length word (u64 `length`, 24 zero bytes), written as
one doubleword and three zero doublewords (`mix_left`). Both go on to label 35 (3808).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem mxne {k : BitVec 5} (h9 : k ≠ 9#5) (h10 : k ≠ 10#5) (h12 : k ≠ 12#5) (hk : k.toNat < 19) :
    ∀ j : BitVec 5, (j = 9#5 ∨ j = 10#5 ∨ j = 12#5 ∨ 19 ≤ j.toNat) → j ≠ k := by
  intro j hj q
  subst q
  rcases hj with q | q | q | q
  · exact h9 q
  · exact h10 q
  · exact h12 q
  · omega

theorem rootAt_mixin (M : Arm64.Memory) (x : BitVec 64) (len : Nat) (hlen : len < 2 ^ 64) :
    Ssz.Layout.rootAt (fun p => ((((M.write64 x (BitVec.ofNat 64 len)).write64 (x + 8#64) 0#64).write64 (x + 16#64) 0#64).write64
      (x + 24#64) 0#64).read8 p) x.toNat = Ssz.Reference.mixinBytes len := by
  unfold Ssz.Layout.rootAt Ssz.Layout.bytesAt Ssz.Reference.mixinBytes
  congr 2
  apply List.map_congr_left
  intro t ht
  simp only [List.mem_range] at ht
  unfold Ssz.Layout.byteAt
  have e : Ssz.Layout.addr (x.toNat + t) = x + BitVec.ofNat 64 t := by
    unfold Ssz.Layout.addr; rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [e]
  exact Ssz.ARM64.MerkleRec.mixin_byte M x len t hlen ht

theorem xzr0 (t : State) : t.readReg64 .xzr = 0#64 := rfl

section
variable {e : Env} {m : Bytes} {a : Args}

/-- A branch node doubleword `brNode used + k` of pass 1 is writable. -/
theorem br_w (he : entry m a) {used : Nat} (hb : 24 + 32 * dN m a ≤ branchSize m a.branch) (ud : used < dN m a)
    {k : Nat} (hk : k + 8 ≤ 32) : ∀ j, j < 8 → writable m a (BitVec.ofNat 64 (brNode m a used + k + j)) := by
  have bf := br_fit he
  have hn : brNode m a used = a.branch + 24 + 32 * (dN m a - 1 - used) := rfl
  have e2 : 32 * (dN m a - 1 - used) + 32 ≤ 32 * dN m a := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  intro j hj
  left; unfold Ssz.Layout.Within; rw [toNat_ofNat_lt (by omega)]; omega

/-- The left mixin turn. -/
theorem mix_left (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {t0 u : State}
    (h : Mx e m a P lv w i s used acc t0 u) (hm1 : P = 1 → (refL m a i s).mixin = 1)
    (pc : u.pc = e.base + BitVec.ofNat 64 3680) :
    ∃ g, Piece e m a 9 u g ∧
      Cr e m a P lv w i s (used + 1) (acc ++ [EthLib.Serialization.Ssz.lengthWord (refL m a i s).length]) g ∧
      g.pc = e.base + BitVec.ofNat 64 3808 := by
  have c0 := h.cr
  have hsp : u.sp = S0 e.state := h.ctx.sp
  have hf := (scr_fit he).1
  have bf := br_fit he
  obtain ⟨l1, l2, l3⟩ := st_fit c0.st
  have wg := work_ge he c0.st
  obtain ⟨u1, s1, c1, r1⟩ := hstep_ldr_sp (ret := ret e) h.ctx pc (by decide) i3680 (by decide) (by decide)
    (by rw [hsp]; exact al0 A) (by rw [hsp]; exact (fperm A h.ctx (k := 152) (by omega)).1)
  have v13 : u1.readReg64 (.gpr 13#5) = BitVec.ofNat 64 P := by
    rw [r1.val, hsp, h.mem]; exact c0.pass
  rw [hsp] at s1
  have p1 : Piece e m a 1 u u1 := Piece.one s1 (ok_frame A (c := 152) (by omega))
  have mx1 := h.step c1 (fun j hj => r1.other j (mxne (by decide) (by decide) (by decide) (by decide) j hj)) r1.mem
  rcases c0.p01 with rfl | rfl
  · obtain ⟨u2, s2, c2, j2⟩ := hstep_cbz_taken (ret := ret e) (d := 3808) c1 r1.pc (by decide) i3684 (by decide)
      (by rw [v13])
    exact ⟨u2, (p1.trans (Piece.one s2 (ok_pev A))).mono (by omega),
      (mx1.step c2 (fun j _ => j2.regs j) j2.mem).cr0 he _, j2.pc⟩
  obtain ⟨_, _, hb⟩ := c0.head rfl
  have ud := h.ult
  obtain ⟨u2, s2, c2, j2⟩ := hstep_cbz_next (ret := ret e) c1 r1.pc (by decide) i3684 (by rw [v13]; decide)
  have mx2 := mx1.step c2 (fun j _ => j2.regs j) j2.mem
  obtain ⟨u2a, s2a, c2a, f2a⟩ := hstep_cmpi (ret := ret e) c2 j2.pc (by decide) i3688
  have mx2a := mx2.step c2a (fun j _ => f2a.regs j) f2a.mem
  have ml : (refL m a i s).mixin < 2 ^ 64 := by
    rw [← (lv_fields c0.st).2.2.2.1]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  obtain ⟨u2b, s2b, c2b, j2b⟩ := hstep_bcond_next (ret := ret e) c2a f2a.pc (by decide) i3692 (by
    rw [f2a.pstate, mx2.x10, show ((0x001#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 1 from rfl,
      ne_iff _ _ ml (by decide), hm1 rfl]; decide)
  have mx2b := mx2a.step c2b (fun j _ => j2b.regs j) j2b.mem
  have x20 : u2b.readReg64 (.gpr 20#5) = BitVec.ofNat 64 lv := by
    rw [mx2b.rg 20#5 (by decide) (by decide) (by decide), c0.x20]
  obtain ⟨u3, s3, c3, r3⟩ := hstep_ldr (ret := ret e) c2b j2b.pc (by decide) i3696 (by decide) (by decide)
    (by rw [x20, show (0x38#64 : BitVec 64) = BitVec.ofNat 64 56 from rfl, ofNat_add64]
        exact (perm8 A c2b (scr_hi he (N := lv + 56) (by omega) (by omega))).1)
  have v14 : u3.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (refL m a i s).length := by
    rw [r3.val, x20, mx2b.mem, show (0x38#64 : BitVec 64) = BitVec.ofNat 64 56 from rfl, lv_read,
      (lv_fields c0.st).2.2.2.2]
  have p3 : Piece e m a 5 u u3 := ((((p1.trans (Piece.one s2 (ok_pev A))).trans (Piece.one s2a (ok_pev A))).trans (Piece.one s2b (ok_pev A)))).trans (Piece.one s3 (by
    rw [x20, show (0x38#64 : BitVec 64) = BitVec.ofNat 64 56 from rfl, ofNat_add64]
    exact ok_rdw A (by omega) fun p hp => by
      right; unfold scratchBytes; unfold Ssz.Layout.Within at hp ⊢; omega))
  have mx3 := mx2b.step c3 (fun j hj => r3.other j (mxne (by decide) (by decide) (by decide) (by decide) j hj)) r3.mem
  have x12 : u3.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (brNode m a used) := mx3.x12
  have hn : brNode m a used = a.branch + 24 + 32 * (dN m a - 1 - used) := rfl
  have e2 : 32 * (dN m a - 1 - used) + 32 ≤ 32 * dN m a := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  have bw := fun {k : Nat} (hk : k + 8 ≤ 32) => br_w he hb ud (used := used) hk
  have addK : ∀ k, BitVec.ofNat 64 (brNode m a used) + BitVec.ofNat 64 k = BitVec.ofNat 64 (brNode m a used + k) :=
    fun k => ofNat_add64 _ _
  have okW : ∀ (k : Nat) (o : Nat), k + 8 ≤ 32 →
      OK e m a (aev e.base o (S0 e.state) true (BitVec.ofNat 64 (brNode m a used + k))) := fun k o hk =>
    ok_wrw A (by omega) fun p hp => by
      left; unfold Ssz.Layout.Within at hp ⊢; omega
  have region : ∀ k, k + 8 ≤ 32 → ∀ p, Within (BitVec.ofNat 64 (brNode m a used + k)) 8 p → Wall e m a p :=
    fun k hk p hp => by
      rw [within_nat_iff (by omega)] at hp
      left; left; unfold Ssz.Layout.Within at hp ⊢; omega
  -- the four stores
  obtain ⟨u4, s4, c4, pc4, m4, g4, _⟩ := hstep_str (ret := ret e) c3 r3.pc (by decide) i3700
    (by rw [x12, show (0x0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, addK]
        exact (perm8 A c3 (bw (k := 0) (by omega))).2)
    (by rw [x12, show (0x0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, addK]; exact region 0 (by omega))
  have x12_4 : u4.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (brNode m a used) := by rw [g4, x12]
  obtain ⟨u5, s5, c5, pc5, m5, g5, _⟩ := hstep_str (ret := ret e) c4 pc4 (by decide) i3704
    (by rw [x12_4, show (0x8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addK]
        exact (perm8 A c4 (bw (k := 8) (by omega))).2)
    (by rw [x12_4, show (0x8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addK]; exact region 8 (by omega))
  have x12_5 : u5.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (brNode m a used) := by rw [g5, x12_4]
  have e24 : BitVec.ofNat 64 (brNode m a used) + 0x10#64 + 8#64 = BitVec.ofNat 64 (brNode m a used + 24) := by
    rw [BitVec.add_assoc, ← addK]; rfl
  obtain ⟨u6, s6, c6, pc6, m6, g6, _⟩ := hstep_stp (ret := ret e) c5 pc5 (by decide) i3708 rfl
    (by rw [x12_5, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addK]
        exact (perm8 A c5 (bw (k := 16) (by omega))).2)
    (by rw [x12_5, e24]; exact (perm8 A c5 (bw (k := 24) (by omega))).2)
    (by
      rw [x12_5]
      rintro p (hp | hp)
      · rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addK] at hp; exact region 16 (by omega) p hp
      · rw [e24] at hp; exact region 24 (by omega) p hp)
  obtain ⟨u7, s7, c7, j7⟩ := hstep_b (ret := ret e) (d := 3808) c6 pc6 (by decide) (by exact i3712) (by decide)
  -- the memory: the length node over the memory of `t0`
  have mfin : u7.mem = nodeMem t0.mem (BitVec.ofNat 64 (brNode m a used)) (BitVec.ofNat 64 (refL m a i s).length) := by
    rw [j7.mem, m6, x12_5, m5, x12_4, m4, x12, v14, r3.mem, mx2b.mem, xzr0, xzr0, BitVec.add_zero, e24,
      show BitVec.ofNat 64 (brNode m a used + 24) = BitVec.ofNat 64 (brNode m a used) + 24#64 from (addK 24).symm]
    rfl
  have hl : (refL m a i s).length < 2 ^ 64 := by
    rw [← (lv_fields c0.st).2.2.2.2]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have hs : ∀ p, Prot0 e m a 1 used p → u7.mem.read8 p = t0.mem.read8 p := by
    intro p hp
    rw [mfin]
    exact nodeMem_out _ (by omega) _ fun q => prot0_sub he A big (c0.head rfl) ud l1 l2 l3 hp (Or.inl q)
  have sb : ∀ x n, a.scratch + 160 ≤ x → x + n ≤ a.scratch + scratchSize m a.scratch →
      SameBytes (fun p => t0.mem.read8 p) (fun p => u7.mem.read8 p) x n := by
    intro x n h1 h2
    obtain ⟨_, _, _, _, hBS, _⟩ := id he
    unfold Ssz.Layout.Apart at hBS
    refine sameBytes_of_agree (fun p hp => ?_) (by omega)
    rw [mfin]
    exact nodeMem_out _ (by omega) _ fun q => by unfold Ssz.Layout.Within at hp q; omega
  have hx : rootAt (fun p => u7.mem.read8 p) (brNode m a used) = EthLib.Serialization.Ssz.lengthWord (refL m a i s).length := by
    have q := rootAt_mixin t0.mem (BitVec.ofNat 64 (brNode m a used)) _ hl
    rw [toNat_ofNat_lt (by omega)] at q
    rw [mfin, ← Ssz.Proofs.Reference.LevelWalk.mixinBytes_eq _ hl, ← q]
    rfl
  have rg7 : ∀ j : BitVec 5, u7.readReg64 (.gpr j) = u3.readReg64 (.gpr j) := fun j => by
    rw [j7.regs, g6, g5, g4]
  refine ⟨u7, ?_, Cr.build he c0 c7 (fun j h1 h2 _ => by rw [rg7, mx3.rg j h1 (by omega) (fun q => by subst q; simp at h2)])
    (by rw [rg7, mx3.rg 20#5 (by decide) (by decide) (by decide), c0.x20]) (by rw [rg7, mx3.x27])
    (by rw [rg7, mx3.rg 28#5 (by decide) (by decide) (by decide), c0.x28]) hs
    (state_same c0.st (sb lv 80 (by omega) (by omega)) (sb w 8 (by omega) (by omega))) (by omega)
    (fun _ => by simp only [List.length_append, List.length_cons, List.length_nil]; rw [c0.len rfl])
    (fun _ => written_snoc he rfl hb (c0.len rfl) c0.usedLe (c0.nodes rfl) hs _ hx), j7.pc⟩
  refine ((((p3.trans (Piece.one s4 ?_)).trans (Piece.one s5 ?_)).trans (Piece.one s6 ?_)).trans
    (Piece.one s7 (ok_pev A))).mono (by omega)
  · rw [x12, show (0x0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, addK]; exact okW 0 _ (by omega)
  · rw [x12_4, show (0x8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addK]; exact okW 8 _ (by omega)
  · rw [x12_5]
    refine ownOk_pair (S0_dist A) fun p hp => Or.inr (Or.inr ⟨fun _ => ?_, fun q => absurd q (by decide)⟩)
    rcases hp with hp | hp
    · rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addK, within_nat_iff (by omega)] at hp
      left; unfold Ssz.Layout.Within at hp ⊢; omega
    · rw [e24, within_nat_iff (by omega)] at hp
      left; unfold Ssz.Layout.Within at hp ⊢; omega

end

end Ssz.ARM64.ssz_build_proof
