import SszProofs.ARM64.ssz_build_proof.PubMix
import SszProofs.ARM64.ssz_build_proof.MixL
import SszProofs.ARM64.ssz_build_proof.MixL2
import SszProofs.ARM64.ssz_build_proof.PubAgreeV
import SszProofs.ARM64.ssz_hash_tree_root.HStepX

/-!
`ssz_build_proof` public trace: the left mixin turn with exact events (`mix_left_x`, a copy of
`mix_left`) and its pair `Pr.mixLeft`.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState afArgs)
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

/-- The own events of the left mixin turn in pass `P`: the pass word and the branch (pass 0
ends there), then the length word and the four stores of the length node. -/
def mlTr (base : BitVec 64) (s : State) (lv brN : Nat) : Nat → List Event
  | 0 => [aev base 3680 (S0 s) false (S0 s + 0x98#64), pev base 3684 (S0 s)]
  | _ => [aev base 3680 (S0 s) false (S0 s + 0x98#64), pev base 3684 (S0 s), pev base 3688 (S0 s),
      pev base 3692 (S0 s),
      aev base 3696 (S0 s) false (BitVec.ofNat 64 lv + BitVec.ofNat 64 56),
      aev base 3700 (S0 s) true (BitVec.ofNat 64 brN + 0x0#64),
      aev base 3704 (S0 s) true (BitVec.ofNat 64 brN + 0x8#64),
      pairEv base 3708 (S0 s) true (BitVec.ofNat 64 brN + 0x10#64), pev base 3712 (S0 s)]

/-- The own events of the left mixin turn of mixin 2 before the call. -/
def ml2Tr (base : BitVec 64) (s : State) (lv : Nat) : List Event :=
  [aev base 3680 (S0 s) false (S0 s + 0x98#64), pev base 3684 (S0 s), pev base 3688 (S0 s), pev base 3692 (S0 s),
    pev base 3716 (S0 s), aev base 3720 (S0 s) false (BitVec.ofNat 64 lv + BitVec.ofNat 64 16), pev base 3724 (S0 s)]

section
variable {e : Env} {m : Bytes} {a : Args}

/-- `mix_left` with its exact events `mlTr`. -/
theorem mix_left_x (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {t0 u : State}
    {wd : ByteArray} (hwd : P = 1 → wd = EthLib.Serialization.Ssz.lengthWord (refL m a i s).length)
    (h : Mx e m a P lv w i s used acc t0 u) (hm1 : P = 1 → (refL m a i s).mixin = 1)
    (pc : u.pc = e.base + BitVec.ofNat 64 3680) :
    ∃ g, Seg e.base e.sha (ret e) u g (mlTr e.base e.state lv (brNode m a used) P) ∧
      Cr e m a P lv w i s (used + 1) (acc ++ [wd]) g ∧
      g.pc = e.base + BitVec.ofNat 64 3808 ∧
      (∀ k, k < 80 → g.mem.read8 (addr (lv + k)) = u.mem.read8 (addr (lv + k))) := by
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
  have mx1 := h.step c1 (fun j hj => r1.other j (mxne (by decide) (by decide) (by decide) (by decide) j hj)) r1.mem
  rcases c0.p01 with rfl | rfl
  · obtain ⟨u2, s2, c2, j2⟩ := hstep_cbz_taken (ret := ret e) (d := 3808) c1 r1.pc (by decide) i3684 (by decide)
      (by rw [v13])
    exact ⟨u2, s1.trans s2, (mx1.step c2 (fun j _ => j2.regs j) j2.mem).cr0 he _, j2.pc,
      fun k _ => by rw [(mx1.step c2 (fun j _ => j2.regs j) j2.mem).mem, h.mem]⟩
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
  rw [x20, show (0x38#64 : BitVec 64) = BitVec.ofNat 64 56 from rfl] at s3
  have v14 : u3.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (refL m a i s).length := by
    rw [r3.val, x20, mx2b.mem, show (0x38#64 : BitVec 64) = BitVec.ofNat 64 56 from rfl, lv_read,
      (lv_fields c0.st).2.2.2.2]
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
  rw [x12] at s4
  obtain ⟨u5, s5, c5, pc5, m5, g5, _⟩ := hstep_str (ret := ret e) c4 pc4 (by decide) i3704
    (by rw [x12_4, show (0x8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addK]
        exact (perm8 A c4 (bw (k := 8) (by omega))).2)
    (by rw [x12_4, show (0x8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addK]; exact region 8 (by omega))
  have x12_5 : u5.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (brNode m a used) := by rw [g5, x12_4]
  rw [x12_4] at s5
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
  rw [x12_5] at s6
  obtain ⟨u7, s7, c7, j7⟩ := hstep_b (ret := ret e) (d := 3808) c6 pc6 (by decide) i3712 (by decide)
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
    (fun _ => written_snoc he rfl hb (c0.len rfl) c0.usedLe (c0.nodes rfl) hs _ (by rw [hwd rfl]; exact hx)), j7.pc,
    fun k hk => by rw [h.mem]; exact sb lv 80 (by omega) (by omega) k hk⟩
  exact s1.trans (s2.trans (s2a.trans (s2b.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))))


/-- The left mixin turn of a container with mixin 2 in pass 1. -/
theorem mix_left2_x (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {t0 u : State}
    (h : Mx e m a 1 lv w i s used acc t0 u) (hm2 : (refL m a i s).mixin = 2)
    (pc : u.pc = e.base + BitVec.ofNat 64 3680) :
    ∃ u5 g evs u7, Seg e.base e.sha (ret e) u u5 (ml2Tr e.base e.state lv) ∧
      Seg e.base e.sha (ret e) u5 g (mkEvent e.sha (.bl 0xfffffffffffff9e0#64) u5 :: evs) ∧
      Seg e.base e.sha (ret e) g u7 [pev e.base 3732 (S0 e.state)] ∧
      u5.pc = e.base + BitVec.ofNat 64 3728 ∧ u5.sp = S0 e.state ∧ u5.mem = u.mem ∧
      (∀ p, SetKeep m a (e.base.toNat + 9648) p → u5.mem.read8 p = mC e p) ∧
      (∀ p, readable m a p → u5.mem.read8 p = m p) ∧
      ActiveFieldsWord.entry (fun p => u5.mem.read8 p) (afArgs a (fun p => u5.mem.read8 p) lv (brNode m a used)) ∧
      ssz_active_fields_word.machine.admissible (calleeEnv e.base e.sha (.bl 0xfffffffffffff9e0#64) u5 0)
        (fun p => u5.mem.read8 p) (afArgs a (fun p => u5.mem.read8 p) lv (brNode m a used)) ∧
      DWalk e.base e.sha 0 (calleeEnv e.base e.sha (.bl 0xfffffffffffff9e0#64) u5 0).state g evs ∧
      (∀ p, ActiveFieldsWord.readable (fun q => u5.mem.read8 q)
          (afArgs a (fun p => u5.mem.read8 p) lv (brNode m a used)) p →
        (readable m a p ∧ u5.mem.read8 p = m p) ∨ (SetKeepN m a (e.base.toNat + 9648) p ∧ u5.mem.read8 p = mC e p)) ∧
      Cr e m a 1 lv w i s (used + 1) (acc ++ [Ssz.Reference.walkMixinWord (descriptorAt m a.type) (refL m a i s)]) u7 ∧
      u7.pc = e.base + BitVec.ofNat 64 3808 ∧
      (∀ k, k < 80 → u7.mem.read8 (addr (lv + k)) = u.mem.read8 (addr (lv + k))) := by
  have c0 := h.cr
  have hsp : u.sp = S0 e.state := h.ctx.sp
  have hf := (scr_fit he).1
  have bf := br_fit he
  have r := room A
  have al := A.spAligned
  have hsp0 := e.state.sp.isLt
  have S0N := S0_toNat r.1
  obtain ⟨l1, l2, l3⟩ := st_fit c0.st
  have wg := work_ge he c0.st
  have ud := h.ult
  obtain ⟨u1, s1, c1, r1⟩ := hstep_ldr_sp (ret := ret e) h.ctx pc (by decide) i3680 (by decide) (by decide)
    (by rw [hsp]; exact al0 A) (by rw [hsp]; exact (fperm A h.ctx (k := 152) (by omega)).1)
  have v13 : u1.readReg64 (.gpr 13#5) = BitVec.ofNat 64 1 := by
    rw [r1.val, hsp, h.mem]; exact c0.pass
  rw [hsp] at s1
  have mx1 := h.step c1 (fun j hj => r1.other j (mxne (by decide) (by decide) (by decide) (by decide) j hj)) r1.mem
  obtain ⟨u2, s2, c2, j2⟩ := hstep_cbz_next (ret := ret e) c1 r1.pc (by decide) i3684 (by rw [v13]; decide)
  have mx2 := mx1.step c2 (fun j _ => j2.regs j) j2.mem
  obtain ⟨u2a, s2a, c2a, f2a⟩ := hstep_cmpi (ret := ret e) c2 j2.pc (by decide) i3688
  have mx2a := mx2.step c2a (fun j _ => f2a.regs j) f2a.mem
  have ml : (refL m a i s).mixin < 2 ^ 64 := by
    rw [← (lv_fields c0.st).2.2.2.1]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  obtain ⟨u2b, s2b, c2b, j2b⟩ := hstep_bcond_taken (ret := ret e) (d := 3716) c2a f2a.pc (by decide) i3692 (by decide)
    (by rw [f2a.pstate, mx2.x10, show ((0x001#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 1 from rfl,
      ne_iff _ _ ml (by decide), hm2]; decide)
  have mx2b := mx2a.step c2b (fun j _ => j2b.regs j) j2b.mem
  -- the arguments
  obtain ⟨u3, s3, c3, r3⟩ := hstep_mov (ret := ret e) c2b j2b.pc (by decide) i3716 (by decide) (by decide)
  have mx3 := mx2b.step c3 (fun j hj => r3.other j (mxne (by decide) (by decide) (by decide) (by decide) j hj)) r3.mem
  have x20 : u3.readReg64 (.gpr 20#5) = BitVec.ofNat 64 lv := by
    rw [mx3.rg 20#5 (by decide) (by decide) (by decide), c0.x20]
  obtain ⟨u4, s4, c4, r4⟩ := hstep_ldr (ret := ret e) c3 r3.pc (by decide) i3720 (by decide) (by decide)
    (by rw [x20, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, ofNat_add64]
        exact (perm8 A c3 (scr_hi he (N := lv + 16) (by omega) (by omega))).1)
  have v1 : u4.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (levelAt (fun p => t0.mem.read8 p) lv).a := by
    rw [r4.val, x20, mx3.mem, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, lv_read]
    rfl
  rw [x20, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl] at s4
  have mx4 := mx3.step c4 (fun j hj => r4.other j (mxne (by decide) (by decide) (by decide) (by decide) j hj)) r4.mem
  obtain ⟨u5, s5, c5, r5⟩ := hstep_mov (ret := ret e) c4 r4.pc (by decide) i3724 (by decide) (by decide)
  have mx5 := mx4.step c5 (fun j hj => r5.other j (mxne (by decide) (by decide) (by decide) (by decide) j hj)) r5.mem
  have t5 : Seg e.base e.sha (ret e) u u5 (ml2Tr e.base e.state lv) :=
    s1.trans (s2.trans (s2a.trans (s2b.trans (s3.trans (s4.trans s5)))))
  have v0 : u5.readReg64 (.gpr 0#5) = BitVec.ofNat 64 (BuildProofCall.ctxOf a) := by
    rw [r5.other 0#5 (by decide), r4.other 0#5 (by decide), r3.val, mx2b.rg 19#5 (by decide) (by decide) (by decide), c0.x19, cA, reg3 A,
      show ((0x060#12 : BitVec 12).zeroExtend 64) = BitVec.ofNat 64 96 from rfl, ofNat_add64]
    rfl
  have v1' : u5.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (levelAt (fun p => t0.mem.read8 p) lv).a := by
    rw [r5.other 1#5 (by decide), v1]
  have v2 : u5.readReg64 (.gpr 2#5) = BitVec.ofNat 64 (brNode m a used) := by
    rw [r5.val, mx4.x12]
  -- the call
  have hmb : (fun p => u5.mem.read8 p) = (fun p => t0.mem.read8 p) := by rw [mx5.mem]
  have keepU : AgreeOn (SetKeep m a (e.base.toNat + 9648)) (mC e) (fun p => u5.mem.read8 p) := fun p hp => by
    show u5.mem.read8 p = mC e p
    rw [mx5.mem]; exact c0.keep p hp
  obtain ⟨hs, hz⟩ := setup_at he A big keepU
  have stU : LevelState m (fun p => u5.mem.read8 p) a lv w i s := by rw [hmb]; exact c0.st
  have lf := lv_fields stU
  have hm2' : (levelAt (fun p => u5.mem.read8 p) lv).mixin = 2 := by
    show u64At _ (lv + 48) = 2; rw [lf.2.2.2.1]; exact hm2
  have hn : brNode m a used = a.branch + 24 + 32 * (dN m a - 1 - used) := rfl
  have e2 : 32 * (dN m a - 1 - used) + 32 ≤ 32 * dN m a := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  obtain ⟨hb, _⟩ : 24 + 32 * dN m a ≤ branchSize m a.branch ∧ True := by
    have := (c0.head rfl); exact ⟨this.2.2, trivial⟩
  have o8 : brNode m a used % 8 = 0 := by rw [hn]; omega
  have oLo : a.branch + 24 ≤ brNode m a used := by rw [hn]; omega
  have oHi : brNode m a used + 32 ≤ a.branch + branchSize m a.branch := by rw [hn]; omega
  obtain ⟨entA, resA, rdA, wrA⟩ := BuildProofCall.activeFieldsWord_call he hs big stU o8 oLo oHi hm2'
  have hmu : (fun p => u5.mem.read8 p) = (fun p => t0.mem.read8 p) := hmb
  have usp : u5.sp = S0 e.state := c5.sp
  have spu : u5.sp = e.state.sp - BitVec.ofNat 64 208 := by rw [usp, S0_eq]
  have pcT : u5.pc + 0xfffffffffffff9e0#64 = e.base + BitVec.ofNat 64 2160 := by rw [r5.pc]; bv_omega
  have keepT : Ssz.ARM64.ssz_verify_merkle_proof.Keep e.state.mem u5.mem :=
    (enter_keep _).trans c5.keep
  have hlvA : (levelAt (fun p => u5.mem.read8 p) lv).a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have v1u : u5.readReg64 (.gpr 1#5) = BitVec.ofNat 64 (levelAt (fun p => u5.mem.read8 p) lv).a := by
    rw [v1', hmu]
  have admA : ssz_active_fields_word.machine.admissible (calleeEnv e.base e.sha (.bl 0xfffffffffffff9e0#64) u5 0)
      (fun p => u5.mem.read8 p) (afArgs a (fun p => u5.mem.read8 p) lv (brNode m a used)) := by
    refine callee_admI (k := 208) (L := fun _ => False) A keepT c5.linked c5.running
      (by omega) spu rfl (by omega) (by rw [usp]; exact S0_aligned al r.1) pcT
      (afl_args v0 v1u v2) (by simp only [ssz_active_fields_word.argList, afArgs, List.length_cons, List.length_nil]; omega)
      (afl_fit (by show a.scratch + 96 < 2 ^ 64; omega) hlvA (by omega)) ?_ ?_ ?_
    · intro p hp; exact hp.elim
    · intro p hp
      rcases rdA p hp with q' | q'
      · exact Or.inl q'
      · exact Or.inr (Or.inl q')
    · intro p hp; exact wrA p hp
  have callee := equal_at ssz_active_fields_word.equal entA admA
  have cstack : ∀ p, stack (calleeEnv e.base e.sha (.bl 0xfffffffffffff9e0#64) u5 0) p →
      e.state.sp.toNat - 6624 ≤ p.toNat ∧ p.toNat < (S0 e.state).toNat := by
    intro p hp
    unfold stack at hp
    rw [callee_sp, usp] at hp
    simp only [calleeEnv] at hp
    omega
  have inner : Inner (calleeEnv e.base e.sha (.bl 0xfffffffffffff9e0#64) u5 0) e :=
    ⟨rfl, rfl, fun p hp => by have := cstack p hp; rw [stack_iff A]; omega⟩
  obtain ⟨g, evs, sg, cg, gpc, gsp, gregs, G, unch, cwalk⟩ := hstep_lcall_x (ret := ret e) c5 r5.pc (by decide) i3728
    (fun j hj => by
      simp only [F18, beq_iff_eq] at hj
      exact Or.inl hj) admA callee
    (fun p hp => by
      rcases hp with q' | q'
      · exact Or.inl (wrA p q')
      · exact Or.inr (Or.inl (cstack p q')))
  have AC : Admissible 2160 (ssz_active_fields_word.argList (afArgs a (fun p => u5.mem.read8 p) lv (brNode m a used))) 0
      (ActiveFieldsWord.readable (fun p => u5.mem.read8 p) (afArgs a (fun p => u5.mem.read8 p) lv (brNode m a used)))
      (ActiveFieldsWord.writable (fun p => u5.mem.read8 p) (afArgs a (fun p => u5.mem.read8 p) lv (brNode m a used)))
      (calleeEnv e.base e.sha (.bl 0xfffffffffffff9e0#64) u5 0) (fun p => u5.mem.read8 p) := admA
  have hroom := AC.stackRoom
  rw [callee_sp] at hroom
  have gS : stackUse (calleeEnv e.base e.sha (.bl 0xfffffffffffff9e0#64) u5 0) evs ≤ 0 := G.stack
  have gC : ∀ c ∈ calls (calleeEnv e.base e.sha (.bl 0xfffffffffffff9e0#64) u5 0) evs, c ∈ spec.callees := fun c hc =>
    (List.not_mem_nil (G.calls c hc)).elim
  have gRes : ActiveFieldsWord.result (fun p => u5.mem.read8 p) (afArgs a (fun p => u5.mem.read8 p) lv (brNode m a used))
      (project (calleeEnv e.base e.sha (.bl 0xfffffffffffff9e0#64) u5 0) g evs).status (fun p => g.mem.read8 p) := G.result
  obtain ⟨_, hroot⟩ := resA _ _ gRes
  -- the memory after the call
  have gm : ∀ p, ¬Ssz.Layout.Within (brNode m a used) 32 p → g.mem.read8 p = t0.mem.read8 p := by
    intro p hp
    rw [← mx5.mem]
    exact unch p (fun q' => hp q') (fun hst => by
      have := cstack p hst
      unfold stack at hst
      rw [callee_sp, usp] at hst
      simp only [calleeEnv] at hst
      omega)
  have hs0 : ∀ p, Prot0 e m a 1 used p → g.mem.read8 p = t0.mem.read8 p := by
    intro p hp
    exact gm p fun q => prot0_sub he A big (c0.head rfl) ud l1 l2 l3 hp (Or.inl q)
  have sb : ∀ x n, a.scratch + 160 ≤ x → x + n ≤ a.scratch + scratchSize m a.scratch →
      SameBytes (fun p => t0.mem.read8 p) (fun p => g.mem.read8 p) x n := by
    intro x n h1 h2
    obtain ⟨_, _, _, _, hBS, _⟩ := id he
    unfold Ssz.Layout.Apart at hBS
    refine sameBytes_of_agree (fun p hp => ?_) (by omega)
    exact gm p fun q => by unfold Ssz.Layout.Within at hp q; omega
  have hg : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → g.readReg64 (.gpr j) = u5.readReg64 (.gpr j) :=
    fun j h1 h2 => gregs j (Or.inr ⟨h1, h2⟩)
  have hx : rootAt (fun p => g.mem.read8 p) (brNode m a used) =
      Ssz.Reference.walkMixinWord (descriptorAt m a.type) (refL m a i s) := hroot
  have hsA : ∀ p, ActiveFieldsWord.readable (fun q => u5.mem.read8 q)
      (afArgs a (fun p => u5.mem.read8 p) lv (brNode m a used)) p →
      (readable m a p ∧ u5.mem.read8 p = m p) ∨ (SetKeepN m a (e.base.toNat + 9648) p ∧ u5.mem.read8 p = mC e p) := by
    intro p hp
    rcases hp with hc | hd
    · have hc' : Ssz.Layout.Within (a.scratch + 96 + 8) 8 p := hc
      have hN : SetKeepN m a (e.base.toNat + 9648) p :=
        Or.inr (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hc' ⊢; omega)))
      exact Or.inr ⟨hN, by rw [mx5.mem]; exact c0.keep p hN.keep⟩
    · have F := BuildProofCall.facts he hs
      have hd' : descriptorBytes (fun q => u5.mem.read8 q) a.type p := hd
      rw [F.descBytes] at hd'
      exact Or.inl ⟨Or.inl hd', hs.agree p (Or.inl hd')⟩
  obtain ⟨u7, s7, c7, j7⟩ := hstep_b (ret := ret e) (d := 3808) cg (by rw [gpc]) (by decide) i3732 (by decide)
  have hm7 : (fun p => u7.mem.read8 p) = (fun p => g.mem.read8 p) := by rw [j7.mem]
  have hg7 : ∀ j : BitVec 5, u7.readReg64 (.gpr j) = g.readReg64 (.gpr j) := fun j => j7.regs j
  refine ⟨u5, g, evs, u7, t5, sg, s7, r5.pc, usp, mx5.mem.trans h.mem.symm, (fun p hp => by rw [mx5.mem]; exact c0.keep p hp),
    (fun p hp => hs.agree p hp), entA, admA, cwalk, hsA, Cr.build he c0 c7 (fun j h1 h2 h3 => by
      rw [hg7, hg j h1 (by omega), mx5.rg j h1 (by omega) (fun q => by subst q; simp at h2)])
    (by rw [hg7, hg 20#5 (by decide) (by decide), mx5.rg 20#5 (by decide) (by decide) (by decide), c0.x20])
    (by rw [hg7, hg 27#5 (by decide) (by decide), mx5.x27])
    (by rw [hg7, hg 28#5 (by decide) (by decide), mx5.rg 28#5 (by decide) (by decide) (by decide), c0.x28])
    (fun p hp => by rw [j7.mem]; exact hs0 p hp)
    (by rw [hm7]; exact state_same c0.st (sb lv 80 (by omega) (by omega)) (sb w 8 (by omega) (by omega))) (by omega)
    (fun _ => by simp only [List.length_append, List.length_cons, List.length_nil]; rw [c0.len rfl])
    (fun _ => by
      rw [hm7]; exact written_snoc he rfl hb (c0.len rfl) c0.usedLe (c0.nodes rfl) hs0 _ hx), j7.pc,
    fun k hk => by
      have := sb lv 80 (by omega) (by omega) k hk
      rw [j7.mem, h.mem]; exact this⟩

end

end Ssz.ARM64.ssz_build_proof
