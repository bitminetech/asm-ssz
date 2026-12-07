import SszProofs.ARM64.ssz_build_proof.PubMix
import SszProofs.ARM64.ssz_build_proof.MixL

/-!
`ssz_build_proof` public trace: the left mixin turn with exact events (`mix_left_x`, a copy of
`mix_left`) and its pair `Pr.mixLeft`.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

/-- The own events of the left mixin turn in pass `P`: the pass word and the branch (pass 0
ends there), then the length word and the four stores of the length node. -/
def mlTr (base : BitVec 64) (s : State) (lv brN : Nat) : Nat → List Event
  | 0 => [aev base 2800 (S0 s) false (S0 s + 0x98#64), pev base 2804 (S0 s)]
  | _ => [aev base 2800 (S0 s) false (S0 s + 0x98#64), pev base 2804 (S0 s),
      aev base 2808 (S0 s) false (BitVec.ofNat 64 lv + BitVec.ofNat 64 56),
      aev base 2812 (S0 s) true (BitVec.ofNat 64 brN + 0x0#64),
      aev base 2816 (S0 s) true (BitVec.ofNat 64 brN + 0x8#64),
      pairEv base 2820 (S0 s) true (BitVec.ofNat 64 brN + 0x10#64), pev base 2824 (S0 s)]

section
variable {e : Env} {m : Bytes} {a : Args}

/-- `mix_left` with its exact events `mlTr`. -/
theorem mix_left_x (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {t0 u : State}
    (h : Mx e m a P lv w i s used acc t0 u) (pc : u.pc = e.base + BitVec.ofNat 64 2800) :
    ∃ g, Seg e.base e.sha (ret e) u g (mlTr e.base e.state lv (brNode m a used) P) ∧
      Cr e m a P lv w i s (used + 1) (acc ++ [EthLib.Serialization.Ssz.lengthWord (refL m a i s).length]) g ∧
      g.pc = e.base + BitVec.ofNat 64 2880 ∧
      (∀ k, k < 80 → g.mem.read8 (addr (lv + k)) = u.mem.read8 (addr (lv + k))) := by
  have c0 := h.cr
  have hsp : u.sp = S0 e.state := h.ctx.sp
  have hf := (scr_fit he).1
  have bf := br_fit he
  obtain ⟨l1, l2, l3⟩ := st_fit c0.st
  have wg := work_ge he c0.st
  obtain ⟨u1, s1, c1, r1⟩ := hstep_ldr_sp (ret := ret e) h.ctx pc (by decide) i2800 (by decide) (by decide)
    (by rw [hsp]; exact al0 A) (by rw [hsp]; exact (fperm A h.ctx (k := 152) (by omega)).1)
  have v13 : u1.readReg64 (.gpr 13#5) = BitVec.ofNat 64 P := by
    rw [r1.val, hsp, h.mem]; exact c0.pass
  rw [hsp] at s1
  have mx1 := h.step c1 (fun j hj => r1.other j (mxne (by decide) (by decide) (by decide) j hj)) r1.mem
  rcases c0.p01 with rfl | rfl
  · obtain ⟨u2, s2, c2, j2⟩ := hstep_cbz_taken (ret := ret e) (d := 2880) c1 r1.pc (by decide) i2804 (by decide)
      (by rw [v13])
    exact ⟨u2, s1.trans s2, (mx1.step c2 (fun j _ => j2.regs j) j2.mem).cr0 he _, j2.pc,
      fun k _ => by rw [(mx1.step c2 (fun j _ => j2.regs j) j2.mem).mem, h.mem]⟩
  obtain ⟨_, _, hb⟩ := c0.head rfl
  have ud := h.ult
  obtain ⟨u2, s2, c2, j2⟩ := hstep_cbz_next (ret := ret e) c1 r1.pc (by decide) i2804 (by rw [v13]; decide)
  have mx2 := mx1.step c2 (fun j _ => j2.regs j) j2.mem
  have x20 : u2.readReg64 (.gpr 20#5) = BitVec.ofNat 64 lv := by
    rw [mx2.rg 20#5 (by decide) (by decide) (by decide), c0.x20]
  obtain ⟨u3, s3, c3, r3⟩ := hstep_ldr (ret := ret e) c2 j2.pc (by decide) i2808 (by decide) (by decide)
    (by rw [x20, show (0x38#64 : BitVec 64) = BitVec.ofNat 64 56 from rfl, ofNat_add64]
        exact (perm8 A c2 (scr_hi he (N := lv + 56) (by omega) (by omega))).1)
  rw [x20, show (0x38#64 : BitVec 64) = BitVec.ofNat 64 56 from rfl] at s3
  have v14 : u3.readReg64 (.gpr 14#5) = BitVec.ofNat 64 (refL m a i s).length := by
    rw [r3.val, x20, mx2.mem, show (0x38#64 : BitVec 64) = BitVec.ofNat 64 56 from rfl, lv_read,
      (lv_fields c0.st).2.2.2.2]
  have mx3 := mx2.step c3 (fun j hj => r3.other j (mxne (by decide) (by decide) (by decide) j hj)) r3.mem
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
  obtain ⟨u4, s4, c4, pc4, m4, g4, _⟩ := hstep_str (ret := ret e) c3 r3.pc (by decide) i2812
    (by rw [x12, show (0x0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, addK]
        exact (perm8 A c3 (bw (k := 0) (by omega))).2)
    (by rw [x12, show (0x0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, addK]; exact region 0 (by omega))
  have x12_4 : u4.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (brNode m a used) := by rw [g4, x12]
  rw [x12] at s4
  obtain ⟨u5, s5, c5, pc5, m5, g5, _⟩ := hstep_str (ret := ret e) c4 pc4 (by decide) i2816
    (by rw [x12_4, show (0x8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addK]
        exact (perm8 A c4 (bw (k := 8) (by omega))).2)
    (by rw [x12_4, show (0x8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, addK]; exact region 8 (by omega))
  have x12_5 : u5.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (brNode m a used) := by rw [g5, x12_4]
  rw [x12_4] at s5
  have e24 : BitVec.ofNat 64 (brNode m a used) + 0x10#64 + 8#64 = BitVec.ofNat 64 (brNode m a used + 24) := by
    rw [BitVec.add_assoc, ← addK]; rfl
  obtain ⟨u6, s6, c6, pc6, m6, g6, _⟩ := hstep_stp (ret := ret e) c5 pc5 (by decide) i2820 rfl
    (by rw [x12_5, show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addK]
        exact (perm8 A c5 (bw (k := 16) (by omega))).2)
    (by rw [x12_5, e24]; exact (perm8 A c5 (bw (k := 24) (by omega))).2)
    (by
      rw [x12_5]
      rintro p (hp | hp)
      · rw [show (0x10#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, addK] at hp; exact region 16 (by omega) p hp
      · rw [e24] at hp; exact region 24 (by omega) p hp)
  rw [x12_5] at s6
  obtain ⟨u7, s7, c7, j7⟩ := hstep_b (ret := ret e) (d := 2880) c6 pc6 (by decide) i2824 (by decide)
  -- the memory: the length node over the memory of `t0`
  have mfin : u7.mem = nodeMem t0.mem (BitVec.ofNat 64 (brNode m a used)) (BitVec.ofNat 64 (refL m a i s).length) := by
    rw [j7.mem, m6, x12_5, m5, x12_4, m4, x12, v14, r3.mem, mx2.mem, xzr0, xzr0, BitVec.add_zero, e24,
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
    have q := Ssz.ARM64.ssz_level_root.T.rootAt_mixin t0.mem (BitVec.ofNat 64 (brNode m a used)) _ hl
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
    (fun _ => written_snoc he rfl hb (c0.len rfl) c0.usedLe (c0.nodes rfl) hs _ hx), j7.pc,
    fun k hk => by rw [h.mem]; exact sb lv 80 (by omega) (by omega) k hk⟩
  exact s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The left mixin turn of both runs. -/
theorem Pr.mixLeft (pr : Pr e₁ e₂ m₁ m₂ a) (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc₁ acc₂ : List ByteArray} {t₁ t₂ u₁ u₂ : State} (SA : Ssz.Proofs.Reference.Frame.SlotAgree m₁ m₂ a.type i s)
    (h₁ : Mx e₁ m₁ a P lv w i s used acc₁ t₁ u₁) (h₂ : Mx e₂ m₂ a P lv w i s used acc₂ t₂ u₂)
    (pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 2800) (pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 2800)
    (lv₀ : LvAll lv u₁ u₂) :
    ∃ g₁ g₂, Two e₁ e₂ u₁ g₁ u₂ g₂ ∧
      Cr e₁ m₁ a P lv w i s (used + 1) (acc₁ ++ [EthLib.Serialization.Ssz.lengthWord (refL m₁ a i s).length]) g₁ ∧
      Cr e₂ m₂ a P lv w i s (used + 1) (acc₂ ++ [EthLib.Serialization.Ssz.lengthWord (refL m₁ a i s).length]) g₂ ∧
      g₁.pc = e₁.base + BitVec.ofNat 64 2880 ∧ g₂.pc = e₂.base + BitVec.ofNat 64 2880 ∧ LvAll lv g₁ g₂ := by
  have V := pr.vals
  have rr := refL_two SA
  have bn : brNode m₂ a used = brNode m₁ a used := by
    unfold brNode; rw [dN_same pr]
  have L : mlTr e₂.base e₂.state lv (brNode m₂ a used) P = mlTr e₁.base e₁.state lv (brNode m₁ a used) P := by
    rw [bn]; unfold mlTr; rw [V.base, V.S0]
  obtain ⟨g₁, q₁, C₁, p₁, k₁⟩ := mix_left_x pr.he₁ pr.A₁ big₁ h₁ pc₁
  obtain ⟨g₂, q₂, C₂, p₂, k₂⟩ := mix_left_x pr.he₂ pr.A₂ big₂ h₂ pc₂
  rw [L] at q₂
  rw [rr] at C₂
  exact ⟨g₁, g₂, Two.of_eq q₁ q₂, C₁, C₂, p₁, p₂, fun k hk => by rw [k₁ k hk, k₂ k hk]; exact lv₀ k hk⟩

end

end Ssz.ARM64.ssz_build_proof
