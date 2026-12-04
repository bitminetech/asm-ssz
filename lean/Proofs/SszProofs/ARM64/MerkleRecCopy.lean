import SszProofs.ARM64.MerkleRecStep5
import SszProofs.ARM64.Copy32

/-!
COPY32 (`ldp x16, x17, [rs]`, `stp x16, x17, [rd]`, `ldp x16, x17, [rs, #16]`,
`stp x16, x17, [rd, #16]`) at a word of the three Merkle functions under `Ctx`: four
steps, their events, the memory `copyMem` of Copy32.lean.
-/

namespace Ssz.ARM64.MerkleRec

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

/-- The four events of COPY32 at `o` from `src` to `dst`. -/
def copyTr (base : BitVec 64) (o : Nat) (S src dst : BitVec 64) : List Event :=
  [pairEv base o S false (src + 0#64), pairEv base (o + 4) S true (dst + 0#64),
   pairEv base (o + 8) S false (src + 16#64), pairEv base (o + 12) S true (dst + 16#64)]

theorem copy_seg {t : State} {o : Nat} {rs rd : BitVec 5}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o)
    (h0 : Plain o) (h1 : Plain (o + 4)) (h2 : Plain (o + 8)) (h3 : Plain (o + 12))
    (i0 : instrAt o = some (.ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr rs) 0#64)))
    (i1 : instrAt (o + 4) = some (.stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr rd) 0#64)))
    (i2 : instrAt (o + 8) = some (.ldp .W64 false (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr rs) 16#64)))
    (i3 : instrAt (o + 12) = some (.stp .W64 (.gpr 16#5) (.gpr 17#5) (.Offset (.gpr rd) 16#64)))
    (f16 : F 16 = false) (f17 : F 17 = false)
    (rs16 : rs ≠ 16#5) (rs17 : rs ≠ 17#5) (rd16 : rd ≠ 16#5) (rd17 : rd ≠ 17#5)
    {src dst : BitVec 64} (hs : t.readReg64 (.gpr rs) = src) (hd : t.readReg64 (.gpr rd) = dst)
    (readable : ∀ k, k < 32 → t.mem.canRead (src + BitVec.ofNat 64 k) 1 = true)
    (writable : ∀ k, k < 32 → t.mem.canWrite (dst + BitVec.ofNat 64 k) 1 = true)
    (region : ∀ p, Within dst 32 p → W p) :
    ∃ u, Seg base sha ret t u (copyTr base o s.sp src dst) ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 (o + 16) ∧ u.mem = copyMem t.mem src dst ∧
      (∀ j, j ≠ 16#5 → j ≠ 17#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  have rc : ∀ c, c + 8 ≤ 32 → t.mem.canRead (src + BitVec.ofNat 64 c) 8 = true := fun c hc =>
    canRead_range t.mem src 32 c 8 hc readable
  have wc : ∀ c, c + 8 ≤ 32 → t.mem.canWrite (dst + BitVec.ofNat 64 c) 8 = true := fun c hc =>
    canWrite_range t.mem dst 32 c 8 hc writable
  have e8 : (8#64 : BitVec 64) = BitVec.ofNat 64 8 := rfl
  have e16 : (16#64 : BitVec 64) = BitVec.ofNat 64 16 := rfl
  have z : (0#64 : BitVec 64) = BitVec.ofNat 64 0 := rfl
  have a24 : src + 16#64 + 8#64 = src + BitVec.ofNat 64 24 := by rw [BitVec.add_assoc]; rfl
  have d24 : dst + 16#64 + 8#64 = dst + BitVec.ofNat 64 24 := by rw [BitVec.add_assoc]; rfl
  have w32 : ∀ c, c + 8 ≤ 32 → ∀ p, Within (dst + BitVec.ofNat 64 c) 8 p → W p := fun c hc p hp =>
    region p (within_shift_n hp hc (by omega))
  -- step 1: ldp
  obtain ⟨u1, s1, c1, p1, m1, v16, v17, o1, ps1⟩ := step_ldp (ret := ret) c pc h0 i0 f16 f17
    (by rw [hs, z]; exact rc 0 (by omega)) (by rw [hs, z, e8, add_lit]; exact rc 8 (by omega))
  rw [hs] at s1 v16 v17
  have hd1 : u1.readReg64 (.gpr rd) = dst := by rw [o1 _ rd16 rd17, hd]
  have hs1 : u1.readReg64 (.gpr rs) = src := by rw [o1 _ rs16 rs17, hs]
  -- step 2: stp
  obtain ⟨u2, s2, c2, p2, m2, o2, sp2⟩ := step_stp (ret := ret) c1 p1 h1 i1 rfl
    (by rw [hd1, m1, z]; exact wc 0 (by omega)) (by rw [hd1, m1, z, e8, add_lit]; exact wc 8 (by omega))
    (fun p hp => by
      rw [hd1, z] at hp
      rcases hp with hp | hp
      · exact w32 0 (by omega) p hp
      · rw [e8, add_lit] at hp; exact w32 8 (by omega) p hp)
  rw [hd1] at s2 m2
  rw [v16, v17, m1] at m2
  have hs2 : u2.readReg64 (.gpr rs) = src := by rw [o2, hs1]
  have hd2 : u2.readReg64 (.gpr rd) = dst := by rw [o2, hd1]
  -- step 3: ldp
  obtain ⟨u3, s3, c3, p3, m3, v16', v17', o3, ps3⟩ := step_ldp (ret := ret) c2 p2 h2 i2 f16 f17
    (by rw [hs2, m2, e16]; exact canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ (rc 16 (by omega))))
    (by rw [hs2, m2, a24]
        exact canRead_write64 _ _ _ _ _ (canRead_write64 _ _ _ _ _ (rc 24 (by omega))))
  rw [hs2] at s3 v16' v17'
  have hd3 : u3.readReg64 (.gpr rd) = dst := by rw [o3 _ rd16 rd17, hd2]
  -- step 4: stp
  obtain ⟨u4, s4, c4, p4, m4, o4, sp4⟩ := step_stp (ret := ret) c3 p3 h3 i3 rfl
    (by rw [hd3, m3, m2, canWrite_write64, canWrite_write64, e16]; exact wc 16 (by omega))
    (by rw [hd3, m3, m2, canWrite_write64, canWrite_write64, d24]; exact wc 24 (by omega))
    (fun p hp => by
      rw [hd3, e16] at hp
      rcases hp with hp | hp
      · exact w32 16 (by omega) p hp
      · rw [← e16, d24] at hp; exact w32 24 (by omega) p hp)
  rw [hd3] at s4 m4
  refine ⟨u4, ?_, c4, ?_, ?_, ?_⟩
  · have h := s1.trans (s2.trans (s3.trans s4))
    simp only [copyTr, List.cons_append, List.nil_append] at h ⊢
    exact h
  · rw [p4]
  · rw [m4, v16', v17', m3, m2, copyMem, BitVec.add_zero, BitVec.add_zero]
  · intro j h16 h17
    rw [o4, o3 _ h16 h17, o2, o1 _ h16 h17]

end Ssz.ARM64.MerkleRec
