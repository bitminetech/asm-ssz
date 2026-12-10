import SszProofs.ARM64.ssz_progressive_root.HashCall

/-!
The two STPs of zero to `out` (2028 and 2032 after the first loop, 2116 and 2120 when the range
starts at or after the count): the 32 bytes at `out` are zero, no other byte changes.
-/

namespace Ssz.ARM64.ssz_progressive_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep keep_write64)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem ofNat_toNat64'' (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by simp

theorem read8_write64_zero (m : Arm64.Memory) (a p : BitVec 64) :
    (m.write64 a 0#64).read8 p = if (p - a).toNat < 8 then 0#8 else m.read8 p := by
  by_cases h : (p - a).toNat < 8
  · rw [if_pos h]
    obtain ⟨k, hk, hpk⟩ : ∃ k, k < 8 ∧ p = a + BitVec.ofNat 64 k :=
      ⟨(p - a).toNat, h, by rw [ofNat_toNat64'']; bv_omega⟩
    subst hpk
    rw [read8_write64_at m a 0#64 k hk]
    first | simp | (interval_cases k <;> decide)
  · rw [if_neg h]
    exact read8_write64_out m a p 0#64 h

/-- `out` after the two STPs of zero. -/
def clearOut (m : Arm64.Memory) (O : BitVec 64) : Arm64.Memory :=
  (((m.write64 (O + 0#64) 0#64).write64 (O + 0#64 + 8#64) 0#64).write64 (O + 16#64) 0#64).write64
    (O + 16#64 + 8#64) 0#64

theorem clearOut_read (m : Arm64.Memory) (O p : BitVec 64) :
    (clearOut m O).read8 p = if (p - O).toNat < 32 then 0#8 else m.read8 p := by
  unfold clearOut
  simp only [read8_write64_zero]
  split_ifs <;> first | (exfalso; bv_omega) | rfl

/-- The events of the two zero stores. -/
def zeroTr (base S O : BitVec 64) (P : Nat) : List Event :=
  [pairEv base P S true (O + 0#64), pairEv base (P + 4) S true (O + 16#64)]

theorem within_zero {O p : BitVec 64} {c : Nat} (hc : c + 16 ≤ 32)
    (h : Ssz.ARM64.Within (O + BitVec.ofNat 64 c) 8 p ∨ Ssz.ARM64.Within (O + BitVec.ofNat 64 c + 8#64) 8 p) :
    Ssz.ARM64.Within O 32 p := by
  unfold Ssz.ARM64.Within at *
  rcases h with h | h <;> bv_omega

section
variable {e : Env} {m : Bytes} {a : ProgressiveRoot.Args}

theorem out_write (he : ProgressiveRoot.entry m a) (A : Adm e m a) {t : State} (keepT : Keep e.state.mem t.mem)
    {c : Nat} (hc : c + 8 ≤ 32) :
    t.mem.canWrite (BitVec.ofNat 64 a.out + BitVec.ofNat 64 c) 8 = true := by
  have fo : a.out + 32 ≤ 2 ^ 64 := he.2.2.2.2.2.2.2.2.2.1.2
  refine canWrite_range t.mem (BitVec.ofNat 64 a.out) 32 c 8 hc fun k hk => ?_
  rw [(keepT _).2]
  refine (A.writePerm _ (Or.inl ?_)).2
  have := byte_addr (b := a.out) (n := 32) hk fo
  unfold addr at this
  rw [BitVec.ofNat_add] at this
  exact this

theorem good_zero (he : ProgressiveRoot.entry m a) (A : Adm e m a) (P : Nat) :
    Good e (ProgressiveRoot.readable m a) (ProgressiveRoot.writable m a) names (Bnd m a)
      (zeroTr e.base (S0 e.state) (BitVec.ofNat 64 a.out) P) := by
  apply good_of_own
  have d := S0_dist he A
  have fo : a.out + 32 ≤ 2 ^ 64 := he.2.2.2.2.2.2.2.2.2.1.2
  intro ev hev
  simp only [zeroTr, List.mem_cons, List.mem_nil_iff, or_false] at hev
  have wr : ∀ c, c + 16 ≤ 32 → ∀ p, Ssz.ARM64.Within (BitVec.ofNat 64 a.out + BitVec.ofNat 64 c) 8 p ∨
      Ssz.ARM64.Within (BitVec.ofNat 64 a.out + BitVec.ofNat 64 c + 8#64) 8 p →
      stack e p ∨ image e p ∨ ((true = true → ProgressiveRoot.writable m a p) ∧
        (true = false → ProgressiveRoot.readable m a p ∨ ProgressiveRoot.writable m a p)) := by
    intro c hc p hp
    have h := within_zero hc hp
    have h' := (within_nat_iff fo p).mp h
    exact Or.inr (Or.inr ⟨fun _ => Or.inl h', fun h => by cases h⟩)
  rcases hev with rfl | rfl
  · exact ownOk_pairEvent d (wr 0 (by omega))
  · exact ownOk_pairEvent d (wr 16 (by omega))

/-- The two STPs of zero to `out`. -/
theorem zero_out (he : ProgressiveRoot.entry m a) (A : Adm e m a) {s t : State} {F : Nat → Bool} {P : Nat}
    {ret : BitVec 64} (hP : (instrAt P = some (Arm64.Instr.stp (RegWidth.W64) (Reg.xzr) (Reg.xzr)
      (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000000#64))) ∧
      (instrAt (P + 4) = some (Arm64.Instr.stp (RegWidth.W64) (Reg.xzr) (Reg.xzr)
      (AddrMode.Offset (Reg.gpr 0x18#5) 0x0000000000000010#64))) ∧ Plain P ∧ Plain (P + 4))
    (c : Ctx e.base e.sha s F (Wall e m a) t) (hS : s.sp = S0 e.state) (keepT : Keep e.state.mem t.mem)
    (pc : t.pc = e.base + BitVec.ofNat 64 P) (x24 : t.readReg64 (.gpr 24#5) = BitVec.ofNat 64 a.out) :
    ∃ g, Seg e.base e.sha ret t g (zeroTr e.base (S0 e.state) (BitVec.ofNat 64 a.out) P) ∧
      Ctx e.base e.sha s F (Wall e m a) g ∧ g.pc = e.base + BitVec.ofNat 64 (P + 8) ∧
      (∀ j, g.readReg64 (.gpr j) = t.readReg64 (.gpr j)) ∧ g.sp = t.sp ∧
      (∀ p, g.mem.read8 p = if (p - BitVec.ofNat 64 a.out).toNat < 32 then 0#8 else t.mem.read8 p) := by
  have fo : a.out + 32 ≤ 2 ^ 64 := he.2.2.2.2.2.2.2.2.2.1.2
  have wrW : ∀ c, c + 16 ≤ 32 → ∀ p, Ssz.ARM64.Within (BitVec.ofNat 64 a.out + BitVec.ofNat 64 c) 8 p ∨
      Ssz.ARM64.Within (BitVec.ofNat 64 a.out + BitVec.ofNat 64 c + 8#64) 8 p → Wall e m a p := by
    intro c hc p hp
    have h := (within_nat_iff fo p).mp (within_zero hc hp)
    exact Or.inl (Or.inl h)
  have add8 : ∀ O : BitVec 64, ∀ c : Nat, O + BitVec.ofNat 64 c + 8#64 = O + BitVec.ofNat 64 (c + 8) := by
    intro O c; bv_omega
  obtain ⟨u1, s1, c1, p1, m1, rg1, sp1⟩ := step_stp (ret := ret) c pc hP.2.2.1 hP.1 rfl
    (by rw [x24]; simpa using out_write he A keepT (c := 0) (by omega))
    (by rw [x24]; have := out_write he A keepT (c := 8) (by omega); rw [add8] at *; simpa using this)
    (fun p hp => by
      rw [x24] at hp
      exact wrW 0 (by omega) p (by simpa using hp))
  have x24' : u1.readReg64 (.gpr 24#5) = BitVec.ofNat 64 a.out := by rw [rg1, x24]
  have keep1 : Keep e.state.mem u1.mem := by
    rw [m1]; exact (keepT.trans (keep_write64 _ _ _)).trans (keep_write64 _ _ _)
  obtain ⟨u2, s2, c2, p2, m2, rg2, sp2⟩ := step_stp (ret := ret) c1 p1 hP.2.2.2 hP.2.1 rfl
    (by rw [x24']; have := out_write he A keep1 (c := 16) (by omega); simpa using this)
    (by rw [x24']; have := out_write he A keep1 (c := 24) (by omega); rw [add8] at *; simpa using this)
    (fun p hp => by
      rw [x24'] at hp
      exact wrW 16 (by omega) p hp)
  have mem : u2.mem = clearOut t.mem (BitVec.ofNat 64 a.out) := by
    rw [m2, m1, x24', x24]; rfl
  refine ⟨u2, ?_, c2, by rw [p2], fun j => by rw [rg2, rg1], by rw [sp2, sp1], fun p => ?_⟩
  · have h := s1.trans s2
    rw [hS, x24, x24'] at h
    exact h
  · rw [mem, clearOut_read]

end

end Ssz.ARM64.ssz_progressive_root
