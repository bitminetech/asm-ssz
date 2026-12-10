import SszProofs.ARM64.ssz_build_proof.CallS

/-!
`ssz_build_proof`: the locals of the loop. The permissions of a frame doubleword
(`fperm`), its bytes in `Wall` (`fwall`), `Cr` over a store to a local other than the pass
word (`Cr.fstore`), loads of the locals and the node words (`nodeMem`, `nodeMem_out`).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The four node words of a length node at `x`. -/
def nodeMem (M : Arm64.Memory) (x v : BitVec 64) : Arm64.Memory :=
  (((M.write64 x v).write64 (x + 8#64) 0#64).write64 (x + 16#64) 0#64).write64 (x + 24#64) 0#64

theorem nodeMem_out (M : Arm64.Memory) {N : Nat} (hN : N + 32 ≤ 2 ^ 64) (v : BitVec 64) {p : BitVec 64}
    (hp : ¬Ssz.Layout.Within N 32 p) : (nodeMem M (BitVec.ofNat 64 N) v).read8 p = M.read8 p := by
  have o (k : Nat) (hk : k + 8 ≤ 32) : ¬Within (BitVec.ofNat 64 N + BitVec.ofNat 64 k) 8 p := by
    rw [ofNat_add64, within_nat_iff (by omega)]
    unfold Ssz.Layout.Within at hp ⊢; omega
  unfold nodeMem
  rw [read8_write64_out _ _ _ _ (o 24 (by omega)), read8_write64_out _ _ _ _ (o 16 (by omega)),
    read8_write64_out _ _ _ _ (o 8 (by omega)), read8_write64_out _ _ _ _ (by
      have := o 0 (by omega); rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this)]

section
variable {e : Env} {m : Bytes} {a : Args}

theorem fperm (A : Adm e m a) {t : State} {W : BitVec 64 → Prop} (c : Ctx e.base e.sha (s0 e.state) F18 W t)
    {k : Nat} (hk : k + 8 ≤ 208) :
    t.mem.canRead (S0 e.state + BitVec.ofNat 64 k) 8 = true ∧
      t.mem.canWrite (S0 e.state + BitVec.ofNat 64 k) 8 = true := by
  have q : ∀ j, j < 8 → (s0 e.state).mem.canRead (S0 e.state + BitVec.ofNat 64 k + BitVec.ofNat 64 j) 1 = true ∧
      (s0 e.state).mem.canWrite (S0 e.state + BitVec.ofNat 64 k + BitVec.ofNat 64 j) 1 = true := by
    intro j hj
    have e1 : S0 e.state + BitVec.ofNat 64 k + BitVec.ofNat 64 j =
        e.state.sp + (0 - BitVec.ofNat 64 208) + BitVec.ofNat 64 (k + j) := by
      rw [S0_eq', BitVec.add_assoc, ofNat_add64]
    rw [m0_eq, enter_canWrite, e1]
    have sp := A.stackPerm _ (frame_byte A (k := k + j) (by omega))
    exact ⟨enter_canRead _ _ _ _ 1 sp.1, sp.2⟩
  have h1 := canRead_range t.mem (S0 e.state + BitVec.ofNat 64 k) 8 0 8 (le_refl _) fun j hj => by rw [(c.keep _).1]; exact (q j hj).1
  have h2 := canWrite_range t.mem (S0 e.state + BitVec.ofNat 64 k) 8 0 8 (le_refl _) fun j hj => by rw [(c.keep _).2]; exact (q j hj).2
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- A local doubleword lies in `Wall`. -/
theorem fwall (A : Adm e m a) {k : Nat} (h1 : 96 ≤ k) (hk : k + 8 ≤ 208) :
    ∀ p, Within (S0 e.state + BitVec.ofNat 64 k) 8 p → Wall e m a p := by
  intro p hp
  have q := (within_S0 A hk p).mp hp
  exact Or.inr (Or.inr ((within_S0 A (c := 96) (n := 112) (by omega) p).mpr ⟨by omega, by omega⟩))

/-- A store to a local other than the pass word keeps `Cr`. -/
theorem Cr.fstore (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {t u : State}
    (c : Cr e m a P lv w i s used acc t) (cu : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u)
    {k : Nat} (h1 : 96 ≤ k) (hk : k + 8 ≤ 208) (hk2 : k + 8 ≤ 152 ∨ 160 ≤ k) {v : BitVec 64}
    (mem : u.mem = t.mem.write64 (S0 e.state + BitVec.ofNat 64 k) v)
    (rg : ∀ j, u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) : Cr e m a P lv w i s used acc u := by
  have hf := (scr_fit he).1
  obtain ⟨l1, l2, l3⟩ := st_fit c.st
  have wg := work_ge he c.st
  refine Cr.of_same he A c cu (fun j _ _ => rg j) (fun p hp => ?_)
  rw [mem]
  apply read8_write64_out
  intro hw
  rcases hp with hp | hp | hp
  · exact prot_frame he A big c.head c.usedLe hk hk2 hw hp
  · exact notStack A (Or.inr (Or.inr (by unfold scratchBytes; unfold Ssz.Layout.Within at hp ⊢; omega)))
      (frame_within A hk hw)
  · exact notStack A (Or.inr (Or.inr (by unfold scratchBytes; unfold Ssz.Layout.Within at hp ⊢; omega)))
      (frame_within A hk hw)

/-- The pass word under `Cr`. -/
theorem Cr.pass_ok (A : Adm e m a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {t : State}
    (c : Cr e m a P lv w i s used acc t) :
    t.mem.canRead (t.sp + 0x98#64) 8 = true ∧ t.sp + 0x98#64 = S0 e.state + BitVec.ofNat 64 152 ∧
      t.mem.read64 (t.sp + 0x98#64) = BitVec.ofNat 64 P := by
  have hsp : t.sp = S0 e.state := c.ctx.sp
  rw [hsp]
  exact ⟨(fperm A c.ctx (k := 152) (by omega)).1, rfl, c.pass⟩

end

end Ssz.ARM64.ssz_build_proof
