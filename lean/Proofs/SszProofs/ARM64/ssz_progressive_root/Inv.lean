import SszProofs.ARM64.ssz_progressive_root.Search

/-!
The memory facts every state of the second loop of `ssz_progressive_root` keeps (`Inv`): the
level a level of its value, and the work size word as at entry.
-/

namespace Ssz.ARM64.ssz_progressive_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- Equal little endian numbers are equal bytes. -/
theorem sameBytes_of_u64 {m m' : Bytes} {a : Nat} (h : u64At m' a = u64At m a) : SameBytes m m' a 8 := by
  intro i hi
  have e : (byteAt m' (a + i)).toNat = (byteAt m (a + i)).toNat := by
    rw [← Ssz.Proofs.Reference.MerklePacked.readLE_byte m' 8 a i hi,
      ← Ssz.Proofs.Reference.MerklePacked.readLE_byte m 8 a i hi]
    exact congrArg (fun n => (n >>> (8 * i)) % 256) h
  exact BitVec.eq_of_toNat_eq e

/-- The memory facts of the loop. -/
structure Inv (e : Env) (m : Bytes) (a : ProgressiveRoot.Args) (t : State) : Prop where
  walk : WalkOf m (valueLevel (ProgressiveRoot.D m a) m a.node a.slot) (levelAt (fun p => t.mem.read8 p) a.level)
  wsz : workSize (fun p => t.mem.read8 p) a.work = workSize m a.work

section
variable {e : Env} {m : Bytes} {a : ProgressiveRoot.Args}

/-- The caller's reads it may not write are as at entry. -/
theorem kept_of_ctx (he : ProgressiveRoot.entry m a) (A : Adm e m a) {t : State}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t) :
    ∀ p, ProgressiveRoot.readable m a p → ¬ProgressiveRoot.writable m a p → (fun p => t.mem.read8 p) p = m p := by
  intro p hr hw
  have ns := notStack A (Or.inl hr)
  show t.mem.read8 p = m p
  rw [c.same p (fun h => hw (ws_contract he A (Or.inl hr) h)), m0_byte he A ns]

theorem work_w8 (he : ProgressiveRoot.entry m a) : 8 ≤ workSize m a.work := by
  obtain ⟨hx, hL, _, _, _, _, _, _, ⟨_, hneed, _⟩, _⟩ := he
  have hi : a.node < (descriptorAt m a.desc).nodesCount := hL.1.1
  have h := Ssz.Proofs.Reference.SubtreeContract.own_le_need m a.desc a.node hx.1 hi
  unfold Ssz.Reference.subtreeOwnBytes at h
  have : workNeed (descriptorAt m a.desc) a.node ≤ workSize m a.work := hneed
  omega


theorem work_w8_fit (he : ProgressiveRoot.entry m a) : a.work + 8 ≤ 2 ^ 64 := by
  have := (Ssz.Proofs.Reference.CallSite.Bounds.prog_shaWork he).2
  have := work_w8 he
  omega

theorem byte_addr {b n i : Nat} (hi : i < n) (hf : b + n ≤ 2 ^ 64) : Ssz.Layout.Within b n (addr (b + i)) := by
  unfold Ssz.Layout.Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

/-- `Inv` from the bytes a step or a callee keeps. -/
theorem inv_of_same (he : ProgressiveRoot.entry m a) {t g : State} (I : Inv e m a t)
    (same : ∀ p, Ssz.Layout.Within a.work 8 p → g.mem.read8 p = t.mem.read8 p)
    (walk : WalkOf m (valueLevel (ProgressiveRoot.D m a) m a.node a.slot) (levelAt (fun p => g.mem.read8 p) a.level)) :
    Inv e m a g := by
  refine ⟨walk, ?_⟩
  rw [← I.wsz]
  apply u64At_same
  intro i hi
  exact same _ (byte_addr (b := a.work) hi (by have := (work_w8_fit he); omega))

/-- The work size word is the one of the entry, as bytes. -/
theorem wsz_bytes {t : State} (I : Inv e m a t) : SameBytes m (fun p => t.mem.read8 p) a.work 8 :=
  sameBytes_of_u64 I.wsz

/-- A store of 8 bytes at SP + 96 or SP + 104 keeps `Inv`. -/
theorem inv_local (he : ProgressiveRoot.entry m a) (A : Adm e m a) {t g : State} (I : Inv e m a t)
    {c : Nat} (hc : c = 96 ∨ c = 104) {v : BitVec 64}
    (hg : g.mem = t.mem.write64 (S0 e.state + BitVec.ofNat 64 c) v) : Inv e m a g := by
  have notS : ∀ p, Within (S0 e.state + BitVec.ofNat 64 c) 8 p → stack e p := fun p hp =>
    frame_within he A (c := c) (k := 8) (by omega) hp
  have w8 := work_w8 he
  have hF : a.level + levelSize ≤ 2 ^ 64 := he.2.2.2.1
  refine inv_of_same he I (fun p hp => ?_) ?_
  · rw [hg, read8_write64_out _ _ _ _ (fun h => notStack A (Or.inr (Or.inr (Or.inl (by
      unfold Ssz.Layout.Within at hp ⊢; omega)))) (notS p h))]
  · have hl : levelAt (fun p => g.mem.read8 p) a.level = levelAt (fun p => t.mem.read8 p) a.level :=
      levelAt_same (fun i hi => by
        show g.mem.read8 _ = t.mem.read8 _
        rw [hg, read8_write64_out _ _ _ _ (fun h => notStack A (Or.inl (Or.inr (Or.inl (byte_addr (b := a.level) (n := levelSize) (i := i) (by unfold levelSize; omega)
        (by have := hF; omega))))) (notS _ h))])
    rw [hl]; exact I.walk

end

end Ssz.ARM64.ssz_progressive_root
