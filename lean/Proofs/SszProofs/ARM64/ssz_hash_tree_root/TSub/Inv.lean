import SszProofs.ARM64.ssz_hash_tree_root.TDefs
import SszProofs.ARM64.ssz_hash_tree_root.TSub.SetupC

/-!
The memory facts every state of the two loops of `ssz_subtree_root` keeps (`Inv`): the
level a level of its value, the work size word, the leaf work's size word (a level that
is not packed), the leaf work address at SP + 112, and the frontier slots `Fr`.

`FL`: the registers the loops hold fixed (X18 to X25, X27, X28); callees keep them.
-/

namespace Ssz.ARM64.ssz_subtree_root.T

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- The registers the loops hold fixed. -/
def FL (n : Nat) : Bool := n == 18 || n == 19 || n == 20 || n == 21 || n == 22 || n == 23 || n == 24 || n == 25 ||
  n == 27 || n == 28

theorem fl_kept : ∀ j : BitVec 5, FL j.toNat = true → Kept j := by
  intro j h
  simp only [FL, Bool.or_eq_true, beq_iff_eq] at h
  unfold Kept; omega

theorem fl18 : ∀ n, F18 n = true → FL n = true := by
  intro n h; simp only [F18, beq_iff_eq] at h; subst h; rfl

abbrev slot (a : SubtreeRoot.Args) (j : Nat) : Nat := subtreeSlotAt a.work j

/-- The memory facts of the loops. -/
structure Inv (e : Env) (m : Bytes) (a : SubtreeRoot.Args) (t : State) (Fr : Frontier) : Prop where
  walk : WalkOf m (valueLevel (SubtreeRoot.D m a) m a.node a.slot) (levelAt (fun p => t.mem.read8 p) a.level)
  wsz : workSize (fun p => t.mem.read8 p) a.work = workSize m a.work
  lwz : (SubtreeRoot.L m a).mode ≠ modePacked → HoldsU64 (fun p => t.mem.read8 p) (lw m a) (lws m a)
  l112 : t.mem.read64 (S0 e.state + 112#64) = BitVec.ofNat 64 (lw m a)
  fr : ∀ i, i ≤ dp m a → rootAt (fun p => t.mem.read8 p) (slot a i) = Fr i

section
variable {e : Env} {m : Bytes} {a : SubtreeRoot.Args}

/-- The caller's reads it may not write are as at entry. -/
theorem kept_of_ctx (he : SubtreeRoot.entry m a) (A : Adm e m a) {t : State}
    (c : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t) :
    Ssz.Proofs.Reference.CallSite.SubtreeCall.Kept m (fun p => t.mem.read8 p) a := by
  intro p hr hw
  have ns := notStack A (Or.inl hr)
  show t.mem.read8 p = m p
  rw [c.same p (fun h => hw (ws_contract he A (Or.inl hr) h)), m0_byte he A ns]

theorem byte_addr {b n i : Nat} (hi : i < n) (hf : b + n ≤ 2 ^ 64) : Ssz.Layout.Within b n (addr (b + i)) := by
  unfold Ssz.Layout.Within addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

/-- `Inv` from the bytes a step or a callee keeps. -/
theorem inv_of_same (he : SubtreeRoot.entry m a) {t g : State} {Fr : Frontier} (I : Inv e m a t Fr)
    (same : ∀ p, (Ssz.Layout.Within a.work (hN m a - a.work) p ∨ Within (S0 e.state + 112#64) 8 p) →
      g.mem.read8 p = t.mem.read8 p)
    (walk : WalkOf m (valueLevel (SubtreeRoot.D m a) m a.node a.slot) (levelAt (fun p => g.mem.read8 p) a.level))
    (lwz : (SubtreeRoot.L m a).mode ≠ modePacked → HoldsU64 (fun p => g.mem.read8 p) (lw m a) (lws m a)) :
    Inv e m a g Fr := by
  obtain ⟨w8, hW, hhN, hlw, hlws, lw8, _⟩ := nums he
  have hsz : sz m a = workSize m a.work := rfl
  have hd := dp_le he
  refine ⟨walk, ?_, lwz, ?_, ?_⟩
  · rw [← I.wsz]
    apply u64At_same
    intro i hi
    exact same _ (Or.inl (byte_addr (by rw [hhN]; omega) (by omega)))
  · rw [← I.l112]
    exact read64_congr fun i hi => same _ (Or.inr (within_offset _ i 8 hi (by omega)))
  · intro i hi
    rw [← I.fr i hi]
    apply rootAt_congr
    intro k hk
    have hk' : slot a i + k = a.work + (8 + 32 * i + k) := by
      show subtreeSlotAt a.work i + k = _; unfold subtreeSlotAt; omega
    rw [hk']
    exact same _ (Or.inl (byte_addr (by rw [hhN]; omega) (by omega)))

/-- A store of 8 bytes at a local other than SP + 112 keeps `Inv`. -/
theorem local_disj {S p : BitVec 64} (hS : S.toNat + 128 ≤ 2 ^ 64) {c : Nat} (hc : c = 96 ∨ c = 104 ∨ c = 120)
    (h1 : Within (S + BitVec.ofNat 64 c) 8 p) (h2 : Within (S + 112#64) 8 p) : False := by
  unfold Within at h1 h2
  rcases hc with rfl | rfl | rfl <;> bv_omega

theorem inv_local (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a) {t g : State} {Fr : Frontier} (I : Inv e m a t Fr)
    {c : Nat} (hc : c = 96 ∨ c = 104 ∨ c = 120) {v : BitVec 64}
    (hg : g.mem = t.mem.write64 (S0 e.state + BitVec.ofNat 64 c) v) : Inv e m a g Fr := by
  obtain ⟨w8, hW, hhN, hlw, hlws, lw8, _⟩ := nums he
  have hsz : sz m a = workSize m a.work := rfl
  have r := room he A
  have notS : ∀ p, Within (S0 e.state + BitVec.ofNat 64 c) 8 p → stack e p := fun p hp =>
    frame_within he A (c := c) (k := 8) (by omega) hp
  have wk : ∀ p, Ssz.Layout.Within a.work (sz m a) p → g.mem.read8 p = t.mem.read8 p := by
    intro p hp
    rw [hg, read8_write64_out _ _ _ _ (fun h => notStack A (Or.inr (Or.inr (Or.inl hp))) (notS p h))]
  have lv : ∀ p, Ssz.Layout.Within a.level levelSize p → g.mem.read8 p = t.mem.read8 p := by
    intro p hp
    rw [hg, read8_write64_out _ _ _ _ (fun h => notStack A (Or.inl (Or.inr (Or.inl hp))) (notS p h))]
  have hF := level_fit he
  refine inv_of_same he I (fun p hp => ?_) ?_ ?_
  · rcases hp with hp | hp
    · exact wk p (by unfold Ssz.Layout.Within at hp ⊢; rw [hhN] at hp; omega)
    · rw [hg, read8_write64_out]
      intro h
      exact local_disj (by rw [S0_toNat r.1]; omega) hc h hp
  · rw [levelAt_same (m₁ := fun p => t.mem.read8 p) (fun i hi => lv _ (byte_addr (by unfold levelSize; omega)
      (by unfold levelSize; omega)))]
    exact I.walk
  · intro hm
    have h := I.lwz hm
    refine ⟨h.1, ?_⟩
    rw [← h.2]
    apply u64At_same
    intro i hi
    have := lws_ge he hz hm
    apply wk
    unfold Ssz.Layout.Within addr
    rw [hlw, hhN] at hlws
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

end

end Ssz.ARM64.ssz_subtree_root.T
