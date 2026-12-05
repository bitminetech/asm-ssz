import SszProofs.ARM64.ssz_build_proof.Enter
import SszProofs.ARM64.ssz_build_proof.Steps

/-!
`ssz_build_proof`: run pieces (`Piece n t u`: a good event list of at most `n` events from
`t` to `u`), the `OwnOk` of the loop's accesses (`ok_rdw`, `ok_wrw`), and the end of a run
at a status label under `Ctx` with `Wall` (`refuse_wall`).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- A run piece from `t` to `u`: its events are good and at most `n`. -/
def Piece (e : Env) (m : Bytes) (a : Args) (n : Nat) (t u : State) : Prop :=
  ∃ L, Seg e.base e.sha (ret e) t u L ∧ GoodB e m a L ∧ L.length ≤ n

section
variable {e : Env} {m : Bytes} {a : Args}

theorem Piece.trans {n k : Nat} {t u v : State} (h1 : Piece e m a n t u) (h2 : Piece e m a k u v) :
    Piece e m a (n + k) t v := by
  obtain ⟨L1, s1, g1, l1⟩ := h1
  obtain ⟨L2, s2, g2, l2⟩ := h2
  exact ⟨L1 ++ L2, s1.trans s2, g1.append g2, by simp only [List.length_append]; omega⟩

theorem Piece.mono {n k : Nat} {t u : State} (h : Piece e m a n t u) (hk : n ≤ k) : Piece e m a k t u := by
  obtain ⟨L, s, g, l⟩ := h
  exact ⟨L, s, g, by omega⟩

theorem Piece.nil (t : State) : Piece e m a 0 t t :=
  ⟨[], Seg.nil t, good_of_own (fun ev h => absurd h (by simp)), le_refl _⟩

theorem Piece.one {t u : State} {ev : Event} (s : Seg e.base e.sha (ret e) t u [ev]) (ok : OK e m a ev) :
    Piece e m a 1 t u :=
  ⟨[ev], s, good_of_own (fun ev' h => by simp only [List.mem_cons, List.mem_nil_iff, or_false] at h; rw [h]; exact ok),
    le_refl _⟩

/-- A read of a writable doubleword. -/
theorem ok_rdw (A : Adm e m a) {base : BitVec 64} {o : Nat} {N : Nat} (hN : N + 8 ≤ 2 ^ 64)
    (h : ∀ p, Ssz.Layout.Within N 8 p → writable m a p) :
    OK e m a (aev base o (S0 e.state) false (BitVec.ofNat 64 N)) :=
  ownOk_aev (S0_dist A) fun p hp =>
    Or.inr (Or.inr ⟨fun h => absurd h (by decide), fun _ => Or.inr (h p ((within_nat_iff hN p).mp hp))⟩)

/-- A write of a writable doubleword. -/
theorem ok_wrw (A : Adm e m a) {base : BitVec 64} {o : Nat} {N : Nat} (hN : N + 8 ≤ 2 ^ 64)
    (h : ∀ p, Ssz.Layout.Within N 8 p → writable m a p) :
    OK e m a (aev base o (S0 e.state) true (BitVec.ofNat 64 N)) := ok_wr A hN h

/-- The permissions of a writable doubleword under `Ctx`. -/
theorem perm8 (A : Adm e m a) {t : State} {W : BitVec 64 → Prop} (c : Ctx e.base e.sha (s0 e.state) F18 W t)
    {N : Nat} (hw : ∀ k, k < 8 → writable m a (BitVec.ofNat 64 (N + k))) :
    t.mem.canRead (BitVec.ofNat 64 N) 8 = true ∧ t.mem.canWrite (BitVec.ofNat 64 N) 8 = true := by
  have q : ∀ k, k < 8 → (s0 e.state).mem.canRead (BitVec.ofNat 64 N + BitVec.ofNat 64 k) 1 = true ∧
      (s0 e.state).mem.canWrite (BitVec.ofNat 64 N + BitVec.ofNat 64 k) 1 = true := by
    intro k hk
    rw [m0_eq, enter_canWrite, Ssz.ARM64.ssz_hash_tree_root.ofNat_add64]
    exact ⟨enter_canRead _ _ _ _ 1 (A.writePerm _ (hw k hk)).1, (A.writePerm _ (hw k hk)).2⟩
  have h1 := canRead_range t.mem (BitVec.ofNat 64 N) 8 0 8 (le_refl _) fun k hk => by rw [(c.keep _).1]; exact (q k hk).1
  have h2 := canWrite_range t.mem (BitVec.ofNat 64 N) 8 0 8 (le_refl _) fun k hk => by rw [(c.keep _).2]; exact (q k hk).2
  rw [Ssz.ARM64.ssz_hash_tree_root.ofNat_add64, Nat.add_zero] at h1 h2
  exact ⟨h1, h2⟩

/-- A scratch doubleword from `scratch + 160` on is writable. -/
theorem scr_hi (he : entry m a) {N : Nat} (h1 : a.scratch + 160 ≤ N) (h2 : N + 8 ≤ a.scratch + scratchSize m a.scratch) :
    ∀ k, k < 8 → writable m a (BitVec.ofNat 64 (N + k)) := by
  have hf := (scr_fit he).1
  intro k hk
  right; unfold scratchBytes Ssz.Layout.Within; rw [toNat_ofNat_lt (by omega)]; omega

/-- A status label reached under `Ctx` with `Wall`: the rest of the run. -/
theorem refuse_wall (A : Adm e m a) {v : State} (cv : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) v)
    {o : Nat} {imm : BitVec 16} {off : BitVec 64}
    (pc : v.pc = e.base + BitVec.ofNat 64 o) (ho : HPlain o) (hb : HPlain (o + 4))
    (i0 : instrAt o = some (.moveWide .W64 .MOVZ (.gpr 0#5) imm 0)) (i1 : instrAt (o + 4) = some (.b off))
    (hd : BitVec.ofNat 64 (o + 4) + off = BitVec.ofNat 64 3232)
    (hres : result m a (imm.zeroExtend 64).toNat (fun p => v.mem.read8 p)) :
    ∃ fn L, Rest e m a 9 v fn L := by
  obtain ⟨fn, w, out⟩ := tail_status cv pc ho hb i0 i1 hd (al0 A)
    (frame_out A (fun p h => notStack A (Or.inr h))) (frame_perm A)
  refine ⟨fn, _, ⟨w, (good_pev2 A o (o + 4)).append (good_leave A), ?_,
    ⟨out.pc, out.sp, fun k h1 h2 => out.regs k h1 (by omega), out.x18⟩, ?_, ?_⟩⟩
  · simp only [List.length_append, List.length_cons, List.length_nil, leaveTrace]
    omega
  · rw [out.x0, out.mem]; exact hres
  · intro p hw hs
    rw [out.mem, cv.same p (notWr A (le_refl _) hw hs)]
    exact m0_byte A hs

end

end Ssz.ARM64.ssz_build_proof
