import SszProofs.X86_64.ssz_subtree_root.Loop4

/-! The leaf loop of `ssz_subtree_root` (label 20) against `leafLoop`: one turn (`leaf_turn`)
and the whole loop (`leaf_loop`), from RBP = `k` to RBP = `m` at 0x15e. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI ld cmpMI movR)
open Crypto.ARM64.Imported (DataAccess)

/-- The steps of one leaf turn outside the leaf call's `T`: 30 and at most 64 merge turns. -/
abbrev turnSteps (T : Nat) : Nat := 30 + T + 64 * mergeTurn

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem leaf_turn (T : Nat) (bL sbL : Bytes → Ssz.Contract.LevelLeaf.Args → Nat) (hL : LeafOk m a N T bL sbL)
    {u : Cpu} {k : Nat} {F : Frontier} {hv : ByteArray} (s : LSt e m a u k F hv)
    (pc : u.rip = pcAt e.link 0xc7) (hk : k < mm m a) :
    ∃ tr v n, SPiece e m a N u v tr n ∧ n ≤ turnSteps T ∧
      LSt e m a v (k + 1) (leafTurn (leafF m a) (lo0 m a) k F).1 (leafTurn (leafF m a) (lo0 m a) k F).2 ∧
      v.rip = pcAt e.link 0xc7 := by
  obtain ⟨tr1, s1, p1, l1, rip1⟩ := h.test20 s pc (by omega)
  rw [if_pos hk] at rip1
  obtain ⟨tr2, s2, n2, p2, hn2, l2, rip2, j2⟩ := h.leaf_part T bL sbL hL l1 rip1 hk
  obtain ⟨tr3, s3, n3, p3, hn3, m3, rip3, hd3⟩ := h.merge_loop 64 (k := k) (j := 0) rfl ⟨l2, j2⟩ rip2 hk
    (fun i hi => absurd hi (by omega))
  obtain ⟨_, k64⟩ := h.k_lt k hk
  obtain ⟨tr4, s4, p4, l4, rip4⟩ := h.store_part m3 rip3 hd3 (by omega)
  refine ⟨_, s4, _, ((p1.append p2).append p3).append p4, by unfold turnSteps; omega, l4, rip4⟩

theorem leaf_loop (T : Nat) (bL sbL : Bytes → Ssz.Contract.LevelLeaf.Args → Nat) (hL : LeafOk m a N T bL sbL)
    (n : Nat) : ∀ {u : Cpu} {k : Nat} {F : Frontier} {hv : ByteArray}, n + k = mm m a → LSt e m a u k F hv →
    u.rip = pcAt e.link 0xc7 →
    ∃ tr v q, SPiece e m a N u v tr q ∧ q ≤ n * turnSteps T + 2 ∧
      LSt e m a v (mm m a) (leafLoop (leafF m a) (lo0 m a) (mm m a) k F hv).1
        (leafLoop (leafF m a) (lo0 m a) (mm m a) k F hv).2 ∧ v.rip = pcAt e.link 0x15e := by
  induction n with
  | zero =>
    intro u k F hv hn s pc
    obtain ⟨tr1, s1, p1, l1, rip1⟩ := h.test20 s pc (by omega)
    rw [if_neg (by omega)] at rip1
    have e1 : leafLoop (leafF m a) (lo0 m a) (mm m a) k F hv = (F, hv) := by
      rw [leafLoop, if_neg (by omega)]
    rw [e1, show mm m a = k by omega]
    exact ⟨_, s1, 2, p1, by omega, l1, rip1⟩
  | succ n ih =>
    intro u k F hv hn s pc
    obtain ⟨tr1, s1, n1, p1, hn1, l1, rip1⟩ := h.leaf_turn T bL sbL hL s pc (by omega)
    obtain ⟨tr2, s2, n2, p2, hn2, l2, rip2⟩ := ih (k := k + 1) (by omega) l1 rip1
    have e1 : leafLoop (leafF m a) (lo0 m a) (mm m a) k F hv =
        leafLoop (leafF m a) (lo0 m a) (mm m a) (k + 1) (leafTurn (leafF m a) (lo0 m a) k F).1
          (leafTurn (leafF m a) (lo0 m a) k F).2 := by
      rw [leafLoop, if_pos (by omega)]
    rw [e1]
    refine ⟨_, s2, _, p1.append p2, ?_, l2, rip2⟩
    rw [Nat.succ_mul]; omega

end Setup

end Ssz.X86_64.ssz_subtree_root
