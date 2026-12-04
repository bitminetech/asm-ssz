import SszProofs.X86_64.ssz_subtree_root.Blocks4

/-! The frame of `ssz_subtree_root`: the slots `fs e k = R - 120 + k` (R the entry RSP), their
reads after stores, and the memory facts the run keeps off the frame. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

theorem rq_store_other (M : Mem) (A B : Nat) (hA : A + 8 ≤ 2 ^ 64) (hB : B + 8 ≤ 2 ^ 64)
    (disj : A + 8 ≤ B ∨ B + 8 ≤ A) (v : Val) :
    (M.writeSize .q (nv A) v).readSize .q (nv B) = M.readSize .q (nv B) := by
  apply load_congr
  intro j hj
  rw [← BitVec.ofNat_add]
  exact store_nat_outside _ _ hA _ _ (by rw [toNat_ofNat_lt (by omega)]; omega)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem fs_val (k : Nat) (hk : k ≤ 120) : (fs e k).toNat = (e.cpu.regs.get .rsp).toNat - 120 + k := by
  have := h.room; have := h.big
  unfold fs; rw [toNat_ofNat_lt (by omega)]

theorem stack_sub (d : Val) (hd : 8 ≤ d.toNat ∧ d.toNat ≤ 128) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp - d + BitVec.ofNat 64 j) := by
  have := h.room; have := h.big
  rw [show e.cpu.regs.get .rsp - d = nv ((e.cpu.regs.get .rsp).toNat - d.toNat) by
    rw [← h.rsp_sub d.toNat (by omega)]; simp, nv_add, toNat_ofNat_lt (by omega)]
  apply h.stack_frame <;> rw [toNat_ofNat_lt (by omega)] <;> omega

theorem slot_other (M : Mem) (k k' : Nat) (hk : k ≤ 112) (hk' : k' ≤ 112) (ne : k + 8 ≤ k' ∨ k' + 8 ≤ k) (v : Val) :
    (M.writeSize .q (fs e k') v).readSize .q (fs e k) = M.readSize .q (fs e k) := by
  have := h.room; have := h.big
  exact rq_store_other M _ _ (by omega) (by omega) (by omega) v

/-- A store whose bytes are not stack bytes keeps every frame slot. -/
theorem slot_far (M : Mem) (A : Nat) (hA : A + 8 ≤ 2 ^ 64) (hn : ∀ j < 8, ¬stack e (nv (A + j))) (k : Nat)
    (hk : k ≤ 112) (v : Val) : (M.writeSize .q (nv A) v).readSize .q (fs e k) = M.readSize .q (fs e k) := by
  have := h.room; have := h.big
  apply rq_store_other M _ _ hA (by omega)
  by_contra c
  rcases Nat.lt_or_ge A ((e.cpu.regs.get .rsp).toNat - 120 + k) with q | q
  · apply hn ((e.cpu.regs.get .rsp).toNat - 120 + k - A) (by omega)
    apply h.stack_frame <;> rw [toNat_ofNat_lt (by omega)] <;> omega
  · apply hn 0 (by omega)
    apply h.stack_frame <;> rw [toNat_ofNat_lt (by omega)] <;> omega

/-- A store into the frame keeps every byte off the stack. -/
theorem store_fs_off (M : Mem) (k : Nat) (hk : k ≤ 112) (v : Val) (p : Val) (ns : ¬stack e p) :
    (M.writeSize .q (fs e k) v).read p = M.read p := by
  have := h.room; have := h.big
  have hp := (h.stack_iff p).not.mp ns
  exact store_nat_outside _ _ (by omega) _ _ (by omega)

theorem saved_fs {M : Mem} (sv : Saved e M) (k : Nat) (hk : k ≤ 64) (v : Val) :
    Saved e (M.writeSize .q (fs e k) v) := by
  have := h.room; have := h.big
  intro p lo hi
  rw [store_nat_outside _ _ (by omega) _ _ (by omega)]
  exact sv p lo hi

theorem saved_far {M : Mem} (sv : Saved e M) (A : Nat) (hA : A + 8 ≤ 2 ^ 64)
    (hn : ∀ j < 8, ¬stack e (nv (A + j))) (v : Val) : Saved e (M.writeSize .q (nv A) v) := by
  have := h.room; have := h.big
  intro p lo hi
  rw [store_nat_outside _ _ hA _ _ ?_]
  · exact sv p lo hi
  by_contra c
  apply hn (p.toNat - A) (by omega)
  rw [show A + (p.toNat - A) = p.toNat by omega, show nv p.toNat = p by simp]
  exact h.stack_frame p (by omega) hi

end Setup

end Ssz.X86_64.ssz_subtree_root
