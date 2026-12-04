import SszProofs.RISCV64.ssz_serialize.Setup2b

/-! The header words of `serialized` at the second call: `offset` 24 and `count` the length. -/

namespace Ssz.RISCV64.ssz_serialize

open Crypto.RISCV64
open Ssz.Contract.Serialize
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) (W : WordFacts e m a P)
  (hp : P.nScr ≤ P.scr) {c0 : CPU} {len : Nat}
  (K1 : ∀ p, ¬Within (slN P + 32) 8 p → ¬Deep P p → c0.mem.read8 p = mcOf base e a P p) (h24 : 24 ≤ outSize m a)
include g W hp K1 h24

/-- A word of the header is apart from the `ctx.write` store and the cursor store. -/
theorem hdr_ap {j1 : Nat} (hj : j1 + 8 ≤ 24) :
    ∀ w ∈ [(ofN (a.scratch + 112), (1 : Addr)), (P.sp - ofN 112, ofN (a.serialized + 24))], ∀ j < 8,
      8 ≤ (ofN (a.serialized + j1) + ofN j - w.1).toNat := by
  have F := facts g.ent g.adm
  have big := spBig W
  obtain ⟨-, -, -, -, -, -, apS, -⟩ := g.ent
  have sF := W.C.sF; have sb := W.C.big; unfold scr at sF sb
  have oF := F.oF
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
  refine ⟨fun j hj8 => ?_, ?_⟩
  · rw [← BitVec.ofNat_add, BitVec.toNat_sub, toNat_of (by omega), toNat_of (by omega)]
    unfold Apart scratchSize at apS; omega
  · refine ap_sk big (by omega) (by omega) fun j hj8 hs => ?_
    have hw : writable m a (ofN (a.serialized + j1 + j)) := by
      left; unfold Within; rw [toNat_of (by omega)]; omega
    exact (g.adm.stackApart _ (by rw [stk_iff g W]; exact hs)).2.2 hw

theorem w2_h8 : u64At (mc2 c0 a P len) (a.serialized + 8) = 24 := by
  have F := facts g.ent g.adm
  have oF := F.oF
  rw [mc2_u64 g W hp K1 h24]
  unfold W2N
  rw [show ∀ x0 x1 x2 x3 : Addr × Addr, [x0, x1, x2, x3] = [] ++ x0 :: [x1, x2, x3] from fun _ _ _ _ => rfl,
    Ssz.RISCV64.Mem.writes_read64_at]
  · rfl
  · intro w hw
    simp only [List.mem_cons] at hw
    rcases hw with rfl | hw
    · intro j hj
      simp only
      rw [← BitVec.ofNat_add, BitVec.toNat_sub, toNat_of (by omega), toNat_of (by omega)]; omega
    · exact hdr_ap g W hp K1 h24 (j1 := 8) (by omega) w (by simpa using hw)

theorem w2_h16 (hl : len < 2 ^ 64) : u64At (mc2 c0 a P len) (a.serialized + 16) = len := by
  rw [mc2_u64 g W hp K1 h24]
  unfold W2N
  rw [show ∀ x0 x1 x2 x3 : Addr × Addr, [x0, x1, x2, x3] = [x0] ++ x1 :: [x2, x3] from fun _ _ _ _ => rfl,
    Ssz.RISCV64.Mem.writes_read64_at _ _ _ _ _ (hdr_ap g W hp K1 h24 (j1 := 16) (by omega))]
  exact toNat_of hl

end

end Ssz.RISCV64.ssz_serialize
