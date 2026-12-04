import SszProofs.RISCV64.ssz_value_level.Entry

/-! Every readable byte lies in the board's RAM window, so the packed bytes of a valid
slot's level are at most 2^32. -/

namespace Ssz.RISCV64.ssz_value_level

open Ssz.Contract.ValueLevel
open Ssz.RISCV64.Machine (Env)

local notation "ofN" => BitVec.ofNat 64

theorem perm_some (mem : Crypto.RISCV64.Memory) (p : Crypto.RISCV64.Addr) (hc : mem.canRead p 1 = true) :
    (mem.perm p).isSome = true := by
  cases hp : mem.perm p with
  | none =>
    have : mem.allPerm (·.r) p 1 = true := (Bool.and_eq_true _ _).mp hc |>.1
    simp [Arm64.Memory.allPerm, hp] at this
  | some _ => rfl

theorem ram_of_read {e : Env} {m : Bytes} {a : Args} (adm : Adm e m a) {p : Crypto.Baseline.Address}
    (h : Ssz.Contract.ValueLevel.readable m a p) : p.toNat < 0x100000000 := by
  have h1 := adm.readPerm p h
  have h2 := perm_some _ _ h1
  exact (adm.placed.ram p h2).2

set_option maxHeartbeats 4000000 in
/-- The packed bytes of the walk's level are at most 2^32. -/
theorem walk_small {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) {i : Nat}
    (F : DFacts m a i) (hp : (Ssz.Reference.valueLevelWalk (D m a) m i (slotRef m a)).mode = Ssz.Layout.modePacked) :
    (Ssz.Reference.valueLevelWalk (D m a) m i (slotRef m a)).b ≤ 2 ^ 32 := by
  have hk := Ssz.Proofs.Reference.ValueLevelWalk.kind_ne_zero m a.desc ent.1.1
  have hs := Ssz.Proofs.Reference.ValueLevelWalk.spineOk m a.desc ent.1.1
  rw [Ssz.Proofs.Reference.ValueLevelWalk.valueLevelWalk_eq (D m a) hk hs] at hp ⊢
  have sv := ent.2.2.2.2.1
  rw [nodeIndex_eq F] at sv
  obtain ⟨-, x, n, hx, hxa, hab, hsp⟩ := Ssz.Proofs.ValueCover.packed_cover (D m a) F.all m i (slotRef m a) sv hp
  generalize Ssz.Reference.valueLevel (D m a) m i (slotRef m a) = W at *
  by_contra hb
  have hq : Ssz.Layout.Within x n (ofN (W.a + W.b - 1)) := by
    unfold Ssz.Layout.Within; rw [toNat_of (by omega)]; omega
  have hr : Ssz.Contract.ValueLevel.readable m a (ofN (W.a + W.b - 1)) := by
    unfold Ssz.Contract.ValueLevel.readable
    have h3 := hsp _ hq
    rw [← nodeIndex_eq F] at h3
    exact Or.inr (Or.inr h3)
  have := ram_of_read adm hr
  rw [toNat_of (by omega)] at this
  omega

set_option maxHeartbeats 4000000 in
/-- A nested value lies in the RAM window. -/
theorem nested_small {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) {i : Nat}
    (F : DFacts m a i) (hf : (slotRef m a).form ≠ Ssz.Layout.formPlace) (hpos : 0 < Ssz.Layout.u64At m (slotRef m a).p)
    (hfit : (slotRef m a).p + Ssz.Layout.u64At m (slotRef m a).p ≤ 2 ^ 64) :
    (slotRef m a).p + Ssz.Layout.u64At m (slotRef m a).p ≤ 2 ^ 32 := by
  have hq : Ssz.Layout.Within (slotRef m a).p (Ssz.Layout.u64At m (slotRef m a).p)
      (ofN ((slotRef m a).p + Ssz.Layout.u64At m (slotRef m a).p - 1)) := by
    unfold Ssz.Layout.Within; rw [toNat_of (by omega)]; omega
  have h3 : Ssz.Contract.L0.slotSpan (D m a) m i (slotRef m a)
      (ofN ((slotRef m a).p + Ssz.Layout.u64At m (slotRef m a).p - 1)) := by
    unfold Ssz.Contract.L0.slotSpan; rw [if_neg hf]; exact hq
  rw [← nodeIndex_eq F] at h3
  have := ram_of_read adm (p := ofN ((slotRef m a).p + Ssz.Layout.u64At m (slotRef m a).p - 1)) (Or.inr (Or.inr h3))
  rw [toNat_of (by omega)] at this
  omega

end Ssz.RISCV64.ssz_value_level
