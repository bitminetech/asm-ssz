import SszProofs.RISCV64.ssz_deserialize_size.FixCall

/-! The size store at the end of an accepted run. -/

namespace Ssz.RISCV64.ssz_deserialize_size

open Crypto.RISCV64
open Ssz.Contract.DeserializeSize
open Ssz.Layout
open Ssz.RISCV64 (Op localAt Event runCall routineBase)
open Ssz.RISCV64.VL
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites leaveAcc)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt Away)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} {xn : List (Addr × Addr)} {J : Nat}
  {out : CPU} {trace : List Event} {e' : Env} (g : Good base e m a P) (C : CallFacts e m a P)
  (O : Out base e m a P xn J out trace e')
include g C O

theorem szW (i : Nat) (hi : i < 8) : writable m a (ofN a.size + 0 + ofN i) := by
  have zF := (facts g.ent g.adm).zF
  left; unfold Within; rw [add0, ← BitVec.ofNat_add, toNat_of (by omega)]; omega

theorem szFacts :
    (ofN a.size + 0x0).toNat % 8 = 0 ∧ out.mem.canWrite (ofN a.size + 0x0) 8 = true ∧
      Q e m a (.write (ofN a.size + 0x0) .double) ∧
      (∀ v : Addr, ∀ w ∈ [(ofN a.size + 0x0, v)], ∀ k < 11, ∀ i < 8, 8 ≤ (slot P.sp k + ofN i - w.1).toNat) := by
  have F := facts g.ent g.adm
  have zF := F.zF
  have big := spBig C
  have stkN : ∀ q : Addr, 0 < (P.sp - q).toNat → (P.sp - q).toNat ≤ 4384 → Machine.stack bound e q := by
    intro q h1 h2; rw [stk_iff g C]; exact ⟨h1, h2⟩
  have nsz : ∀ j < 8, ¬(0 < (P.sp - ofN (a.size + j)).toNat ∧ (P.sp - ofN (a.size + j)).toNat ≤ 4384) := by
    intro j hj hs
    have hw := szW g C O j hj
    rw [add0, ← BitVec.ofNat_add] at hw
    exact (g.adm.stackApart _ (stkN _ hs.1 hs.2)).2.2 hw
  refine ⟨by rw [add0, toNat_of (by omega)]; exact F.zA, ?_, Footprint.ok_write _ _ fun i hi _ _ => szW g C O i hi, ?_⟩
  · rw [Ssz.RISCV64.Bytes.canWrite_of_perm O.auth.perm]
    exact Ssz.RISCV64.Mem.canWrite_from _ _ _ fun i hi => (g.adm.writePerm _ (szW g C O i hi)).2
  · intro v w hw k hk i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw
    exact sep_of zF (by omega) nsz k hk i hi

/-- After the size store: the stored word and the bytes left unchanged. -/
theorem szMem {t : CPU} {v : Nat} (hv : v < 2 ^ 64) (tm : t.mem = writes out.mem [(ofN a.size + 0x0, ofN v)])
    (hx : XN P xn) :
    HoldsU64 (fun p => t.mem.read8 p) a.size v ∧
      ∀ p, ¬writable m a p → ¬Machine.stack bound e p → t.mem.read8 p = m p := by
  have zF := (facts g.ent g.adm).zF
  refine ⟨⟨hv, ?_⟩, ?_⟩
  · rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ t.mem (fun _ => rfl), tm]
    show ((out.mem.write64 (ofN a.size + 0x0) (ofN v)).read64 (ofN a.size)).toNat = v
    rw [add0, Ssz.RISCV64.Bytes.read64_write64, toNat_of hv]
  · intro p hw hs
    rw [tm]
    show (out.mem.write64 (ofN a.size + 0x0) (ofN v)).read8 p = m p
    rw [Ssz.RISCV64.Bytes.read8_write64_outside _ _ _ _ ?_, Out.unch g C hx O p hw hs]
    by_contra hc; apply hw; left; unfold Within; rw [add0] at hc; bv_omega

end

end Ssz.RISCV64.ssz_deserialize_size
