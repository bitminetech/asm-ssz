import SszProofs.RISCV64.ssz_deserialize_size.Cases

/-! Reads from the state `out` after the callee: the cursor words, `ctx.end`, descriptor words,
and the bytes the run leaves unchanged. -/

namespace Ssz.RISCV64.ssz_deserialize_size

open Crypto.RISCV64
open Ssz.Contract.DeserializeSize
open Ssz.Layout
open Ssz.RISCV64 (Op localAt Event runCall routineBase)
open Ssz.RISCV64.VL
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites leaveAcc)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt Away)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} {xn : List (Addr × Addr)} {J : Nat}
  {out : CPU} {trace : List Event} {e' : Env} (g : Good base e m a P) (C : CallFacts e m a P) (hx : XN P xn)
  (O : Out base e m a P xn J out trace e')
include g C hx O

theorem Out.cstk {q : Addr} (hq : Machine.stack cBound e' q) : Machine.stack bound e q := by
  unfold Machine.stack cBound at hq
  rw [O.e2] at hq; unfold spc at hq
  rw [stk_iff g C]; have := spBig C; generalize P.sp = sp at *; bv_omega

theorem Out.agree (p : Addr) (hs : ¬Machine.stack bound e p) : out.mem.read8 p = mcOf base e a P xn p :=
  O.mem p (fun h => hs (loc_stack g C (within_sub (y := slN P) (k := 48) (by omega) (by omega) h)))
    (fun h => hs (Out.cstk g C hx O h))

theorem Out.unch (p : Addr) (hw : ¬writable m a p) (hs : ¬Machine.stack bound e p) : out.mem.read8 p = m p := by
  rw [Out.agree g C hx O p hs]
  refine mc_eq g C hx p hs fun hc => hw (scr_w g C ?_)
  have sF := C.sF; have sbig := C.big; unfold scr at sF sbig
  unfold Within scratchSize; omega

theorem Out.read64 {y : Nat} (hy : ∀ i < 8, ¬Machine.stack bound e (ofN y + ofN i)) :
    out.mem.read64 (ofN y) = (writes e.cpu.mem (WN base e a P xn)).read64 (ofN y) := by
  apply Ssz.RISCV64.Bytes.read64_eq
  intro i hi
  rw [Out.agree g C hx O _ (hy i hi)]; rfl

/-- A cursor word of the call (`k = 32`: `pos`, `k = 40`: `next`). -/
theorem Out.cur {k v : Nat} (hk : k = 32 ∨ k = 40) (Hv : HoldsU64 (fun p => out.mem.read8 p) (slN P + k) v) :
    (spc P + ofN k).toNat % 8 = 0 ∧ out.mem.canRead (spc P + ofN k) 8 = true ∧
      out.mem.read64 (spc P + ofN k) = ofN v ∧ Q e m a (.read (spc P + ofN k) .double) := by
  have big := spBig C
  have sl := slN_eq g C
  have spA := C.spA
  have hx' : spc P + ofN k = ofN (slN P + k) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_of (by rw [sl]; omega), sl]; unfold spc; generalize P.sp = sp at *; bv_omega
  have hk' : 32 ≤ k ∧ k ≤ 40 := by omega
  have stk : ∀ i, i < 8 → Machine.stack bound e (spc P + ofN k + ofN i) := by
    intro i hi
    rw [stk_iff g C]; unfold spc; generalize P.sp = sp at *
    constructor <;> bv_omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hx', toNat_of (by rw [sl]; omega), sl]; omega
  · exact Ssz.RISCV64.Mem.canRead_from _ _ _ fun i hi => O.auth.read _ 1 ((g.adm.stackPerm _ (stk i hi)).1)
  · rw [hx']
    have := Ssz.RISCV64.ContractBridge.u64At_read64 (fun p => out.mem.read8 p) out.mem (fun _ => rfl) (slN P + k)
    apply BitVec.eq_of_toNat_eq
    rw [← this, Hv.2, toNat_of Hv.1]
  · apply Footprint.ok_read
    intro i hi hs
    exact absurd (stk i hi) hs

/-- `ctx.end` after the call. -/
theorem Out.ctxEnd (hcs : stP a P + cntP P < 2 ^ 64) :
    (ofN (a.scratch + 96) + 0x18).toNat % 8 = 0 ∧ out.mem.canRead (ofN (a.scratch + 96) + 0x18) 8 = true ∧
      out.mem.read64 (ofN (a.scratch + 96) + 0x18) = ofN (stP a P + cntP P) ∧
      Q e m a (.read (ofN (a.scratch + 96) + 0x18) .double) := by
  have sF := C.sF; have sbig := C.big; unfold scr at sF sbig
  have sA := C.sA
  have hadr : ofN (a.scratch + 96) + 0x18 = ofN (a.scratch + 120) := by addrEqS
  have nsb : ∀ i < 8, ¬Machine.stack bound e (ofN (a.scratch + 120) + ofN i) := by
    intro i hi hs
    rw [stk_iff g C, ← BitVec.ofNat_add] at hs
    exact C.ns (120 + i) (by omega) (by rw [show a.scratch + (120 + i) = a.scratch + 120 + i by omega]; exact hs)
  have wr : ∀ i < 8, writable m a (ofN (a.scratch + 120) + ofN i) := fun i hi => by
    rw [← BitVec.ofNat_add]
    refine scr_w g C ?_
    unfold Within scratchSize; rw [toNat_of (by omega)]; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hadr, toNat_of (by omega)]; omega
  · rw [hadr]
    exact Ssz.RISCV64.Mem.canRead_from _ _ _ fun i hi => O.auth.read _ 1 (g.adm.writePerm _ (wr i hi)).1
  · rw [hadr, Out.read64 g C hx O nsb]
    have := Ssz.RISCV64.ContractBridge.u64At_read64 (mcOf base e a P xn) (writes e.cpu.mem (WN base e a P xn))
      (fun _ => rfl) (a.scratch + 120)
    apply BitVec.eq_of_toNat_eq
    rw [← this, w_end C hx hcs, toNat_of hcs]
  · rw [hadr]
    exact Footprint.ok_read _ _ fun i hi _ _ => Or.inr (wr i hi)

/-- A descriptor word after the call. -/
theorem Out.desc {x : Nat} (hr : ReadOk m a x) (hA : Away (WN base e a P xn) (ofN x)) {ad : Addr} (hd : ad = ofN x) :
    ad.toNat % 8 = 0 ∧ out.mem.canRead ad 8 = true ∧ out.mem.read64 ad = ofN (u64At m x) ∧
      Q e m a (.read ad .double) := by
  obtain ⟨l, c, v, q⟩ := ldOk g.adm hr hA hd
  have nsb : ∀ i < 8, ¬Machine.stack bound e (ofN x + ofN i) := fun i hi => by
    rw [← BitVec.ofNat_add]; exact notStack g.adm (hr.rd i hi)
  subst hd
  exact ⟨l, O.auth.read _ 8 c, by rw [Out.read64 g C hx O nsb]; exact v, q⟩

end

end Ssz.RISCV64.ssz_deserialize_size
