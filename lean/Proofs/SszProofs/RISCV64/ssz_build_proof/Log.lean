import SszProofs.RISCV64.ssz_build_proof.Ctx

/-! `ssz_build_proof`, offsets 0x1918 to 0x192a: `s8` := floor(log2 index) by the shift loop
at 0x191c, then `pass` := 0 at `sp + 0x38`. The end is label 30 of pass 0. -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_build_proof.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites)

local notation "ofN" => BitVec.ofNat 64

/-- `D`: floor(log2 index), the number of branch nodes. -/
abbrev dD (m : Bytes) (a : Args) : Nat := Nat.log2 (index m a)

theorem dD_lt (m : Bytes) (a : Args) : dD m a < 64 := by
  have h1 := u64_lt m a.gindex
  have h2 : index m a < 2 ^ 64 := h1
  unfold dD
  by_cases h0 : index m a = 0
  · rw [h0]; decide
  have h3 := Nat.log2_self_le h0
  by_contra hc
  have : 2 ^ 64 ≤ 2 ^ Nat.log2 (index m a) := Nat.pow_le_pow_right (by omega) (by omega)
  omega

/-- `RQ` with its step count rewritten. -/
theorem rqCast {Tr : Reg → Bool} {base : Addr} {c0 : CPU} {Q : Access → Prop}
    {N N' : Nat} {W W' : List (Addr × Addr)} {R R' : Regs} {A : List Access} {n n' : Nat}
    (h : RQ Tr base c0 Q N W R N' W' R' A n) (hn : n = n') : RQ Tr base c0 Q N W R N' W' R' A n' := by
  subst hn; exact h

section
variable {base : Addr} {c0 : CPU} {N k : Nat} {W : List (Addr × Addr)} {R : Regs}

theorem srliRv {dst x : Reg} {c : BitVec 6} {vx val : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.srli dst x c, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hx : R x = some vx) (he : vx >>> c.toNat = val) :
    Run Tr base c0 N W R (N + k) W (Function.update R dst (some val)) [.fetch (base + BitVec.ofNat 64 N) k] 1 := by
  rw [← he]; exact srliR listed hN even hd hd0 hx

end

theorem shr1 {n : Nat} (h : n < 2 ^ 64) (k : Nat) :
    BitVec.ofNat 64 (n / 2 ^ k) >>> (1 : BitVec 6).toNat = BitVec.ofNat 64 (n / 2 ^ (k + 1)) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.mod_eq_of_lt (by have := Nat.div_le_self n (2 ^ k); omega),
    Nat.mod_eq_of_lt (by have := Nat.div_le_self n (2 ^ (k + 1)); omega),
    Nat.div_div_eq_div_mul, Nat.pow_succ]
  rfl

theorem s8_succ (k : Nat) : ofN k - 1 + 0x1 = ofN (k + 1) - 1 := by
  rw [BitVec.ofNat_add]; generalize ofN k = x; bv_omega

theorem s8_fin (k : Nat) : ofN (k + 1) - 1 = ofN k := by
  rw [BitVec.ofNat_add]; generalize ofN k = x; bv_omega

/-- The view at the loop head with `k` shifts done. -/
def viewL (m : Bytes) (a : Args) (e : Env) (k : Nat) : Regs :=
  regsOf [(0, 0), (2, sp1 e), (19, ofN a.value), (20, ofN a.branch), (21, ofN a.scratch), (22, ofN (index m a)),
    (10, ofN a.type), (23, ofN (nd m a)), (9, ofN (a.scratch + 96)), (5, ofN (index m a / 2 ^ k)), (24, ofN k - 1)]

/-- The view at label 30: `viewX` and `s8 = D`. -/
def view30 (m : Bytes) (a : Args) (e : Env) : Regs :=
  regsOf [(0, 0), (2, sp1 e), (19, ofN a.value), (20, ofN a.branch), (21, ofN a.scratch), (22, ofN (index m a)),
    (10, ofN a.type), (23, ofN (nd m a)), (9, ofN (a.scratch + 96)), (24, ofN (dD m a))]

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {W : List (Addr × Addr)}

theorem hfq' : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k

set_option maxRecDepth 100000 in
/-- The loop start: `mv t0, s6`, `li s8, -1`. -/
theorem logStart : RQ Tr e.base e.cpu (Q b e m a) 0x1918 W (viewX m a e) 0x191c W (viewL m a e 0)
    [.fetch (e.base + ofN 0x1918) 2, .fetch (e.base + ofN 0x191a) 2] 2 := by
  have C0 : RQ Tr e.base e.cpu (Q b e m a) 0x1918 W (viewX m a e) 0x1918 W (viewX m a e) [] 0 :=
    ⟨Run.refl _ _ _, fun x hx => absurd hx List.not_mem_nil⟩
  have C := (C0.trans (q1 hfq' (mvR at_98 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hfq' (liR at_9a (by imgB) (by decide) rfl (by decide)))
  exact RQ.weaken C (by unfold viewL; rw [Nat.pow_zero, Nat.div_one]; wkr)

set_option maxRecDepth 100000 in
/-- One turn of the loop while bits remain. -/
theorem logTurn {k : Nat} (h : index m a / 2 ^ k ≠ 0) :
    RQ Tr e.base e.cpu (Q b e m a) 0x191c W (viewL m a e k) 0x191c W (viewL m a e (k + 1))
      [.fetch (e.base + ofN 0x191c) 4, .fetch (e.base + ofN 0x1920) 4, .fetch (e.base + ofN 0x1924) 2,
        .fetch (e.base + ofN 0x1926) 2] 4 := by
  have hn : index m a < 2 ^ 64 := u64_lt m a.gindex
  have hq : index m a / 2 ^ k < 2 ^ 64 := by have := Nat.div_le_self (index m a) (2 ^ k); omega
  have C0 : RQ Tr e.base e.cpu (Q b e m a) 0x191c W (viewL m a e k) 0x191c W (viewL m a e k) [] 0 :=
    ⟨Run.refl _ _ _, fun x hx => absurd hx List.not_mem_nil⟩
  have C := (((C0.trans (q1 hfq' (brF at_9c (by imgB) (by decide) rfl rfl
      (by rw [ssz_value_level.tk_eq' (x := index m a / 2 ^ k) hq]; exact decide_eq_false h)))).trans
    (q1 hfq' (srliRv at_a0 (by imgB) (by decide) rfl (by decide) rfl (shr1 hn k)))).trans
    (q1 hfq' (addiRv at_a4 (by imgB) (by decide) rfl (by decide) rfl (s8_succ k)))).trans
    (q1 hfq' (jumpR at_a6 (by imgB) (by decide) (T := 0x191c) (by decide)))
  exact RQ.weaken C (by unfold viewL; wkr)

/-- The loop ends when no bit remains. -/
theorem logEnd {k : Nat} (h : index m a / 2 ^ k = 0) :
    RQ Tr e.base e.cpu (Q b e m a) 0x191c W (viewL m a e k) 0x1928 W (viewL m a e k)
      [.fetch (e.base + ofN 0x191c) 4] 1 := by
  have hn : index m a < 2 ^ 64 := u64_lt m a.gindex
  have hq : index m a / 2 ^ k < 2 ^ 64 := by have := Nat.div_le_self (index m a) (2 ^ k); omega
  exact q1 hfq' (brT at_9c (by imgB) (by decide) rfl rfl
    (by rw [ssz_value_level.tk_eq' (x := index m a / 2 ^ k) hq]; exact decide_eq_true h) (by decide))

/-- The loop, from `k` shifts done to the end. -/
theorem logLoop (h0 : index m a ≠ 0) : ∀ d k, k + d = dD m a + 1 →
    ∃ A, RQ Tr e.base e.cpu (Q b e m a) 0x191c W (viewL m a e k) 0x1928 W (viewL m a e (dD m a + 1)) A (4 * d + 1) := by
  intro d
  induction d with
  | zero =>
    intro k hk
    have hk' : k = dD m a + 1 := by omega
    subst hk'
    refine ⟨_, logEnd ?_⟩
    exact Nat.div_eq_of_lt Nat.lt_log2_self
  | succ d ih =>
    intro k hk
    have hp : 2 ^ k ≤ index m a :=
      Nat.le_trans (Nat.pow_le_pow_right (by omega) (by unfold dD at hk; omega)) (Nat.log2_self_le h0)
    have hne : index m a / 2 ^ k ≠ 0 := by
      have := Nat.div_pos hp (Nat.two_pow_pos k); omega
    obtain ⟨A, R⟩ := ih (k + 1) (by omega)
    exact ⟨_, rqCast ((logTurn hne).trans R) (by omega)⟩

end

end Ssz.RISCV64.ssz_build_proof
