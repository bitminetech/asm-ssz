import SszProofs.RISCV64.ssz_subtree_root.PubAcc
import SszProofs.RISCV64.ssz_subtree_root.PubLeafF

/-! The two runs of `ssz_subtree_root` side by side.

- `Two e₁ e₂ u₁ v₁ u₂ v₂`: a segment of each run with the same accesses, steps and calls.
- `PC b e₁ e₂ m₁ m₂ a`: the two entries (same base and `sp`, memories that agree on `RdS`) and
  the public numbers they share (`dp`, `lo`, `cnt`, `mm`, the zero roots, the `sha` address,
  the `Level`).
- `keptS`: a descriptor, `Ctx`, zero-root or value byte keeps its entry value at every memory
  of the run.
- `LvEq a u₁ u₂`: the first 80 bytes of `level` are equal in the two states. -/

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.RISCV64 (routineBase Event runCall)
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.Mem (writes)
open Ssz.Proofs.Reference.Frame (AgreeOn sameBytes_of_agree levelAt_same u64At_same ctx_fields_frame)
open Ssz.Proofs.Reference.CallSite.SubtreeCall (leafArgs hashArgs)

local notation "ofN" => BitVec.ofNat 64

/-- A segment of each run with the same accesses, steps and calls. -/
def Two (e₁ e₂ : Env) (u₁ v₁ u₂ v₂ : CPU) : Prop :=
  ∃ A n cs, Seg e₁.base e₁.cpu.mem u₁ 0 v₁ 0 A n cs ∧ Seg e₂.base e₂.cpu.mem u₂ 0 v₂ 0 A n cs

section
variable {e₁ e₂ : Env}

theorem Two.trans {u₁ v₁ w₁ u₂ v₂ w₂ : CPU} (h : Two e₁ e₂ u₁ v₁ u₂ v₂) (h' : Two e₁ e₂ v₁ w₁ v₂ w₂) :
    Two e₁ e₂ u₁ w₁ u₂ w₂ := by
  obtain ⟨A, n, cs, g₁, g₂⟩ := h
  obtain ⟨A', n', cs', g₁', g₂'⟩ := h'
  exact ⟨_, _, _, g₁.trans g₁', g₂.trans g₂'⟩

theorem Two.of {u₁ v₁ u₂ v₂ : CPU} {A A' : List Access} {n : Nat} {cs cs' : List String}
    (g₁ : Seg e₁.base e₁.cpu.mem u₁ 0 v₁ 0 A n cs) (g₂ : Seg e₂.base e₂.cpu.mem u₂ 0 v₂ 0 A' n cs')
    (hA : A' = A) (hc : cs' = cs) : Two e₁ e₂ u₁ v₁ u₂ v₂ :=
  ⟨A, n, cs, g₁, by rw [← hA, ← hc]; exact g₂⟩

theorem Two.refl {u₁ u₂ : CPU} (h₁ : Ssz.RISCV64.Bytes.Auth e₁.cpu.mem u₁.mem)
    (h₂ : Ssz.RISCV64.Bytes.Auth e₂.cpu.mem u₂.mem) : Two e₁ e₂ u₁ u₁ u₂ u₂ :=
  ⟨[], 0, [], Seg.refl 0 h₁, Seg.refl 0 h₂⟩

/-- Two call segments whose callee traces have the same accesses, calls and length. -/
theorem Two.call {s₁ out₁ s₂ out₂ : CPU} {tr₁ tr₂ : List Event} {r : Ssz.RISCV64.Routine}
    (hB : e₁.base = e₂.base) (hpc : s₁.pc = s₂.pc)
    (g₁ : Seg e₁.base e₁.cpu.mem s₁ 0 out₁ 0 ([.fetch s₁.pc 4] ++ Machine.accesses tr₁) (1 + tr₁.length)
      (Machine.calleeName e₁.base (routineBase e₁.base r) :: Machine.calls e₁.base tr₁))
    (g₂ : Seg e₂.base e₂.cpu.mem s₂ 0 out₂ 0 ([.fetch s₂.pc 4] ++ Machine.accesses tr₂) (1 + tr₂.length)
      (Machine.calleeName e₂.base (routineBase e₂.base r) :: Machine.calls e₂.base tr₂))
    (T : SameT e₁.base tr₁ tr₂) : Two e₁ e₂ s₁ out₁ s₂ out₂ := by
  obtain ⟨Ta, Tc, Tl⟩ := T
  refine ⟨_, _, _, g₁, g₂.cast ?_ ?_ ?_⟩
  · show [Access.fetch s₂.pc 4] ++ Machine.accesses tr₂ = [Access.fetch s₁.pc 4] ++ Machine.accesses tr₁
    rw [hpc, Ta]
  · rw [Tl]
  · rw [← hB, Tc]

end

/-- The two entries. -/
structure PC (b : Nat) (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) : Prop where
  ent₁ : entry m₁ a
  ent₂ : entry m₂ a
  adm₁ : Adm b e₁ m₁ a
  adm₂ : Adm b e₂ m₂ a
  hb : 128 + 576 ≤ b
  hB : e₁.base = e₂.base
  hSP : e₁.cpu.reg 2 = e₂.cpu.reg 2
  ag : ∀ p, RdS m₁ a p → m₁ p = m₂ p

namespace PC
variable {b : Nat} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (P : PC b e₁ e₂ m₁ m₂ a)
include P

theorem sp1_eq : sp1 e₂ = sp1 e₁ := by unfold sp1; rw [P.hSP]

theorem L_eq : L m₂ a = L m₁ a := by
  have lF := (facts P.ent₁ P.adm₁).lF
  exact levelAt_same (sameBytes_of_agree (fun p hp => (P.ag p (Or.inr (Or.inl hp))).symm)
    (by omega))

theorem range_eq (o : Nat) (ho : o + 8 ≤ 16) : u64At m₂ (a.range + o) = u64At m₁ (a.range + o) := by
  have rF := (facts P.ent₁ P.adm₁).rF
  apply u64At_same
  intro i hi
  exact (P.ag _ (Or.inr (Or.inr (Or.inl ⟨by simp [addr]; rw [Nat.mod_eq_of_lt (by omega)]; omega,
    by simp [addr]; rw [Nat.mod_eq_of_lt (by omega)]; omega⟩)))).symm

theorem lo_eq : lo m₂ a = lo m₁ a := by
  have := P.range_eq 0 (by omega)
  simpa [Ssz.Contract.SubtreeRoot.lo, rangeLo] using this

theorem depth_eq : depth m₂ a = depth m₁ a := by
  have := P.range_eq 8 (by omega)
  simpa [Ssz.Contract.SubtreeRoot.depth, rangeDepth] using this

theorem dp_eq : dp m₂ a = dp m₁ a := P.depth_eq

theorem cnt_eq : cnt m₂ a = cnt m₁ a := by unfold cnt; rw [P.L_eq]

theorem mm_eq : mm m₂ a = mm m₁ a := by unfold mm; rw [P.cnt_eq, P.lo_eq, P.dp_eq]

theorem hN_eq : hN m₂ a = hN m₁ a := by unfold hN; rw [P.dp_eq]

theorem lw_eq : lw m₂ a = lw m₁ a := by unfold lw; rw [P.dp_eq]

theorem args_eq (x : Nat) : leafArgs m₂ a x = leafArgs m₁ a x := by
  unfold leafArgs; rw [P.depth_eq]

theorem hargs_eq (l r : Nat) : hashArgs m₂ a l r = hashArgs m₁ a l r := by
  unfold hashArgs; rw [P.depth_eq]

/-- The descriptor, zero roots and value span are the same sets in the two runs. -/
theorem shared :
    descriptorBytes m₂ a.desc = descriptorBytes m₁ a.desc ∧ ctxZero m₂ a.ctx = ctxZero m₁ a.ctx ∧
      slotSpan (descriptorAt m₂ a.desc) m₂ a.node a.slot = slotSpan (descriptorAt m₁ a.desc) m₁ a.node a.slot :=
  shared_same (ctx := a.ctx) P.ent₁.1.1 P.ent₁.2.1.1 (facts P.ent₁ P.adm₁).cF (fun p hp => P.ag p (Or.inl (Or.inl hp)))
    (fun p hp => P.ag p (Or.inl (Or.inr (Or.inl hp)))) (fun p hp => P.ag p (Or.inr (Or.inr (Or.inr hp))))

theorem zero_eq : ctxZero m₂ a.ctx = ctxZero m₁ a.ctx := P.shared.2.1

theorem sha_eq : ctxSha m₂ a.ctx = ctxSha m₁ a.ctx := by
  have cF := (facts P.ent₁ P.adm₁).cF
  unfold ctxSha
  apply u64At_same
  exact sameBytes_of_agree (fun p hp => (P.ag p (Or.inl (Or.inr (Or.inl (by
    have hp' : Within (a.ctx + 32) 8 p := hp
    unfold Within at hp'
    refine ⟨⟨by omega, by omega⟩, fun hh => ?_⟩
    unfold Within at hh
    omega))))).symm) (by omega)

end PC

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- A descriptor, `Ctx`, zero-root or value byte keeps its entry value. -/
theorem keptS (ent : entry m a) (adm : Adm b e m a) {M : Memory} (chg : Chg b e (writable m a) m M) {p : Address}
    (hp : descriptorBytes m a.desc p ∨ ctxRd a.ctx p ∨ Within (ctxZero m a.ctx) (65 * 32) p ∨
      slotSpan (D m a) m a.node a.slot p) : M.read8 p = m p := by
  rcases hp with hp | hp | hp | hp
  · exact keepR adm chg (Or.inl (Or.inl hp)) (notW ent (Or.inl hp))
  · have h64 : Within a.ctx 64 p := by have := hp.1; unfold Within at this ⊢; omega
    exact keepR adm chg (Or.inl (Or.inr (Or.inl h64))) (notW ent (Or.inr (Or.inl h64)))
  · exact keepR adm chg (Or.inl (Or.inr (Or.inr (Or.inr hp)))) (notW ent (Or.inr (Or.inr (Or.inr (Or.inl hp)))))
  · exact keepR adm chg (Or.inr (Or.inr (Or.inr hp))) (notW_span ent hp)

/-- The shared sets of a run memory are those of the entry memory. -/
theorem sharedM (ent : entry m a) (adm : Adm b e m a) {M : Memory} (chg : Chg b e (writable m a) m M) :
    descriptorBytes (fun p => M.read8 p) a.desc = descriptorBytes m a.desc ∧
      ctxZero (fun p => M.read8 p) a.ctx = ctxZero m a.ctx ∧
      slotSpan (descriptorAt (fun p => M.read8 p) a.desc) (fun p => M.read8 p) a.node a.slot =
        slotSpan (descriptorAt m a.desc) m a.node a.slot :=
  shared_same (ctx := a.ctx) ent.1.1 ent.2.1.1 (facts ent adm).cF
    (fun p hp => (keptS ent adm chg (Or.inl hp)).symm) (fun p hp => (keptS ent adm chg (Or.inr (Or.inl hp))).symm)
    (fun p hp => (keptS ent adm chg (Or.inr (Or.inr (Or.inr hp)))).symm)

end

/-- The first 80 bytes of `level` are equal in two states. -/
def LvEq (a : Args) (u₁ u₂ : CPU) : Prop :=
  ∀ i < 80, u₁.mem.read8 (addr (a.level + i)) = u₂.mem.read8 (addr (a.level + i))

theorem within_eq' {x n : Nat} {p : Address} (h : Within x n p) : ∃ i, i < n ∧ p = addr (x + i) := by
  unfold Within at h
  refine ⟨p.toNat - x, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  rw [show x + (p.toNat - x) = p.toNat by omega]
  simp [addr]

/-- A byte inside one 64-bit store depends only on the stored word. -/
theorem read8_one (M M' : Memory) (x v p : Addr) (h : (p - x).toNat < 8) :
    (writes M [(x, v)]).read8 p = (writes M' [(x, v)]).read8 p := by
  have e1 : ([(x, v)] : List (Addr × Addr)) = [] ++ [(x, v)] := rfl
  rw [e1, Ssz.RISCV64.Mem.writes_snoc, Ssz.RISCV64.Mem.writes_snoc, Ssz.RISCV64.Bytes.read8_write64,
    Ssz.RISCV64.Bytes.read8_write64]
  split
  · rfl
  · exfalso
    rename_i h1
    bv_omega

end Ssz.RISCV64.ssz_subtree_root
