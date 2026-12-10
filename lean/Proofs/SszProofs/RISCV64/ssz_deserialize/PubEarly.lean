import SszProofs.RISCV64.ssz_deserialize.Cases

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64 Ssz.Contract.Deserialize Ssz.Layout
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Seg (Done)
open Ssz.RISCV64.SailRun (Placed)
open Ssz.RISCV64.FrameMacros (leaveAcc)
open Ssz.RISCV64.ssz_child_level (toNat_of)

local notation "ofN" => BitVec.ofNat 64
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- A readable word holds the same number in two memories that agree on readable bytes. -/
theorem u64_agree {m₁ m₂ : Bytes} {a : Args} {x : Nat} (h : ReadOk m₁ a x)
    (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) : u64At m₂ x = u64At m₁ x := by
  apply Ssz.Proofs.Reference.Frame.u64At_same
  apply Ssz.Proofs.Reference.Frame.sameBytes_of_agree _ h.fit
  intro p hp
  unfold Within at hp
  have hpe : p = ofN (x + (p.toNat - x)) := by
    apply BitVec.eq_of_toNat_eq; rw [toNat_of (by omega)]; omega
  rw [hpe]
  exact (agree _ (h.rd _ (by omega))).symm

/-- The public values of two entries that agree on the readable bytes are equal. -/
theorem pub_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (ent₁ : entry m₁ a)
    (hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2) (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    pubOf e₂ m₂ a = pubOf e₁ m₁ a := by
  have r8 := u64_agree (rd_desc ent₁ (k := 8) (by decide) (by decide)) agree
  have r40 := u64_agree (rd_desc ent₁ (k := 40) (by decide) (by decide)) agree
  have r24 := u64_agree (rd_desc ent₁ (k := 24) (by decide) (by decide)) agree
  have rs := u64_agree (rd_scr ent₁) agree
  have hnd : nd m₂ a = nd m₁ a := by unfold nd nOff rootI; rw [r8, r40]
  have n64 := u64_agree (rd_node ent₁ (k := 64) (by decide) (by decide)) agree
  have n24 := u64_agree (rd_node ent₁ (k := 24) (by decide) (by decide)) agree
  have n0 := u64_agree (rd_node ent₁ (k := 0) (by decide) (by decide)) agree
  have n32 := u64_agree (rd_node ent₁ (k := 32) (by decide) (by decide)) agree
  have b8 := u64_agree (rd_bl ent₁ (k := 8) (by decide) (by decide)) agree
  have b16 := u64_agree (rd_bl ent₁ (k := 16) (by decide) (by decide)) agree
  simp only [Nat.add_zero] at n0
  unfold pubOf nOff rootI fOff scr nScr nSsz nKind nMem bOff bCnt
  rw [hsp, r8, r40, r24, rs, hnd, n64, n24, n0, n32, b8, b16]

/-- Equal accesses, step counts and calls of two completed wrapper runs. -/
def TracePair (base : Addr) (e₁ e₂ : Env) : Prop :=
  ∃ t₁ t₂ A n cs, Done base e₁.cpu t₁ A n cs ∧ Done base e₂.cpu t₂ A n cs

section
variable {base : Addr} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {P : Pub}

/-- A local path to LEAVE has one trace for both admissible entries. -/
theorem finishPrePair (g₁ : Good base e₁ m₁ a P) (g₂ : Good base e₂ m₂ a P)
    {c k : Nat} {W : Env → Bytes → List (Addr × Addr)}
    (pre : RunG base a P 0x1e40 (fun _ _ => []) (fun e _ => view0 a e.cpu)
      0x203c W (fun _ _ => viewF P c) k) : TracePair base e₁ e₂ := by
  obtain ⟨A, n, _, H⟩ := pre
  have one : ∀ e m, Good base e m a P →
      ∃ t, Done base e.cpu t (A ++ leaveAcc base 0x203c P.sp) (n + 13) [] := by
    intro e m g
    obtain ⟨R, _⟩ := H e m g
    have C := facts g.ent g.adm
    have V := pubv g
    have placed : Placed base e.cpu.mem := g.base ▸ g.adm.placed
    obtain ⟨s, seg, st⟩ := R placed e.cpu (st0 g)
    have big : 160 ≤ P.sp.toNat := by rw [V.1]; have := C.sp; unfold bound at this; omega
    have spA : P.sp.toNat % 16 = 0 := by rw [V.1]; exact C.spA
    have canR : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canRead (P.sp - ofN j) 1 = true := by
      intro j h0 hj
      refine (g.adm.stackPerm _ ?_).1
      unfold Machine.stack bound
      rw [← V.1]
      generalize P.sp = sp at big
      bv_omega
    have s2 : s.reg 2 = spc P := st.known 2 _ rfl
    obtain ⟨t, dT, -⟩ := leaveRun placed seg.auth st.pc P.sp (by rw [s2]; rfl) big spA canR
    exact ⟨t, seg.done dT⟩
  obtain ⟨t₁, d₁⟩ := one e₁ m₁ g₁
  obtain ⟨t₂, d₂⟩ := one e₂ m₂ g₂
  exact ⟨t₁, t₂, _, _, [], d₁, d₂⟩

theorem tracePairSmall (g₁ : Good base e₁ m₁ a P) (g₂ : Good base e₂ m₂ a P)
    (hs : P.scr < P.nScr) : TracePair base e₁ e₂ :=
  finishPrePair g₁ g₂ (smallRun2 base a P hs)

theorem tracePairWrongLength (g₁ : Good base e₁ m₁ a P) (g₂ : Good base e₂ m₂ a P)
    (hp : P.nScr ≤ P.scr) (h0 : P.nSsz ≠ 0) (hg : ¬FixGo P) : TracePair base e₁ e₂ := by
  have hc : refCode P ≠ 0 := by unfold refCode; split <;> decide
  have hl : refCode P < 2 ^ 64 := by unfold refCode; split <;> decide
  exact finishPrePair g₁ g₂ ((refRun base a P hp h0 hg).trans (refTail base a P (refCode P) hc hl))

end

end Ssz.RISCV64.ssz_deserialize
