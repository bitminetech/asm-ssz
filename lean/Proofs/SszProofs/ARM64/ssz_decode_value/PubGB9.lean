import SszProofs.ARM64.ssz_decode_value.PubGB8
import SszProofs.Reference.DecodeWalkAgree

/-!
Public trace, group B: the dispatch at label 31 (5656 to 5796) for one run with its events, and the
tools that combine the two runs.

- `disp31_ev`: `ByteList` (kind 4) at 5664, `BitList` (kind 6) at 5800, else label 50 (6516).
- `pair_err`, `pair_at`: two runs that end alike (refused at 7212, or at 7052 with the same walk state)
  and the same events give `RestTwo`.
- `st_agree`: the accepted walk states of the two runs are equal.
- `enc_byte_agree`: the encoded bytes of the two memories are equal.
-/

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.Layout (u64At byteAt)
open Ssz.Reference (DState decStep decFinish)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The state at 7052 from `Acc`. -/
theorem AtOut.of_acc {e : Env} {m : Bytes} {a : Args} {u₀ v : State} {evs₀ L : List Event} {st : DState}
    (acc : Acc e m a u₀ evs₀ v L) (pc : v.pc = e.base + BitVec.ofNat 64 7052) (cur : CurAt m a v st) :
    AtOut e m a u₀ evs₀ L st :=
  ⟨v, acc.seg, ⟨acc.core, pc, cur⟩⟩

/-- Two runs that are refused alike with the same events. -/
theorem pair_err (T : TailErrN) {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
    {u₁ u₂ : State} {evs₁ evs₂ L₁ L₂ : List Event} {c : Nat}
    (o₁ : ErrOut e₁ m₁ a u₁ evs₁ L₁ c) (o₂ : ErrOut e₂ m₂ a u₂ evs₂ L₂ c) (hL : L₂ = L₁) :
    RestTwo e₁ e₂ u₁ u₂ := by
  subst hL
  obtain ⟨v₁, s₁, D₁⟩ := o₁
  obtain ⟨v₂, s₂, D₂⟩ := o₂
  exact (Two.of_eq s₁ s₂).rest (T e₁ e₂ m₁ m₂ a pr v₁ _ v₂ _ c D₁ D₂)

/-- Two runs at 7052 with the same walk state and events. -/
theorem pair_at {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (J : J288P e₁ e₂ m₁ m₂ a)
    {u₁ u₂ : State} {evs₁ evs₂ L₁ L₂ : List Event} {st : DState}
    (hstep : decStep (D m₁ a) m₁ (kid m₁ a) (endAddr m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (scope m₁ a)
      (st0 m₁ a) = decFinish (slotRef m₁ a) (.ok st))
    (o₁ : AtOut e₁ m₁ a u₁ evs₁ L₁ st) (o₂ : AtOut e₂ m₂ a u₂ evs₂ L₂ st) (hL : L₂ = L₁) :
    RestTwo e₁ e₂ u₁ u₂ := by
  subst hL
  obtain ⟨v₁, s₁, h₁⟩ := o₁
  obtain ⟨v₂, s₂, h₂⟩ := o₂
  exact (Two.of_eq s₁ s₂).rest (J v₁ _ v₂ _ st hstep h₁ h₂)

/-- The accepted state of the second run is that of the first. -/
theorem st_agree {m₁ m₂ : Bytes} {a : Args} (ra : RefAgree m₁ m₂ a) {x₁ x₂ : DState}
    (h₁ : decStep (D m₁ a) m₁ (kid m₁ a) (endAddr m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (scope m₁ a)
      (st0 m₁ a) = decFinish (slotRef m₁ a) (.ok x₁))
    (h₂ : decStep (D m₂ a) m₂ (kid m₂ a) (endAddr m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (scope m₂ a)
      (st0 m₂ a) = decFinish (slotRef m₂ a) (.ok x₂)) : x₂ = x₁ := by
  have h := step_of_agree ra h₁
  rw [h₂] at h
  have := Ssz.Proofs.Reference.DecodeAgree.decFinish_inj (slotRef m₂ a) h
  injection this

/-- The encoded bytes of the two memories are equal. -/
theorem enc_byte_agree {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
    {x : Nat} (h1 : pos m₁ a ≤ x) (h2 : x < endAddr m₁ a) : byteAt m₂ x = byteAt m₁ x := by
  have e63 : endAddr m₁ a ≤ 2 ^ 56 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := pr.he₁; exact h
  have hx : Ssz.Layout.Within (pos m₁ a) (endAddr m₁ a - pos m₁ a) (BitVec.ofNat 64 x) := by
    unfold Ssz.Layout.Within
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have := pr.ag _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hx)))))
  unfold byteAt Ssz.Layout.addr
  rw [← this]

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The dispatch of a part that is not a container. -/
theorem disp31_ev (he : entry m a) (A : Adm e m a)
    {u₀ u : State} {evs₀ L : List Event} {r b : Nat} {stp : DState} (core : Acc e m a u₀ evs₀ u L)
    (pc : u.pc = e.base + BitVec.ofNat 64 5656) (pr : PartRegs m a u r b) (cur : CurAt m a u stp) :
    ((nd m a).kind = Ssz.Layout.kindByteList ∧
      ∃ v, Acc e m a u₀ evs₀ v (L ++ [pev e.base 5656 (T0 e).sp, pev e.base 5660 (T0 e).sp]) ∧
        v.pc = e.base + BitVec.ofNat 64 5664 ∧ PartRegs m a v r b ∧ CurAt m a v stp) ∨
    ((nd m a).kind ≠ Ssz.Layout.kindByteList ∧ (nd m a).kind = Ssz.Layout.kindBitList ∧
      ∃ v, Acc e m a u₀ evs₀ v (L ++ [pev e.base 5656 (T0 e).sp, pev e.base 5660 (T0 e).sp,
          pev e.base 5792 (T0 e).sp, pev e.base 5796 (T0 e).sp]) ∧
        v.pc = e.base + BitVec.ofNat 64 5800 ∧ PartRegs m a v r b ∧ CurAt m a v stp) ∨
    ((nd m a).kind ≠ Ssz.Layout.kindByteList ∧ (nd m a).kind ≠ Ssz.Layout.kindBitList ∧
      ∃ v, Acc e m a u₀ evs₀ v (L ++ [pev e.base 5656 (T0 e).sp, pev e.base 5660 (T0 e).sp,
          pev e.base 5792 (T0 e).sp, pev e.base 5796 (T0 e).sp]) ∧
        v.pc = e.base + BitVec.ofNat 64 6516 ∧ PartRegs m a v r b ∧ CurAt m a v stp) := by
  have klt := kind_lt he
  obtain ⟨u1, s1, c1, f1⟩ := step_cmpi (ret := ret e) core.ctx pc (by decide) i5656
  have core1 := core.ext s1 c1 (good_pev1 A 5656) (fun j _ => f1.regs j) (fun p _ => by rw [f1.mem])
  by_cases h4 : (nd m a).kind = Ssz.Layout.kindByteList
  · obtain ⟨u2, s2, c2, j2⟩ := step_bcond_next (ret := ret e) c1 f1.pc (by decide) i5660
      (by rw [f1.pstate, ne_iff', pr.x24, h4]; rfl)
    have core2 := core1.ext s2 c2 (good_pev1 A 5660) (fun j _ => j2.regs j) (fun p _ => by rw [j2.mem])
    exact Or.inl ⟨h4, u2, core2.of_eq (by simp), j2.pc, pr_keep (fun j => by rw [j2.regs, f1.regs]) pr,
      cur.mem_eq (by rw [j2.mem, f1.mem])⟩
  · obtain ⟨u2, s2, c2, j2⟩ := step_bcond_taken (ret := ret e) (d := 5792) c1 f1.pc (by decide) i5660 (by decide)
      (by rw [f1.pstate, ne_iff', pr.x24]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]
          intro h; exact h4 ((ofNat_eq_iff klt (by decide)).mp h))
    have core2 := core1.ext s2 c2 (good_pev1 A 5660) (fun j _ => j2.regs j) (fun p _ => by rw [j2.mem])
    obtain ⟨u3, s3, c3, f3⟩ := step_cmpi (ret := ret e) c2 j2.pc (by decide) i5792
    have core3 := core2.ext s3 c3 (good_pev1 A 5792) (fun j _ => f3.regs j) (fun p _ => by rw [f3.mem])
    have x24 : u2.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nd m a).kind := by rw [j2.regs, f1.regs]; exact pr.x24
    by_cases h6 : (nd m a).kind = Ssz.Layout.kindBitList
    · obtain ⟨u4, s4, c4, j4⟩ := step_bcond_next (ret := ret e) c3 f3.pc (by decide) i5796
        (by rw [f3.pstate, ne_iff', x24, h6]; rfl)
      have core4 := core3.ext s4 c4 (good_pev1 A 5796) (fun j _ => j4.regs j) (fun p _ => by rw [j4.mem])
      exact Or.inr (Or.inl ⟨h4, h6, u4, core4.of_eq (by simp), j4.pc,
        pr_keep (fun j => by rw [j4.regs, f3.regs, j2.regs, f1.regs]) pr,
        cur.mem_eq (by rw [j4.mem, f3.mem, j2.mem, f1.mem])⟩)
    · obtain ⟨u4, s4, c4, j4⟩ := step_bcond_taken (ret := ret e) (d := 6516) c3 f3.pc (by decide) i5796 (by decide)
        (by rw [f3.pstate, ne_iff', x24]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]
            intro h; exact h6 ((ofNat_eq_iff klt (by decide)).mp h))
      have core4 := core3.ext s4 c4 (good_pev1 A 5796) (fun j _ => j4.regs j) (fun p _ => by rw [j4.mem])
      exact Or.inr (Or.inr ⟨h4, h6, u4, core4.of_eq (by simp), j4.pc,
        pr_keep (fun j => by rw [j4.regs, f3.regs, j2.regs, f1.regs]) pr,
        cur.mem_eq (by rw [j4.mem, f3.mem, j2.mem, f1.mem])⟩)

end

end Ssz.ARM64.ssz_decode_value.Pub
