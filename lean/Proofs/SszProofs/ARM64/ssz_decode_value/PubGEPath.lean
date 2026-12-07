import SszProofs.ARM64.ssz_decode_value.PubGEVarList
import SszProofs.ARM64.ssz_decode_value.PubGECheck
import SszProofs.ARM64.ssz_decode_value.PubGEEmpty

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue
open Ssz.ARM64.ssz_value_level (pev)
open Ssz.Proofs.Reference.CallSite.DecodeRel (varTable)
open Ssz.Reference (DState u32At)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

private theorem table_same (pr : Pr e₁ e₂ m₁ m₂ a) :
    varTable m₂ (nd m₂ a) (scope m₂ a) (endAddr m₂ a) (pos m₂ a) =
      varTable m₁ (nd m₁ a) (scope m₁ a) (endAddr m₁ a) (pos m₁ a) := by
  have ra := refAgree_of_pr pr
  rw [ra.nd, ra.scope, ra.endA, ra.pos]
  have := pe_e63 pr.he₁
  have hp : pos m₁ a ≤ endAddr m₁ a := pr.he₁.2.2.2.2.2.2.1
  have hb : Ssz.Proofs.Reference.DecodeAgree.EncSame m₁ m₂ (pos m₁ a) (endAddr m₁ a) :=
    Ssz.Proofs.Reference.Frame.sameBytes_of_agree (fun q hq =>
      (pr.ag q (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hq)))))).symm) (by omega)
  exact Ssz.Proofs.Reference.DecodeAgree.varTable_mem hb _ _ _ le_rfl (fun h => (pe_vlen pr.he₁ h).2)

private theorem chk_start_pair (pr : Pr e₁ e₂ m₁ m₂ a) (ihp : IHypP m₁ a) (J : J288P e₁ e₂ m₁ m₂ a)
    {r b count : Nat} {stp : DState} {u₁ u₂ : State} {evs₁ evs₂ : List Event}
    (c₁ : Core e₁ m₁ a u₁ evs₁) (c₂ : Core e₂ m₂ a u₂ evs₂)
    (pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 6860) (pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 6860)
    (pe₁ : PEAt m₁ a u₁ r b stp) (pe₂ : PEAt m₂ a u₂ r b stp)
    (hes₁ : (en m₁ a).sszSize = 0) (hes₂ : (en m₂ a).sszSize = 0)
    (hne₁ : ¬((nd m₁ a).kind ≠ Ssz.Layout.kindVector ∧ scope m₁ a = 0))
    (hne₂ : ¬((nd m₂ a).kind ≠ Ssz.Layout.kindVector ∧ scope m₂ a = 0))
    (tab₁ : varTable m₁ (nd m₁ a) (scope m₁ a) (endAddr m₁ a) (pos m₁ a) = .ok count)
    (tab₂ : varTable m₂ (nd m₂ a) (scope m₂ a) (endAddr m₂ a) (pos m₂ a) = .ok count)
    (x27₁ : u₁.readReg64 (.gpr 27#5) = BitVec.ofNat 64 count)
    (x27₂ : u₂.readReg64 (.gpr 27#5) = BitVec.ofNat 64 count)
    (x11₁ : u₁.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m₁ a))
    (x11₂ : u₂.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m₂ a)) :
    RestTwo e₁ e₂ u₁ u₂ := by
  obtain ⟨v₁, sg₁, cx₁, r₁⟩ := step_movz (ret := ret e₁) c₁.ctx pc₁ (by decide) i6860 rfl (by decide)
  obtain ⟨v₂, sg₂, cx₂, r₂⟩ := step_movz (ret := ret e₂) c₂.ctx pc₂ (by decide) i6860 rfl (by decide)
  have ac₁ := (Acc.start c₁).regE sg₁ cx₁ (good_pev1 pr.A₁ 6860) r₁
  have ac₂ := (Acc.start c₂).regE sg₂ cx₂ (good_pev1 pr.A₂ 6860) r₂
  refine (two_of_pr sg₁ sg₂ (by rw [pr.base, pge_T0 pr])).rest ?_
  exact chk_loop_pair pr ihp J hes₁ hes₂ hne₁ hne₂ tab₁ tab₂ count 0 v₁ _ v₂ _ (Nat.sub_zero _)
    (Nat.zero_le _) ac₁.core ac₂.core r₁.pc r₂.pc
    (pe₁.keep (fun j hj => r₁.other _ (pe_free hj (by decide))) r₁.mem)
    (pe₂.keep (fun j hj => r₂.other _ (pe_free hj (by decide))) r₂.mem)
    (by rw [r₁.val]; rfl) (by rw [r₂.val]; rfl)
    (by rw [r₁.other 27#5 (by decide), x27₁]) (by rw [r₂.other 27#5 (by decide), x27₂])
    (by rw [r₁.other 11#5 (by decide), x11₁]) (by rw [r₂.other 11#5 (by decide), x11₂]) rfl rfl

private theorem vec_pair (pr : Pr e₁ e₂ m₁ m₂ a) (ihp : IHypP m₁ a) (J : J288P e₁ e₂ m₁ m₂ a)
    {r b : Nat} {stp : DState} {u₁ u₂ : State} {evs₁ evs₂ : List Event}
    (c₁ : Core e₁ m₁ a u₁ evs₁) (c₂ : Core e₂ m₂ a u₂ evs₂)
    (pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 6720) (pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 6720)
    (pe₁ : PEAt m₁ a u₁ r b stp) (pe₂ : PEAt m₂ a u₂ r b stp)
    (hes₁ : (en m₁ a).sszSize = 0) (hes₂ : (en m₂ a).sszSize = 0)
    (hk₁ : (nd m₁ a).kind = Ssz.Layout.kindVector) (hk₂ : (nd m₂ a).kind = Ssz.Layout.kindVector) :
    RestTwo e₁ e₂ u₁ u₂ := by
  have sp := pge_T0 pr
  have ra := refAgree_of_pr pr
  have eq := table_same pr
  have o₁ := e_vec_trace pr.he₁ pr.A₁ c₁ pc₁ pe₁ hes₁ hk₁
  have o₂ := e_vec_trace pr.he₂ pr.A₂ c₂ pc₂ pe₂ hes₂ hk₂
  dsimp only at o₁ o₂
  rcases o₁ with ⟨t₁, d₁⟩ | ⟨t₁, d₁⟩ | ⟨t₁, d₁⟩ | ⟨t₁, v₁, a₁, k₁, p₁⟩ <;>
    rcases o₂ with ⟨t₂, d₂⟩ | ⟨t₂, d₂⟩ | ⟨t₂, d₂⟩ | ⟨t₂, v₂, a₂, k₂, p₂⟩
  all_goals try solve | rw [eq, t₁] at t₂; cases t₂
  · exact pair_err tail_err_n pr d₁ d₂ (by rw [pr.base, sp])
  · exact pair_err tail_err_n pr d₁ d₂ (by rw [pr.base, sp])
  · exact pair_err tail_err_n pr d₁ d₂ (by rw [pr.base, sp, ra.pos])
  · have hne₁ : ¬((nd m₁ a).kind ≠ Ssz.Layout.kindVector ∧ scope m₁ a = 0) := fun h => h.1 hk₁
    have hne₂ : ¬((nd m₂ a).kind ≠ Ssz.Layout.kindVector ∧ scope m₂ a = 0) := fun h => h.1 hk₂
    exact (two_of_pr a₁.trace.seg a₂.trace.seg (by rw [pr.base, sp, ra.pos])).rest
      (chk_start_pair pr ihp J a₁.trace.core a₂.trace.core a₁.pc a₂.pc a₁.facts a₂.facts hes₁ hes₂ hne₁ hne₂
        t₁ (t₂.trans (congrArg (fun n : Ssz.Layout.TypeNode => Except.ok n.length) ra.nd)) k₁ (by rwa [ra.nd] at k₂) p₁ p₂)

private theorem list_pair (pr : Pr e₁ e₂ m₁ m₂ a) (ihp : IHypP m₁ a) (J : J288P e₁ e₂ m₁ m₂ a)
    {r b : Nat} {stp : DState} {u₁ u₂ : State} {evs₁ evs₂ : List Event}
    (c₁ : Core e₁ m₁ a u₁ evs₁) (c₂ : Core e₂ m₂ a u₂ evs₂)
    (pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 6772) (pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 6772)
    (pe₁ : PEAt m₁ a u₁ r b stp) (pe₂ : PEAt m₂ a u₂ r b stp)
    (hes₁ : (en m₁ a).sszSize = 0) (hes₂ : (en m₂ a).sszSize = 0)
    (hk₁ : (nd m₁ a).kind ≠ Ssz.Layout.kindVector) (hk₂ : (nd m₂ a).kind ≠ Ssz.Layout.kindVector) :
    RestTwo e₁ e₂ u₁ u₂ := by
  have sp := pge_T0 pr
  have ra := refAgree_of_pr pr
  have eq := table_same pr
  have o₁ := e_list_trace pr.he₁ pr.A₁ c₁ pc₁ pe₁ hes₁ hk₁
  have o₂ := e_list_trace pr.he₂ pr.A₂ c₂ pc₂ pe₂ hes₂ hk₂
  dsimp only at o₁ o₂
  rcases o₁ with ⟨z₁, v₁, a₁, ht₁⟩ | ⟨z₁, o₁⟩
  · rcases o₂ with ⟨z₂, v₂, a₂, ht₂⟩ | ⟨z₂, _⟩
    · exact (two_of_pr a₁.trace.seg a₂.trace.seg (by rw [pr.base, sp])).rest
        (e_empty_pair pr J v₁ _ v₂ _ r b stp a₁.trace.core a₂.trace.core a₁.pc a₂.pc a₁.facts a₂.facts ht₁ ht₂)
    · exact (z₂ (by rw [ra.scope]; exact z₁)).elim
  rcases o₂ with ⟨z₂, _⟩ | ⟨z₂, o₂⟩
  · exact (z₁ (by rw [← ra.scope]; exact z₂)).elim
  rcases o₁ with ⟨t₁, d₁⟩ | ⟨h₁, t₁, d₁⟩ | ⟨t₁, d₁⟩ | ⟨t₁, d₁⟩ | ⟨t₁, d₁⟩ |
    ⟨t₁, d₁⟩ | ⟨h₁, t₁, d₁⟩ | ⟨t₁, v₁, a₁, k₁, p₁⟩ <;>
    rcases o₂ with ⟨t₂, d₂⟩ | ⟨h₂, t₂, d₂⟩ | ⟨t₂, d₂⟩ | ⟨t₂, d₂⟩ | ⟨t₂, d₂⟩ |
      ⟨t₂, d₂⟩ | ⟨h₂, t₂, d₂⟩ | ⟨t₂, v₂, a₂, k₂, p₂⟩
  all_goals try solve | rw [eq, t₁] at t₂; cases t₂
  all_goals try solve | rw [ra.endA, ra.pos] at h₂; exact (h₂ h₁).elim
  all_goals try solve | rw [ra.endA, ra.pos] at h₂; exact (h₁ h₂).elim
  · exact pair_err tail_err_n pr d₁ d₂ (by rw [pr.base, sp])
  · exact pair_err tail_err_n pr d₁ d₂ (by rw [pr.base, sp])
  · exact pair_err tail_err_n pr d₁ d₂ (by rw [pr.base, sp, ra.pos])
  · exact pair_err tail_err_n pr d₁ d₂ (by rw [pr.base, sp, ra.pos])
  · exact pair_err tail_err_n pr d₁ d₂ (by rw [pr.base, sp, ra.pos])
  · exact pair_err tail_err_n pr d₁ d₂ (by rw [pr.base, sp, ra.pos])
  · exact pair_err tail_err_n pr d₁ d₂ (by rw [pr.base, sp, ra.pos])
  · have hc : u32At m₂ (pos m₂ a) / 4 = u32At m₁ (pos m₁ a) / 4 :=
      Except.ok.inj (t₂.symm.trans (eq.trans t₁))
    have hne₁ : ¬((nd m₁ a).kind ≠ Ssz.Layout.kindVector ∧ scope m₁ a = 0) := fun h => z₁ h.2
    have hne₂ : ¬((nd m₂ a).kind ≠ Ssz.Layout.kindVector ∧ scope m₂ a = 0) := fun h => z₂ h.2
    exact (two_of_pr a₁.trace.seg a₂.trace.seg (by rw [pr.base, sp, ra.pos])).rest
      (chk_start_pair pr ihp J a₁.trace.core a₂.trace.core a₁.pc a₂.pc a₁.facts a₂.facts hes₁ hes₂ hne₁ hne₂
        t₁ (by rwa [hc] at t₂) k₁ (by rwa [hc] at k₂) p₁ p₂)

private theorem var_pair (pr : Pr e₁ e₂ m₁ m₂ a) (ihp : IHypP m₁ a) (J : J288P e₁ e₂ m₁ m₂ a)
    (u₁ : State) (evs₁ : List Event) (u₂ : State) (evs₂ : List Event) (r b : Nat) (stp : DState)
    (core₁ : Core e₁ m₁ a u₁ evs₁) (core₂ : Core e₂ m₂ a u₂ evs₂)
    (pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 6712) (pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 6712)
    (pe₁ : PEAt m₁ a u₁ r b stp) (pe₂ : PEAt m₂ a u₂ r b stp) (hes₁ : (en m₁ a).sszSize = 0) :
    RestTwo e₁ e₂ u₁ u₂ := by
  have ra := refAgree_of_pr pr
  obtain ⟨_, heq, _, _, _⟩ := sameE_of_pr pr pe₁.seq
  have hes₂ : (en m₂ a).sszSize = 0 := by rw [heq]; exact hes₁
  obtain ⟨v₁, s₁, c₁, f₁⟩ := step_cmpi (ret := ret e₁) core₁.ctx pc₁ (by decide) i6712
  obtain ⟨v₂, s₂, c₂, f₂⟩ := step_cmpi (ret := ret e₂) core₂.ctx pc₂ (by decide) i6712
  have a₁ := (Acc.start core₁).flagE s₁ c₁ (good_pev1 pr.A₁ 6712) f₁
  have a₂ := (Acc.start core₂).flagE s₂ c₂ (good_pev1 pr.A₂ 6712) f₂
  have ne₁ : ConditionHolds .NE v₁.pstate = !decide ((nd m₁ a).kind = Ssz.Layout.kindVector) := by
    rw [f₁.pstate, ne_iff', pe₁.regs.x24, show ((7#12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 7 from rfl]
    congr 1
    exact decide_eq_decide.mpr (ofNat_eq_iff (n := 7) (kind_lt pr.he₁) (by decide))
  have ne₂ : ConditionHolds .NE v₂.pstate = !decide ((nd m₁ a).kind = Ssz.Layout.kindVector) := by
    rw [f₂.pstate, ne_iff', pe₂.regs.x24, ra.nd, show ((7#12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 7 from rfl]
    congr 1
    exact decide_eq_decide.mpr (ofNat_eq_iff (n := 7) (kind_lt pr.he₁) (by decide))
  have t₁ := pe₁.keep (fun j _ => f₁.regs j) f₁.mem
  have t₂ := pe₂.keep (fun j _ => f₂.regs j) f₂.mem
  by_cases hk : (nd m₁ a).kind = Ssz.Layout.kindVector
  · obtain ⟨w₁, sw₁, cx₁, j₁⟩ := step_bcond_next (ret := ret e₁) c₁ f₁.pc (by decide) i6716 (by rw [ne₁]; simp [hk])
    obtain ⟨w₂, sw₂, cx₂, j₂⟩ := step_bcond_next (ret := ret e₂) c₂ f₂.pc (by decide) i6716 (by rw [ne₂]; simp [hk])
    have b₁ := a₁.jumpE sw₁ cx₁ (good_pev1 pr.A₁ 6716) j₁
    have b₂ := a₂.jumpE sw₂ cx₂ (good_pev1 pr.A₂ 6716) j₂
    exact (two_of_pr b₁.seg b₂.seg (by rw [pr.base, pge_T0 pr])).rest
      (vec_pair pr ihp J b₁.core b₂.core j₁.pc j₂.pc (t₁.keep (fun j _ => j₁.regs j) j₁.mem)
        (t₂.keep (fun j _ => j₂.regs j) j₂.mem) hes₁ hes₂ hk (by rw [ra.nd]; exact hk))
  · obtain ⟨w₁, sw₁, cx₁, j₁⟩ := step_bcond_taken (ret := ret e₁) (d := 6772) c₁ f₁.pc (by decide) i6716 (by decide)
      (by rw [ne₁]; simp [hk])
    obtain ⟨w₂, sw₂, cx₂, j₂⟩ := step_bcond_taken (ret := ret e₂) (d := 6772) c₂ f₂.pc (by decide) i6716 (by decide)
      (by rw [ne₂]; simp [hk])
    have b₁ := a₁.jumpE sw₁ cx₁ (good_pev1 pr.A₁ 6716) j₁
    have b₂ := a₂.jumpE sw₂ cx₂ (good_pev1 pr.A₂ 6716) j₂
    exact (two_of_pr b₁.seg b₂.seg (by rw [pr.base, pge_T0 pr])).rest
      (list_pair pr ihp J b₁.core b₂.core j₁.pc j₂.pc (t₁.keep (fun j _ => j₁.regs j) j₁.mem)
        (t₂.keep (fun j _ => j₂.regs j) j₂.mem) hes₁ hes₂ hk (by rw [ra.nd]; exact hk))

end

/-- Both runs of the sequence path have the same events. -/
theorem pathEP : PathEP := by
  intro e₁ e₂ m₁ m₂ a pr ihp J
  exact e_head_pair pr ihp J (e_empty_pair pr J) (var_pair pr ihp J)

end Ssz.ARM64.ssz_decode_value.Pub
