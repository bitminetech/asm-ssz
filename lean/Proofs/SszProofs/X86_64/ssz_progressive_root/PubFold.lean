import SszProofs.X86_64.ssz_progressive_root.PubPre

/-! One turn of the second loop in both runs (`turn_seg`: the argument block, the `ssz_subtree_root`
call, the hash argument block and the `ssz_hash_pair` call) and the loop (`fold_two`). -/
namespace Ssz.X86_64.ssz_progressive_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ProgressiveRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.ProgressiveCall Ssz.Proofs.Reference.CallSite.MeasureP
open Ssz.X86_64.ssz_level_root (u64_of_read calleeName_st calleeName_hp ld stR stI movR leaI cmpMI zeroD retI)
open Crypto.ARM64.Imported (DataAccess)

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem turn_seg (J : ∀ n, Joint n) (n : Nat) (ih : QP n) (P : P2 e₁ e₂ m₁ m₂ a)
    (hμ₁ : measure4 (D m₁ a) a.node .progressive < n + 1) {u₁ u₂ : Cpu} {lo d : Nat} {acc₁ acc₂ : ByteArray}
    (c₁ : LS e₁ m₁ a u₁ 0x7a lo d acc₁) (c₂ : LS e₂ m₂ a u₂ 0x7a lo d acc₂) (hsp : SpineStart lo d)
    (hlo : lo < cnt m₁ a) (lv : LvE a u₁.mem u₂.mem)
    (K : ∀ (g₁ g₂ : Cpu) (acc₁' acc₂' : ByteArray), LS e₁ m₁ a g₁ 0xa3 lo d acc₁' → LS e₂ m₂ a g₂ 0xa3 lo d acc₂' →
      LvE a g₁.mem g₂.mem → Seg a e₁ e₂ g₁ g₂) : Seg a e₁ e₂ u₁ u₂ := by
  have hl : e₁.link = e₂.link := P.E.link
  have sp : SP e₂ = SP e₁ := P.sp
  have hlo₂ : lo < cnt m₂ a := by rw [P.cnt_eq]; exact hlo
  have hμ₂ := P.mu n hμ₁
  have lf := P.h₁.levelFits
  obtain ⟨t1₁, v₁, a1₁, s1₁, mem1₁⟩ := P.h₁.sub_args c₁
  obtain ⟨t1₂, v₂, a1₂, s1₂, mem1₂⟩ := P.h₂.sub_args c₂
  refine Seg.consA a1₁ a1₂ rfl P.E ?_
  have lv1 : LvE a v₁.mem v₂.mem := by rw [mem1₁, mem1₂]; exact lv
  have hs₁ := P.h₁.sub_setup s1₁ hsp hlo
  have hs₂ := P.h₂.sub_setup s1₂ hsp hlo₂
  obtain ⟨eq₁, en₁, mu₁, bv₁, hb₁, st₁⟩ := sub_ok J n m₁ a P.h₁.entry hμ₁ _ _ _ _ _ hs₁
  obtain ⟨eq₂, en₂, mu₂, bv₂, hb₂, st₂⟩ := sub_ok J n m₂ a P.h₂.entry hμ₂ _ _ _ _ _ hs₂
  have hS₁ := prog_sub_ok J n m₁ a P.h₁.entry hμ₁
  have hS₂ := prog_sub_ok J n m₂ a P.h₂.entry hμ₂
  obtain ⟨t2₁, g₁, k₁, hk₁, p2₁, r₁, X₁, Ad₁⟩ := P.h₁.sub_run s1₁ hsp hlo _ _ _ hS₁
  obtain ⟨t2₂, g₂, k₂, hk₂, p2₂, r₂, X₂, Ad₂⟩ := P.h₂.sub_run s1₂ hsp hlo₂ _ _ _ hS₂
  have bb₁ : bSub (mcS v₁) (stArgs a (rF e₁) (tF e₁)) + 128 ≤ bProg m₁ a := by rw [bv₁]; exact hb₁
  have bb₂ : bSub (mcS v₂) (stArgs a (rF e₂) (tF e₂)) + 128 ≤ bProg m₂ a := by rw [bv₂]; exact hb₂
  have cs₁ := P.h₁.cstackC_sub callSub v₁ (bSub (mcS v₁) (stArgs a (rF e₁) (tF e₁))) bb₁ (P.h₁.callS_rsp s1₁)
  have cs₂ := P.h₂.cstackC_sub callSub v₂ (bSub (mcS v₂) (stArgs a (rF e₂) (tF e₂))) bb₂ (P.h₂.callS_rsp s1₂)
  have cr₁ := P.h₁.cenvC_rsp callSub v₁ (bSub (mcS v₁) (stArgs a (rF e₁) (tF e₁))) (P.h₁.callS_rsp s1₁)
  have cr₂ := P.h₂.cenvC_rsp callSub v₂ (bSub (mcS v₂) (stArgs a (rF e₂) (tF e₂))) (P.h₂.callS_rsp s1₂)
  have agS := sub_agree P s1₁ s1₂ hsp hlo lv1
  have rF2 := P.rF2
  have tF2 := P.tF2
  rw [rF2, tF2] at X₂ Ad₂ en₂ bv₂ cs₂ cr₂
  have S := call_sameLv (s₁ := v₁) (s₂ := v₂) (i₁ := callSub) (i₂ := callSub) (ih.2.1 _ _ en₁ mu₁) en₂ Ad₁ Ad₂
    ⟨hl, by rw [cr₁, cr₂, P.E.rsp], by show bSub _ _ = bSub _ _; rw [bv₁, bv₂, P.lv_eq]⟩ agS X₁ X₂ P.E rfl rfl cs₁ cs₂
    (by simp only [callSub, accessOf_call]; rw [s1₁.ls.core.rsp, s1₂.ls.core.rsp, sp])
    (by simp only [callName, callSub]; rw [s1₁.ls.rip, s1₂.ls.rip, hl])
  refine Seg.cons p2₁ p2₂ S.1 (by simp [S.2.1]) ?_
  have lv2 : LvE a g₁.mem g₂.mem := fun i hi => S.2.2 _ (within80 (c := a.level) (by omega) i hi)
  obtain ⟨t3₁, w₁, a3₁, h3₁, mem3₁⟩ := P.h₁.hash_args r₁
  obtain ⟨t3₂, w₂, a3₂, h3₂, mem3₂⟩ := P.h₂.hash_args r₂
  refine Seg.consA a3₁ a3₂ rfl P.E ?_
  have lv3 : LvE a w₁.mem w₂.mem := by rw [mem3₁, mem3₂]; exact lv2
  obtain ⟨t4₁, f₁, k₁', hk₁', p4₁, c4₁, X₁', Ad₁', lvk₁⟩ := P.h₁.hash_run h3₁
  obtain ⟨t4₂, f₂, k₂', hk₂', p4₂, c4₂, X₂', Ad₂', lvk₂⟩ := P.h₂.hash_run h3₂
  have hb : 576 + 128 ≤ bProg m₁ a := by have := P.h₁.big; omega
  have hb2 : 576 + 128 ≤ bProg m₂ a := by have := P.h₂.big; omega
  have cs₁' := P.h₁.cstackC_sub callHash w₁ 576 hb (P.h₁.callH_rsp h3₁)
  have cs₂' := P.h₂.cstackC_sub callHash w₂ 576 hb2 (P.h₂.callH_rsp h3₂)
  have cr₁' := P.h₁.cenvC_rsp callHash w₁ 576 (P.h₁.callH_rsp h3₁)
  have cr₂' := P.h₂.cenvC_rsp callHash w₂ 576 (P.h₂.callH_rsp h3₂)
  have eH₁ := (hashPair_call P.h₁.entry (P.h₁.hash_setup h3₁)).1
  have eH₂ := (hashPair_call P.h₂.entry (P.h₂.hash_setup h3₂)).1
  rw [tF2] at Ad₂' eH₂
  have SH := ssz_hash_pair.publicTrace_ctx eH₁ eH₂ Ad₁' Ad₂'
    ⟨hl, by rw [cr₁', cr₂', P.E.rsp], rfl⟩ (hash_agree P h3₁ h3₂) X₁' X₂'
  have S4 := call_same_run (s₁ := w₁) (s₂ := w₂) (i₁ := callHash) (i₂ := callHash) SH
    ⟨hl, by rw [cr₁', cr₂', P.E.rsp], rfl⟩ P.E rfl rfl cs₁' cs₂'
    (by simp only [callHash, accessOf_call]; rw [h3₁.ls.core.rsp, h3₂.ls.core.rsp, sp])
    (by simp only [callName, callHash]; rw [h3₁.ls.rip, h3₂.ls.rip, hl])
  refine Seg.cons p4₁ p4₂ S4.1 (by simp [S4.2]) ?_
  exact K f₁ f₂ _ _ c4₁ c4₂ (fun i hi => by rw [lvk₁ i hi, lvk₂ i hi]; exact lv3 i hi)

theorem exit_of_ls {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N) {f : Cpu} {lo d : Nat}
    {acc : ByteArray} (c : LS e m a f 0xc6 lo d acc) : Exit e f :=
  ⟨c.core.live, h.text_core c.core, c.core.df, c.rip, c.core.rsp, c.core.saved⟩

/-- The second loop in both runs, from the last level with data `mm` down to the first level `k`. -/
theorem fold_two (J : ∀ n, Joint n) (n : Nat) (ih : QP n) (P : P2 e₁ e₂ m₁ m₂ a)
    (hμ₁ : measure4 (D m₁ a) a.node .progressive < n + 1) {k : Nat} (hk : d0 m₁ a = 2 * k) :
    ∀ nn mm lo' d' (acc₁ acc₂ : ByteArray) (u₁ u₂ : Cpu), mm - k = nn → k ≤ mm → mm ≤ 32 → d' = 2 * mm →
      lo' = spineLo mm → lo' < cnt m₁ a → LS e₁ m₁ a u₁ 0x7a lo' d' acc₁ → LS e₂ m₂ a u₂ 0x7a lo' d' acc₂ →
      LvE a u₁.mem u₂.mem → Seg a e₁ e₂ u₁ u₂ := by
  intro nn
  have sp : SP e₂ = SP e₁ := P.sp
  have hk₂ : d0 m₂ a = 2 * k := by rw [P.d0_eq]; exact hk
  induction nn with
  | zero =>
    intro mm lo' d' acc₁ acc₂ u₁ u₂ hn hkm hm32 hd hlo hlt c₁ c₂ lv
    have hmk : mm = k := by omega
    subst hmk
    refine turn_seg J n ih P hμ₁ c₁ c₂ ⟨mm, hm32, hd, hlo⟩ hlt lv (fun g₁ g₂ a₁ a₂ c₁' c₂' lv' => ?_)
    obtain ⟨tr1, w₁, p1, e1, -, -, mw₁⟩ := P.h₁.test c₁' (by omega)
    obtain ⟨tr2, w₂, p2, e2, -, -, mw₂⟩ := P.h₂.test c₂' (by omega)
    refine Seg.consA p1 p2 (by simp only [Setup.testAcc]; rw [sp]) P.E ?_
    exact seg_exit P.h₁ P.h₂ P.E (exit_of_ls P.h₁ (e1 (by omega))) (exit_of_ls P.h₂ (e2 (by omega)))
      (fun i hi => by rw [mw₁, mw₂]; exact lv' i hi)
  | succ nn ihn =>
    intro mm lo' d' acc₁ acc₂ u₁ u₂ hn hkm hm32 hd hlo hlt c₁ c₂ lv
    obtain ⟨j, rfl⟩ : ∃ j, mm = j + 1 := ⟨mm - 1, by omega⟩
    subst hd hlo
    have hsl := spineLo_succ j
    have h4 : 0 < 4 ^ j := Nat.pow_pos (by omega)
    have hp2 : 2 ^ (2 * (j + 1) - 2) = 4 ^ j := by
      rw [show 2 * (j + 1) - 2 = 2 * j by omega, two_pow_two_mul]
    have hlo'' : spineLo (j + 1) - 2 ^ (2 * (j + 1) - 2) = spineLo j := by rw [hp2]; omega
    have hlt'' : spineLo j < cnt m₁ a := by omega
    have hc : cnt m₁ a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
    have hc₂ : cnt m₂ a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
    refine turn_seg J n ih P hμ₁ c₁ c₂ ⟨j + 1, hm32, rfl, rfl⟩ hlt lv (fun g₁ g₂ a₁ a₂ c₁' c₂' lv' => ?_)
    obtain ⟨tr1, w₁, p1, -, e1, rcx₁, mem₁⟩ := P.h₁.test c₁' (by omega)
    obtain ⟨tr2, w₂, p2, -, e2, rcx₂, mem₂⟩ := P.h₂.test c₂' (by omega)
    refine Seg.consA p1 p2 (by simp only [Setup.testAcc]; rw [sp]) P.E ?_
    have cw₁ := e1 (by omega)
    have cw₂ := e2 (by rw [P.d0_eq]; omega)
    obtain ⟨tr3, x₁, p3, cx₁, lvk₁⟩ := P.h₁.up cw₁ rcx₁ (by omega) (by omega) (by rw [hp2]; omega) (by omega)
    obtain ⟨tr4, x₂, p4, cx₂, lvk₂⟩ := P.h₂.up cw₂ rcx₂ (by omega) (by omega) (by rw [hp2]; omega) (by omega)
    refine Seg.consA p3 p4 (by simp only [upAcc]; rw [sp]) P.E ?_
    rw [hlo'', show 2 * (j + 1) - 2 = 2 * j by omega] at cx₁ cx₂
    exact ihn j (spineLo j) (2 * j) _ _ x₁ x₂ (by omega) (by omega) (by omega) rfl rfl hlt'' cx₁ cx₂
      (fun i hi => by rw [lvk₁ i hi, lvk₂ i hi, mem₁, mem₂]; exact lv' i hi)

end

end Ssz.X86_64.ssz_progressive_root
