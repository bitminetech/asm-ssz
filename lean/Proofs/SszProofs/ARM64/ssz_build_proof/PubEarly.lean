import SszProofs.ARM64.ssz_build_proof.PubDef

/-!
`ssz_build_proof` public trace: ENTER, the head, the index and size checks and the status
ends of both runs (`Pr.early`). The events are exact (`chkTr`, `tail_status`), so they
agree by `Vals`.
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut JumpOut FlagOut subFlags pc_next)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The exact events of the checks (3444 to 3468). -/
def chkTr (base : BitVec 64) (s : State) : List Event :=
  if gW s = 0#64 then [pev base 3444 (S0 s)]
  else if gW s = 1#64 then [pev base 3444 (S0 s), pev base 3448 (S0 s), pev base 3452 (S0 s)]
  else [pev base 3444 (S0 s), pev base 3448 (S0 s), pev base 3452 (S0 s),
    aev base 3456 (S0 s) false (rS s + 0#64), aev base 3460 (S0 s) false (nodeA s + 64#64),
    pev base 3464 (S0 s), pev base 3468 (S0 s)]

section
variable {base sha ret : BitVec 64} {s : State} {W : BitVec 64 → Prop}

theorem checks_x {u : State} (c : Ctx base sha (s0 s) F18 W u) (ho : HeadOut base s u)
    (okS : RdOk (s0 s) W (rS s + 0#64)) (okN : RdOk (s0 s) W (nodeA s + 64#64)) :
    ∃ v, Seg base sha ret u v (chkTr base s) ∧ Ctx base sha (s0 s) F18 W v ∧ v.mem = m0 s ∧
      (∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) ∧
      ChkEnd base s v := by
  by_cases h0 : gW s = 0#64
  · obtain ⟨u1, s1, c1, j1⟩ := hstep_cbz_taken (ret := ret) (d := 4440) c ho.pc (by decide) i3444 (by decide)
      (by rw [ho.x24]; exact h0)
    refine ⟨u1, ?_, c1, by rw [j1.mem, ho.mem], fun j _ _ => j1.regs j, Or.inl ⟨h0, j1.pc⟩⟩
    rw [chkTr, if_pos h0]; exact s1
  obtain ⟨u1, s1, c1, j1⟩ := hstep_cbz_next (ret := ret) c ho.pc (by decide) i3444 (by rw [ho.x24]; exact h0)
  obtain ⟨u2, s2, c2, f2⟩ := hstep_cmpi (ret := ret) c1 j1.pc (by decide) i3448
  have x24 : u1.readReg64 (.gpr 24#5) = gW s := by rw [j1.regs, ho.x24]
  have m2 : u2.mem = m0 s := by rw [f2.mem, j1.mem, ho.mem]
  by_cases h1 : gW s = 1#64
  · obtain ⟨u3, s3, c3, j3⟩ := hstep_bcond_taken (ret := ret) (d := 4432) c2 f2.pc (by decide) i3452 (by decide)
      (by rw [f2.pstate, Ssz.ARM64.ssz_value_level.eq_iff, x24, h1]; rfl)
    have h := s1.trans (s2.trans s3)
    refine ⟨u3, ?_, c3, by rw [j3.mem, m2], fun j _ _ => by rw [j3.regs, f2.regs, j1.regs],
      Or.inr (Or.inl ⟨h0, h1, j3.pc⟩)⟩
    rw [chkTr, if_neg h0, if_pos h1]
    simpa only [List.cons_append, List.nil_append] using h
  obtain ⟨u3, s3, c3, j3⟩ := hstep_bcond_next (ret := ret) c2 f2.pc (by decide) i3452
    (by rw [f2.pstate, Ssz.ARM64.ssz_value_level.eq_iff, x24]; exact decide_eq_false (by
      intro h; exact h1 (by rw [h]; rfl)))
  have x23 : u3.readReg64 (.gpr 23#5) = rS s := by rw [j3.regs, f2.regs, j1.regs, ho.x23]
  obtain ⟨u4, s4, c4, r4⟩ := hstep_ld (ret := ret) c3 j3.pc (by decide) i3456 (by decide) (by decide) x23 okS
  have x25 : u4.readReg64 (.gpr 25#5) = nodeA s := by rw [r4.other _ (by decide), j3.regs, f2.regs, j1.regs, ho.x25]
  obtain ⟨u5, s5, c5, r5⟩ := hstep_ld (ret := ret) c4 r4.pc (by decide) i3460 (by decide) (by decide) x25 okN
  obtain ⟨u6, s6, c6, f6⟩ := hstep_cmp (ret := ret) c5 r5.pc (by decide) i3464
  have fl : u6.pstate = subFlags (szW s) (needW s) := by rw [f6.pstate, r5.other _ (by decide), r4.val, r5.val]
  have m6 : u6.mem = m0 s := by rw [f6.mem, r5.mem, r4.mem, j3.mem, m2]
  have g6 : ∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → u6.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
    intro j h9 h10
    rw [f6.regs, r5.other _ h10, r4.other _ h9, j3.regs, f2.regs, j1.regs]
  have hseg : ∀ v, (∃ h : Seg base sha ret u v ([pev base 3444 (S0 s), pev base 3448 (S0 s), pev base 3452 (S0 s),
      aev base 3456 (S0 s) false (rS s + 0#64), aev base 3460 (S0 s) false (nodeA s + 64#64),
      pev base 3464 (S0 s), pev base 3468 (S0 s)]), True) → Seg base sha ret u v (chkTr base s) := by
    rintro v ⟨h, -⟩
    rw [chkTr, if_neg h0, if_neg h1]; exact h
  by_cases hc : ConditionHolds .CC (subFlags (szW s) (needW s)) = true
  · obtain ⟨u7, s7, c7, j7⟩ := hstep_bcond_taken (ret := ret) (d := 4424) c6 f6.pc (by decide) i3468 (by decide)
      (by rw [fl]; exact hc)
    have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))
    simp only [List.cons_append, List.nil_append] at h
    exact ⟨u7, hseg _ ⟨h, trivial⟩, c7, by rw [j7.mem, m6], fun j h9 h10 => by rw [j7.regs, g6 j h9 h10],
      Or.inr (Or.inr (Or.inl ⟨h0, h1, hc, j7.pc⟩))⟩
  · obtain ⟨u7, s7, c7, j7⟩ := hstep_bcond_next (ret := ret) c6 f6.pc (by decide) i3468
      (by rw [fl]; simpa using hc)
    have h := s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans s7)))))
    simp only [List.cons_append, List.nil_append] at h
    exact ⟨u7, hseg _ ⟨h, trivial⟩, c7, by rw [j7.mem, m6], fun j h9 h10 => by rw [j7.regs, g6 j h9 h10],
      Or.inr (Or.inr (Or.inr ⟨h0, h1, by simpa using hc, j7.pc⟩))⟩

end

section
variable {e : Env} {m : Bytes} {a : Args} {ret : BitVec 64}

/-- The entry, the head and the checks, with exact events. -/
theorem pre_all_x (he : entry m a) (A : Adm e m a) :
    ∃ u v, Seg e.base e.sha ret e.state v
        ((enterTrace e.base 3376 e.state.sp 208 ++ headTr e.base e.state) ++ chkTr e.base e.state) ∧
      Ctx e.base e.sha (s0 e.state) F18 (W0 e) v ∧ HeadOut e.base e.state u ∧ v.mem = m0 e.state ∧
      (∀ j : BitVec 5, j ≠ 9#5 → j ≠ 10#5 → v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) ∧
      ChkEnd e.base e.state v := by
  have sf := scr_fit he
  have nd := node_in he
  have df := dfacts he
  obtain ⟨u, sg, cu, ho⟩ := head_all (ret := ret) he A
  have okS : RdOk (s0 e.state) (W0 e) (rS e.state + 0#64) := by
    rw [BitVec.add_zero, reg3 A]
    exact rdokR A (by omega) fun p hp => Or.inr (Or.inr (Or.inr (Or.inl hp)))
  have okN : RdOk (s0 e.state) (W0 e) (nodeA e.state + 64#64) := by
    rw [nodeA_val he A, show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, Ssz.ARM64.ssz_hash_tree_root.ofNat_add64]
    exact rdokR A (by omega) fun p hp => Or.inl (by unfold descriptorBytes Ssz.Layout.Within at *; omega)
  obtain ⟨v, sv, cv, mv, rv, ce⟩ := checks_x (ret := ret) cu ho okS okN
  exact ⟨u, v, sg.trans sv, cv, ho, mv, rv, ce⟩

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- A status label `MOV X0, #imm; B 90f; LEAVE` reached by both runs. -/
theorem Pr.status_two (pr : Pr e₁ e₂ m₁ m₂ a) {W₁ W₂ : BitVec 64 → Prop} {v₁ v₂ : State}
    (c₁ : Ctx e₁.base e₁.sha (s0 e₁.state) F18 W₁ v₁) (c₂ : Ctx e₂.base e₂.sha (s0 e₂.state) F18 W₂ v₂)
    (fo₁ : ∀ p, Within (e₁.state.sp + (0 - BitVec.ofNat 64 208)) 96 p → ¬W₁ p)
    (fo₂ : ∀ p, Within (e₂.state.sp + (0 - BitVec.ofNat 64 208)) 96 p → ¬W₂ p)
    {o : Nat} {imm : BitVec 16} {off : BitVec 64}
    (pc₁ : v₁.pc = e₁.base + BitVec.ofNat 64 o) (pc₂ : v₂.pc = e₂.base + BitVec.ofNat 64 o)
    (ho : HPlain o) (hb : HPlain (o + 4))
    (i0 : instrAt o = some (.moveWide .W64 .MOVZ (.gpr 0#5) imm 0)) (i1 : instrAt (o + 4) = some (.b off))
    (hd : BitVec.ofNat 64 (o + 4) + off = BitVec.ofNat 64 4476) : RestTwo e₁ e₂ v₁ v₂ := by
  obtain ⟨f₁, w₁, -⟩ := tail_status c₁ pc₁ ho hb i0 i1 hd (al0 pr.A₁) fo₁ (frame_perm pr.A₁)
  obtain ⟨f₂, w₂, -⟩ := tail_status c₂ pc₂ ho hb i0 i1 hd (al0 pr.A₂) fo₂ (frame_perm pr.A₂)
  have V := pr.vals
  have hL : ([pev e₂.base o (S0 e₂.state), pev e₂.base (o + 4) (S0 e₂.state)] ++
      leaveTrace e₂.base 4476 (S0 e₂.state) 208) =
      ([pev e₁.base o (S0 e₁.state), pev e₁.base (o + 4) (S0 e₁.state)] ++
      leaveTrace e₁.base 4476 (S0 e₁.state) 208) := by rw [V.base, V.S0]
  rw [hL] at w₂
  exact ⟨f₁, f₂, _, _, w₁, w₂, SameEv.refl _ _⟩

/-- ENTER, the head, the checks and the status ends of both runs. -/
theorem Pr.early (pr : Pr e₁ e₂ m₁ m₂ a) :
    RestTwo e₁ e₂ e₁.state e₂.state ∨
    ∃ u₁ v₁ u₂ v₂, Two e₁ e₂ e₁.state v₁ e₂.state v₂ ∧ AtSetup e₁ m₁ a u₁ v₁ ∧ AtSetup e₂ m₂ a u₂ v₂ := by
  have V := pr.vals
  obtain ⟨u₁, v₁, s₁, cv₁, ho₁, mv₁, rv₁, ce₁⟩ := pre_all_x (ret := ret e₁) pr.he₁ pr.A₁
  obtain ⟨u₂, v₂, s₂, cv₂, ho₂, mv₂, rv₂, ce₂⟩ := pre_all_x (ret := ret e₂) pr.he₂ pr.A₂
  have hL : ((enterTrace e₂.base 3376 e₂.state.sp 208 ++ headTr e₂.base e₂.state) ++ chkTr e₂.base e₂.state) =
      ((enterTrace e₁.base 3376 e₁.state.sp 208 ++ headTr e₁.base e₁.state) ++ chkTr e₁.base e₁.state) := by
    rw [V.headTr_eq, ← pr.sp, V.base]
    unfold chkTr
    rw [V.gW, V.S0, V.rS, V.nodeA]
  rw [hL] at s₂
  have T : Two e₁ e₂ e₁.state v₁ e₂.state v₂ := Two.of_eq s₁ s₂
  have fo₁ : ∀ p, Within (e₁.state.sp + (0 - BitVec.ofNat 64 208)) 96 p → ¬W0 e₁ p :=
    frame_out pr.A₁ (fun _ h => h.elim)
  have fo₂ : ∀ p, Within (e₂.state.sp + (0 - BitVec.ofNat 64 208)) 96 p → ¬W0 e₂ p :=
    frame_out pr.A₂ (fun _ h => h.elim)
  unfold ChkEnd at ce₁ ce₂
  rw [V.gW, V.szW, V.needW] at ce₂
  rcases ce₁ with ⟨g1, p1⟩ | ⟨g0, g1, p1⟩ | ⟨g0, g1, hc, p1⟩ | ⟨g0, g1, hc, p1⟩ <;>
    rcases ce₂ with ⟨h1, q1⟩ | ⟨h0, h1, q1⟩ | ⟨h0, h1, hd, q1⟩ | ⟨h0, h1, hd, q1⟩
  all_goals first
    | (exfalso; simp_all; done)
    | skip
  · exact Or.inl (T.rest (pr.status_two cv₁ cv₂ fo₁ fo₂ p1 q1 (by decide) (by decide) i4440 i4444 (by decide)))
  · exact Or.inl (T.rest (pr.status_two cv₁ cv₂ fo₁ fo₂ p1 q1 (by decide) (by decide) i4432 i4436 (by decide)))
  · exact Or.inl (T.rest (pr.status_two cv₁ cv₂ fo₁ fo₂ p1 q1 (by decide) (by decide) i4424 i4428 (by decide)))
  · have i0 : index m₁ a ≠ 0 := fun h => g0 ((gW_zero pr.he₁ pr.A₁).mpr h)
    have i1 : index m₁ a ≠ 1 := fun h => g1 ((gW_one pr.he₁ pr.A₁).mpr h)
    have j0 : index m₂ a ≠ 0 := fun h => h0 (by rw [← V.gW]; exact (gW_zero pr.he₂ pr.A₂).mpr h)
    have j1 : index m₂ a ≠ 1 := fun h => h1 (by rw [← V.gW]; exact (gW_one pr.he₂ pr.A₂).mpr h)
    rw [cc_iff pr.he₁ pr.A₁] at hc hd
    have t₁ : 2 ≤ index m₁ a := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr i0) (Ne.symm i1))
    have t₂ : 2 ≤ index m₂ a := Nat.succ_le_of_lt (Nat.lt_of_le_of_ne (Nat.one_le_iff_ne_zero.mpr j0) (Ne.symm j1))
    have b₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch := of_decide_eq_false hc
    have b₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch := by
      rw [big_same pr.he₁ pr.ag]; exact b₁
    have S₁ : AtSetup e₁ m₁ a u₁ v₁ := ⟨cv₁, ho₁, mv₁, rv₁, p1, t₁, b₁⟩
    have S₂ : AtSetup e₂ m₂ a u₂ v₂ := ⟨cv₂, ho₂, mv₂, rv₂, q1, t₂, b₂⟩
    exact Or.inr ⟨u₁, v₁, u₂, v₂, T, S₁, S₂⟩

end

end Ssz.ARM64.ssz_build_proof
