import SszProofs.ARM64.ssz_build_proof.PubTree5
import SszProofs.ARM64.ssz_build_proof.PubNext
import SszProofs.ARM64.ssz_build_proof.PubMixR
import SszProofs.Reference.FrameProof

/-! The two-run induction for the level loop of the ARM64 proof builder. -/
namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64.Contract Ssz.ARM64.MerkleRec Ssz.Contract.BuildProof Ssz.Contract.L0 Ssz.Layout Ssz.Reference
open Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite.Measure

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem OutPair.prepend {P : Nat} {acc₁ acc₂ xs : List ByteArray} {g₁ g₂ : State}
    {result : Except Nat (List ByteArray)}
    (h : OutPair e₁ e₂ m₁ m₂ a P (acc₁ ++ xs) (acc₂ ++ xs) g₁ g₂ result) :
    OutPair e₁ e₂ m₁ m₂ a P acc₁ acc₂ g₁ g₂ (result.map (xs ++ ·)) := by
  cases result with
  | error c => exact h
  | ok nodes => simpa only [Except.map, OutPair, List.append_assoc] using h

theorem AtC.read_level {e : Env} {m : Bytes} {P lv w i : Nat} {s : SlotRef}
    {used q : Nat} {acc : List ByteArray} {t u : State}
    (h : AtC e m a P lv w i s used acc q t u) :
    LevelOf (descriptorAt m a.type) m i s (levelAt (fun p => u.mem.read8 p) lv) := by
  rw [h.mem]
  exact h.cr.st.level

theorem Pr.tree (pr : Pr e₁ e₂ m₁ m₂ a)
    (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) (h0 : index m₁ a ≠ 0)
    {P f lv w i used : Nat} {s : SlotRef} {acc₁ acc₂ : List ByteArray} {u₁ u₂ : State}
    (IH : LevelsPair e₁ e₂ m₁ m₂ a P f) (hf : levelsOf (descriptorAt m₁ a.type) i ≤ f + 1)
    (SA : SlotAgree m₁ m₂ a.type i s)
    (c₁ : Cr e₁ m₁ a P lv w i s used acc₁ u₁) (c₂ : Cr e₂ m₂ a P lv w i s used acc₂ u₂)
    (pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 2880) (pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 2880)
    (lv₀ : LvAll lv u₁ u₂) :
    ∃ g₁ g₂, Two e₁ e₂ u₁ g₁ u₂ g₂ ∧ OutPair e₁ e₂ m₁ m₂ a P acc₁ acc₂ g₁ g₂
      (BuildProofWalk.treePart (descriptorAt m₁ a.type) m₁ (f + 1) (refL m₁ a i s) (index m₁ a) (dN m₁ a - used)) := by
  obtain ⟨x₁, x₂, init, loop₁, loop₂, lx⟩ := pr.tree35 big₁ big₂ h0 SA c₁ c₂ pc₁ pc₂ lv₀
  obtain ⟨step, q, nodes₁, nodes₂, y₁, y₂, loop, exit₁, exit₂, ly⟩ :=
    pr.treeLoop big₁ big₂ h0 SA (refL m₁ a i s).depth 0 0 [] [] x₁ x₂ (by simp) loop₁ loop₂ lx
  have nodesSame := (At38.same pr SA exit₁ exit₂).2
  subst nodes₂
  unfold BuildProofWalk.treePart
  dsimp only
  rw [exit₁.loop]
  dsimp only
  rcases pr.seg38 big₁ big₂ h0 SA exit₁ exit₂ ly with
    ⟨limit, done, z₁, z₂, tail, out₁, out₂, pc₁, pc₂, _⟩ |
    ⟨limit, packed, z₁, z₂, tail, out₁, out₂, pc₁, pc₂⟩ |
    ⟨limit, packed, gap, z₁, z₂, tail, out₁, out₂, pc₁, pc₂⟩ |
    ⟨limit, depth, t₁, t₂, z₁, z₂, tail, call₁, call₂, lz⟩
  · rw [ite_eq_left limit]
    rw [done] at out₁ out₂
    rw [← dN_same pr] at out₂
    exact ⟨z₁, z₂, init.trans (loop.trans tail), ⟨_, _, _, _, out₁, pc₁⟩, ⟨_, _, _, _, out₂, pc₂⟩⟩
  · rw [ite_eq_right (by omega), ite_eq_left packed]
    exact ⟨z₁, z₂, init.trans (loop.trans tail), out₁, out₂,
      Or.inr (Or.inl ⟨rfl, pc₁⟩), Or.inr (Or.inl ⟨rfl, pc₂⟩)⟩
  · rw [ite_eq_right (by omega), ite_eq_right packed, ite_eq_left gap]
    exact ⟨z₁, z₂, init.trans (loop.trans tail), out₁, out₂,
      Or.inr (Or.inr ⟨rfl, pc₁⟩), Or.inr (Or.inr ⟨rfl, pc₂⟩)⟩
  · rw [ite_eq_right (by omega), ite_eq_right call₁.hmode, ite_eq_right (by have := call₁.hq; omega)]
    obtain ⟨w₁, w₂, call, ctx₁, ctx₂, pc₁, pc₂, rg₁, rg₂, cl₁, cl₂, keep₁, keep₂, lw⟩ :=
      pr.callChild big₁ big₂ SA call₁ call₂ lz
    obtain ⟨v₁, run₁, at₁, lv₁⟩ := child_next_x pr.he₁ pr.A₁ big₁ call₁ ctx₁ pc₁ rg₁ cl₁ keep₁
    obtain ⟨v₂, run₂, at₂, lv₂⟩ := child_next_x pr.he₂ pr.A₂ big₂ call₂ ctx₂ pc₂ rg₂ cl₂ keep₂
    have V := pr.vals
    have ht : ncTr e₂.base e₂.state w = ncTr e₁.base e₁.state w := by unfold ncTr; rw [V.base, V.S0]
    rw [ht] at run₂
    have hv := pr.he₁.1.1
    have callLevel₁ := call₁.read_level
    have callLevel₂ := call₂.read_level
    have initLevel : LevelOf (descriptorAt m₁ a.type) m₁ i s (refL m₁ a i s) := ⟨callLevel₁.1, Or.inl rfl⟩
    have hl₁ : cSlot m₁ a (levelAt (fun p => z₁.mem.read8 p) lv) q = cSlot m₁ a (refL m₁ a i s) q :=
      cslot_walk callLevel₁.2
    have hl₂ : cSlot m₂ a (levelAt (fun p => z₂.mem.read8 p) lv) q = cSlot m₁ a (refL m₁ a i s) q :=
      (cslot_walk callLevel₂.2).trans (by
        have same := Frame.childSlot_frame SA initLevel call₁.hq
        change cSlot m₂ a (refL m₂ a i s) q = cSlot m₁ a (refL m₁ a i s) q
        rw [refL_two SA]
        exact same)
    rw [hl₁] at at₁
    rw [hl₂] at at₂
    have slots := (Frame.child_agree SA initLevel call₁.hmode call₁.hq).1
    have bound := child_levels_lt m₁ a.type i s (refL m₁ a i s) q hv initLevel call₁.hmode call₁.hq
    obtain ⟨g₁, g₂, child, out⟩ := IH big₁ big₂ h0 (by omega) slots at₁ at₂ (lw.step lv₁ lv₂)
    have hc := (ChildMain.child_slot m₁ a.type i s (refL m₁ a i s) q hv initLevel call₁.hmode call₁.hq).1
    rw [ValueLevelWalk.childLevelWalk_eq _ (ValueLevelWalk.kind_ne_zero m₁ a.type hv), hc,
      show dN m₁ a - used - (refL m₁ a i s).depth = dN m₁ a - (used + step) by omega]
    exact ⟨g₁, g₂, (init.trans (loop.trans tail)).trans (call.trans ((Two.of_eq run₁ run₂).trans child)), out.prepend⟩

theorem Pr.levels (pr : Pr e₁ e₂ m₁ m₂ a) (P f : Nat) : LevelsPair e₁ e₂ m₁ m₂ a P f := by
  induction f with
  | zero =>
    intro lv w i s used acc₁ acc₂ t₁ t₂ big₁ big₂ h0 hf SA at₁ at₂ lv₀
    have := Ssz.Proofs.Reference.CallSite.Bounds.levelsOf_pos pr.he₁.1.1 at₁.cr.st.level
    omega
  | succ f ih =>
    intro lv w i s used acc₁ acc₂ t₁ t₂ big₁ big₂ h0 hf SA at₁ at₂ lv₀
    rw [BuildProofWalk.proofLevels_unfold]
    rcases pr.seg31 h0 SA at₁ at₂ lv₀ with ⟨done, u₁, u₂, head, c₁, c₂, pc₁, pc₂⟩ |
      ⟨more, hm, u₁, u₂, head, c₁, c₂, pc₁, pc₂, lu⟩ |
      ⟨more, hm, u₁, u₂, head, c₁, c₂, pc₁, pc₂, x₁, x₂, lu⟩
    · rw [ite_eq_left (show dN m₁ a - used = 0 by omega)]
      rw [done] at c₁ c₂
      rw [← dN_same pr] at c₂
      exact ⟨u₁, u₂, head, ⟨_, _, _, _, by simpa only [List.append_nil] using c₁, pc₁⟩,
        ⟨_, _, _, _, by simpa only [List.append_nil] using c₂, pc₂⟩⟩
    · rw [ite_eq_right (show dN m₁ a - used ≠ 0 by omega), ite_eq_right (not_not_intro hm)]
      obtain ⟨g₁, g₂, tree, out⟩ := pr.tree big₁ big₂ h0 ih hf SA c₁ c₂ pc₁ pc₂ lu
      exact ⟨g₁, g₂, head.trans tree, out⟩
    · rw [ite_eq_right (show dN m₁ a - used ≠ 0 by omega), ite_eq_left hm]
      obtain ⟨v₁, v₂, mix, mx₁, mx₂, branch⟩ := pr.mixHead h0 c₁ c₂ pc₁ pc₂ x₁ x₂ more
      rcases branch with ⟨right, pc₁, pc₂⟩ | ⟨left, pc₁, pc₂⟩
      · rw [ite_eq_left right]
        rcases pr.mixRight big₁ big₂ h0 SA mx₁ mx₂ pc₁ pc₂ lu with
          ⟨remain, g₁, g₂, tail, out₁, out₂, p₁, p₂⟩ | ⟨remain, g₁, g₂, tail, out₁, out₂, p₁, p₂, _⟩
        · rw [ite_eq_left remain]
          exact ⟨g₁, g₂, head.trans (mix.trans tail), out₁, out₂, Or.inl ⟨rfl, p₁⟩, Or.inl ⟨rfl, p₂⟩⟩
        · rw [ite_eq_right (not_not_intro remain)]
          have done : used + 1 = dN m₁ a := by omega
          rw [done] at out₁ out₂
          rw [← dN_same pr] at out₂
          exact ⟨g₁, g₂, head.trans (mix.trans tail), ⟨_, _, _, _, out₁, p₁⟩, ⟨_, _, _, _, out₂, p₂⟩⟩
      · rw [ite_eq_right (by omega), show dN m₁ a - used - 1 = dN m₁ a - (used + 1) by omega]
        have lvv : LvAll lv v₁ v₂ := fun k hk => by rw [mx₁.mem, mx₂.mem]; exact lu k hk
        obtain ⟨z₁, z₂, turn, cz₁, cz₂, p₁, p₂, lz⟩ := pr.mixLeft big₁ big₂ SA mx₁ mx₂ pc₁ pc₂ lvv
        obtain ⟨g₁, g₂, tree, out⟩ := pr.tree big₁ big₂ h0 ih hf SA cz₁ cz₂ p₁ p₂ lz
        exact ⟨g₁, g₂, head.trans (mix.trans (turn.trans tree)), out.prepend⟩

end

theorem publicTrace : spec.PublicTrace machineA :=
  publicTrace_of_levels fun pr => pr.levels

end Ssz.ARM64.ssz_build_proof
