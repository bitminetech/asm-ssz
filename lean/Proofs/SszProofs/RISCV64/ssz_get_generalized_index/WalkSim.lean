import SszProofs.RISCV64.ssz_get_generalized_index.Ri

/-! `runA` (the RISC-V loop) against `Reference.gindexRun`, and the status codes of a refusal. -/

namespace Ssz.RISCV64.GG

open Ssz.Layout
open Ssz.Reference

def SimRes : Except Nat GState → Except Nat GState → Prop
  | .error c, .error c' => c = c'
  | .ok a, .ok r => Sim a r
  | _, _ => False

theorem runA_sim (D : Descriptor) : ∀ (l : List Nat) (a r : GState), Sim a r → RI r → (∀ x ∈ l, x < 2 ^ 64) →
    SimRes (runA D a l) (gindexRun D r l)
  | [], a, r, h, _, _ => h
  | s :: rest, a, r, h, hr, hl => by
    have hs0 : s < 2 ^ 64 := hl s (List.mem_cons_self ..)
    have hd := Ssz.Proofs.Reference.GindexTurn.depth_le D r.node
    have hL := leaf_lt D r (nodeRec D r.node) s hs0
    have hs := stepA_sim D a r h hr s rest.isEmpty hd hL
    unfold runA gindexRun
    revert hs
    cases hA : stepA D a s rest.isEmpty <;> cases hR : gindexStep D r s rest.isEmpty <;> intro hs <;>
      simp only [SimOut] at hs
    · exact runA_sim D rest _ _ hs (ri_step D r _ hr s rest.isEmpty hd hL hR) (fun x hx => hl x (List.mem_cons_of_mem _ hx))
    · exact hs
    · exact hs

theorem leaf_err {D : Descriptor} {st : GState} {n : TypeNode} {s c : Nat}
    (h : gindexLeaf D st n s = .error c) : c ≤ 22 := by
  unfold gindexLeaf at h
  split_ifs at h <;> first | (cases h; decide) | (cases h)

theorem turn_err_le {sh : Nat → Nat → Nat → Nat} {sp : GState → Nat → Nat → Bool → GState} {st : GState} {n : TypeNode} {L : Except Nat (Nat × Nat × Bool)}
    {s : Nat} {last : Bool} {c : Nat} (hL : ∀ c', L = .error c' → c' ≤ 22)
    (h : turn sh sp st n L s last = .fail c) : c ≤ 22 := by
  cases L with
  | error c' =>
    unfold turn at h
    split_ifs at h <;> cases h <;> first | decide | exact hL _ rfl
  | ok v =>
    obtain ⟨leaf, nxt, pk⟩ := v
    unfold turn at h
    split_ifs at h <;> cases h <;> decide

theorem runA_err (D : Descriptor) : ∀ (l : List Nat) (a : GState) (c : Nat), runA D a l = .error c → c ≤ 22
  | [], a, c, h => by simp [runA] at h
  | s :: rest, a, c, h => by
    unfold runA at h
    revert h
    cases hs : stepA D a s rest.isEmpty with
    | fail c' =>
      intro h; simp at h; subst h
      exact turn_err_le (fun c' hc => leaf_err hc) hs
    | stop _ => intro h; simp at h
    | next a' => intro h; exact runA_err D rest a' c h

end Ssz.RISCV64.GG
