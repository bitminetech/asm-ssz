import SszProofs.X86_64.ssz_get_generalized_index.Turn

/-! The loop: from label 1 at step `k` over the remaining steps, as `asmRun` says. -/
namespace Ssz.X86_64.ssz_get_generalized_index
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.GetGeneralizedIndex
open Crypto.ARM64.Imported (DataAccess)

def walkAcc (P S0 : Nat) (D : Descriptor) : Nat → GState → List Nat → List DataAccess
  | _, _, [] => []
  | k, st, s :: rest => turnAcc P (S0 + 8 * k) D st s rest.isEmpty ++
      match asmStep D st s rest.isEmpty with
      | .next st' => walkAcc P S0 D (k + 1) st' rest
      | _ => []

def walkLen (D : Descriptor) : GState → List Nat → Nat
  | _, [] => 2
  | st, s :: rest => turnLen D st s rest.isEmpty +
      match asmStep D st s rest.isEmpty with
      | .next st' => walkLen D st' rest
      | _ => 0

/-- Where the loop ends: label 90 with the walk's state, or label 99 with a refusal. -/
def LoopOut (e : Env) (m : Bytes) (a : Args) : Except Nat GState → Cpu → Prop
  | .ok st, t => ∃ k, Com e m a k t ∧ t.rip = pcAt e.link 621 ∧ t.regs.get .r8 = nv st.index ∧
      t.mem.readSize .q (nv (sp e + 16)) = nv (if st.over then 1 else 0) ∧ st.index < 2 ^ 64
  | .error c, t => ∃ k, Com e m a k t ∧ t.rip = pcAt e.link 680 ∧ t.regs.get .rax = nv c

theorem drop_range {n k : Nat} (f : Nat → Nat) (hk : k < n) :
    ((List.range n).map f).drop k = f k :: ((List.range n).map f).drop (k + 1) := by
  rw [List.drop_eq_getElem_cons (by simp; omega)]
  simp

theorem drop_empty {n k : Nat} (f : Nat → Nat) (hk : k < n) :
    (((List.range n).map f).drop (k + 1)).isEmpty = decide (k + 1 = n) := by
  by_cases he : k + 1 = n
  · simp [he]
  · have : ((List.range n).map f).drop (k + 1) ≠ [] := by
      intro hz; have := congrArg List.length hz; simp at this; omega
    simp [he, List.isEmpty_iff, this]

section
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem loop : ∀ (rest : List Nat) (k : Nat) (st : GState) (s : Cpu), Head e m a k st s → WalkOk (dOf m a) st →
    k ≤ cnt m a → rest = ((List.range (cnt m a)).map (stepAt m a)).drop k →
    ∃ tr t, Piece e s t tr (walkAcc (sp e) (stepsBase m a) (dOf m a) k st rest) (walkLen (dOf m a) st rest) ∧
      LoopOut e m a (asmRun (dOf m a) st rest) t
  | [], k, st, s, hd, hw, hk, hr => by
    have hke : k = cnt m a := by
      by_contra hne
      have := congrArg List.length hr; simp at this; omega
    obtain ⟨tr, t, p, rp, g, mm, l⟩ := seg_done h hd.com hd.rip hke
    exact ⟨tr, t, p, k, hd.com.frame l (fun x _ => by rw [g]) mm, rp, by rw [g, hd.r8], by rw [mm, hd.flag], hw.2.1⟩
  | s0 :: rest, k, st, s, hd, hw, hk, hr => by
    have hkc : k < cnt m a := by
      by_contra hne
      have := congrArg List.length hr; simp at this; omega
    rw [drop_range _ hkc] at hr
    obtain ⟨hs0, hrest⟩ := List.cons.inj hr
    subst hs0
    have he : rest.isEmpty = decide (k + 1 = cnt m a) := by rw [hrest]; exact drop_empty (stepAt m a) hkc
    obtain ⟨tr1, t1, p1, out⟩ := turn h hd hw hkc
    rw [← he] at p1 out
    revert out
    unfold walkAcc walkLen asmRun
    generalize asmStep (dOf m a) st (stepAt m a k) _ = o
    intro out
    cases o with
    | next st' =>
      obtain ⟨hd', hw'⟩ := out
      obtain ⟨tr2, t2, p2, lo⟩ := loop rest (k + 1) st' t1 hd' hw' (by omega) hrest
      exact ⟨tr1 ++ tr2, t2, p1.append p2, lo⟩
    | stop st' =>
      obtain ⟨c1, rp, r8, fl, hi⟩ := out
      exact ⟨tr1, t1, by simpa using p1, k, c1, rp, r8, fl, hi⟩
    | fail c =>
      obtain ⟨c1, rp, rax⟩ := out
      exact ⟨tr1, t1, by simpa using p1, k, c1, rp, rax⟩

end

end Ssz.X86_64.ssz_get_generalized_index
