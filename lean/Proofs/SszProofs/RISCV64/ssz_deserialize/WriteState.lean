import SszProofs.RISCV64.ssz_deserialize.WriteLocal
import SszProofs.RISCV64.ssz_deserialize.WriteFacts

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64 Ssz.Contract.Deserialize Ssz.Layout
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes writes_read8_outside)
open Ssz.RISCV64.ssz_child_level (toNat_of)
open Ssz.Proofs.Reference.Frame (AgreeOn)

local notation "ofN" => BitVec.ofNat 64
set_option maxRecDepth 100000

/-- The two context words and the six words in the second decoder's incoming frame. -/
def WritePlaces (a : Args) (P : Pub) (W : List (Addr × Addr)) : Prop :=
  ∀ w ∈ W, (∃ k ∈ [16, 24], w.1 = ofN (a.scratch + 96) + ofN k) ∨
    (∃ k ∈ [0, 8, 16, 24, 32, 40], w.1 = spc P + ofN k)

theorem startWritePlaces (a : Args) (P : Pub) : WritePlaces a P (callStartW a P) := by
  intro w hw
  simp only [callStartW, ctxW, List.singleton_append, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Or.inl ⟨16, by simp, rfl⟩
  · exact Or.inl ⟨24, by simp, rfl⟩
  · exact Or.inr ⟨32, by simp, rfl⟩
  · exact Or.inr ⟨0, by simp, rfl⟩
  · exact Or.inr ⟨8, by simp, rfl⟩
  · exact Or.inr ⟨24, by simp, rfl⟩

theorem fixedWritePlaces (a : Args) (P : Pub) : WritePlaces a P (writeFixedW a P) := by
  intro w hw
  rcases List.mem_append.mp hw with hp | hp
  · exact startWritePlaces a P w hp
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl
    · exact Or.inr ⟨16, by simp, rfl⟩
    · exact Or.inr ⟨40, by simp, rfl⟩

theorem variableWritePlaces (a : Args) (P : Pub) : WritePlaces a P (writeVarW a P) := by
  intro w hw
  rcases List.mem_append.mp hw with hp | hp
  · exact startWritePlaces a P w hp
  · obtain rfl := List.mem_singleton.mp hp
    exact Or.inr ⟨16, by simp, rfl⟩

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}
variable (g : Good base e m a P) (C : CallFacts e m a P)
include g C

theorem writePlaces_away {W : List (Addr × Addr)} (hW : WritePlaces a P W) {p : Addr}
    (hl : ¬Within (slN P) 48 p) (hs : ¬Within (a.scratch + 112) 16 p) :
    ∀ w ∈ W, 8 ≤ (p - w.1).toNat := by
  intro w hw
  apply Nat.le_of_not_gt
  intro h
  rcases hW w hw with ⟨k, hk, e⟩ | ⟨k, hk, e⟩
  · have sc := scF C
    have hk1 : 16 ≤ k := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      omega
    have hk2 : k ≤ 24 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      omega
    rw [e, ← BitVec.ofNat_add] at h
    exact hs (within_sub (by omega) (by omega) (within_word (by omega) h))
  · have sl := slN_eq g C
    have hi := C.spR.2
    have hk' : k + 8 ≤ 48 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      omega
    rw [e, ← spc_nat P, ← BitVec.ofNat_add] at h
    exact hl (within_sub (by omega) (by omega) (within_word (by omega) h))

theorem writePlaces_keep {W : List (Addr × Addr)} (hW : WritePlaces a P W)
    (init : Memory) {p : Addr} (hl : ¬Within (slN P) 48 p) (hs : ¬Within (a.scratch + 112) 16 p) :
    (writes init W).read8 p = init.read8 p :=
  writes_read8_outside _ _ _ (writePlaces_away g C hW hl hs)

variable {xn : List (Addr × Addr)} {J : Nat} {out : CPU} {ectx : Env} {trace : List Ssz.RISCV64.Event}
variable {init : Memory} {size : Nat} {W : List (Addr × Addr)}

theorem writeSetup_keep (hx : XN P xn) (O : Out base e m a P xn J out trace ectx)
    (hW : WritePlaces a P W) (hzero : ZeroPrefix out.mem (zeroStart a P) (a.value + size) init)
    {p : Addr} (hstack : ¬Machine.stack bound e p) (hctx : ¬Within (a.scratch + 112) 16 p)
    (hv : ¬Within a.value size p) :
    (writes init W).read8 p = mcOf base e a P xn p := by
  have hlocal : ¬Within (slN P) 48 p := fun h => hstack (loc_stack g C h)
  have hz : ¬(zeroStart a P ≤ p.toNat ∧ p.toNat < a.value + size) := by
    intro hp
    apply hv
    unfold zeroStart at hp
    unfold Within
    split at hp <;> omega
  rw [writePlaces_keep g C hW init hlocal hctx, hzero p, ite_eq_right hz, Out.agree g C hx O p hstack]

end

end Ssz.RISCV64.ssz_deserialize
