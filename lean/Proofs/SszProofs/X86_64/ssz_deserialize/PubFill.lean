import SszProofs.X86_64.ssz_level_root.Pub
import SszProofs.X86_64.ssz_deserialize.PubInputs
import SszProofs.X86_64.ssz_deserialize.WriteHead
import SszProofs.X86_64.ssz_deserialize.Leave
import SszProofs.X86_64.ssz_deserialize_size.PubBase
import SszProofs.X86_64.MerkleRecPub3

namespace Ssz.X86_64.ssz_deserialize

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.Deserialize MerkleRec
open Ssz.X86_64.DeSer (dsr piece_trace_eq)
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_hash_tree_root (movE)

def PairPiece (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) (s₁ s₂ t₁ t₂ : Cpu)
    (tr₁ tr₂ : List (Val × Instr)) : Prop :=
  ∃ n, SPiece e₁ m₁ a s₁ t₁ tr₁ n ∧ SPiece e₂ m₂ a s₂ t₂ tr₂ n ∧
    SameObs e₁ e₂ (observe s₁ (tr₁.map Prod.snd)) (observe s₂ (tr₂.map Prod.snd))

theorem PairPiece.append {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {s₁ s₂ t₁ t₂ u₁ u₂ : Cpu}
    {x₁ x₂ y₁ y₂ : List (Val × Instr)}
    (p : PairPiece e₁ e₂ m₁ m₂ a s₁ s₂ t₁ t₂ x₁ x₂) (q : PairPiece e₁ e₂ m₁ m₂ a t₁ t₂ u₁ u₂ y₁ y₂) :
    PairPiece e₁ e₂ m₁ m₂ a s₁ s₂ u₁ u₂ (x₁ ++ y₁) (x₂ ++ y₂) := by
  obtain ⟨n, p₁, p₂, S⟩ := p
  obtain ⟨k, q₁, q₂, T⟩ := q
  exact ⟨n + k, p₁.append q₁, p₂.append q₂, SameObs.run_app p₁.run p₂.run S T⟩

theorem PairPiece.of_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {s₁ s₂ t₁ t₂ : Cpu}
    {tr₁ tr₂ : List (Val × Instr)} {n₁ n₂ : Nat}
    (p₁ : SPiece e₁ m₁ a s₁ t₁ tr₁ n₁) (p₂ : SPiece e₂ m₂ a s₂ t₂ tr₂ n₂)
    (S : SameObs e₁ e₂ (observe s₁ (tr₁.map Prod.snd)) (observe s₂ (tr₂.map Prod.snd)))
    (L : tr₁.length = tr₂.length) : PairPiece e₁ e₂ m₁ m₂ a s₁ s₂ t₁ t₂ tr₁ tr₂ := by
  rw [p₁.len, p₂.len] at L
  exact ⟨n₁, p₁, L.symm ▸ p₂, S⟩

theorem FillObs.same {e₁ e₂ : Env} {u₁ u₂ : Cpu} {tr₁ tr₂ : List (Val × Instr)}
    (E : SameEnv e₁ e₂) {o₁ o₂ : List Crypto.ARM64.Imported.DataAccess}
    (h₁ : FillObs e₁ u₁ tr₁ o₁) (h₂ : FillObs e₂ u₂ tr₂ o₂) (eq : o₁ = o₂) :
    SameObs e₁ e₂ (observe u₁ (tr₁.map Prod.snd)) (observe u₂ (tr₂.map Prod.snd)) :=
  SameObs.of_access E (h₁.1.trans (eq.trans h₂.1.symm)) (h₁.2.trans h₂.2.symm)

theorem Setup.capacityOff {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    (big : Big m a) (hv : (rootNode m a.type).sszSize = 0) (j : Nat) (hj : j < 8) :
    ¬CtxBytes a (nv (a.value + j)) := by
  have v8 := (h.val8 hv).1
  have cap := h.entry.2.2.2.2.1 hv
  have apart := h.entry.2.2.2.2.2.2.1
  rw [(h.val8 hv).2] at apart
  unfold Apart at apart
  have jn : (nv (a.value + j)).toNat = a.value + j := toNat_ofNat_lt (by omega)
  obtain ⟨sb, _, _⟩ := h.scr_big big
  unfold CtxBytes Within
  rw [jn]
  omega

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
variable (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a)
variable (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
variable (hb₁ : Big m₁ a) (hb₂ : Big m₂ a)
include h₁ h₂ E A hb₁ hb₂

theorem capacitySame {size : Nat} {z₁ z₂ : Cpu}
    (u₁ : ZS e₁ m₁ a (CtxBytes a) size 0x17c (z₁.regs.get .rdi) z₁)
    (u₂ : ZS e₂ m₂ a (CtxBytes a) size 0x17c (z₂.regs.get .rdi) z₂)
    (size64 : size < 2 ^ 64) :
    ∃ tr₁ w₁ tr₂ w₂, PairPiece e₁ e₂ m₁ m₂ a z₁ z₂ w₁ w₂ tr₁ tr₂ ∧
      ((ZS e₁ m₁ a (CtxBytes a) size 0x2bc (nv a.value) w₁ ∧
        ZS e₂ m₂ a (CtxBytes a) size 0x2bc (nv a.value) w₂) ∨
       ∃ s0,
        s0 = (if (root m₁ a).sszSize = 0 then a.value + 8 else a.value) ∧
        ((root m₁ a).sszSize = 0 → size ≤ u64At m₁ a.value) ∧
        ((root m₂ a).sszSize = 0 → size ≤ u64At m₂ a.value) ∧
        ZE e₁ m₁ a (CtxBytes a) s0 size w₁ ∧ ZE e₂ m₂ a (CtxBytes a) s0 size w₂) := by
  have node := A.rootNode h₁.desc_valid
  have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
  by_cases var : (rootNode m₁ a.type).sszSize = 0
  · have var₂ : (rootNode m₂ a.type).sszSize = 0 := by rwa [node]
    have cap := A.capacity var
    by_cases room : u64At m₁ a.value < size
    · obtain ⟨t₁, w₁, p₁, ws₁, o₁⟩ := h₁.scSmallObserved u₁ hb₁ var (h₁.capacityOff hb₁ var) size64 room
      obtain ⟨t₂, w₂, p₂, ws₂, o₂⟩ := h₂.scSmallObserved u₂ hb₂ var₂ (h₂.capacityOff hb₂ var₂) size64 (by rwa [cap])
      have obs := FillObs.same E o₁ o₂ (by unfold capacityReads; rw [A.rootAddr h₁.desc_valid, sp])
      exact ⟨t₁, w₁, t₂, w₂, ⟨6, p₁, p₂, obs⟩, Or.inl ⟨ws₁, ws₂⟩⟩
    · obtain ⟨t₁, w₁, p₁, ws₁, o₁⟩ := h₁.scBigObserved u₁ hb₁ var (h₁.capacityOff hb₁ var) size64 room
      obtain ⟨t₂, w₂, p₂, ws₂, o₂⟩ := h₂.scBigObserved u₂ hb₂ var₂ (h₂.capacityOff hb₂ var₂) size64 (by rwa [cap])
      have obs := FillObs.same E o₁ o₂ (by unfold capacityReads; rw [A.rootAddr h₁.desc_valid, sp])
      exact ⟨t₁, w₁, t₂, w₂, ⟨7, p₁, p₂, obs⟩,
        Or.inr ⟨_, (if_pos var).symm, fun _ => Nat.le_of_not_gt room, fun _ => cap.symm ▸ Nat.le_of_not_gt room, ws₁, ws₂⟩⟩
  · have var₂ : (rootNode m₂ a.type).sszSize ≠ 0 := by rwa [node]
    obtain ⟨t₁, w₁, p₁, ws₁, o₁⟩ := h₁.scFixedObserved u₁ hb₁ var
    obtain ⟨t₂, w₂, p₂, ws₂, o₂⟩ := h₂.scFixedObserved u₂ hb₂ var₂
    have obs := FillObs.same E o₁ o₂ (by rw [A.rootAddr h₁.desc_valid])
    exact ⟨t₁, w₁, t₂, w₂, ⟨3, p₁, p₂, obs⟩,
      Or.inr ⟨_, (if_neg var).symm, fun h => (var h).elim, fun h => (var₂ h).elim, ws₁, ws₂⟩⟩

omit A in
theorem fillSame {X₁ X₂ X₁' X₂' : Address → Prop} {s0 size : Nat} {u₁ u₂ : Cpu}
    (S₁ : ZE e₁ m₁ a X₁ s0 size u₁) (S₂ : ZE e₂ m₂ a X₂ s0 size u₂)
    (hf : a.value + size < 2 ^ 64) (lo : s0 ≤ a.value + size)
    (inc₁ : ∀ p, X₁ p → X₁' p) (inc₂ : ∀ p, X₂ p → X₂' p)
    (w₁ : ∀ p, X₁' p → writable m₁ a p) (w₂ : ∀ p, X₂' p → writable m₂ a p)
    (p₁ : ∀ p : Val, s0 ≤ p.toNat → p.toNat < a.value + size → X₁' p)
    (p₂ : ∀ p : Val, s0 ≤ p.toNat → p.toNat < a.value + size → X₂' p)
    (no : ∀ p : Val, s0 ≤ p.toNat → p.toNat < a.value + size → ¬CtxBytes a p) :
    ∃ tr₁ g₁ tr₂ g₂, PairPiece e₁ e₂ m₁ m₂ a u₁ u₂ g₁ g₂ tr₁ tr₂ ∧
      ZL e₁ m₁ a X₁' u₁.mem s0 (a.value + size) 0x1c7 (a.value + size) (a.value + size) g₁ ∧
      ZL e₂ m₂ a X₂' u₂.mem s0 (a.value + size) 0x1c7 (a.value + size) (a.value + size) g₂ := by
  obtain ⟨tr₁, g₁, n₁, r₁, _, u₁', eq₁, o₁⟩ := h₁.zfillObserved hb₁ S₁ hf lo inc₁ w₁ p₁ no
  obtain ⟨tr₂, g₂, n₂, r₂, _, u₂', eq₂, o₂⟩ := h₂.zfillObserved hb₂ S₂ hf lo inc₂ w₂ p₂ no
  have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
  refine ⟨tr₁, g₁, tr₂, g₂, ⟨n₁, r₁, ?_, FillObs.same E o₁ o₂ (by rw [sp])⟩, u₁', u₂'⟩
  rw [eq₁, ← eq₂]
  exact r₂

omit A in
theorem writeHeadSame {X₁ X₂ : Address → Prop} {M₁ M₂ : Mem} {s0 hi : Nat} {w₁ w₂ : Cpu}
    (S₁ : ZL e₁ m₁ a X₁ M₁ s0 hi 0x1c7 hi hi w₁) (S₂ : ZL e₂ m₂ a X₂ M₂ s0 hi 0x1c7 hi hi w₂)
    (no : ∀ p : Val, s0 ≤ p.toNat → p.toNat < hi → ¬CtxBytes a p) :
    ∃ tr₁ g₁ tr₂ g₂, PairPiece e₁ e₂ m₁ m₂ a w₁ w₂ g₁ g₂ tr₁ tr₂ ∧
      TIn dsr e₁ m₁ a 0x147 1 X₁ a.value g₁ ∧ TIn dsr e₂ m₂ a 0x147 1 X₂ a.value g₂ := by
  obtain ⟨tr₁, g₁, r₁, u₁, _, _, o₁⟩ := h₁.writeHeadObserved hb₁ S₁ no
  obtain ⟨tr₂, g₂, r₂, u₂, _, _, o₂⟩ := h₂.writeHeadObserved hb₂ S₂ no
  exact ⟨tr₁, g₁, tr₂, g₂, ⟨2, r₁, r₂, FillObs.same E o₁ o₂ rfl⟩, u₁, u₂⟩

end

end Ssz.X86_64.ssz_deserialize
