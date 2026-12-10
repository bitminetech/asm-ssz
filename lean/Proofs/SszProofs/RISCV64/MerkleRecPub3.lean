import SszProofs.RISCV64.MerkleRecPub2
import SszProofs.RISCV64.ssz_hash_pair.Main

/-! Raw traces of `ssz_hash_pair` for the two-run proofs: two runs from entries with the same
base, `sp` and arguments whose `sha` addresses agree have the same accesses, calls and length
(`hash_same`). Only the `sha` address word of `Ctx` (bytes `ctx + 32` to `ctx + 40`) matters;
the bytes hashed do not. The proof is that of `ssz_hash_pair.public_trace`. -/

namespace Ssz.RISCV64.ssz_hash_pair

open Crypto.RISCV64
open Ssz.Contract.HashPair
open Ssz.Layout (Within u64At rootAt)
open Ssz.RISCV64 (shaBase runCall)
open Ssz.RISCV64.Machine (Env)

theorem sha_agree {e₁ : Env} {m₁ m₂ : Bytes} {a : Args} (ent₁ : entry m₁ a) (adm₁ : Adm e₁ m₁ a)
    (agree : ∀ p, Within (a.ctx + 32) 8 p → m₁ p = m₂ p) : sha m₁ a = sha m₂ a := by
  have F := facts ent₁ adm₁
  unfold sha Ssz.Layout.ctxSha
  apply u64At_agree
  intro i hi
  apply agree _ ⟨?_, ?_⟩ <;> rw [toNat_ofNat_of (by have := F.ctxF; omega)] <;> omega

/-- **Raw trace of `ssz_hash_pair`.** -/
theorem hash_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (ent₁ : entry m₁ a) (ent₂ : entry m₂ a)
    (adm₁ : Adm e₁ m₁ a) (adm₂ : Adm e₂ m₂ a) (hb : e₁.base = e₂.base) (hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2)
    (hsha : sha m₁ a = sha m₂ a) {n₁ n₂ : Nat} {o₁ o₂ : CPU} {t₁ t₂ : List Ssz.RISCV64.Event}
    (h₁ : runCall e₁.base e₁.cpu 0 n₁ = some (o₁, t₁)) (h₂ : runCall e₂.base e₂.cpu 0 n₂ = some (o₂, t₂)) :
    MerkleRec.SameT e₁.base t₁ t₂ := by
  obtain ⟨c₁, g₁, ⟨evs₁, run₁, acc₁, len₁, calls₁⟩, entry₁, pc₁, ra₁, sp₁, a0₁, a1₁, -⟩ := run ent₁ adm₁
  obtain ⟨c₂, g₂, ⟨evs₂, run₂, acc₂, len₂, calls₂⟩, entry₂, pc₂, ra₂, sp₂, a0₂, a1₂, -⟩ := run ent₂ adm₂
  have u₁ := Ssz.RISCV64.runWith_unique run₁ h₁
  have u₂ := Ssz.RISCV64.runWith_unique run₂ h₂
  simp only [Prod.mk.injEq] at u₁ u₂
  obtain ⟨-, rfl⟩ := u₁
  obtain ⟨-, rfl⟩ := u₂
  have trace : accessTrace (callCode 64) c₁ = accessTrace (callCode 64) c₂ := by
    have size₁ : (shaMessage m₁ a).bytes.size = 64 := msg_size m₁ a
    have size₂ : (shaMessage m₂ a).bytes.size = 64 := msg_size m₂ a
    rw [hb] at entry₁
    have pub := caller_public_trace (shaBase e₂.base) c₁ c₂ _ _ 88 88 entry₁ entry₂ ⟨⟨?_, ?_⟩, by rw [size₁, size₂], ?_⟩
    · rwa [size₁, size₂] at pub
    · rw [pc₁, pc₂, hb]
    · intro r hr
      simp only [publicRegs, entryPublicRegs, Bool.or_eq_true, beq_iff_eq, List.contains_cons,
        List.contains_nil, Bool.or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl | rfl
      · simp [CPU.reg]
      · rw [ra₁, ra₂, hb]
      · rw [sp₁, sp₂, hsp]
      · rw [a0₁, a0₂, hsha]
      · rw [a1₁, a1₂]
    · unfold inputPayload
      have o₁ := entry₁.offsetValue
      have o₂ := entry₂.offsetValue
      rw [o₁, o₂, a0₁, a0₂, hsha]; rfl
  refine ⟨?_, ?_, ?_⟩
  · show evs₁.flatMap (·.1) = evs₂.flatMap (·.1)
    rw [acc₁, acc₂]
    unfold runAcc
    rw [hb, hsp, hsha, trace]
  · rw [calls₁, hb, calls₂]
  · rw [len₁, len₂]

end Ssz.RISCV64.ssz_hash_pair

namespace Ssz.RISCV64.MerkleRec

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Contract.L0 (slotSpan SlotValid)
open Ssz.RISCV64.Machine (Bytes Address)
open Ssz.Proofs.Reference.Frame (AgreeOn SlotAgree ctx_fields_frame sameBytes_of_agree)

/-- Two memories that agree on the descriptor, the narrow `Ctx` and a slot's value have the same
descriptor bytes, zero roots and slot span. -/
theorem shared_same {m₁ m₂ : Bytes} {ctx d i : Nat} {s : SlotRef} (hv : DescriptorValid m₁ d)
    (hs : SlotValid (descriptorAt m₁ d) m₁ i s) (hc : ctx + 64 ≤ 2 ^ 64)
    (hd : ∀ p, descriptorBytes m₁ d p → m₁ p = m₂ p) (hx : ∀ p, ctxRd ctx p → m₁ p = m₂ p)
    (hsp : ∀ p, slotSpan (descriptorAt m₁ d) m₁ i s p → m₁ p = m₂ p) :
    descriptorBytes m₂ d = descriptorBytes m₁ d ∧ ctxZero m₂ ctx = ctxZero m₁ ctx ∧
      slotSpan (descriptorAt m₂ d) m₂ i s = slotSpan (descriptorAt m₁ d) m₁ i s := by
  have hS : SlotAgree m₁ m₂ d i s := ⟨hv, hs, fun p hp => (hd p hp).symm, fun p hp => (hsp p hp).symm⟩
  have hz : SameBytes m₁ m₂ (ctx + 40) 8 :=
    sameBytes_of_agree (fun p hp => (hx p (by
      have hp' : Within (ctx + 40) 8 p := hp
      unfold Within at hp'
      obtain ⟨h, h'⟩ := hp'
      refine ⟨⟨by omega, by omega⟩, fun hh => ?_⟩
      unfold Within at hh
      obtain ⟨h1, h2⟩ := hh
      omega)).symm) (by omega)
  refine ⟨?_, by unfold ctxZero; exact Ssz.Proofs.Reference.Frame.u64At_same hz, hS.slotSame.span⟩
  funext p
  unfold descriptorBytes
  rw [hS.same.size]

/-- `RdR` is the same set for two memories that agree on it. -/
theorem rdR_eq {m₁ m₂ : Bytes} {a : Ssz.Contract.LevelRoot.Args} (ent : Ssz.Contract.LevelRoot.entry m₁ a)
    (ag : ∀ p, RdR m₁ a p → m₁ p = m₂ p) : RdR m₂ a = RdR m₁ a := by
  have cF := ent.1.2.2.1
  unfold Fits at cF
  obtain ⟨h1, h2, h3⟩ := shared_same (ctx := a.ctx) ent.1.1 ent.2.1.1 cF (fun p hp => ag p (Or.inl (Or.inl hp)))
    (fun p hp => ag p (Or.inl (Or.inr (Or.inl hp)))) (fun p hp => ag p (Or.inr (Or.inr hp)))
  funext p
  unfold RdR pubShared
  rw [h1, h2, h3]

theorem rdP_eq {m₁ m₂ : Bytes} {a : Ssz.Contract.ProgressiveRoot.Args}
    (ent : Ssz.Contract.ProgressiveRoot.entry m₁ a) (ag : ∀ p, RdP m₁ a p → m₁ p = m₂ p) :
    RdP m₂ a = RdP m₁ a := by
  have cF := ent.1.2.2.1
  unfold Fits at cF
  obtain ⟨h1, h2, h3⟩ := shared_same (ctx := a.ctx) ent.1.1 ent.2.1.1 cF (fun p hp => ag p (Or.inl (Or.inl hp)))
    (fun p hp => ag p (Or.inl (Or.inr (Or.inl hp)))) (fun p hp => ag p (Or.inr (Or.inr (Or.inr hp))))
  funext p
  unfold RdP pubShared
  rw [h1, h2, h3]

theorem rdS_eq {m₁ m₂ : Bytes} {a : Ssz.Contract.SubtreeRoot.Args}
    (ent : Ssz.Contract.SubtreeRoot.entry m₁ a) (ag : ∀ p, RdS m₁ a p → m₁ p = m₂ p) :
    RdS m₂ a = RdS m₁ a := by
  have cF := ent.1.2.2.1
  unfold Fits at cF
  obtain ⟨h1, h2, h3⟩ := shared_same (ctx := a.ctx) ent.1.1 ent.2.1.1 cF (fun p hp => ag p (Or.inl (Or.inl hp)))
    (fun p hp => ag p (Or.inl (Or.inr (Or.inl hp)))) (fun p hp => ag p (Or.inr (Or.inr (Or.inr hp))))
  funext p
  unfold RdS pubShared
  rw [h1, h2, h3]

theorem rdL_eq {m₁ m₂ : Bytes} {a : Ssz.Contract.LevelLeaf.Args}
    (ent : Ssz.Contract.LevelLeaf.entry m₁ a) (ag : ∀ p, RdL m₁ a p → m₁ p = m₂ p) :
    RdL m₂ a = RdL m₁ a := by
  have cF := ent.1.2.2.1
  unfold Fits at cF
  obtain ⟨h1, h2, h3⟩ := shared_same (ctx := a.ctx) ent.1.1 ent.2.1.1 cF (fun p hp => ag p (Or.inl (Or.inl hp)))
    (fun p hp => ag p (Or.inl (Or.inr (Or.inl hp)))) (fun p hp => ag p (Or.inr (Or.inr (Or.inr hp))))
  funext p
  unfold RdL pubShared
  rw [h1, h2, h3]

/-- A byte of a memory after two 64-bit stores at `x` and `x + 8`, inside them, depends only on the
stored words. -/
theorem read8_two (M M' : Memory) (L L' : List (Addr × Addr)) (x v0 v1 p : Addr) (h : (p - x).toNat < 16) :
    (Ssz.RISCV64.Mem.writes M (L ++ [(x, v0)] ++ [(x + 8, v1)])).read8 p =
      (Ssz.RISCV64.Mem.writes M' (L' ++ [(x, v0)] ++ [(x + 8, v1)])).read8 p := by
  rw [Ssz.RISCV64.Mem.writes_snoc, Ssz.RISCV64.Mem.writes_snoc, Ssz.RISCV64.Mem.writes_snoc,
    Ssz.RISCV64.Mem.writes_snoc, Ssz.RISCV64.Bytes.read8_write64, Ssz.RISCV64.Bytes.read8_write64,
    Ssz.RISCV64.Bytes.read8_write64, Ssz.RISCV64.Bytes.read8_write64]
  split
  · rfl
  · split
    · rfl
    · exfalso
      rename_i h1 h2
      bv_omega

end Ssz.RISCV64.MerkleRec
