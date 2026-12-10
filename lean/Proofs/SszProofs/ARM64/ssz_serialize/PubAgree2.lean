import SszProofs.ARM64.ssz_serialize.PubOk

/-!
`ssz_serialize`, two runs: the second call memories (`mW2`) agree on `EncRdN` (`enc_agree2`).
A byte of the narrow set is either one of the four words that `mid_set` writes (equal in the
two runs) or a byte that the first call leaves as it was (`kept`), where the two first call
memories agree (`ns_agree1`).
-/

namespace Ssz.ARM64.ssz_serialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L2 Ssz.Contract.Serialize Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite
open Ssz.ARM64.ssz_serialize_size hiding argList machine stepBound equal_of_enc equal_at run_all ok_path sIn sAdm size_fit

set_option maxRecDepth 100000
set_option maxHeartbeats 16000000
set_option linter.constructorNameAsVariable false

/-- The second call memory with its parameters exposed. -/
def memH (M : Arm64.Memory) (rXv cAv S0v : BitVec 64) (n : Nat) : Arm64.Memory :=
  (((M.write64 (rXv + 8#64) ((0x0018#16 : BitVec 16).zeroExtend 64)).write64 (rXv + 16#64) (BitVec.ofNat 64 n)).write64
    (cAv + 16#64) ((0x0001#16 : BitVec 16).zeroExtend 64)).write64 (S0v + 0x80#64)
    (rXv + (0x018#12 : BitVec 12).zeroExtend 64)

theorem memW_eq_H (s : State) (M : Arm64.Memory) (n : Nat) : memW s M n = memH M (rX s) (cA s) (S0 s) n := rfl

/-- The four written words. -/
def NWg (rXv cAv S0v : BitVec 64) (p : BitVec 64) : Prop :=
  Ssz.ARM64.Within (rXv + 8#64) 8 p ∨ Ssz.ARM64.Within (rXv + 16#64) 8 p ∨ Ssz.ARM64.Within (cAv + 16#64) 8 p ∨
    Ssz.ARM64.Within (S0v + 0x80#64) 8 p

theorem memH_agr {M M' : Arm64.Memory} {G : BitVec 64 → Prop} (h : Agr G M M') (rXv cAv S0v : BitVec 64) (n : Nat) :
    Agr (fun p => G p ∨ NWg rXv cAv S0v p) (memH M rXv cAv S0v n) (memH M' rXv cAv S0v n) := by
  unfold memH
  refine Agr.mono ((((h.write64 _ _).write64 _ _).write64 _ _).write64 _ _) ?_
  intro p hp
  unfold NWg at hp
  rcases hp with hp | h1 | h2 | h3 | h4
  · exact Or.inl (Or.inl (Or.inl (Or.inl hp)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr h1)))
  · exact Or.inl (Or.inl (Or.inr h2))
  · exact Or.inl (Or.inr h3)
  · exact Or.inr h4

section
variable {o0 : Nat} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The slot of the second call memory is the slot of the first. -/
theorem slot_w (he : entry m a) (A : SAdm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {f : State} {n : Nat} (hs : 24 ≤ outSize m a)
    (kept : ∀ p, ¬Ssz.Layout.Within (curN e.state) 8 p → ¬(stack e p ∧ p.toNat < (S0 e.state).toNat) →
      f.mem.read8 p = (memF e.base e.state).read8 p) :
    slotAt (mW2 e f.mem n) (slotN e.state) = Ssz.Reference.topSlot (descriptorAt m a.type) a.value := by
  have L := sIn he
  have ho := out_fit he
  have hf := (scr_fit L).1
  have b := big_size L big
  have sN := slotN_eq A
  have r := room A
  have hsp := e.state.sp.isLt
  have hslot : slotAt (mW2 e f.mem n) (slotN e.state) = slotAt (mB e) (slotN e.state) := by
    unfold slotAt slotP slotB slotForm
    rw [same_word (M := mB e) (by omega) (fun p hp => slot_byte he A big hs kept (by unfold Ssz.Layout.Within at hp ⊢; omega)),
      same_word (M := mB e) (by omega) (fun p hp => slot_byte he A big hs kept (by unfold Ssz.Layout.Within at hp ⊢; omega)),
      same_word (M := mB e) (by omega) (fun p hp => slot_byte he A big hs kept (by unfold Ssz.Layout.Within at hp ⊢; omega))]
  rw [hslot]; exact slot_b L A big

/-- The second call memory's facts for `ns_of_enc`. -/
theorem ns_enc2 (he : entry m a) (A : SAdm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {f : State} {n : Nat} (hs : 24 ≤ outSize m a)
    (kept : ∀ p, ¬Ssz.Layout.Within (curN e.state) 8 p → ¬(stack e p ∧ p.toNat < (S0 e.state).toNat) →
      f.mem.read8 p = (memF e.base e.state).read8 p) {p : Address}
    (h : EncRdN (mW2 e f.mem n) (encA m a.type a.scratch e) p) : NSet m a.type a.value a.scratch e p := by
  have L := sIn he
  have hf := (scr_fit L).1
  have b := big_size L big
  refine ns_of_enc (m := m) (e := e) (t := a.type) (v := a.value) (sc := a.scratch)
    (Frame.descriptorBytes_frame L.tv.1 (fun q hq => in_w he A big hs kept (n := n) q (Or.inl hq))) ?_
    (ctxZero_w he A big hs kept)
    (span_gen (M := mW2 e f.mem n) (sl := slotN e.state) (c := curN e.state) (sc := a.scratch) L
      (fun q hq => in_w he A big hs kept (n := n) q (Or.inl hq)) (fun q hq => in_w he A big hs kept (n := n) q (Or.inr hq))
      (slot_w he A big hs kept)) h
  have sha := ctxSha_b L A big
  show u64At _ (a.scratch + 96 + 32) = _
  rw [show a.scratch + 96 + 32 = a.scratch + 128 by omega, scr_word he A big hs kept (k := 128) (by omega) (by omega)]
  unfold ctxSha at sha; rw [show a.scratch + 96 + 32 = a.scratch + 128 by omega] at sha; exact sha

/-- A byte of the narrow set, not the cursor word, is not a byte of the callee's stack. -/
theorem ns_nostack (he : entry m a) (A : SAdm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {p : Address} (h : NSet m a.type a.value a.scratch e p) (hc : ¬Ssz.Layout.Within (curN e.state) 8 p) :
    ¬(stack e p ∧ p.toNat < (S0 e.state).toNat) := by
  have L := sIn he
  have hf := (scr_fit L).1
  have b := big_size L big
  have sN := slot_eq L A big
  have r := room A
  have S0N := S0_toNat r.1
  have tb : textBytes = 11728 := rfl
  have pl := A.placed.1
  rcases h with h | h | h | h | h | h | h
  · exact fun hh => notStack A (Or.inl (L.rD p h)) hh.1
  · exact fun hh => notStack A (Or.inr (L.wS p (by unfold scratchBytes; unfold Ssz.Layout.Within at h ⊢; omega))) hh.1
  · exact fun hh => notStack A (Or.inr (L.wS p (by unfold scratchBytes; unfold Ssz.Layout.Within at h ⊢; omega))) hh.1
  · exact fun hh => (A.stackApart p hh.1).1 (Or.inl (by unfold Ssz.Layout.Within at h ⊢; omega))
  · intro hh; have := hh.2; unfold Ssz.Layout.Within at h; omega
  · exact absurd h hc
  · exact fun hh => notStack A (Or.inl (L.rV p h)) hh.1

/-- The second call memories of two runs agree on the narrow set. -/
theorem enc_agree2 (he₁ : entry m₁ a) (he₂ : entry m₂ a)
    (A₁ : SAdm e₁ m₁ a) (A₂ : SAdm e₂ m₂ a)
    (big₁ : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch)
    (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) (hb : e₂.base = e₁.base) (hs : e₂.sha = e₁.sha)
    (hsp : e₂.state.sp = e₁.state.sp) (T : Two e₁ e₂ m₁ m₂ a.type a.scratch)
    {f₁ f₂ : State} {n : Nat} (hs₁ : 24 ≤ outSize m₁ a) (hs₂ : 24 ≤ outSize m₂ a)
    (kept₁ : ∀ p, ¬Ssz.Layout.Within (curN e₁.state) 8 p → ¬(stack e₁ p ∧ p.toNat < (S0 e₁.state).toNat) →
      f₁.mem.read8 p = (memF e₁.base e₁.state).read8 p)
    (kept₂ : ∀ p, ¬Ssz.Layout.Within (curN e₂.state) 8 p → ¬(stack e₂ p ∧ p.toNat < (S0 e₂.state).toNat) →
      f₂.mem.read8 p = (memF e₂.base e₂.state).read8 p) :
    ∀ p, EncRdN (mW2 e₁ f₁.mem n) (encA m₁ a.type a.scratch e₁) p → mW2 e₁ f₁.mem n p = mW2 e₂ f₂.mem n p := by
  have L₁ := sIn he₁
  have L₂ := sIn he₂
  intro p hp
  have hn := ns_enc2 he₁ A₁ big₁ hs₁ kept₁ hp
  have hcur : curN e₂.state = curN e₁.state := by unfold curN; rw [T.hS0]
  have hst : ∀ q, stack e₂ q ↔ stack e₁ q := by
    intro q; unfold stack; rw [A₁.stackBytes, A₂.stackBytes, hsp]
  have key : (f₁.mem.read8 p = f₂.mem.read8 p ∨ NWg (rX e₁.state) (cA e₁.state) (S0 e₁.state) p) →
      mW2 e₁ f₁.mem n p = mW2 e₂ f₂.mem n p := by
    intro h
    show (memW e₁.state f₁.mem n).read8 p = (memW e₂.state f₂.mem n).read8 p
    rw [memW_eq_H, memW_eq_H, T.hrX, T.hS0, show cA e₂.state = cA e₁.state by unfold cA; rw [T.hrS]]
    exact memH_agr (G := fun p => f₁.mem.read8 p = f₂.mem.read8 p) (fun p hp => hp) _ _ _ _ p h
  by_cases hnw : NWg (rX e₁.state) (cA e₁.state) (S0 e₁.state) p
  · exact key (Or.inr hnw)
  · refine key (Or.inl ?_)
    have r := room A₁
    have cN := curN_eq A₁
    have S0N := S0_toNat r.1
    have hsp1 := e₁.state.sp.isLt
    have hc : ¬Ssz.Layout.Within (curN e₁.state) 8 p := fun hh => hnw (Or.inr (Or.inr (Or.inr (by
      rw [cur80, within_nat_iff (by omega)]; exact hh))))
    have ns₁ := ns_nostack he₁ A₁ big₁ hn hc
    have hn₂ : NSet m₁ a.type a.value a.scratch e₁ p := hn
    have mfe : (memF e₁.base e₁.state).read8 p = (memF e₂.base e₂.state).read8 p :=
      ns_agree1 L₁ L₂ A₁ A₂ big₁ big₂ ag hb hs T p hn
    rw [kept₁ p hc ns₁, mfe]
    symm
    apply kept₂ p (by rw [hcur]; exact hc)
    intro hh
    apply ns₁
    rw [T.hS0] at hh
    exact ⟨(hst p).mp hh.1, hh.2⟩

end

end Ssz.ARM64.ssz_serialize
