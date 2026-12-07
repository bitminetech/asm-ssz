import SszProofs.ARM64.ssz_deserialize_size.PubBase
import SszProofs.ARM64.ssz_deserialize_size.PubLocal
import SszProofs.ARM64.ssz_deserialize_size.Paths5

/-! Agreement on the ARM64 decoder's input bytes after the caller's fixed or variable setup. -/

namespace Ssz.ARM64.ssz_deserialize_size

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Ssz.Layout Ssz.Contract.DeserializeSize
open Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite.DecodeTop (TopSetup deSlot)

set_option maxRecDepth 100000
set_option maxHeartbeats 1500000

private theorem read64_byte (m : Arm64.Memory) (a : BitVec 64) (k : Nat) (hk : k < 8) :
    (m.read64 a).extractLsb' (8 * k) 8 = m.read8 (a + BitVec.ofNat 64 k) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases k <;> interval_cases i <;>
    simp only [Arm64.Memory.read64, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  all_goals simp (config := { decide := true })

private theorem byte_of_word_eq {M N : Arm64.Memory} {x p : BitVec 64}
    (eq : M.read64 x = N.read64 x) (hp : Ssz.ARM64.Within x 8 p) :
    M.read8 p = N.read8 p := by
  have hk : (p - x).toNat < 8 := hp
  have addr : p = x + BitVec.ofNat 64 (p - x).toNat := by
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    bv_omega
  have h := congrArg (fun w : BitVec 64 => w.extractLsb' (8 * (p - x).toNat) 8) eq
  rw [read64_byte M x _ hk, read64_byte N x _ hk, ← addr] at h
  exact h

private theorem word_of_range {a n : Nat} {p : Address} (fits : a + 8 * n ≤ 2 ^ 64)
    (hp : Ssz.Layout.Within a (8 * n) p) :
    ∃ k, k < n ∧ Ssz.ARM64.Within (BitVec.ofNat 64 (a + 8 * k)) 8 p := by
  let k := (p.toNat - a) / 8
  have h : a ≤ p.toNat ∧ p.toNat < a + 8 * n := hp
  have small : k < n := by dsimp [k]; omega
  refine ⟨k, small, (within_nat_iff (by omega : a + 8 * k + 8 ≤ 2 ^ 64) p).mpr ?_⟩
  change a + 8 * k ≤ p.toNat ∧ p.toNat < a + 8 * k + 8
  dsimp [k]
  omega

private abbrev callMem (e : Env) (fixed : Bool) : Arm64.Memory :=
  if fixed then memP e.base e.state else memV e.base e.state

private theorem callMem_frame {e : Env} {m : Bytes} {a : Args} {p : Address}
    (h : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (outside : ¬stack e p) (fixed : Bool) : (callMem e fixed).read8 p = mF e p := by
  cases fixed
  · change (memV e.base e.state).read8 p = (memF e.base e.state).read8 p
    exact rdV_byte e.base e.state (frame_stack h A big outside)
  · change (memP e.base e.state).read8 p = (memF e.base e.state).read8 p
    exact rdP_byte e.base e.state (frame_stack h A big outside)

private theorem memF_frame {e : Env} {m : Bytes} {a : Args} {p : Address}
    (h : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (outside : ¬stack e p) : mF e p = (memS e.base e.state).read8 p := by
  have keep := frame_stack h A big outside
  unfold mF memF
  rw [read8_write64_out _ _ _ _ (keep 120 (by decide) (by decide)),
    read8_write64_out _ _ _ _ (keep 104 (by decide) (by decide)),
    read8_write64_out _ _ _ _ (keep 96 (by decide) (by decide)),
    read8_write64_out _ _ _ _ (keep 128 (by decide) (by decide))]

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

private theorem contextWords_same (h₁ : entry m₁ a) (h₂ : entry m₂ a)
    (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a) (pub : SamePublic e₁ e₂)
    (agree : AgreeOn (readable m₁ a) m₁ m₂) (k : Nat) (hk : k < 6) :
    (memS e₁.base e₁.state).read64 (rS e₁.state + BitVec.ofNat 64 (96 + 8 * k)) =
      (memS e₂.base e₂.state).read64 (rS e₂.state + BitVec.ofNat 64 (96 + 8 * k)) := by
  obtain ⟨_, _, offset, count⟩ := publicWords_same h₁ agree
  have hd : AgreeOn (descriptorBytes m₁ a.type) m₁ m₂ := agree.mono (fun _ hp => Or.inl hp)
  have fields := descSame_of_agree h₁.1 hd
  have ht : rT e₁.state = rT e₂.state := (reg0 A₁).trans (reg0 A₂).symm
  have hr : rS e₁.state = rS e₂.state := (reg2 A₁).trans (reg2 A₂).symm
  have hh : hA e₁.state = hA e₂.state := congrArg (fun p => p + 8#64) hr
  have hn : nOff e₁.state = nOff e₂.state := by
    rw [nOff_val h₁ A₁, nOff_val h₂ A₂, fields.nodesOffset]
  have hf : fOff e₁.state = fOff e₂.state := by
    rw [fOff_val h₁ A₁, fOff_val h₂ A₂, fields.fieldsOffset]
  have hst : stA e₁.state = stA e₂.state := by
    have goal : startN m₂ a = startN m₁ a := congrArg (a.serialized + ·) offset
    rw [stA_val h₁ A₁, stA_val h₂ A₂, goal]
  have hcnt : cnt e₁.state = cnt e₂.state := by
    rw [cnt_val h₁ A₁, cnt_val h₂ A₂, count]
  interval_cases k
  · simpa only [Nat.reduceMul, Nat.reduceAdd, rdS96, ht, hn]
  · simpa only [Nat.reduceMul, Nat.reduceAdd, rdS104, ht, hf]
  · simpa only [Nat.reduceMul, Nat.reduceAdd, rdS112]
  · simpa only [Nat.reduceMul, Nat.reduceAdd, rdS120, hst, hcnt]
  · simpa only [Nat.reduceMul, Nat.reduceAdd, rdS128, hh]
  · simpa only [Nat.reduceMul, Nat.reduceAdd, rdS136, pub.1]

private theorem frameWords_same (h₁ : entry m₁ a) (h₂ : entry m₂ a)
    (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a)
    (agree : AgreeOn (readable m₁ a) m₁ m₂) (fixed : Bool) (k : Nat)
    (hk : k = 96 ∨ k = 104 ∨ k = 112 ∨ k = 120 ∨ k = 128 ∨ (k = 136 ∧ fixed = true)) :
    (callMem e₁ fixed).read64 (S0 e₁.state + BitVec.ofNat 64 k) =
      (callMem e₂ fixed).read64 (S0 e₂.state + BitVec.ofNat 64 k) := by
  obtain ⟨root, _, offset, count⟩ := publicWords_same h₁ agree
  have hst : stA e₁.state = stA e₂.state := by
    have goal : startN m₂ a = startN m₁ a := congrArg (a.serialized + ·) offset
    rw [stA_val h₁ A₁, stA_val h₂ A₂, goal]
  have hcnt : cnt e₁.state = cnt e₂.state := by
    rw [cnt_val h₁ A₁, cnt_val h₂ A₂, count]
  have hms : msW e₁.state = msW e₂.state := by
    unfold msW
    rw [memSize_val h₁ A₁, memSize_val h₂ A₂, root]
  rcases hk with rfl | rfl | rfl | rfl | rfl | ⟨rfl, rfl⟩
  · cases fixed <;> simp only [callMem, Bool.false_eq_true, if_false, if_true,
      rdP _ _ 96 (by decide), rdV _ _ 96 (by decide), rdF96]
  · cases fixed <;> simp only [callMem, Bool.false_eq_true, if_false, if_true,
      rdP _ _ 104 (by decide), rdV _ _ 104 (by decide), rdF104]
  · cases fixed <;> simp only [callMem, Bool.false_eq_true, if_false, if_true, rdP112, rdV112]
  · cases fixed <;> simp only [callMem, Bool.false_eq_true, if_false, if_true,
      rdP _ _ 120 (by decide), rdV _ _ 120 (by decide), rdF120, hcnt]
  · cases fixed <;> simp only [callMem, Bool.false_eq_true, if_false, if_true,
      rdP _ _ 128 (by decide), rdV _ _ 128 (by decide), rdF128, hst]
  · simp only [callMem, if_true, rdP136, hms]

/-- All bytes in the narrowed decode footprint agree after either top-call setup. -/
theorem measureCallBytes_same (h₁ : entry m₁ a) (h₂ : entry m₂ a)
    (A₁ : Adm e₁ m₁ a) (A₂ : Adm e₂ m₂ a) (pub : SamePublic e₁ e₂)
    (agree : AgreeOn (readable m₁ a) m₁ m₂)
    (big : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch)
    (fixed : Bool) (form : fixed = true ↔ (rootNode m₁ a.type).sszSize ≠ 0) :
    ∀ p, DecRdN (fun q => (callMem e₁ fixed).read8 q) (dArgs m₁ a e₁.state) p →
      (callMem e₁ fixed).read8 p = (callMem e₂ fixed).read8 p := by
  obtain ⟨root, scratch, offset, count⟩ := publicWords_same h₁ agree
  have hd : AgreeOn (descriptorBytes m₁ a.type) m₁ m₂ := agree.mono (fun _ hp => Or.inl hp)
  have reads : readable m₂ a = readable m₁ a := by
    funext p
    simp only [readable, descriptorBytes_frame h₁.1 hd, offset, count]
  have big₂ : ¬scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch := by rw [root, scratch]; exact big
  have sp : S0 e₁.state = S0 e₂.state :=
    (S0_eq e₁.state).trans ((congrArg (· - BitVec.ofNat 64 160) pub.2.2.2.2.1).trans (S0_eq e₂.state).symm)
  have rs : rS e₁.state = rS e₂.state := (reg2 A₁).trans (reg2 A₂).symm
  have sameRead (p : Address) (hp : readable m₁ a p) :
      (callMem e₁ fixed).read8 p = (callMem e₂ fixed).read8 p := by
    have h₂p : readable m₂ a p := reads.symm ▸ hp
    rw [callMem_frame h₁ A₁ big (notStack A₁ (Or.inl hp)),
      callMem_frame h₂ A₂ big₂ (notStack A₂ (Or.inl h₂p)),
      mF_readable h₁ A₁ big hp, mF_readable h₂ A₂ big₂ h₂p]
    exact (agree p hp).symm
  have prepared : ∃ nx, TopSetup m₁ (fun q => (callMem e₁ fixed).read8 q)
      a.type (a.scratch + 96) (slotN e₁.state) (curN e₁.state) (startN m₁ a)
      (byteListCount m₁ a.serialized) 0 nx := by
    cases fixed with
    | false =>
      have var : (rootNode m₁ a.type).sszSize = 0 := by
        by_contra h
        exact Bool.noConfusion (form.mpr h)
      exact ⟨_, ts_V h₁ A₁ big (hcE_of h₁ A₁) var⟩
    | true =>
      exact ⟨_, ts_P h₁ A₁ big (hcE_of h₁ A₁) (form.mp rfl)⟩
  obtain ⟨_, setup⟩ := prepared
  have sameFrame (p : Address) (k : Nat)
      (hk : k = 96 ∨ k = 104 ∨ k = 112 ∨ k = 120 ∨ k = 128 ∨ (k = 136 ∧ fixed = true))
      (hp : Ssz.ARM64.Within (S0 e₁.state + BitVec.ofNat 64 k) 8 p) :
      (callMem e₁ fixed).read8 p = (callMem e₂ fixed).read8 p := by
    have eq := frameWords_same h₁ h₂ A₁ A₂ agree fixed k hk
    rw [← sp] at eq
    exact byte_of_word_eq eq hp
  intro p hp
  apply (decRdN_top (room := 0) setup p).mp at hp
  rcases hp with hd' | ctx | slot | pos | ⟨slotForm, next⟩ | enc
  · exact sameRead p (Or.inl hd')
  · have end₁ := (scr_fit h₁).1
    have size := big_size h₁ big
    have hctxFits : a.scratch + 96 + 48 ≤ 2 ^ 64 := by omega
    obtain ⟨k, hk, hword⟩ := word_of_range (n := 6) hctxFits ctx
    rw [Nat.add_assoc, ← ofNat_add64, ← reg2 A₁] at hword
    have h₁out : ¬stack e₁ p := notStack A₁ (Or.inr (Or.inr (by
      change Ssz.Layout.Within a.scratch (scratchSize m₁ a.scratch) p
      unfold Ssz.Layout.Within at ctx ⊢
      omega)))
    have h₂out : ¬stack e₂ p := notStack A₂ (Or.inr (Or.inr (by
      change Ssz.Layout.Within a.scratch (scratchSize m₂ a.scratch) p
      rw [scratch]
      unfold Ssz.Layout.Within at ctx ⊢
      omega)))
    have eq := contextWords_same h₁ h₂ A₁ A₂ pub agree k hk
    rw [← rs] at eq
    rw [callMem_frame h₁ A₁ big h₁out, callMem_frame h₂ A₂ big₂ h₂out,
      memF_frame h₁ A₁ big h₁out, memF_frame h₂ A₂ big₂ h₂out]
    exact byte_of_word_eq eq hword
  · obtain ⟨k, hk, hword⟩ := word_of_range (n := 4) setup.slFits slot
    rw [ofNat_slot_add h₁ A₁ big] at hword
    exact sameFrame p (96 + 8 * k) (by omega) hword
  · have w := (within_nat_iff (by have := setup.cFits; unfold Fits at this; omega) p).mpr pos
    rw [ofNat_cur h₁ A₁ big] at w
    exact sameFrame p 128 (by simp) w
  · have isFixed : fixed = true := by
      apply form.mpr
      intro var
      have hroot : (Ssz.Reference.nodeRec (DD m₁ a) (DD m₁ a).root).sszSize = 0 := by
        rw [rootNode_rec h₁, var]
      unfold deSlot at slotForm
      rw [if_neg (not_not_intro hroot)] at slotForm
      exact absurd slotForm (by decide)
    have w := (within_nat_iff (by have := setup.cFits; unfold Fits at this; omega) p).mpr next
    rw [ofNat_cur_add h₁ A₁ big] at w
    exact sameFrame p 136 (by simp [isFixed]) w
  · exact sameRead p (Or.inr (Or.inr (Or.inl enc)))

end
end Ssz.ARM64.ssz_deserialize_size
