import SszProofs.ARM64.ssz_deserialize.WriteCtx

namespace Ssz.ARM64.ssz_deserialize

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.Deserialize Ssz.Contract.L0 Ssz.Contract.L2 Ssz.Layout Ssz.Reference
open Ssz.Proofs.Reference.CallSite.DecodeTop Ssz.Proofs.Reference.Frame

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
set_option linter.constructorNameAsVariable false

section
variable {e : Env} {m : Bytes} {a : Args} {u t : State} {size : Nat}

/-- The actual pre-call state satisfies the common top-level decoder setup. -/
theorem write_top_setup (he : entry m a) (A : Adm e m a)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    (g : At89C e m a u) (z : Zeroed e m a u t size) (written : writtenExtent m a = size)
    (extent : size ≤ valueExtent m a) :
    let mc := writeBytes e m a t
    TopSetup m mc a.type (a.scratch + 96) (slotN e.state) (curN e.state)
      (startN m a) (byteListCount m a.serialized) a.value (u64At mc (curN e.state + 8)) := by
  dsimp only
  let mc := writeBytes e m a t
  let ctx := a.scratch + 96
  have facts := write_inputs he A big g z extent (writeRoot m a)
  have desc := descSame_of_agree he.1 facts.1
  obtain ⟨ctxFor, _, ctxEnd', ctxSha', ctxZero'⟩ := write_ctx he A big g z written extent
  have words := callMem_frame e.state t.mem (writeRoot m a)
  have sc := big_size he big
  have hf := (scr_fit he).1
  have al := A.spAligned
  have sp := room A
  have sl := slotN_eq A
  have cur := curN_eq A
  have spLt := e.state.sp.isLt
  have plt := A.placed.1
  have tb : textBytes = 10480 := rfl
  have b := bl_facts he
  have df := dfacts he
  have vFits := (fit A).2.2.2
  have rr := rootNode_rec he
  have ms := (root_lt he).2.2
  have valueFits := he.2.2.2.2.2.1
  have rootReg := reg3 A
  have raw := u64At_read64 mc (writeCallMem e.state t.mem (writeRoot m a)) (fun _ => rfl)
  have fst : u64At mc (slotN e.state) = a.value := by
    rw [raw, ofNat_slot he A big, words.p, rootReg, toNat_ofNat_lt vFits]
  have snd : u64At mc (slotN e.state + 8) = a.value := by
    rw [raw, ofNat_slot_add he A big, words.b, rootReg, toNat_ofNat_lt vFits]
  have frm : u64At mc (slotN e.state + 16) =
      (if (rootNode m a.type).sszSize = 0 then formTop else formPlace) := by
    rw [raw, ofNat_slot_add he A big, words.form]
    unfold writeRoot
    by_cases h : (rootNode m a.type).sszSize = 0 <;> simp [h] <;> rfl
  have hslot : slotAt mc (slotN e.state) = deSlot (DD m a) a.value := by
    unfold slotAt slotP Ssz.Layout.slotB slotForm deSlot
    rw [fst, snd, frm, rr]
    by_cases h : (rootNode m a.type).sszSize = 0 <;> simp [h]
  have shared : ApartFromShared mc ctx a.type (curN e.state) 16 := by
    unfold ApartFromShared
    rw [desc.size, ctxSha', ctxZero']
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact cur_apart A (by omega) (by have := df.1; omega)
        (fun p hp => notStack A (Or.inl (Or.inl hp)))
    · exact cur_apart A (by unfold ctx; omega) (by decide)
        (fun p hp => by
          have inside : scratchBytes m a.scratch p := by
            change Ssz.Layout.Within (a.scratch + 96) 64 p at hp
            unfold Ssz.Layout.Within at hp
            unfold scratchBytes Ssz.Layout.Within
            omega
          exact notStack A (Or.inr (Or.inr inside)))
    · exact cur_apart A (by omega) (by decide)
        (fun p hp => by
          have inside : scratchBytes m a.scratch p := by
            unfold Ssz.Layout.Within at hp
            unfold scratchBytes Ssz.Layout.Within
            omega
          exact notStack A (Or.inr (Or.inr inside)))
    · exact cur_apart A (by rw [tb] at plt; omega) (by decide)
        (fun p hp hs => (A.stackApart p hs).1 (Or.inl (by unfold Ssz.Layout.Within at hp ⊢; rw [tb]; omega)))
  refine ⟨he.1, facts.1, facts.2, ctxFor, ctxEnd', hslot, ?_, ?_, ?_, ?_, ?_, ?_, shared,
    hcE_of he A, ?_, ?_, ?_, encodingFits he, cnt_lt he, b.2, desc_end he⟩
  · unfold slotScope
    rw [raw, ofNat_slot_add he A big, words.scope, cnt_val he A, toNat_ofNat_lt (cnt_lt he)]
  · rw [sl]; omega
  · unfold Fits; rw [sl]; omega
  · rw [cur]; omega
  · unfold Fits; rw [cur]; omega
  · unfold Ssz.Layout.Apart; rw [cur, sl]; omega
  · have lim := (bl_facts he).2
    refine ⟨by unfold startN; omega, ?_⟩
    rw [raw, ofNat_cur he A big, words.pos, stA_val he A, toNat_ofNat_lt (by unfold startN; omega)]
  · exact ⟨Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _, rfl⟩
  · intro h
    have fx : (rootNode m a.type).sszSize ≠ 0 := by rwa [rr] at h
    have sizeEq : valueExtent m a = (rootNode m a.type).memSize := if_neg fx
    rw [sizeEq] at valueFits
    rw [raw, ofNat_cur_add he A big, words.next (by simp [writeRoot, fx]), rootReg, show msW e.state = _ from memSize_val he A,
      ofNat_add64, toNat_ofNat_lt valueFits, rr]

end
end Ssz.ARM64.ssz_deserialize
