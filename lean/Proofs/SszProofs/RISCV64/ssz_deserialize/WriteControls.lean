import SszProofs.RISCV64.ssz_deserialize.WriteState

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64 Ssz.Contract.Deserialize Ssz.Layout
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.Proofs.Reference.Frame (AgreeOn sameBytes_of_agree u64At_same bytesAt_same)

set_option maxRecDepth 100000

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}
variable {xn : List (Addr × Addr)} {J : Nat} {out : CPU} {ectx : Env} {trace : List Ssz.RISCV64.Event}
variable {init : Memory} {size : Nat} {W : List (Addr × Addr)}
variable (g : Good base e m a P) (C : CallFacts e m a P)
variable (hx : XN P xn) (O : Out base e m a P xn J out trace ectx)
variable (hW : WritePlaces a P W) (hzero : ZeroPrefix out.mem (zeroStart a P) (a.value + size) init)
variable (hsize : writtenExtent m a = size)
include g C hx O hW hzero hsize

abbrev writeMemory (init : Memory) (W : List (Addr × Addr)) : Bytes := fun p => (writes init W).read8 p

/-- Written setup words leave the descriptor and the serialized input unchanged. -/
theorem writeInput_bytes :
    AgreeOn (descriptorBytes m a.type) m (writeMemory init W) ∧
      AgreeOn (Within (startOf m a) (countOf m a)) m (writeMemory init W) := by
  have hbig : 256 ≤ scratchSize m a.scratch := C.big
  have hsz := g.ent.2.2.2.2.2.2.1
  have hwsize : writtenExtent m a ≤ valueExtent m a := by
    unfold writtenExtent valueExtent
    split
    · cases reference m a <;> simp
    · exact le_rfl
  have hDesc := g.ent.2.2.2.2.2.2.2.1
  have hEnc := g.ent.2.2.2.2.2.2.2.2.1
  have hScDesc := g.ent.2.2.2.2.2.2.2.2.2.1
  have hScEnc := g.ent.2.2.2.2.2.2.2.2.2.2.1
  have hBytes := g.ent.2.1.2.2.2.1
  unfold Apart D at hDesc hScDesc
  unfold Apart at hEnc hScEnc
  constructor
  · intro p hp
    have hstack : ¬Machine.stack bound e p := notStack g.adm (Or.inl hp)
    have hp' := hp
    unfold descriptorBytes Within at hp'
    have ctx : ¬Within (a.scratch + 112) 16 p := by unfold Within; omega
    have val : ¬Within a.value size p := by unfold Within; omega
    change (writes init W).read8 p = m p
    rw [writeSetup_keep g C hx O hW hzero hstack ctx val]
    refine mc_eq g C hx p hstack ?_
    omega
  · intro p hp
    have hstack : ¬Machine.stack bound e p := notStack g.adm (Or.inr (Or.inr (Or.inl hp)))
    have hp' := hp
    unfold Within startOf countOf at hp'
    have ctx : ¬Within (a.scratch + 112) 16 p := by unfold Within; omega
    have val : ¬Within a.value size p := by unfold Within; omega
    change (writes init W).read8 p = m p
    rw [writeSetup_keep g C hx O hW hzero hstack ctx val]
    refine mc_eq g C hx p hstack ?_
    omega

/-- Opcode loads of the ByteList offset and count observe the same header as at entry. -/
theorem writeHeader_bytes :
    AgreeOn (Within a.serialized 24) m (writeMemory init W) := by
  have hbig : 256 ≤ scratchSize m a.scratch := C.big
  have hwsize : writtenExtent m a ≤ valueExtent m a := by
    unfold writtenExtent valueExtent
    split
    · cases reference m a <;> simp
    · exact le_rfl
  have hEnc := g.ent.2.2.2.2.2.2.2.2.1
  have hScEnc := g.ent.2.2.2.2.2.2.2.2.2.2.1
  have hOff := g.ent.2.1.2.1
  have hBytes := g.ent.2.1.2.2.2.1
  unfold Apart at hEnc hScEnc
  intro p hp
  have hstack : ¬Machine.stack bound e p := notStack g.adm (Or.inr (Or.inl hp))
  have hp' := hp
  unfold Within at hp'
  have ctx : ¬Within (a.scratch + 112) 16 p := by unfold Within; omega
  have val : ¬Within a.value size p := by unfold Within; omega
  change (writes init W).read8 p = m p
  rw [writeSetup_keep g C hx O hW hzero hstack ctx val]
  refine mc_eq g C hx p hstack ?_
  omega

theorem sharedScratch_bytes {p : Addr} (hs : Within a.scratch (scratchSize m a.scratch) p)
    (hc : ¬Within (a.scratch + 112) 16 p) :
    writeMemory init W p = mcOf base e a P xn p := by
  have hsW : writable m a p := Or.inr hs
  have hstack : ¬Machine.stack bound e p := fun ht => (g.adm.stackApart p ht).2.2 hsW
  have hval : ¬Within a.value size p := by
    intro h
    rw [← hsize] at h
    exact (valueSeparate g h).2 hs
  exact writeSetup_keep g C hx O hW hzero hstack hc hval

theorem writeScratch_word {k : Nat} (hk : k + 8 ≤ 144) (hSlot : k + 8 ≤ 112 ∨ 128 ≤ k) :
    u64At (writeMemory init W) (a.scratch + k) = u64At (mcOf base e a P xn) (a.scratch + k) := by
  have hs : a.scratch + 144 ≤ 2 ^ 64 := scF C
  have hBig : 256 ≤ scratchSize m a.scratch := C.big
  apply u64At_same (sameBytes_of_agree _ (by omega))
  intro p hp
  apply sharedScratch_bytes g C hx O hW hzero hsize
  · unfold Within at hp ⊢
    omega
  · unfold Within at hp ⊢
    omega

theorem writeZeroTable (old : ZeroTable (mcOf base e a P xn) (zv base).toNat) :
    ZeroTable (writeMemory init W) (zv base).toNat := by
  refine ⟨old.1, ?_⟩
  intro d hd
  have hbig : 256 ≤ scratchSize m a.scratch := C.big
  have hr : AgreeOn (Within ((zv base).toNat + 32 * d) 32) (mcOf base e a P xn) (writeMemory init W) := by
    intro p hp
    have hi : Machine.image e p := zt_image g (within_sub (by omega) (by omega) hp)
    have hstack : ¬Machine.stack bound e p := fun h => (g.adm.stackApart p h).1 hi
    have ctx : ¬Within (a.scratch + 112) 16 p := fun h => g.adm.dataApart p
      (scr_w g C (within_sub (by omega) (by omega) h)) hi
    have val : ¬Within a.value size p := by
      intro h
      rw [← hsize] at h
      exact g.adm.dataApart p (Or.inl h) hi
    exact writeSetup_keep g C hx O hW hzero hstack ctx val
  have h64 := old.1
  unfold Fits at h64
  rw [bytesAt_same (sameBytes_of_agree hr (by omega)), old.2 d hd]

theorem writeInput_unchanged (hWlocal : WriteLocal e m a W) :
    ∀ p, ¬writable m a p → ¬Machine.stack bound e p → writeMemory init W p = m p := by
  intro p hw hstack
  have hs : ¬Within a.scratch (scratchSize m a.scratch) p := fun h => hw (Or.inr h)
  have hv : ¬Within a.value size p := fun h => hw (Or.inl (hsize.symm ▸ h))
  have hz : ¬(zeroStart a P ≤ p.toNat ∧ p.toNat < a.value + size) := by
    intro h
    apply hv
    unfold zeroStart at h
    unfold Within
    split at h <;> omega
  change (writes init W).read8 p = m p
  rw [writeLocal_keep hWlocal init p hstack hs, hzero p, ite_eq_right hz]
  exact Out.unch g C hx O p hw hstack


end

end Ssz.RISCV64.ssz_deserialize
