import SszProofs.RISCV64.ssz_build_proof.PubLevel3
import SszProofs.RISCV64.ssz_hash_tree_root.PubNJoint
import SszProofs.RISCV64.ssz_hash_tree_root.PubNChild
import SszProofs.RISCV64.ssz_hash_tree_root.PubF

/-! `ssz_build_proof` public trace: what two call memories of a level agree on (`Pr.callMem`), and the
`Level` equality `LvB` that the two runs carry through the level induction.

`LvB lv u₁ u₂`: the 80 bytes of the `Level` at `lv` are equal in the two states. Two calls of
`ssz_subtree_root` or `ssz_child_level` read all 80 bytes (`RdSn`, `RdCn`), the walk fields included,
which the earlier calls on the same `Level` may have moved. -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.VL
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Mem (writes)
open Ssz.Proofs.Reference.Frame (AgreeOn SlotAgree)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (ctxOf)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {u : CPU}

/-- Frame stores below the slots keep every writable byte. -/
theorem frame_keepW (adm : Adm b e m a) (hb : 192 ≤ b) {N : Nat} {W : List (Addr × Addr)} {R : Regs} {t : CPU}
    (st : St Tr e.base u N W R t) (hW : ∀ w ∈ W, ∃ k, k + 8 ≤ 96 ∧ k % 8 = 0 ∧ k ≠ 56 ∧ w.1 = sp1 e + ofN k) :
    ∀ p, writable m a p → t.mem.read8 p = u.mem.read8 p := by
  have hm : t.mem = writes u.mem W := st.mem
  intro p hp
  rw [hm]
  apply writes_read8_keep
  intro w hw
  obtain ⟨k, hk, -, -, he⟩ := hW w hw
  rw [he]; exact frame_notW adm hb hk hp

/-- The `Level` bytes are kept where the writable bytes are kept. -/
theorem lv_keepW (ent : entry m a) (st : Ssz.Proofs.Reference.CallSite.BuildProofCall.LevelState m
      (fun p => u.mem.read8 p) a lv w i s) {t : CPU} (hs : ∀ p, writable m a p → t.mem.read8 p = u.mem.read8 p) :
    ∀ j < 80, t.mem.read8 (addr (lv + j)) = u.mem.read8 (addr (lv + j)) := by
  obtain ⟨h1, h2, h3⟩ := st_fits ent st
  exact fun j hj => hs _ (wr_range ent (x := lv) (n := 80) (Or.inl ⟨by omega, by omega⟩) j hj)

theorem LvB.step {u₁ u₂ t₁ t₂ : CPU} (h : LvB lv u₁ u₂) (k₁ : ∀ j < 80, t₁.mem.read8 (addr (lv + j)) = u₁.mem.read8 (addr (lv + j)))
    (k₂ : ∀ j < 80, t₂.mem.read8 (addr (lv + j)) = u₂.mem.read8 (addr (lv + j))) : LvB lv t₁ t₂ :=
  fun j hj => by rw [k₁ j hj, k₂ j hj]; exact h j hj

/-- `Level` bytes of a `Level` equal in the two states are the same record. -/
theorem LvB.levelAt {u₁ u₂ : CPU} (h : LvB lv u₁ u₂) :
    levelAt (fun p => u₁.mem.read8 p) lv = levelAt (fun p => u₂.mem.read8 p) lv :=
  (Ssz.Proofs.Reference.Frame.levelAt_same (m := fun p => u₁.mem.read8 p) (m' := fun p => u₂.mem.read8 p)
    (fun j hj => (h j hj).symm)).symm

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

set_option maxHeartbeats 4000000 in
/-- **What two call memories with `Cr` states agree on**: the descriptor, the first 48 `Ctx` bytes, the zero
table and the slot's value span; and the call-memory forms of the descriptor, the zero table address and
the slot span. -/
theorem Pr.callMem (hbig : ¬scr m₁ a < nScr m₁ a) {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc₁ acc₂ : List ByteArray} {v₁ v₂ : CPU} (c₁ : Cr bound e₁ m₁ a P lv w i s used acc₁ v₁)
    (c₂ : Cr bound e₂ m₂ a P lv w i s used acc₂ v₂) (hag : SlotAgree m₁ m₂ a.type i s) :
    (∀ p, descriptorBytes m₁ a.type p → v₁.mem.read8 p = v₂.mem.read8 p) ∧
    (∀ p, Within (a.scratch + 96) 48 p → v₁.mem.read8 p = v₂.mem.read8 p) ∧
    (∀ p, Within (ssz_hash_tree_root.zv e₁.base).toNat (65 * 32) p → v₁.mem.read8 p = v₂.mem.read8 p) ∧
    (∀ p, Ssz.Contract.L0.slotSpan (descriptorAt m₁ a.type) m₁ i s p → v₁.mem.read8 p = v₂.mem.read8 p) ∧
    descriptorBytes (fun p => v₁.mem.read8 p) a.type = descriptorBytes m₁ a.type ∧
    ctxZero (fun p => v₁.mem.read8 p) (ctxOf a) = (ssz_hash_tree_root.zv e₁.base).toNat ∧
    Ssz.Contract.L0.slotSpan (descriptorAt (fun p => v₁.mem.read8 p) a.type) (fun p => v₁.mem.read8 p) i s =
      Ssz.Contract.L0.slotSpan (descriptorAt m₁ a.type) m₁ i s := by
  have hb : 192 ≤ bound := by unfold bound; omega
  have hv := pr.ent₁.1.1
  have hbig₂ : ¬scr m₂ a < nScr m₂ a := by rw [pr.scr_same, pr.nScr_same]; exact hbig
  have hs₁ := big_scr hv hbig
  have hs₂ := big_scr pr.ent₂.1.1 hbig₂
  have sF₁ := (facts pr.ent₁ pr.adm₁).sF
  have sF₂ := (facts pr.ent₂ pr.adm₂).sF
  unfold scr at sF₁ sF₂ hs₁ hs₂
  have hF : a.scratch + 144 ≤ 2 ^ 64 := by omega
  have hD := pr.descSame
  have hd₂ : descriptorBytes m₂ a.type = descriptorBytes m₁ a.type := by
    funext p; unfold descriptorBytes; rw [hD.size]
  have W₁ := c₁.inv.ctx
  have W₂ := c₂.inv.ctx
  have dA₁ : AgreeOn (descriptorBytes m₁ a.type) m₁ (fun p => v₁.mem.read8 p) :=
    fun p hp => c₁.inv.keep p (Or.inl (Or.inl hp))
  have dA₂ : AgreeOn (descriptorBytes m₂ a.type) m₂ (fun p => v₂.mem.read8 p) :=
    fun p hp => c₂.inv.keep p (Or.inl (Or.inl hp))
  have sA₁ : AgreeOn (Ssz.Contract.L0.slotSpan (descriptorAt m₁ a.type) m₁ i s) m₁ (fun p => v₁.mem.read8 p) :=
    fun p hp => c₁.inv.keep p (Or.inl (Or.inr (Or.inl (c₁.st.sub p hp))))
  have sA₂ : AgreeOn (Ssz.Contract.L0.slotSpan (descriptorAt m₂ a.type) m₂ i s) m₂ (fun p => v₂.mem.read8 p) :=
    fun p hp => c₂.inv.keep p (Or.inl (Or.inr (Or.inl (c₂.st.sub p hp))))
  have spanEq : Ssz.Contract.L0.slotSpan (descriptorAt m₂ a.type) m₂ i s =
      Ssz.Contract.L0.slotSpan (descriptorAt m₁ a.type) m₁ i s := hag.slotSame.span
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    have hp₂ : descriptorBytes m₂ a.type p := by rw [hd₂]; exact hp
    exact (dA₁ p hp).trans ((pr.ag p (Or.inl hp)).trans (dA₂ p hp₂).symm)
  · intro p hc
    have hin : InScr a p := by unfold InScr Within at *; omega
    have W : ∀ k, (k = 0 ∨ k = 8 ∨ k = 16 ∨ k = 24 ∨ k = 32 ∨ k = 40) →
        u64At (fun p => v₁.mem.read8 p) (a.scratch + 96 + k) = u64At (fun p => v₂.mem.read8 p) (a.scratch + 96 + k) := by
      intro k hk
      rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [Nat.add_zero, W₁.nodes, W₂.nodes, pr.nOff_same]
      · rw [show a.scratch + 96 + 8 = a.scratch + 104 by omega, W₁.fields, W₂.fields, pr.fOff_same]
      · rw [show a.scratch + 96 + 16 = a.scratch + 112 by omega, W₁.write, W₂.write]
      · rw [show a.scratch + 96 + 24 = a.scratch + 120 by omega, W₁.end0, W₂.end0]
      · rw [show a.scratch + 96 + 32 = a.scratch + 128 by omega, W₁.sha, W₂.sha]
      · rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega, W₁.zero, W₂.zero, pr.base]
    unfold Within at hc
    have hk : (p.toNat - (a.scratch + 96)) / 8 * 8 = 0 ∨ (p.toNat - (a.scratch + 96)) / 8 * 8 = 8 ∨
        (p.toNat - (a.scratch + 96)) / 8 * 8 = 16 ∨ (p.toNat - (a.scratch + 96)) / 8 * 8 = 24 ∨
        (p.toNat - (a.scratch + 96)) / 8 * 8 = 32 ∨ (p.toNat - (a.scratch + 96)) / 8 * 8 = 40 := by omega
    have pe : p = addr (a.scratch + 96 + (p.toNat - (a.scratch + 96)) / 8 * 8 + (p.toNat - (a.scratch + 96)) % 8) := by
      apply BitVec.eq_of_toNat_eq
      simp only [addr, BitVec.toNat_ofNat]
      have := p.isLt
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    rw [pe]
    exact Ssz.RISCV64.MerkleRec.byte_of_u64eq (W _ hk) _ (by omega)
  · intro p hz
    have Z₁ := ssz_hash_tree_root.zt_holds pr.adm₁ (fun p hp => c₁.inv.keep p (Or.inr hp))
    have Z₂ := ssz_hash_tree_root.zt_holds pr.adm₂ (fun p hp => c₂.inv.keep p (Or.inr hp))
    rw [pr.base] at Z₂
    exact ssz_hash_tree_root.zt_bytes_eq Z₁ Z₂ hz
  · intro p hp
    have hp₂ : Ssz.Contract.L0.slotSpan (descriptorAt m₂ a.type) m₂ i s p := by rw [spanEq]; exact hp
    exact (sA₁ p hp).trans ((pr.ag p (Or.inr (Or.inl (c₁.st.sub p hp)))).trans (sA₂ p hp₂).symm)
  · exact Ssz.Proofs.Reference.Frame.descriptorBytes_frame hv dA₁
  · have hzv : (zvB e₁.base).toNat = (ssz_hash_tree_root.zv e₁.base).toNat := by rw [zvB_eq]
    unfold ctxZero ctxOf scrCtx
    rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega, W₁.zero, hzv]
  · have hS : SlotAgree m₁ (fun p => v₁.mem.read8 p) a.type i s :=
      Ssz.Proofs.Reference.Frame.SlotAgree.mk hv c₁.st.level.1 dA₁ sA₁
    exact hS.slotSame.span

end

end Ssz.RISCV64.ssz_build_proof
