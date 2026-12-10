import SszProofs.X86_64.ssz_hash_tree_root.PubLocal
import SszProofs.X86_64.ssz_hash_tree_root.PubCallV
import SszProofs.X86_64.ssz_hash_tree_root.PubVal

/-! The public values of two runs of `ssz_hash_tree_root` from memories that agree on the
readable bytes, and the agreement of the two `ssz_value_level` call memories.

- `rootAddr_same`, `big_same`, `topForm_same`: the root node address, the size check and the
  form are functions of the descriptor and the size word.
- `callV_agree`: the two `ssz_value_level` call memories agree on the descriptor, the first two
  `Ctx` words and the slot words 0 and 16 (`ssz_value_level.sameRunD`). -/
namespace Ssz.X86_64.ssz_hash_tree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.HashTreeRoot Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved zeroD retI)

variable {a : Args}

theorem descSame {e₁ : Env} {m₁ m₂ : Bytes} (h₁ : Setup e₁ m₁ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    Frame.DescSame (descriptorAt m₁ a.type) (descriptorAt m₂ a.type) :=
  desc_agree h₁.desc_valid (fun p hp => ag p (Or.inl hp))

theorem rootAddr_same {e₁ : Env} {m₁ m₂ : Bytes} (h₁ : Setup e₁ m₁ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    rootAddr m₂ a = rootAddr m₁ a := by
  have hD := descSame h₁ ag
  unfold rootAddr; rw [Frame.nodeAddr_same hD, hD.root]

theorem rootNode_same {e₁ : Env} {m₁ m₂ : Bytes} (h₁ : Setup e₁ m₁ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    rootNode m₂ a.type = rootNode m₁ a.type := by
  have hD := descSame h₁ ag
  unfold rootNode; rw [hD.root, hD.node]

theorem scratchSize_same {e₁ : Env} {m₁ m₂ : Bytes} (h₁ : Setup e₁ m₁ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    scratchSize m₂ a.scratch = scratchSize m₁ a.scratch := by
  have sf := h₁.scratch_fits
  obtain ⟨s8, s8', _⟩ := h₁.entry.2.1
  unfold scratchSize
  exact Frame.u64At_same (Frame.sameBytes_of_agree (fun p hp => (ag p (Or.inr (Or.inr hp))).symm)
    (by unfold Fits at *; omega))

theorem big_same {e₁ : Env} {m₁ m₂ : Bytes} (h₁ : Setup e₁ m₁ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    (scratchSize m₂ a.scratch < (rootNode m₂ a.type).scratch) = (scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch) := by
  rw [scratchSize_same h₁ ag, rootNode_same h₁ ag]

theorem topForm_same {e₁ : Env} {m₁ m₂ : Bytes} (h₁ : Setup e₁ m₁ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    topForm m₂ a = topForm m₁ a := by
  unfold topForm; rw [rootNode_same h₁ ag]

namespace Setup
variable {e : Env} {m : Bytes} (h : Setup e m a)
include h

/-- A readable byte keeps its entry value at the `ssz_value_level` call. -/
theorem mcV_readable (hb : Big m a) (w : Cpu) (c : AtV e m a w) (p : Val) (hp : readable m a p) : mcV w p = m p := by
  have ns := h.readable_not_stack hp
  rw [h.mcV_off w c p ns, c.keep p ns (h.readable_not_ctx hb p hp)]

/-- The `nodes` word of the `Ctx` at the call. -/
theorem mcV_nodes (hb : Big m a) (w : Cpu) (c : AtV e m a w) :
    (X86.step callV w).mem.readSize .q (nv (a.scratch + 96)) = nv (a.type + (descriptorAt m a.type).nodesOffset) := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have cw : CtxWords e m a (X86.step callV w).mem := c.ctx.transfer (by omega) (fun p cb => by
    have ns : ¬stack e p := fun s' => h.writable_not_stack (h.ctx_writable hb p cb) s'
    exact h.mcV_off w c p ns)
  exact cw.nodes

/-- The `fields` word of the `Ctx` at the call. -/
theorem mcV_fields (hb : Big m a) (w : Cpu) (c : AtV e m a w) :
    (X86.step callV w).mem.readSize .q (nv (a.scratch + 104)) = nv (a.type + (descriptorAt m a.type).fieldsOffset) := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have cw : CtxWords e m a (X86.step callV w).mem := c.ctx.transfer (by omega) (fun p cb => by
    have ns : ¬stack e p := fun s' => h.writable_not_stack (h.ctx_writable hb p cb) s'
    exact h.mcV_off w c p ns)
  exact cw.fields

/-- A slot word at the call. -/
theorem mcV_slot (w : Cpu) (c : AtV e m a w) (k : Nat) (hk : k ≤ 16) :
    (X86.step callV w).mem.readSize .q (nv (slotN e + k)) = w.mem.readSize .q (nv (slotN e + k)) := by
  have r := h.room
  apply read_same _ (by unfold slotN; omega)
  intro j hj
  exact h.mcV_eq w c _ (Or.inr (by unfold slotN; rw [toNat_ofNat_lt (by omega)]; omega))

theorem u64_slot (w : Cpu) (c : AtV e m a w) (k : Nat) (hk : k ≤ 16) (v : Nat) (hv : v < 2 ^ 64)
    (hw : w.mem.readSize .q (nv (slotN e + k)) = nv v) : u64At (mcV w) (slotN e + k) = v := by
  have r := h.room
  exact u64_of_read _ _ _ (by unfold slotN; omega) hv (by rw [h.mcV_slot w c k hk, hw])

end Setup

/-- The two `ssz_value_level` call memories agree on the bytes `sameRunD` asks for. -/
theorem callV_agree {e₁ e₂ : Env} {m₁ m₂ : Bytes} (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) (hb₁ : Big m₁ a) (hb₂ : Big m₂ a)
    {w₁ w₂ : Cpu} (c₁ : AtV e₁ m₁ a w₁) (c₂ : AtV e₂ m₂ a w₂) :
    (∀ p, (descriptorBytes (mcV w₁) a.type p ∨ Within (a.scratch + 96) 16 p) → mcV w₁ p = mcV w₂ p) ∧
    u64At (mcV w₁) (slotN e₁) = u64At (mcV w₂) (slotN e₁) ∧
    u64At (mcV w₁) (slotN e₁ + 16) = u64At (mcV w₂) (slotN e₁ + 16) := by
  obtain ⟨s256, sfit, s8⟩ := h₁.scr_big hb₁
  have hD := descSame h₁ ag
  have hn : slotN e₂ = slotN e₁ := by unfold slotN; rw [E.rsp]
  have off : ∀ p, readable m₁ a p → mcV w₁ p = mcV w₂ p := fun p hp => by
    have ns₂ : ¬stack e₂ p := fun s => h₁.readable_not_stack hp ((E.stack p).mpr s)
    rw [h₁.mcV_readable hb₁ w₁ c₁ p hp, h₂.mcV_off w₂ c₂ p ns₂, c₂.keep p ns₂ (h₁.readable_not_ctx hb₁ p hp)]
    exact ag p hp
  have hdb : descriptorBytes (mcV w₁) a.type = descriptorBytes m₁ a.type :=
    Frame.descriptorBytes_frame h₁.desc_valid (fun p hp => h₁.mcV_readable hb₁ w₁ c₁ p (Or.inl hp))
  have av : a.value < 2 ^ 64 := h₁.adm.argFit _ (by simp [args])
  have tf : ∀ m, topForm m a < 2 ^ 64 := fun m => by
    unfold topForm; split <;> decide
  refine ⟨fun p hp => ?_, ?_, ?_⟩
  · rcases hp with hp | hp
    · rw [hdb] at hp; exact off p (Or.inl hp)
    · unfold Within at hp
      by_cases hlo : p.toNat < a.scratch + 104
      · have e1 := h₁.mcV_nodes hb₁ w₁ c₁
        have e2 := h₂.mcV_nodes hb₂ w₂ c₂
        rw [hD.nodesOffset] at e2
        have pe : p = nv (a.scratch + 96) + BitVec.ofNat 64 (p.toNat - (a.scratch + 96)) := by
          rw [nv_add]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ofNat]; have := p.isLt
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [pe]
        exact read_of_load (by rw [e1, e2]) _ (by omega)
      · have e1 := h₁.mcV_fields hb₁ w₁ c₁
        have e2 := h₂.mcV_fields hb₂ w₂ c₂
        rw [hD.fieldsOffset] at e2
        have pe : p = nv (a.scratch + 104) + BitVec.ofNat 64 (p.toNat - (a.scratch + 104)) := by
          rw [nv_add]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ofNat]; have := p.isLt
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [pe]
        exact read_of_load (by rw [e1, e2]) _ (by omega)
  · have q1 := h₁.u64_slot w₁ c₁ 0 (by decide) _ av (by rw [Nat.add_zero]; exact c₁.slot.p)
    have q2 := h₂.u64_slot w₂ c₂ 0 (by decide) _ av (by rw [Nat.add_zero]; exact c₂.slot.p)
    rw [Nat.add_zero] at q1 q2; rw [hn] at q2; rw [q1, q2]
  · rw [h₁.u64_slot w₁ c₁ 16 (by decide) _ (tf m₁) (by
        rw [show nv (slotN e₁ + 16) = SP e₁ + 0x10 by unfold SP slotN; rw [nv_add]; rfl]; exact c₁.slot.form),
      ← hn, h₂.u64_slot w₂ c₂ 16 (by decide) _ (tf m₂) (by
        rw [show nv (slotN e₂ + 16) = SP e₂ + 0x10 by unfold SP slotN; rw [nv_add]; rfl]; exact c₂.slot.form),
      topForm_same h₁ ag]

end Ssz.X86_64.ssz_hash_tree_root
