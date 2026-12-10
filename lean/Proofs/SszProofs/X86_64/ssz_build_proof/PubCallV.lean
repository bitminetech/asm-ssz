import SszProofs.X86_64.ssz_build_proof.PubTop
import SszProofs.X86_64.ssz_hash_tree_root.PubVal

/-! The `ssz_value_level` call of both runs: the callee memories agree on what
`ssz_value_level.sameRunD` asks for (`Pr.callV_agree`), and the call part has equal observations
(`Pr.callV`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (ctxOf vlArgs)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- A readable byte keeps its entry value at the `ssz_value_level` call. -/
theorem mcV_readable {P : Nat} (w : Cpu) (c : AtV e m a P w) (p : Val) (hp : readable m a p) : mcV w p = m p := by
  rw [h.mcV_off w c p (h.readable_not_stack hp)]; exact c.inv.rd p hp

/-- The `nodes` word of the `Ctx` at the call. -/
theorem mcV_nodes (hb : Big m a) {P : Nat} (w : Cpu) (c : AtV e m a P w) :
    (X86.step c241 w).mem.readSize .q (nv (a.scratch + 96)) = nv (a.type + (descriptorAt m a.type).nodesOffset) := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have cw : CtxW e m a (X86.step c241 w).mem := c.inv.ctx.transfer (by omega) (fun p cb => by
    have ns : ¬stack e p := fun s' => h.writable_not_stack (h.ctx_writable hb p cb) s'
    exact h.mcV_off w c p ns)
  exact cw.nodes

/-- The `fields` word of the `Ctx` at the call. -/
theorem mcV_fields (hb : Big m a) {P : Nat} (w : Cpu) (c : AtV e m a P w) :
    (X86.step c241 w).mem.readSize .q (nv (a.scratch + 104)) = nv (a.type + (descriptorAt m a.type).fieldsOffset) := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have cw : CtxW e m a (X86.step c241 w).mem := c.inv.ctx.transfer (by omega) (fun p cb => by
    have ns : ¬stack e p := fun s' => h.writable_not_stack (h.ctx_writable hb p cb) s'
    exact h.mcV_off w c p ns)
  exact cw.fields

/-- A slot word at the call. -/
theorem mcV_slot {P : Nat} (w : Cpu) (c : AtV e m a P w) (k : Nat) (hk : k ≤ 16) :
    (X86.step c241 w).mem.readSize .q (nv (slotN e + k)) = w.mem.readSize .q (nv (slotN e + k)) := by
  have r := h.room
  apply ssz_hash_tree_root.read_same _ (by unfold slotN; omega)
  intro j hj
  exact h.mcV_eq w c _ (Or.inr (by unfold slotN; rw [toNat_ofNat_lt (by omega)]; omega))

theorem u64_slot {P : Nat} (w : Cpu) (c : AtV e m a P w) (k : Nat) (hk : k ≤ 16) (v : Nat) (hv : v < 2 ^ 64)
    (hw : w.mem.readSize .q (SP e + BitVec.ofNat 64 k) = nv v) : u64At (mcV w) (slotN e + k) = v := by
  have r := h.room
  exact ssz_hash_tree_root.u64_of_read _ (slotN e + k) v (by unfold slotN; omega) hv
    (by rw [h.mcV_slot w c k hk, ← h.sp_add k (by omega)]; exact hw)

end Setup

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

/-- The two `ssz_value_level` call memories agree on the descriptor, the `Ctx` word at `scratch + 96`
and the slot words 0 and 16. -/
theorem Pr.callV_agree (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {P : Nat} {w₁ w₂ : Cpu} (c₁ : AtV e₁ m₁ a P w₁)
    (c₂ : AtV e₂ m₂ a P w₂) :
    (∀ p, (descriptorBytes (mcV w₁) a.type p ∨ Within (a.scratch + scrCtx) 16 p) → mcV w₁ p = mcV w₂ p) ∧
    u64At (mcV w₁) (slotN e₁) = u64At (mcV w₂) (slotN e₁) ∧
    u64At (mcV w₁) (slotN e₁ + 16) = u64At (mcV w₂) (slotN e₁ + 16) := by
  obtain ⟨s256, sfit, s8⟩ := pr.h₁.scr_big hb₁
  have hD := pr.descSame
  have r := pr.h₁.room
  have hn : slotN e₂ = slotN e₁ := by unfold slotN; rw [pr.E.rsp]
  have hdb₁ : descriptorBytes (mcV w₁) a.type = descriptorBytes m₁ a.type :=
    Frame.descriptorBytes_frame pr.h₁.desc_valid (fun p hp => pr.h₁.mcV_readable w₁ c₁ p (Or.inl hp))
  have hdb₂ : descriptorBytes m₂ a.type = descriptorBytes m₁ a.type :=
    Frame.descriptorBytes_frame pr.h₁.desc_valid (fun p hp => (pr.ag p (Or.inl hp)).symm)
  have av : a.value < 2 ^ 64 := pr.h₁.adm.argFit _ (by simp [args])
  have tf : ∀ m, topFormV m a < 2 ^ 64 := fun m => by unfold topFormV; split <;> omega
  refine ⟨fun p hp => ?_, ?_, ?_⟩
  · rcases hp with hp | hp
    · rw [hdb₁] at hp
      have hp₂ : readable m₂ a p := Or.inl (by rw [hdb₂]; exact hp)
      have ns₂ : ¬stack e₂ p := fun s => pr.h₁.readable_not_stack (Or.inl hp) ((pr.E.stack p).mpr s)
      rw [pr.h₁.mcV_readable w₁ c₁ p (Or.inl hp), pr.h₂.mcV_off w₂ c₂ p ns₂, c₂.inv.rd p hp₂]
      exact pr.ag p (Or.inl hp)
    · unfold Within at hp
      unfold scrCtx at hp
      by_cases hlo : p.toNat < a.scratch + 104
      · have e1 := pr.h₁.mcV_nodes hb₁ w₁ c₁
        have e2 := pr.h₂.mcV_nodes hb₂ w₂ c₂
        rw [hD.nodesOffset] at e2
        have pe : p = nv (a.scratch + 96) + BitVec.ofNat 64 (p.toNat - (a.scratch + 96)) := by
          rw [nv_add]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ofNat]; have := p.isLt
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [pe]
        exact read_of_load (by rw [e1, e2]) _ (by omega)
      · have e1 := pr.h₁.mcV_fields hb₁ w₁ c₁
        have e2 := pr.h₂.mcV_fields hb₂ w₂ c₂
        rw [hD.fieldsOffset] at e2
        have pe : p = nv (a.scratch + 104) + BitVec.ofNat 64 (p.toNat - (a.scratch + 104)) := by
          rw [nv_add]; apply BitVec.eq_of_toNat_eq
          simp only [BitVec.toNat_ofNat]; have := p.isLt
          rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
        rw [pe]
        exact read_of_load (by rw [e1, e2]) _ (by omega)
  · have q1 := pr.h₁.u64_slot w₁ c₁ 0 (by decide) _ av c₁.slotP
    have q2 := pr.h₂.u64_slot w₂ c₂ 0 (by decide) _ av c₂.slotP
    rw [Nat.add_zero] at q1 q2; rw [hn] at q2; rw [q1, q2]
  · rw [pr.h₁.u64_slot w₁ c₁ 16 (by decide) _ (tf m₁) c₁.slotF, ← hn,
      pr.h₂.u64_slot w₂ c₂ 16 (by decide) _ (tf m₂) c₂.slotF]
    unfold topFormV; rw [pr.rootNode_same]

/-- The `ssz_value_level` call part of both runs. -/
theorem Pr.call_v (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {P : Nat} {w₁ w₂ : Cpu} (c₁ : AtV e₁ m₁ a P w₁)
    (c₂ : AtV e₂ m₂ a P w₂) :
    ∃ f₁ f₂, BTwo e₁ e₂ m₁ m₂ a w₁ f₁ w₂ f₂ ∧ AfterV e₁ m₁ a P f₁ ∧ AfterV e₂ m₂ a P f₂ := by
  obtain ⟨t₁, f₁, k₁, -, P₁, A₁, -, tr₁, rfl, l₁, X₁, Ad₁, en₁⟩ := pr.h₁.call_value hb₁ w₁ c₁
  obtain ⟨t₂, f₂, k₂, -, P₂, A₂, -, tr₂, rfl, l₂, X₂, Ad₂, en₂⟩ := pr.h₂.call_value hb₂ w₂ c₂
  have hD := pr.descSame
  have hn : slotN e₂ = slotN e₁ := by unfold slotN; rw [pr.E.rsp]
  have hvl : vlArgs m₂ a (slotN e₂) = vlArgs m₁ a (slotN e₁) := by
    unfold vlArgs; rw [hn, hD.root, Frame.nodeAddr_same hD]
  rw [hvl] at Ad₂ en₂
  obtain ⟨agV, eP, eF⟩ := pr.callV_agree hb₁ hb₂ c₁ c₂
  have ceV : SameEnv (cenvV e₁ w₁) (cenvV e₂ w₂) :=
    ⟨pr.E.link, by rw [pr.h₁.cenvV_rsp w₁ c₁, pr.h₂.cenvV_rsp w₂ c₂, pr.E.rsp], rfl⟩
  have SV := ssz_value_level.sameRunD en₁ en₂ Ad₁ Ad₂ ceV agV eP eF X₁ X₂
  refine ⟨f₁, f₂, BTwo.call pr.E ceV rfl rfl rfl rfl (pr.h₁.cstackV_sub w₁ c₁) (pr.h₂.cstackV_sub w₂ c₂) ?_ ?_ SV
    (l₁ ▸ P₁) (l₂ ▸ P₂), A₁, A₂⟩
  · rw [c241]; simp only [accessOf_call]; rw [c₁.rsp, c₂.rsp, pr.sp_eq]
  · rw [c241]; simp only [callName]; rw [c₁.rip, c₂.rip, pr.E.link]

/-- **`TopPair`**: label 30 to label 31 of the top level in both runs. -/
theorem Pr.top (P : Nat) : TopPair e₁ e₂ m₁ m₂ a P := by
  intro u₁ u₂ hu₁ hu₂ hb₁ hb₂
  obtain ⟨v₁, v₂, T1, V₁, V₂⟩ := pr.slot hu₁ hu₂ hb₁ hb₂
  obtain ⟨f₁, f₂, T2, F₁, F₂⟩ := pr.call_v hb₁ hb₂ V₁ V₂
  obtain ⟨x₁, x₂, T3, W₁, W₂, lvb⟩ := pr.work hb₁ hb₂ F₁ F₂
  have hroot : (descriptorAt m₂ a.type).root = (descriptorAt m₁ a.type).root := pr.descSame.root
  have hslot : MerkleLinks.topSlot m₂ a.type a.value = MerkleLinks.topSlot m₁ a.type a.value :=
    Frame.topSlot_frame pr.h₁.desc_valid (fun p hp => (pr.ag p (Or.inl hp)).symm)
  rw [hroot, hslot] at W₂
  exact ⟨x₁, x₂, (T1.append T2).append T3, W₁, W₂, lvb⟩

end

end Ssz.X86_64.ssz_build_proof
