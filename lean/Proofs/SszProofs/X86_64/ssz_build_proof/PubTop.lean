import SszProofs.X86_64.ssz_build_proof.PubHead2
import SszProofs.X86_64.ssz_level_leaf.PubAgree

/-! The two straight blocks around the `ssz_value_level` call of both runs: `slot_pt` / `work_pt`
(exact pieces of `slot_part` / `work_part`) and their pair lemmas `Pr.slot`, `Pr.work`. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)
open Ssz.X86_64.ssz_child_level (PT)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The root node address word `slotB` reads back. -/
theorem rootV_eq {P : Nat} {u : Cpu} (hu : At30 e m a P u) (hb : Big m a) : rootV u = nv (rootAddr m a) := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have r := h.room
  obtain ⟨sv, sb, ss, sr⟩ := hu.inv.slots
  have e0 : u.regs.get .rsp + 0 = SP e + BitVec.ofNat 64 0 := by rw [hu.rsp]; rfl
  have e8 : u.regs.get .rsp + 8 = SP e + BitVec.ofNat 64 8 := by rw [hu.rsp]; rfl
  have e120 : u.regs.get .rsp + 0x78 = SP e + BitVec.ofNat 64 120 := by rw [hu.rsp]; rfl
  have m0eq : slotM0 u = (u.mem.writeSize .q (SP e + BitVec.ofNat 64 0) (valV u)).writeSize .q
      (SP e + BitVec.ofNat 64 8) (valV u) := by
    unfold slotM0; rw [e0, e8]
  unfold rootV
  rw [m0eq, e120, h.frame_store 8 120 (by omega) (by omega) (by omega), h.frame_store 0 120 (by omega) (by omega)
    (by omega)]
  exact sr

theorem slot_pt {P : Nat} {u : Cpu} (hu : At30 e m a P u) (hb : Big m a) :
    ∃ v tr, AtV e m a P v ∧ PT e u v tr 14 (accessList (observe u slotB)) [] := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have r := h.room
  have text := h.inv_text hu.inv
  obtain ⟨tr, v, p, A⟩ := h.slot_part hu hb
  obtain ⟨tr', X⟩ := pt_block e 184 slotB l_slotB u hu.rip
    (slotB_straight u hu.live e.link text (fun k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rw [hu.rsp, h.sp_add k (by omega)]
      exact h.textApart_stack _ (by have := h.sp_toNat; omega) (by omega))) slotB_plain
  exact ⟨v, tr, A, p.pt (X.congr rfl (by decide) rfl rfl)⟩

theorem work_pt (hb : Big m a) {P : Nat} {u : Cpu} (hu : AfterV e m a P u) :
    ∃ v tr, At31 e m a P (a.scratch + 160) (a.scratch + 256) (descriptorAt m a.type).root
      (MerkleLinks.topSlot m a.type a.value) 0 [] v ∧ PT e u v tr 6 (accessList (observe u workB)) [] ∧
      HoldsLevel (fun p => v.mem.read p) (a.scratch + scrLevel) (topLv m a) := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have r := h.room
  obtain ⟨sv, sb, ss, sr⟩ := hu.inv.slots
  have e112 : u.regs.get .rsp + 0x70 = SP e + 0x70 := by rw [hu.rsp]
  have hscr : u.mem.readSize .q (u.regs.get .rsp + 0x70) = nv a.scratch := by rw [e112]; exact ss
  have addr : u.mem.readSize .q (u.regs.get .rsp + 0x70) + 0x100 = nv (a.scratch + 256) := by
    rw [hscr, ofNat_add_lit]
  have hz := CallSite.BuildProofCall.size_ge h.entry hb
  have w72 := work_need_ge h.entry.1.1 (CallSite.BuildProofCall.top_valid h.entry).1
  have wW : ∀ k < 8, writable m a (nv (a.scratch + 256 + k)) := fun k hk => h.scr_w _ (by omega) (by omega)
  obtain ⟨tr, v, p, A, H⟩ := h.work_part hb hu
  obtain ⟨tr', X⟩ := pt_block e 246 workB l_workB u hu.rip
    (workB_straight u hu.live e.link hu.text (by rw [addr]; exact h.textApart_writable _ (by omega) wW))
    workB_plain
  exact ⟨v, tr, A, p.pt (X.congr rfl (by decide) rfl rfl), H⟩

end Setup

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

/-- The two TOP_SLOT blocks. -/
theorem Pr.slot {P : Nat} {u₁ u₂ : Cpu} (hu₁ : At30 e₁ m₁ a P u₁) (hu₂ : At30 e₂ m₂ a P u₂) (hb₁ : Big m₁ a)
    (hb₂ : Big m₂ a) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧ AtV e₁ m₁ a P v₁ ∧ AtV e₂ m₂ a P v₂ := by
  obtain ⟨v₁, x₁, c₁, X₁⟩ := pr.h₁.slot_pt hu₁ hb₁
  obtain ⟨v₂, x₂, c₂, X₂⟩ := pr.h₂.slot_pt hu₂ hb₂
  refine ⟨v₁, v₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl ?_ rfl), c₁, c₂⟩
  rw [slotB_access u₁ hu₁.live, slotB_access u₂ hu₂.live, hu₁.rsp, hu₂.rsp, pr.sp_eq,
    show rootV u₁ = nv (rootAddr m₁ a) from pr.h₁.rootV_eq hu₁ hb₁,
    show rootV u₂ = nv (rootAddr m₂ a) from pr.h₂.rootV_eq hu₂ hb₂, pr.rootAddr_same]

/-- The two work blocks. -/
theorem Pr.work {P : Nat} {u₁ u₂ : Cpu} (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) (hu₁ : AfterV e₁ m₁ a P u₁)
    (hu₂ : AfterV e₂ m₂ a P u₂) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧
      At31 e₁ m₁ a P (a.scratch + 160) (a.scratch + 256) (descriptorAt m₁ a.type).root
        (MerkleLinks.topSlot m₁ a.type a.value) 0 [] v₁ ∧
      At31 e₂ m₂ a P (a.scratch + 160) (a.scratch + 256) (descriptorAt m₂ a.type).root
        (MerkleLinks.topSlot m₂ a.type a.value) 0 [] v₂ ∧ LvB (a.scratch + 160) v₁ v₂ := by
  obtain ⟨v₁, x₁, c₁, X₁, H₁⟩ := pr.h₁.work_pt hb₁ hu₁
  obtain ⟨v₂, x₂, c₂, X₂, H₂⟩ := pr.h₂.work_pt hb₂ hu₂
  have hroot : (descriptorAt m₂ a.type).root = (descriptorAt m₁ a.type).root := pr.descSame.root
  have hslot : MerkleLinks.topSlot m₂ a.type a.value = MerkleLinks.topSlot m₁ a.type a.value :=
    Frame.topSlot_frame pr.h₁.desc_valid (fun p hp => (pr.ag p (Or.inl hp)).symm)
  have tl : topLv m₂ a = topLv m₁ a := by
    unfold topLv; rw [hroot, hslot]; exact Frame.valueLevel_frame pr.topAgree
  rw [tl] at H₂
  refine ⟨v₁, v₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl ?_ rfl), c₁, c₂,
    fun j hj => (ssz_level_leaf.holdsLevel_bytes H₁ H₂ j hj).symm⟩
  have s₁ : u₁.mem.readSize .q (u₁.regs.get .rsp + 0x70) = nv a.scratch := by rw [hu₁.rsp]; exact hu₁.inv.slots.scratch
  have s₂ : u₂.mem.readSize .q (u₂.regs.get .rsp + 0x70) = nv a.scratch := by rw [hu₂.rsp]; exact hu₂.inv.slots.scratch
  rw [workB_access u₁ hu₁.live, workB_access u₂ hu₂.live, s₁, s₂, hu₁.rsp, hu₂.rsp, pr.sp_eq]

end

end Ssz.X86_64.ssz_build_proof
