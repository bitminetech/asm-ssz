import SszProofs.X86_64.ssz_value_level.Run

/-! Every access of the run reads a readable byte, writes a byte of `level`, or reads
the return slot. -/
namespace Ssz.X86_64.ssz_value_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ValueLevel Ssz.Contract.L0 Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- One access in the footprint. -/
def Ok1 (e : Env) (m : Bytes) (a : Args) (x : DataAccess) : Prop :=
  ∀ j < x.bytes, stack e (x.address + BitVec.ofNat 64 j) ∨ code e.link (x.address + BitVec.ofNat 64 j) ∨
    (if x.write then writable m a (x.address + BitVec.ofNat 64 j)
      else readable m a (x.address + BitVec.ofNat 64 j) ∨ writable m a (x.address + BitVec.ofNat 64 j))

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem ok_wr (c : Val) (hc : c.toNat + 8 ≤ 96) : Ok1 e m a (wr (nv a.level + c)) := by
  intro j hj
  have hj' : j < 8 := hj
  right; right
  have lf := h.levelFits
  show Within a.level levelSize (nv a.level + c + BitVec.ofNat 64 j)
  rw [ofNat_add_val, ← BitVec.ofNat_add]
  exact within_of (by simp [levelSize]; omega) (by omega) (by simp [levelSize]; omega)

theorem ok_rlv (c : Val) (hc : c.toNat + 8 ≤ 96) : Ok1 e m a (rd8 (nv a.level + c)) := by
  intro j hj
  have hj' : j < 8 := hj
  right; right
  have lf := h.levelFits
  show readable m a (nv a.level + c + BitVec.ofNat 64 j) ∨ writable m a (nv a.level + c + BitVec.ofNat 64 j)
  right
  show Within a.level levelSize (nv a.level + c + BitVec.ofNat 64 j)
  rw [ofNat_add_val, ← BitVec.ofNat_add]
  exact within_of (by simp [levelSize]; omega) (by omega) (by simp [levelSize]; omega)

theorem ok_rd (x : Nat) (c : Val) (fit : x + c.toNat + 8 ≤ 2 ^ 64)
    (r : ∀ j < 8, readable m a (BitVec.ofNat 64 (x + c.toNat + j))) : Ok1 e m a (rd8 (nv x + c)) := by
  intro j hj
  have hj' : j < 8 := hj
  right; right
  show readable m a (nv x + c + BitVec.ofNat 64 j) ∨ writable m a (nv x + c + BitVec.ofNat 64 j)
  rw [ofNat_add_val, ← BitVec.ofNat_add]
  exact Or.inl (r j hj')

theorem ok_sp : Ok1 e m a (rd8 (e.cpu.regs.get .rsp)) := by
  intro j hj
  have hj' : j < 8 := hj
  left
  have r := h.room
  show stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j)
  rw [h.stack_iff, BitVec.toNat_add, toNat_ofNat_lt (by omega)]
  have := (e.cpu.regs.get .rsp).isLt
  omega

theorem ok_node (j : Nat) (hj : j < (D m a).nodesCount) (c : Val) (hc : c.toNat + 8 ≤ 72) :
    Ok1 e m a (rd8 (nv ((D m a).nodeAddr j) + c)) := by
  have f := h.nodeAddr_fit j hj
  have l := h.layout.1
  exact h.ok_rd _ c (by omega) (fun k hk => by rw [Nat.add_assoc]; exact h.readable_node j hj _ (by omega))

theorem ok_tr50 : ∀ x ∈ tr50 a.level (e.cpu.regs.get .rsp), Ok1 e m a x := by
  intro x hx
  simp only [tr50, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl
  · exact h.ok_wr 0 (by decide)
  · exact h.ok_wr 0x10 (by decide)
  · exact h.ok_wr 0x18 (by decide)
  · exact h.ok_wr 8 (by decide)
  · exact h.ok_sp

theorem ok_tr35 : ∀ x ∈ tr35 a.level (e.cpu.regs.get .rsp), Ok1 e m a x := by
  intro x hx
  simp only [tr35, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.ok_wr 0 (by decide)
  · exact h.ok_wr 8 (by decide)
  · exact h.ok_wr 0x10 (by decide)
  · exact h.ok_wr 0x18 (by decide)
  · exact h.ok_wr 0x48 (by decide)
  · exact h.ok_sp

theorem ok_tr40 (j : Nat) (hj : j < (D m a).nodesCount) :
    ∀ x ∈ tr40 a.level ((D m a).nodeAddr j) (e.cpu.regs.get .rsp), Ok1 e m a x := by
  intro x hx
  simp only [tr40, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.ok_wr 0 (by decide)
  · exact h.ok_node j hj 8 (by decide)
  · exact h.ok_wr 8 (by decide)
  · exact h.ok_wr 0x10 (by decide)
  · exact h.ok_wr 0x18 (by decide)
  · exact h.ok_sp

theorem ok_rd0 (x : Nat) (fit : x + 8 ≤ 2 ^ 64) (r : ∀ j < 8, readable m a (BitVec.ofNat 64 (x + j))) :
    Ok1 e m a (rd8 (nv x)) := by
  have := h.ok_rd x 0 (by simpa using fit) (fun j hj => by simpa using r j hj)
  simpa using this

theorem ok_trL40 (j : Nat) (hj : j < (D m a).nodesCount)
    (prog : levelDepth (u64At m ((D m a).nodeAddr j + 56)) = 64 → 1 ≤ u64At m ((D m a).nodeAddr j + 8) ∧
      u64At m ((D m a).nodeAddr j + 16) + u64At m ((D m a).nodeAddr j + 8) ≤ (D m a).fieldsCount) :
    ∀ x ∈ (trL40 (u64At m) a.level ((D m a).nodeAddr j) a.ctx (e.cpu.regs.get .rsp)).2, Ok1 e m a x := by
  intro x hx
  unfold trL40 at hx
  split at hx
  · rename_i hD
    obtain ⟨hl1, hfc⟩ := prog hD
    have hk9 : u64At m ((D m a).nodeAddr j + 16) + u64At m ((D m a).nodeAddr j + 8) - 1 < (D m a).fieldsCount := by omega
    have hfd := h.ctx_fields
    have hfn : flagsN (u64At m) ((D m a).nodeAddr j) a.ctx =
        (D m a).fieldAddr (u64At m ((D m a).nodeAddr j + 16) + u64At m ((D m a).nodeAddr j + 8) - 1) + 24 := by
      unfold flagsN
      rw [hfd]
      show (u64At m ((D m a).nodeAddr j + 8) + u64At m ((D m a).nodeAddr j + 16) - 1) * 32 +
          (a.desc + (D m a).fieldsOffset) + 24 =
        (D m a).base + (D m a).fieldsOffset + fieldStride * (u64At m ((D m a).nodeAddr j + 16) +
          u64At m ((D m a).nodeAddr j + 8) - 1) + 24
      unfold fieldStride; rw [show (D m a).base = a.desc from rfl]; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false, tr41] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact h.ok_rlv 0x28 (by decide)
    · exact h.ok_wr 0 (by decide)
    · exact h.ok_node j hj 8 (by decide)
    · exact h.ok_node j hj 0x10 (by decide)
    · exact h.ok_rd a.ctx 8 (by have := h.ctxFits; simp; omega) (fun k hk => by simpa using h.readable_ctx (8 + k) (by omega))
    · have hf1 := h.nodeAddr_fit j hj
      refine h.ok_rd0 _ (by rw [hfn]; have := h.fieldAddr_fit _ hk9; have := h.layout.1; omega) (fun k hk => ?_)
      rw [hfn, show (D m a).fieldAddr _ + 24 + k = (D m a).fieldAddr _ + (24 + k) by omega]
      exact h.readable_field _ hk9 _ (by omega)
    · exact h.ok_wr 8 (by decide)
    · exact h.ok_wr 0x10 (by decide)
    · exact h.ok_wr 0x18 (by decide)
    · exact h.ok_wr 0x30 (by decide)
    · exact h.ok_sp
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact h.ok_rlv 0x28 (by decide)
    · exact h.ok_tr40 j hj x hx

theorem ok_tr32 (j : Nat) (hj : j < (D m a).nodesCount) :
    ∀ x ∈ tr32 a.level ((D m a).nodeAddr j) (e.cpu.regs.get .rsp), Ok1 e m a x := by
  intro x hx
  simp only [tr32, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h.ok_wr 0 (by decide)
  · exact h.ok_wr 8 (by decide)
  · exact h.ok_wr 0x10 (by decide)
  · exact h.ok_wr 0x18 (by decide)
  · exact h.ok_node j hj 0x20 (by decide)
  · exact h.ok_wr 0x20 (by decide)
  · exact h.ok_sp

theorem ok_tr30 (j : Nat) (hj : j < (D m a).nodesCount) :
    ∀ x ∈ (tr30 (u64At m) a.level ((D m a).nodeAddr j) (e.cpu.regs.get .rsp)).2, Ok1 e m a x := by
  intro x hx
  unfold tr30 at hx
  split at hx
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact h.ok_node j hj _ (by decide)
    · exact h.ok_tr35 x hx
  split at hx
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact h.ok_node j hj _ (by decide)
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.ok_node j hj _ (by decide)
    · exact h.ok_tr32 j hj x hx
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact h.ok_node j hj _ (by decide)
    rcases List.mem_cons.mp hx with rfl | hx
    · exact h.ok_node j hj _ (by decide)
    · exact h.ok_tr50 x hx

theorem ok_ctx : Ok1 e m a (rd8 (nv a.ctx + 0)) :=
  h.ok_rd _ 0 (by have := h.ctxFits; simp; omega) (fun j hj => by simpa using h.readable_ctx j (by omega))

theorem ok_self (c : Val) (hc : c.toNat + 8 ≤ 72) : Ok1 e m a (rd8 (nv a.node + c)) := by
  have := h.ok_node _ h.node_index.1 c hc
  rw [← h.node_index.2] at this; exact this

theorem ok_trPart (hkind : K m a = 4 ∨ K m a = 6 ∨ K m a = 7 ∨ K m a = 8 ∨ K m a = 9) :
    ∀ x ∈ (trPart (u64At m) a.level a.node a.ctx (e.cpu.regs.get .rsp)).2, Ok1 e m a x := by
  intro x hx
  have hn := h.node_index
  unfold trPart at hx
  split at hx
  · rename_i k9'
    have := h.ok_trL40 _ hn.1 (fun _ => by rw [← hn.2]; exact h.container_fields k9')
    rw [← hn.2] at this; exact this x hx
  split at hx
  · rcases List.mem_append.mp hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact h.ok_wr 0x38 (by decide)
      · exact h.ok_wr 0x30 (by decide)
    · exact h.ok_tr50 x hx
  split at hx
  · rcases List.mem_append.mp hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact h.ok_wr 0x38 (by decide)
      · exact h.ok_wr 0x30 (by decide)
    · exact h.ok_tr50 x hx
  rename_i k9 k4 k6
  have k78 : K m a = 7 ∨ K m a = 8 := by simp only [K] at hkind ⊢; omega
  have ef := h.elem_facts k78
  split at hx
  · rcases List.mem_append.mp hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact h.ok_wr 0x38 (by decide)
      · exact h.ok_wr 0x30 (by decide)
      · exact h.ok_self 0x10 (by decide)
      · exact h.ok_ctx
    · rw [ef.2] at hx; exact h.ok_tr30 _ ef.1 x hx
  · rcases List.mem_append.mp hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact h.ok_self 0x10 (by decide)
      · exact h.ok_ctx
    · rw [ef.2] at hx; exact h.ok_tr30 _ ef.1 x hx

theorem ok_slot (c : Val) (hc : c.toNat + 8 ≤ 32) : Ok1 e m a (rd8 (nv a.slot + c)) :=
  h.ok_rd _ c (by have := h.slotFits; omega)
    (fun j hj => by rw [Nat.add_assoc]; exact h.readable_slot _ (by omega))

theorem ok_trTop : ∀ x ∈ (trTop (u64At m) a.ctx a.node a.slot a.level (e.cpu.regs.get .rsp)).2, Ok1 e m a x := by
  intro x hx
  have hn := h.node_index
  unfold trTop at hx
  rcases List.mem_append.mp hx with hx | hx
  · simp only [trAP, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact h.ok_slot 0 (by decide)
    · exact h.ok_slot 8 (by decide)
    · exact h.ok_slot 0x10 (by decide)
    · exact h.ok_self 0 (by decide)
    · exact h.ok_self 0x38 (by decide)
  have a1 : ∀ y ∈ trA1 a.level, Ok1 e m a y := by
    intro y hy
    simp only [trA1, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
    · exact h.ok_wr 0x28 (by decide)
    · exact h.ok_wr 0x30 (by decide)
    · exact h.ok_wr 0x38 (by decide)
    · exact h.ok_wr 0x20 (by decide)
    · exact h.ok_wr 0x40 (by decide)
    · exact h.ok_wr 0x48 (by decide)
  unfold trTail at hx
  split at hx
  · rename_i hF
    have sn := h.slot_nested hF
    split at hx
    · rcases List.mem_append.mp hx with hx | hx
      · exact a1 x hx
      · have := h.ok_trL40 _ hn.1 (fun _ => by rw [← hn.2]; exact h.container_fields (by omega))
        rw [← hn.2] at this; exact this x hx
    · rename_i k9
      obtain ⟨s24, hk⟩ := sn.2.2.2 k9
      rcases List.mem_append.mp hx with hx | hx
      · exact a1 x hx
      rcases List.mem_append.mp hx with hx | hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        have rd : ∀ c : Val, c.toNat + 8 ≤ 16 → Ok1 e m a (rd8 (nv (P m a) + 8 + c)) := by
          intro c hc
          rw [show nv (P m a) + 8 + c = nv (P m a + 8) + c by
            apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]]
          exact h.ok_rd _ c (by have := sn.2.1; omega) (fun j hj => sn.2.2.1 _ (within_of sn.2.1 (by omega) (by omega)))
        rcases hx with rfl | rfl
        · exact rd 0 (by decide)
        · exact rd 8 (by decide)
      · exact h.ok_trPart (by omega) x hx
  rename_i hF
  have hF0 : F m a = 0 := by simpa using hF
  split at hx
  · rename_i s0
    obtain ⟨pf, rdb, hk⟩ := h.slot_place_part hF0 s0
    rcases List.mem_append.mp hx with hx | hx
    · exact a1 x hx
    rcases List.mem_append.mp hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl; exact h.ok_self _ (by decide)
    rcases List.mem_append.mp hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact h.ok_rd (P m a) 0 (by simp; omega) (fun j hj => rdb _ (within_of pf (by omega) (by simp; omega)))
      · exact h.ok_rd (P m a) 8 (by simp; omega) (fun j hj => rdb _ (within_of pf (by omega) (by simp; omega)))
    · exact h.ok_trPart hk x hx
  split at hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact a1 x hx
    rcases List.mem_append.mp hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl; exact h.ok_self _ (by decide)
    · rename_i k9''
      have := h.ok_trL40 _ hn.1 (fun _ => by rw [← hn.2]; exact h.container_fields k9'')
      rw [← hn.2] at this; exact this x hx
  split at hx
  · rename_i k7
    have ef := h.elem_facts (Or.inl k7)
    rcases List.mem_append.mp hx with hx | hx
    · exact a1 x hx
    rcases List.mem_append.mp hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · exact h.ok_self _ (by decide)
      · exact h.ok_self _ (by decide)
      · exact h.ok_ctx
      · exact h.ok_self _ (by decide)
    · rw [ef.2] at hx; exact h.ok_tr30 _ ef.1 x hx
  · rcases List.mem_append.mp hx with hx | hx
    · exact a1 x hx
    rcases List.mem_append.mp hx with hx | hx
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl; exact h.ok_self _ (by decide)
    · exact h.ok_tr50 x hx

end Setup

end Ssz.X86_64.ssz_value_level
