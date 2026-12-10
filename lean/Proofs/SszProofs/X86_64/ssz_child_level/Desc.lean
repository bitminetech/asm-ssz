import SszProofs.X86_64.ssz_child_level.Fixed

/-! Loads of descriptor and `Ctx` bytes, the shape of a fields-mode level, and the second
mode compare (offsets 0x22 to 0x52) shared by the variable and fields paths. -/
namespace Ssz.X86_64.ssz_child_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ChildLevel Ssz.Contract.L0 Ssz.Reference
  Ssz.Proofs.Reference
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem layout : a.desc + (D m a).size ≤ 2 ^ 64 ∧ descFixed ≤ (D m a).nodesOffset ∧
    (D m a).nodesOffset + 72 * (D m a).nodesCount ≤ (D m a).fieldsOffset ∧
    (D m a).fieldsOffset + 32 * (D m a).fieldsCount ≤ (D m a).size := by
  obtain ⟨_, hfit, h1, _, h2, _, h3, _⟩ := h.hv
  exact ⟨hfit, h1, by unfold nodeStride at h2; exact h2, by unfold fieldStride at h3; exact h3⟩

theorem allValid : MerkleSeq.AllValid (D m a) := h.hv.2.2.2.2.2.2.2.2.1

theorem desc_readable (x : Nat) (lo : a.desc ≤ x) (hi : x < a.desc + (D m a).size) : readable m a (nv x) := by
  have l := h.layout.1
  refine Or.inl (Or.inl ?_)
  show a.desc ≤ (nv x).toNat ∧ (nv x).toNat < a.desc + (descriptorAt m a.desc).size
  rw [toNat_ofNat_lt (by omega)]; exact ⟨lo, hi⟩

theorem desc_u64 {M : Mem} (hk : Keep0 e M) (x : Nat) (d : Val) (lo : a.desc ≤ x)
    (hi : x + d.toNat + 8 ≤ a.desc + (D m a).size) :
    M.readSize .q (nv x + d) = nv (u64At m (x + d.toNat)) := by
  have l := h.layout.1
  exact h.keep0_u64 hk x d (by omega) (fun j hj => h.desc_readable _ (by omega) (by omega))

theorem desc_safe (x : Nat) (d : Val) (lo : a.desc ≤ x) (hi : x + d.toNat + 8 ≤ a.desc + (D m a).size)
    (j : Nat) (hj : j < 8) : Allowed m a false (nv x + d + BitVec.ofNat 64 j) := by
  simp only [Allowed, Bool.false_eq_true, if_false]
  left
  rw [nv_add, ← BitVec.ofNat_add]
  exact h.desc_readable _ (by omega) (by omega)

theorem ctxFits : a.ctx + 64 ≤ 2 ^ 64 := h.entry.1.2.2.1

theorem ctx_readable (k : Nat) (hk : k < 64) : readable m a (nv (a.ctx + k)) := by
  have := h.ctxFits
  refine Or.inl (Or.inr (Or.inl ?_))
  show a.ctx ≤ (nv (a.ctx + k)).toNat ∧ (nv (a.ctx + k)).toNat < a.ctx + 64
  rw [toNat_ofNat_lt (by omega)]; omega

theorem ctx_u64 {M : Mem} (hk : Keep0 e M) (d : Val) (hd : d.toNat + 8 ≤ 64) :
    M.readSize .q (nv a.ctx + d) = nv (u64At m (a.ctx + d.toNat)) := by
  have := h.ctxFits
  exact h.keep0_u64 hk _ d (by omega) (fun j hj => by rw [Nat.add_assoc]; exact h.ctx_readable _ (by omega))

theorem ctx_safe (d : Val) (hd : d.toNat + 8 ≤ 64) (j : Nat) (hj : j < 8) :
    Allowed m a false (nv a.ctx + d + BitVec.ofNat 64 j) := by
  have := h.ctxFits
  simp only [Allowed, Bool.false_eq_true, if_false]
  left
  rw [nv_add, ← BitVec.ofNat_add, Nat.add_assoc]
  exact h.ctx_readable _ (by omega)

theorem ctx_nodes : u64At m a.ctx = a.desc + (D m a).nodesOffset := h.entry.1.2.2.2.1
theorem ctx_fields : u64At m (a.ctx + 8) = a.desc + (D m a).fieldsOffset := h.entry.1.2.2.2.2.1

/-- The shape of a fields-mode level: the container node `a.node`. -/
theorem fields_shape (hm : (L m a).mode = modeFields) :
    ∃ n, (D m a).node? a.node = some n ∧ a.node < (D m a).nodesCount ∧ (L m a).a = (D m a).nodeAddr a.node ∧
      (L m a).count = n.length ∧ n.element + n.length ≤ (D m a).fieldsCount := by
  obtain ⟨hs, hw⟩ := h.hL
  have same : (L m a).mode = (valueLevel (D m a) m a.node a.slot).mode ∧
      (L m a).a = (valueLevel (D m a) m a.node a.slot).a ∧
      (L m a).count = (valueLevel (D m a) m a.node a.slot).count := by
    rcases hw with e1 | ⟨_, _, _, e1⟩ <;> rw [e1] <;> exact ⟨rfl, rfl, rfl⟩
  have hmW : (valueLevel (D m a) m a.node a.slot).mode ≠ modePacked := by rw [← same.1, hm]; decide
  have hmP : (valueLevel (D m a) m a.node a.slot).mode ≠ modePositions := by rw [← same.1, hm]; decide
  obtain ⟨n, hn, sh⟩ := ChildShape.level_shape (D m a) m h.allValid a.node a.slot hs hmW hmP
  rcases sh with ⟨hk, _, ha, hc⟩ | ⟨_, hf, _⟩
  · obtain ⟨n', info, hn', _, _, _, _, _, _, _, _, hcont⟩ := h.allValid a.node hs.1
    rw [hn] at hn'; cases hn'
    exact ⟨n, hn, hs.1, by rw [same.2.1, ha], by rw [same.2.2, hc], (hcont.1 hk).1⟩
  · rw [← same.1, hm] at hf; rcases hf with c | c <;> exact absurd c (by decide)

end Setup

/-- The second mode compare: offsets 0x22 (taken) to 0x52. -/
theorem Setup.dispatch2 {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) (hm : (L m a).mode ≠ modeFixed)
    {u0 : Cpu} (hd : Head e m a u0) (mem0 : u0.mem = M1 e) (pc0 : u0.rip = pcAt e.link 0x22)
    (rax0 : u0.regs.get .rax = nv (L m a).mode) (ne0 : Cc.ne.eval u0.flags = !decide (nv (L m a).mode = 1)) :
    ∃ tr, Piece e m a u0 {u0 with rip := pcAt e.link 0x52, flags := Flags.sub .q (nv (L m a).mode) 2 u0.flags} tr 2 := by
  have r := h.room
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ 104 := by rw [h.depth_sp]; omega
  have k0 : Keep0 e u0.mem := by rw [mem0]; exact h.keep0_M1
  have t0 : TextLoaded e.link u0.mem := h.keep_text (keep_of0 k0)
  have hne : Cc.ne.eval u0.flags = true := by
    rw [ne0]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro c; exact hm ((h.mode_eq 1 (by decide)).mp c)
  have p1 := jcc_piece_taken e m a 0x22 .ne 0x2a 2 l34 0x4e (by decide) (by decide +kernel) u0 pc0 hd.live t0 hne
    (by rw [hd.rsp]; exact dsp) h.adm.valid
  set u1 : Cpu := {u0 with rip := pcAt e.link 0x4e}
  have p2 := one_piece e m a 0x4e (cmpI .rax 2) l78 u1 rfl hd.live t0 rfl rfl
    (by simp [cmpI, accessOf_cmpRI, safeAcc_nil]) (by show _ ≤ _; rw [show u1.regs.get .rsp = SP e from hd.rsp]; exact dsp)
  have st : X86.step (cmpI .rax 2) u1 = {u0 with rip := pcAt e.link 0x52, flags := Flags.sub .q (nv (L m a).mode) 2 u0.flags} := by
    rw [cmpI, cmpRegImm_step u1 hd.live]
    show ({u1 with rip := pcAt e.link 0x4e + BitVec.ofNat 64 4, flags := Flags.sub .q (u0.regs.get .rax) 2 u0.flags} : Cpu) = _
    rw [pc_next, rax0]
  rw [st] at p2
  exact ⟨_, p1.append p2⟩

end Ssz.X86_64.ssz_child_level
