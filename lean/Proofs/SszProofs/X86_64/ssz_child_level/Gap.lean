import SszProofs.X86_64.ssz_child_level.Final
import SszProofs.X86_64.ssz_child_level.Pos

/-! The gap exit of `ssz_child_level` in positions mode: LEAVE and `ret` after `PATH_INTO_GAP`. -/
namespace Ssz.X86_64.ssz_child_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ChildLevel Ssz.Contract.L0 Ssz.Reference
  Ssz.Proofs.Reference
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- LEAVE from offset 0x123: the registers come back, RAX stays. -/
theorem leaveExit {Z : Cpu} (lZ : Z.ms = none) (pZ : Z.rip = pcAt e.link 0x123) (rZ : Z.regs.get .rsp = SP e)
    (sv : Saved e Z.mem) (tx : TextLoaded e.link Z.mem) :
    ∃ tr W, PA e m a Z W tr 7 (accPost (SP e)) ∧ W.ms = none ∧ W.rip = pcAt e.link 0x131 ∧
      W.regs.get .rsp = e.cpu.regs.get .rsp ∧ (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧
      W.regs.get .rax = Z.regs.get .rax ∧ W.mem = Z.mem := by
  have room := h.room
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ 104 := by rw [h.depth_sp]; omega
  -- LEAVE
  obtain ⟨lw, pw, rw', w15, w14, w13, w12, wbp, wbx, gw, mw⟩ := leave_final Z lZ 0x28 4
  have sl (k : Nat) (hk : k ≤ 5) : slot Z 0x28 k = (M1 e).readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 48 + 8 * k)) := by
    unfold slot
    rw [rZ, h.slot_addr (8 * k) (by omega)]
    apply load_congr
    intro j hj
    rw [← BitVec.ofNat_add]
    exact sv _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega)
  obtain ⟨s15, s14, s13, s12, sbp, sbx⟩ := ssz_hash_pair.pushMem_slot e.cpu.mem (e.cpu.regs.get .rsp) e.cpu h.rsp_ge
  have rsps := leave_rsp Z lZ 0x28 4
  rw [rZ] at rsps
  have safe : SafeAcc e m a (accessList (observe Z (leaveCode 0x28 4))) := by
    rw [leave_access Z lZ, rZ]
    intro acc hacc j hj
    left
    have st' (c : Nat) (hc : c ≤ 40) (hj : j < 8) : stack e (SP e + 0x28 + BitVec.ofNat 64 c + BitVec.ofNat 64 j) := by
      rw [h.slot_addr c (by omega), ← BitVec.ofNat_add, h.stack_iff, toNat_ofNat_lt (by omega)]; omega
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hj ⊢
    · have := st' 0 (by omega) hj; simpa using this
    · exact st' 8 (by omega) hj
    · exact st' 16 (by omega) hj
    · exact st' 24 (by omega) hj
    · exact st' 32 (by omega) hj
    · exact st' 40 (by omega) hj
  have dep : ∀ x ∈ observe Z (leaveCode 0x28 4), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 104 := by
    intro x hx
    have := List.mem_map_of_mem (f := fun x : Cpu × Instr => x.1.regs.get .rsp) hx
    rw [rsps] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    have d (c : Nat) (hc : c ≤ 48) : (e.cpu.regs.get .rsp + 8 - (SP e + 0x28 + BitVec.ofNat 64 c)).toNat ≤ 104 := by
      rw [h.slot_addr c hc]
      exact h.depth_le _ (48 - c) (by omega) (by rw [h.rsp_sub (48 - c) (by omega)]; exact congrArg nv (by omega))
    rcases this with c | c | c | c | c | c | c <;> rw [c]
    · exact dsp
    · have := d 0 (by omega); simpa using this
    · exact d 8 (by omega)
    · exact d 16 (by omega)
    · exact d 24 (by omega)
    · exact d 32 (by omega)
    · exact d 40 (by omega)
  obtain ⟨tr2, p2⟩ := block_pa e m a 0x123 (leaveCode 0x28 4) l_leave Z pZ (leave_straight Z lZ _ _ _ tx) (leave_plain _ _) safe dep
  refine ⟨_, _, p2.congr rfl rfl (by rw [leave_access Z lZ, rZ]; simp [accPost]), lw, by rw [pw, pZ, pc_next], ?_, ?_, gw .rax (by simp), mw⟩
  · rw [rw', rZ]; unfold SP
    rw [show (0x28 : Val) = BitVec.ofNat 64 40 from rfl, ← BitVec.ofNat_add,
      show (48 : Val) = BitVec.ofNat 64 48 from rfl, ← BitVec.ofNat_add]
    apply BitVec.eq_of_toNat_eq; rw [toNat_ofNat_lt (by omega)]; omega
  · intro g hg
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [wbx, sl 5 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 5 = (e.cpu.regs.get .rsp).toNat - 8 by omega]; exact sbx
    · rw [wbp, sl 4 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 4 = (e.cpu.regs.get .rsp).toNat - 16 by omega]; exact sbp
    · rw [w12, sl 3 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 3 = (e.cpu.regs.get .rsp).toNat - 24 by omega]; exact s12
    · rw [w13, sl 2 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 2 = (e.cpu.regs.get .rsp).toNat - 32 by omega]; exact s13
    · rw [w14, sl 1 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 1 = (e.cpu.regs.get .rsp).toNat - 40 by omega]; exact s14
    · rw [w15, sl 0 (by omega), show (e.cpu.regs.get .rsp).toNat - 48 + 8 * 0 = (e.cpu.regs.get .rsp).toNat - 48 by omega]; exact s15


/-- Positions mode at a gap: the run to the `ret`, with `PATH_INTO_GAP` and the stack bytes only changed. -/
theorem gapRun (hm : (L m a).mode = modePositions) (hgap : childGap (D m a) (L m a) (idx m a) = true)
    {u0 : Cpu} (hd : Head e m a u0) (mem0 : u0.mem = M1 e)
    (pc0 : u0.rip = pcAt e.link 0x22) (rax0 : u0.regs.get .rax = nv (L m a).mode)
    (ne0 : Cc.ne.eval u0.flags = !decide (nv (L m a).mode = 1)) :
    ∃ n, (D m a).node? a.node = some n ∧ n.length = u64At m ((L m a).a + 8) ∧ (∀ j, j < n.length → posOf m a n j ≠ idx m a) ∧
    ∃ k tr W, k = 21 + 9 * n.length ∧ PA e m a u0 W tr k (accPosHead a ((D m a).nodeAddr a.node) ++ accScan m a n 0 n.length ++ accPost (SP e)) ∧ W.ms = none ∧
      W.rip = pcAt e.link 0x131 ∧ W.regs.get .rsp = e.cpu.regs.get .rsp ∧
      (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧ W.regs.get .rax = nv Status.PATH_INTO_GAP ∧
      W.mem = M1 e := by
  obtain ⟨n, hn, -, -, hi0, hLa, hnode, -, -, hfc⟩ := h.posCtx hm
  have hlen : n.length = u64At m ((L m a).a + 8) := by rw [hLa, hnode]; rfl
  have hl : n.length < 2 ^ 64 := by rw [hlen]; exact u64_lt m _
  obtain ⟨tr0, s0, p0, S0⟩ := h.posStart n hm hi0 hLa hnode hfc hd mem0 pc0 rax0 ne0
  have nidx : (D m a).nodeIndex (L m a).a = a.node := by rw [hLa]; exact MerkleLevels.nodeIndex_nodeAddr _ _
  have hnone : (D m a).positionField n (idx m a) = none := by
    unfold childGap at hgap
    simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hgap
    have := hgap.2
    rw [nidx, hn, Option.getD_some] at this
    exact this
  have hb : ∀ j, j < n.length → posOf m a n j ≠ idx m a := (ChildPositions.positionField_none_iff (D m a) n (idx m a)).1 hnone
  obtain ⟨tr1, w1, p1, S1⟩ := h.scan_run n hfc hl n.length S0 (by omega) (fun j _ hj => hb j (by omega))
  rw [Nat.zero_add] at S1
  obtain ⟨tr2, w2, p2, l2, m2, r2, s2, a2⟩ := h.scan_end n S1 hl
  have sv : Saved e w2.mem := by rw [m2]; exact h.saved_M1
  have tx : TextLoaded e.link w2.mem := by rw [m2]; exact h.keep_text (keep_of0 h.keep0_M1)
  obtain ⟨tr3, W, p3, lW, pW, rW, sW, aW, mW⟩ := h.leaveExit l2 r2 s2 sv tx
  exact ⟨n, hn, hlen, fun j hj => hb j hj, 10 + 9 * n.length + 4 + 7, _, W, by omega,
    (((p0.append p1).append p2).append p3).congr rfl (by omega) (by simp),
    lW, pW, rW, sW, by rw [aW, a2], by rw [mW, m2]⟩

end Setup

end Ssz.X86_64.ssz_child_level
