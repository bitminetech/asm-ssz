import SszProofs.X86_64.ssz_build_proof.Mix

/-! A left mixin turn (offsets 334 to 443): pass 0 goes on to label 35; pass 1 stores the
length word (u64 `length`, three zero words) into node `used`, which is EthLib's
`lengthWord length` (`mixMem_root`, `mixinBytes_eq`), then label 35. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved rip_add plain_of mixMem)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)
open EthLib.Serialization.Ssz (lengthWord)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- Pass 1: the length word into node `used` (offsets 342 to 374). -/
theorem len_store (hb : Big m a) {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (hbig : 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Mx e m a 1 lv w i s used acc u) (rip : u.rip = pcAt e.link 342) :
    ∃ tr v, BPiece e m a u v tr 5 ∧ SameBytes (fun p => u.mem.read p) (fun p => v.mem.read p) lv 80 ∧ v.rip = pcAt e.link 374 ∧
      Cr e m a 1 lv w i s (used + 1) (acc ++ [lengthWord (refL m a i s).length]) v := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, apBS, _⟩ := h.entry
  unfold Fits at bF
  have text := h.inv_text c.inv
  have ul := c.usedLt
  obtain ⟨lo', wq, we⟩ := st_fit c.st
  have wg := LevelState.work_ge h.entry c.st
  generalize hA : nodeAt m a used = A
  have hn : A = a.branch + 24 + 32 * (dOf m a - 1 - used) := by rw [← hA]
  have oLo : a.branch + 24 ≤ A := by omega
  have oHi : A + 32 ≤ a.branch + branchSize m a.branch := by
    rw [hn]
    have : 32 * (dOf m a - 1 - used) + 32 ≤ 32 * dOf m a := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have rdx : u.regs.get .rdx = nv A := by rw [c.rdx, hA]
  have wB : ∀ t < 32, writable m a (nv (A + t)) := fun t ht =>
    Or.inl (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega)
  have ta (o : Nat) (ho : o + 8 ≤ 32) : TextApart e.link (nv A + BitVec.ofNat 64 o) := by
    rw [← BitVec.ofNat_add]
    exact h.textApart_writable _ (by omega) (fun t ht => by rw [Nat.add_assoc]; exact wB _ (by omega))
  have len_lt : (refL m a i s).length < 2 ^ 64 := by
    rw [← (lv_fields c.st).2.2.2.2]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  obtain ⟨t1, p1⟩ := block_piece (N := 4240) (Al := Allowed e m a) (C := CallOk) bp member 342 lenB l_lenB u rip
    (lenB_straight u c.live e.link text (by rw [rdx]; exact ta 0 (by omega)) (by rw [rdx]; exact ta 8 (by omega))
      (by rw [rdx]; exact ta 16 (by omega)) (by rw [rdx]; exact ta 24 (by omega)))
    (plain_of _ (by decide)) (by
      rw [lenB_access u c.live, rdx, c.r12]
      intro acc' hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl | rfl | rfl | rfl <;> simp only at hj ⊢
      · rw [nv_add, show (0x38 : Val).toNat = 56 from rfl, ← BitVec.ofNat_add]
        exact safe_r (Or.inr (h.scr_w _ (by omega) (by omega)))
      · rw [add0, ← BitVec.ofNat_add]; exact safe_w (wB _ (by omega))
      · rw [ofNat_add_lit, ← BitVec.ofNat_add]
        exact safe_w (show writable m a (nv (A + 8 + j)) by rw [Nat.add_assoc]; exact wB _ (by omega))
      · rw [ofNat_add_lit, ← BitVec.ofNat_add]
        exact safe_w (show writable m a (nv (A + 16 + j)) by rw [Nat.add_assoc]; exact wB _ (by omega))
      · rw [ofNat_add_lit, ← BitVec.ofNat_add]
        exact safe_w (show writable m a (nv (A + 24 + j)) by rw [Nat.add_assoc]; exact wB _ (by omega)))
    (fun x hx => by rw [lenB_rsp u c.live x hx, c.rsp]; exact h.dsp)
  obtain ⟨l1, rip1, mem1, fl1, rest⟩ := lenB_facts u c.live
  generalize hs1 : runBlock lenB u = v at p1 l1 rip1 mem1 fl1 rest
  have lenR : u.mem.readSize .q (u.regs.get .r12 + 0x38) = nv (refL m a i s).length := by
    rw [c.r12, nv_add, show (0x38 : Val).toNat = 56 from rfl, lv_word, (lv_fields c.st).2.2.2.2]
  have mv : v.mem = mixMem u.mem A (refL m a i s).length := by
    rw [mem1, lenR, rdx, add0, ofNat_add_lit, ofNat_add_lit, ofNat_add_lit]
    rfl
  have sm : SameOff (fun p => Within A 32 p) u.mem v.mem := by rw [mv]; exact mix_same _ _ _ (by omega)
  have smS : SameOff (SubMod e m a A) u.mem v.mem := sm.mono (fun p q => Or.inr (Or.inl q))
  have root : rootAt (fun p => v.mem.read p) A = lengthWord (refL m a i s).length := by
    rw [mv, ssz_level_root.mixMem_root _ _ _ (by omega) len_lt, LevelWalk.mixinBytes_eq _ len_lt]
  have offA : ∀ x n, a.scratch ≤ x → x + n ≤ a.scratch + scratchSize m a.scratch →
      SameBytes (fun p => u.mem.read p) (fun p => v.mem.read p) x n := fun x n lo hi t ht =>
    sm _ (fun q => by
      have q' : Within A 32 (nv (x + t)) := q
      unfold Within at q'; rw [toNat_ofNat_lt (by omega)] at q'
      unfold Apart at apBS; omega)
  have g (r : GPR) (n1 : r ≠ .rax) : v.regs.get r = u.regs.get r := rest r n1
  refine ⟨_, v, p1, offA lv 80 (by omega) (by omega), by rw [rip1, rip, pcOf_next], ⟨l1, by rw [fl1]; exact c.df,
    by rw [g _ (by decide)]; exact c.rsp, by rw [g _ (by decide)]; exact c.rbx,
    by rw [g _ (by decide)]; exact c.rbp, by rw [g _ (by decide)]; exact c.r15,
    by rw [g _ (by decide)]; exact c.r12, by rw [g _ (by decide)]; exact c.r13,
    by rw [g _ (by decide)]; exact c.r14, h.inv_sub hb A oLo oHi c.inv smS,
    by rw [show (0x38 : Val) = BitVec.ofNat 64 56 from rfl, h.sub_word hb A oLo oHi smS 56 (by omega)]; exact c.pass,
    fun _ => ⟨(h.sub_branch_word hb A smS _ (by omega) (Or.inl (by omega)) (by omega)).trans (c.head rfl).1,
      (h.sub_branch_word hb A smS _ (by omega) (Or.inl (by omega)) (by omega)).trans (c.head rfl).2⟩,
    state_same c.st (offA lv 80 (by omega) (by omega)) (offA w 8 (by omega) (by omega)),
    by omega, fun _ => by simp [c.len rfl],
    fun _ => h.sub_written hb ul hbig (by rw [hA]; exact smS) (c.len rfl) (c.nodes rfl) _ (by rw [hA]; exact root)⟩⟩

/-- A left mixin turn, offsets 334 to 443. -/
theorem mix_left (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (hP : P ≤ 1) (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Mx e m a P lv w i s used acc u) (rip : u.rip = pcAt e.link 334) :
    ∃ tr v n, BPiece e m a u v tr n ∧ n ≤ 8 ∧ v.rip = pcAt e.link 443 ∧
      Cr e m a P lv w i s (used + 1) (acc ++ [lengthWord (refL m a i s).length]) v := by
  obtain ⟨t1, g1, p1, a1, rg1, mm1, e1, _⟩ := h.pass_cmp hP l_passA (h.Mx_at c rip) c.pass
  have c1 := c.same a1.live a1.df rg1 mm1
  obtain ⟨t2, g2, p2, l2, pc2, rg2, mm2, fl2⟩ := h.jcc_piece l_je35b (je35b_target e.link) (by decide) a1
  have c2 := c1.same l2 (by rw [fl2]; exact a1.df) rg2 mm2
  rw [e1] at pc2
  by_cases q : P = 0
  · rw [decide_eq_true q, if_pos rfl] at pc2
    exact ⟨_, _, _, p1.append p2, by omega, pc2, c2.cr0 q _⟩
  rw [decide_eq_false q, if_neg (by decide)] at pc2
  have q1 : P = 1 := by omega
  subst q1
  obtain ⟨t3, g3, p3, -, pc3, c3⟩ := h.len_store hb (hbig rfl) c2 pc2
  obtain ⟨t4, g4, p4, a4, rg4, mm4, fl4⟩ := h.jmp_piece l_jmp35 (jmp35_target e.link) (by decide) (h.Cr_at c3 pc3)
  exact ⟨_, _, _, ((p1.append p2).append p3).append p4, by omega, a4.rip,
    c3.same a4.live a4.df (fun g _ => by rw [rg4]) mm4⟩

end Setup

end Ssz.X86_64.ssz_build_proof
