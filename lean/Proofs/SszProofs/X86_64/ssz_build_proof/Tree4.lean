import SszProofs.X86_64.ssz_build_proof.Tree3
import SszProofs.Reference.GindexArith

/-! One turn of the tree loop, second part: in pass 1 the sibling range
`((q' xor 1) << (depth − step'), depth − step')` and the arguments of `ssz_subtree_root`
(`sib_args`, offsets 662 to 705; the zero root when the first leaf is past 2^64 - 1, `sib_zero`), then `tree_turn`: label 36 to label 36 with one more node. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved rip_add plain_of)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)

/-- The sibling range start of a turn: `base + ((q' xor 1) << (TD - step'))`. -/
abbrev sibLo (m : Bytes) (a : Args) (T step q TD base : Nat) : Nat :=
  base + ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1)))

theorem addCF_nv {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    Flags.addCF .q (nv x) (nv y) = decide (2 ^ 64 ≤ x + y) := by
  have ux : Value.uval .q (nv x) = x := by
    simp [Value.uval, Value.trunc, and_mask_q, toNat_ofNat_lt hx]
  have uy : Value.uval .q (nv y) = y := by
    simp [Value.uval, Value.trunc, and_mask_q, toNat_ofNat_lt hy]
  simp [Flags.addCF, ux, uy, Size.bits]

/-- The sibling range of a turn starts as `RangeStart` asks. -/
theorem tree_rs {depth base TD step y : Nat} (ok : TreeOk depth base TD) (hy : y < 2 ^ (step + 1))
    (hs : step + 1 ≤ TD) :
    Ssz.Contract.L0.RangeStart depth (base + (y <<< (TD - (step + 1)))) (TD - (step + 1)) := by
  rcases ok with ⟨rfl, -⟩ | ⟨hd, k, hk, hTD, rfl⟩
  · exact Or.inl (by rw [Nat.zero_add]; exact shl_mod _ _)
  · refine Or.inr ⟨hd, k, hk, by omega, ?_, ?_, ?_⟩
    · exact Nat.le_add_right _ _
    · rw [spineLo_succ, Nat.shiftLeft_eq]
      have h4 : 4 ^ k = 2 ^ TD := by rw [hTD, Nat.pow_mul]
      rw [h4]
      have : (y + 1) * 2 ^ (TD - (step + 1)) ≤ 2 ^ (step + 1) * 2 ^ (TD - (step + 1)) :=
        Nat.mul_le_mul_right _ hy
      rw [← Nat.pow_add, show step + 1 + (TD - (step + 1)) = TD by omega] at this
      have e2 : (y + 1) * 2 ^ (TD - (step + 1)) = y * 2 ^ (TD - (step + 1)) + 2 ^ (TD - (step + 1)) := by ring
      omega
    · rw [Nat.add_sub_cancel_left]; exact shl_mod _ _

theorem Cr1.sameR {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc : List ByteArray} {u v : Cpu} (h : Cr1 e m a P lv w i s used acc u) (l : v.ms = none)
    (d : v.flags.df = false) (rg : ∀ g, CrReg g → v.regs.get g = u.regs.get g) (mm : v.mem = u.mem) :
    Cr1 e m a P lv w i s used acc v :=
  ⟨l, d, by rw [rg .rsp (by simp [CrReg])]; exact h.rsp, by rw [rg .rbx (by simp [CrReg])]; exact h.rbx,
    by rw [rg .rbp (by simp [CrReg])]; exact h.rbp, by rw [rg .r15 (by simp [CrReg])]; exact h.r15,
    by rw [rg .r12 (by simp [CrReg])]; exact h.r12, by rw [rg .r13 (by simp [CrReg])]; exact h.r13,
    by rw [rg .r14 (by simp [CrReg])]; exact h.r14, by rw [mm]; exact h.inv,
    by rw [mm]; exact h.pass, by rw [mm]; exact h.head, by rw [mm]; exact h.st, h.usedLt, h.len,
    by rw [mm]; exact h.nodes⟩

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- Pass 1, offsets 662 to 705: the range `(lo, dp)` and the arguments of `ssz_subtree_root`. -/
theorem sib_args (hb : Big m a) {lv w i : Nat} {s : SlotRef} {used0 step lo dp : Nat} {acc : List ByteArray}
    {x : Cpu} (hbig : 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Cr1 e m a 1 lv w i s (used0 + step) acc x) (rip : x.rip = pcAt e.link 662)
    (rax : x.regs.get .rax = nv lo) (rcx : x.regs.get .rcx = nv dp) (lo64 : lo < 2 ^ 64)
    (dpLe : dp ≤ (refL m a i s).depth) (al : Ssz.Contract.L0.RangeStart (refL m a i s).depth lo dp) :
    ∃ tr v, BPiece e m a x v tr 11 ∧ SameBytes (fun p => x.mem.read p) (fun p => v.mem.read p) lv 80 ∧
      AtS e m a lv w i s (used0 + step) acc lo dp 705 v ∧
      ∀ k, 48 ≤ k → k + 8 ≤ 200 →
        v.mem.readSize .q (SP e + BitVec.ofNat 64 k) = x.mem.readSize .q (SP e + BitVec.ofNat 64 k) := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  have rr := h.room
  have dl := h.d_lt
  have text := h.inv_text c.inv
  obtain ⟨lo', wq, we⟩ := st_fit c.st
  have wg := LevelState.work_ge h.entry c.st
  have a32 : x.regs.get .rsp + 0x20 = SP e + BitVec.ofNat 64 32 := by rw [c.rsp]; rfl
  have a40 : x.regs.get .rsp + 0x28 = SP e + BitVec.ofNat 64 40 := by rw [c.rsp]; rfl
  have a104 : x.regs.get .rsp + 0x68 = SP e + BitVec.ofNat 64 104 := by rw [c.rsp]; rfl
  have ta (k : Nat) (hk : k + 8 ≤ 200) : TextApart e.link (SP e + BitVec.ofNat 64 k) := by
    rw [h.sp_add k (by omega)]; exact h.textApart_stack _ (by omega) (by omega)
  obtain ⟨t1, p1⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 662 b662 l_b662 x rip
    (argsB_straight x c.live e.link text (by rw [a32]; exact ta 32 (by omega)) (by rw [a40]; exact ta 40 (by omega)))
    (plain_of _ (by decide)) (by
      rw [argsB_access x c.live, a32, a40, a104]
      intro acc' hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl | rfl <;> simp only at hj ⊢
      · left; exact h.stk 32 j (by omega) hj
      · left; exact h.stk 40 j (by omega) hj
      · left; exact h.stk 104 j (by omega) hj)
    (fun y hy => by rw [argsB_rsp x c.live y hy, c.rsp]; exact h.dsp)
  obtain ⟨l1, rip1, mem1, df1, r8', rdi', rsi', rdx', rcx', rest⟩ := argsB_facts x c.live
  generalize hs1 : runBlock b662 x = v at p1 l1 rip1 mem1 df1 r8' rdi' rsi' rdx' rcx' rest
  generalize hM1 : x.mem.writeSize .q (SP e + BitVec.ofNat 64 32) (nv lo) = M1
  generalize hM2 : M1.writeSize .q (SP e + BitVec.ofNat 64 40) (nv dp) = M2
  have mv : v.mem = M2 := by rw [mem1, rax, rcx, a32, hM1, a40, hM2]
  have fw (k : Nat) (hk : k + 8 ≤ 200) (h1 : 48 ≤ k) :
      v.mem.readSize .q (SP e + BitVec.ofNat 64 k) = x.mem.readSize .q (SP e + BitVec.ofNat 64 k) := by
    rw [mv, ← hM2, h.frame_store 40 k (by omega) hk (by omega), ← hM1, h.frame_store 32 k (by omega) hk (by omega)]
  have outW : ∀ p, writable m a p → v.mem.read p = x.mem.read p := fun p wp => by
    have ns := (h.stack_iff p).not.mp (h.writable_not_stack wp)
    rw [mv, ← hM2, h.sp_add 40 (by omega), store_nat_outside _ _ (by omega) _ _ (by omega), ← hM1,
      h.sp_add 32 (by omega), store_nat_outside _ _ (by omega) _ _ (by omega)]
  have inv1 : Inv e m a v.mem := by
    rw [mv, ← hM2, ← hM1]; exact h.inv_store (h.inv_store c.inv hb 32 (by omega) _) hb 40 (by omega) _
  have bns (y : Nat) (hy : a.branch ≤ y ∧ y + 8 ≤ a.branch + 24) : ∀ j < 8, ¬stack e (nv (y + j)) := fun j hj =>
    h.writable_not_stack (Or.inl (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega))
  have hw (y : Nat) (hy : a.branch ≤ y ∧ y + 8 ≤ a.branch + 24) : v.mem.readSize .q (nv y) = x.mem.readSize .q (nv y) := by
    rw [mv, ← hM2, h.off_store 40 (by omega) _ _ (by omega) (bns y hy), ← hM1,
      h.off_store 32 (by omega) _ _ (by omega) (bns y hy)]
  have g (r : GPR) (n1 : r ≠ .rcx) (n2 : r ≠ .rdx) (n3 : r ≠ .r8) (n4 : r ≠ .rdi) (n5 : r ≠ .rsi) :
      v.regs.get r = x.regs.get r := rest r n1 n2 n3 n4 n5
  have rg32 : nv (rgN e) = SP e + BitVec.ofNat 64 32 := (h.sp_add 32 (by omega)).symm
  have rg40 : nv (rgN e + 8) = SP e + BitVec.ofNat 64 40 := by rw [h.sp_add 40 (by omega)]
  have ul := c.usedLt
  have r8E : v.regs.get .r8 = nv (nodeAt m a (used0 + step)) := by
    rw [← mem1] at r8'
    rw [r8', c.rbp, c.r14, show nv (used0 + step + 1) = nv (used0 + step) + 1#64 from BitVec.ofNat_add _ _, mv, ← hM2,
      show x.regs.get .rsp + 0x68 = SP e + BitVec.ofNat 64 104 from a104,
      h.frame_store 40 104 (by omega) (by omega) (by omega), ← hM1,
      h.frame_store 32 104 (by omega) (by omega) (by omega),
      show SP e + BitVec.ofNat 64 104 = SP e + 0x68 from rfl, c.inv.slots.branch]
    exact node_val _ _ _ ul dl (by omega)
  refine ⟨_, v, p1, fun j hj => outW _ (h.scr_w _ (by omega) (by omega)), ⟨l1, by rw [df1]; exact c.df, by rw [rip1, rip, pcOf_next],
    by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.rsp,
    by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.rbx,
    by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.rbp,
    by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.r15,
    by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.r12,
    by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.r13,
    by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.r14,
    inv1, by rw [show (0x38 : Val) = BitVec.ofNat 64 56 from rfl, fw 56 (by omega) (by omega)]; exact c.pass,
    ⟨(hw _ ⟨by omega, by omega⟩).trans (c.head rfl).1, (hw _ ⟨by omega, by omega⟩).trans (c.head rfl).2⟩,
    state_same c.st (fun j hj => outW _ (h.scr_w _ (by omega) (by omega)))
      (fun j hj => outW _ (h.scr_w _ (by omega) (by omega))),
    ul, c.len rfl,
    h.written_same hbig (fun p wp => outW p (Or.inl wp)) (by rw [c.len rfl]; omega) (c.nodes rfl),
    hbig, by rw [rdi', c.rbx], by rw [rsi', c.r12], by rw [rdx', a32, rg32], by rw [rcx', c.r13],
    r8E, ?_, ?_, lo64, dpLe, al⟩, fun k h1 h2 => fw k h2 h1⟩
  · rw [rg32, mv, ← hM2, h.frame_store 40 32 (by omega) (by omega) (by omega), ← hM1, load_store]
  · rw [rg40, mv, ← hM2, load_store]



theorem zero_tab (hb : Big m a) {M : Mem} (inv : Inv e m a M) (d : Nat) (hd : d ≤ 64) :
    bytesAt (fun p => M.read p) (e.link.base.toNat + zeroHashesOffset + 32 * d) 32 =
      EthLib.Serialization.Ssz.zeroSubtree d := by
  have t := h.adm.valid.text
  have ze := ssz_hash_tree_root.zero_end
  have sf := h.scr_big hb
  have zt : ZeroTable (fun p => M.read p) (e.link.base.toNat + zeroHashesOffset) :=
    ssz_hash_tree_root.zero_table e.link h.adm.valid e.cpu.mem h.adm.loaded.zero _ (fun j hj => by
      have eq : nv (e.link.base.toNat + zeroHashesOffset + j) = e.link.base + BitVec.ofNat 64 (zeroHashesOffset + j) := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_ofNat_lt (by omega), BitVec.toNat_add, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      show M.read _ = _
      rw [eq]
      apply h.code_same inv
      left; rw [BitVec.add_comm, BitVec.add_sub_cancel, toNat_ofNat_lt (by omega)]; omega)
  exact zt.2 d hd

/-- Offsets 715 to 775: the zero root of depth `dp` into node `used0 + step`. -/
theorem sib_zero (hb : Big m a) {lv w i : Nat} {s : SlotRef} {used0 step dp : Nat} {acc : List ByteArray} {x : Cpu}
    (hbig : 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Cr1 e m a 1 lv w i s (used0 + step) acc x) (rip : x.rip = pcAt e.link 715)
    (rcx : x.regs.get .rcx = nv dp) (d64 : dp ≤ 64) :
    ∃ tr v, BPiece e m a x v tr 16 ∧ SameBytes (fun p => x.mem.read p) (fun p => v.mem.read p) lv 80 ∧
      Cr e m a 1 lv w i s (used0 + step + 1) (acc ++ [EthLib.Serialization.Ssz.zeroSubtree dp]) v ∧
      v.rip = pcAt e.link 775 ∧
      ∀ k, k + 8 ≤ 200 →
        v.mem.readSize .q (SP e + BitVec.ofNat 64 k) = x.mem.readSize .q (SP e + BitVec.ofNat 64 k) := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  have rr := h.room
  have dl := h.d_lt
  have ul := c.usedLt
  have text := h.inv_text c.inv
  have a104 : x.regs.get .rsp + 0x68 = SP e + BitVec.ofNat 64 104 := by rw [c.rsp]; rfl
  have zaddr : x.regs.get .rbx + 0x28 = nv (a.scratch + 136) := by
    rw [c.rbx, show (0x28 : Val) = nv 40 from rfl, nv_add, toNat_ofNat_lt (by omega)]
  obtain ⟨t1, p1⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 715 zPre l_zPre x rip
    (zPre_straight x c.live e.link text) (plain_of _ (by decide)) (by
      rw [zPre_access x c.live, a104, zaddr]
      intro acc' hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> simp only at hj ⊢
      · left; exact h.stk 104 j (by omega) hj
      · rw [nv_add, toNat_ofNat_lt (show j < 2 ^ 64 by omega)]
        exact safe_r (Or.inr (h.scr_w (a.scratch + 136 + j) (by omega) (by omega))))
    (fun y hy => by rw [zPre_rsp x c.live y hy, c.rsp]; exact h.dsp)
  obtain ⟨l1, rip1, mem1, df1, rsi1, rcx1, rdx1, rest1⟩ := zPre_facts x c.live
  generalize hs1 : runBlock zPre x = x1 at p1 l1 rip1 mem1 df1 rsi1 rcx1 rdx1 rest1
  generalize hA : nodeAt m a (used0 + step) = A
  have hn : A = a.branch + 24 + 32 * (dOf m a - 1 - (used0 + step)) := by rw [← hA]
  have oLo : a.branch + 24 ≤ A := by omega
  have oHi : A + 32 ≤ a.branch + branchSize m a.branch := by
    rw [hn]
    have : 32 * (dOf m a - 1 - (used0 + step)) + 32 ≤ 32 * dOf m a := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have wB : ∀ t < 32, writable m a (nv (A + t)) := fun t ht =>
    Or.inl (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega)
  set Z := e.link.base.toNat + zeroHashesOffset with hZ
  have zfit : Z + 32 * 65 ≤ 2 ^ 64 := by
    have := ssz_hash_tree_root.zero_end
    have := h.adm.valid.text
    omega
  have rsiE : x1.regs.get .rsi = nv A := by
    rw [rsi1, c.rbp, c.r14, show nv (used0 + step + 1) = nv (used0 + step) + 1#64 from BitVec.ofNat_add _ _, a104,
      show SP e + BitVec.ofNat 64 104 = SP e + 0x68 from rfl, c.inv.slots.branch, ← hA]
    exact node_val _ _ _ ul dl (by omega)
  have rdxE : x1.regs.get .rdx = nv (Z + 32 * dp) := by
    rw [rdx1, zaddr, c.inv.ctx.zero, rcx, ssz_level_leaf.shl5 _ (by omega), ← BitVec.ofNat_add]
  have off1 : x1.mem = x.mem := mem1
  have t1' : TextLoaded e.link x1.mem := by rw [off1]; exact text
  have ns : (GPR.rdx ≠ GPR.r8 ∧ GPR.rdx ≠ GPR.r9 ∧ GPR.rdx ≠ GPR.r10 ∧ GPR.rdx ≠ GPR.r11) := by decide
  have nd : (GPR.rsi ≠ GPR.r8 ∧ GPR.rsi ≠ GPR.r9 ∧ GPR.rsi ≠ GPR.r10 ∧ GPR.rsi ≠ GPR.r11) := by decide
  have ta (o : Nat) (ho : o + 8 ≤ 32) : TextApart e.link (nv A + BitVec.ofNat 64 o) := by
    rw [← BitVec.ofNat_add]
    exact h.textApart_writable _ (by omega) (fun t ht => by rw [Nat.add_assoc]; exact wB _ (by omega))
  have ta4 : ∀ k, k < 4 → TextApart e.link (nv (A + 8 * k)) := fun k hk => by
    have := ta (8 * k) (by omega)
    rwa [← BitVec.ofNat_add] at this
  have pc1 : x1.rip = pcAt e.link 745 := by rw [rip1, rip, pcOf_next]
  obtain ⟨t2, p2⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 745
    (Ssz.X86_64.ssz_subtree_root.copy32 .rdx .rsi 3) l_zCopy x1 pc1
    (Ssz.X86_64.ssz_subtree_root.copy_straight x1 l1 .rdx .rsi 3 A rsiE ns nd e.link t1' ta4)
    (Ssz.X86_64.ssz_subtree_root.copy_plain _ _ _) (by
      rw [Ssz.X86_64.ssz_subtree_root.copy_access x1 l1 .rdx .rsi 3 A (Z + 32 * dp) rdxE rsiE ns nd]
      intro acc' hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      have rdz (d : Nat) (hd : d + 8 ≤ 32) (hj : j < 8) : code e.link (nv (Z + 32 * dp) + nv d + BitVec.ofNat 64 j) := by
        rw [nv_add, nv_add, toNat_ofNat_lt (show d < 2 ^ 64 by omega), toNat_ofNat_lt (show j < 2 ^ 64 by omega)]
        rw [show Z + 32 * dp + d + j = Z + (32 * dp + d + j) by omega]
        exact h.zero_code (32 * dp + d + j) (by omega)
      have wro (d : Nat) (hd : d + 8 ≤ 32) (hj : j < 8) : writable m a (nv A + nv d + BitVec.ofNat 64 j) := by
        rw [nv_add, nv_add, toNat_ofNat_lt (show d < 2 ^ 64 by omega), toNat_ofNat_lt (show j < 2 ^ 64 by omega),
          Nat.add_assoc]
        exact wB _ (by omega)
      rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hj ⊢
      · right; left; exact rdz 0 (by omega) hj
      · right; left; exact rdz 8 (by omega) hj
      · right; left; exact rdz 16 (by omega) hj
      · right; left; exact rdz 24 (by omega) hj
      · right; right; exact wro 0 (by omega) hj
      · right; right; exact wro 8 (by omega) hj
      · right; right; exact wro 16 (by omega) hj
      · right; right; exact wro 24 (by omega) hj)
    (fun y hy => by rw [Ssz.X86_64.ssz_subtree_root.copy_rsp x1 l1 _ _ _ y hy, rest1 .rsp (by decide) (by decide) (by decide), c.rsp]; exact h.dsp)
  obtain ⟨l2, rip2, mem2, fl2, oth2⟩ := Ssz.X86_64.ssz_subtree_root.copy_facts x1 l1 .rdx .rsi 3 A (Z + 32 * dp) rdxE rsiE ns nd
  generalize hs2 : runBlock (Ssz.X86_64.ssz_subtree_root.copy32 .rdx .rsi 3) x1 = v at p2 l2 rip2 mem2 fl2 oth2
  have sm : SameOff (fun p => Within A 32 p) x.mem v.mem := fun p hp => by
    rw [mem2, off1, Ssz.X86_64.copy4_outside _ _ _ _ (by omega) p (by unfold Within at hp; omega)]
  have smS : SameOff (SubMod e m a A) x.mem v.mem := sm.mono (fun p q => Or.inr (Or.inl q))
  have root : rootAt (fun p => v.mem.read p) A = EthLib.Serialization.Ssz.zeroSubtree dp := by
    rw [mem2, off1, Ssz.X86_64.ssz_subtree_root.rootAt_copy4 _ _ _ (by omega)]
    exact h.zero_tab hb c.inv dp d64
  have offA : ∀ x' n, a.scratch ≤ x' → x' + n ≤ a.scratch + scratchSize m a.scratch →
      SameBytes (fun p => x.mem.read p) (fun p => v.mem.read p) x' n := fun x' n lo hi t ht =>
    sm _ (fun q => by
      have q' : Within A 32 (nv (x' + t)) := q
      unfold Within at q'; rw [toNat_ofNat_lt (by omega)] at q'
      obtain ⟨_, _, _, ⟨_, b24, bF⟩, apBS, _⟩ := h.entry
      unfold Apart at apBS; omega)
  have g (r : GPR) (n1 : r ≠ .r8) (n2 : r ≠ .r9) (n3 : r ≠ .r10) (n4 : r ≠ .r11) (n5 : r ≠ .rcx) (n6 : r ≠ .rdx)
      (n7 : r ≠ .rsi) : v.regs.get r = x.regs.get r := by
    rw [oth2 r n1 n2 n3 n4, rest1 r n5 n6 n7]
  have ulD : used0 + step < dOf m a := ul
  obtain ⟨lo', wq, we⟩ := st_fit c.st
  have wg := LevelState.work_ge h.entry c.st
  refine ⟨_, v, p1.append p2, offA lv 80 (by omega) (by omega), ⟨l2, by rw [fl2, df1]; exact c.df,
    by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.rsp,
    by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.rbx,
    by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.rbp,
    by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.r15,
    by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.r12,
    by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.r13,
    by rw [g _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]; exact c.r14,
    h.inv_sub hb A oLo oHi c.inv smS,
    by rw [show (0x38 : Val) = BitVec.ofNat 64 56 from rfl, h.sub_word hb A oLo oHi smS 56 (by omega)]; exact c.pass,
    fun _ => ⟨(h.sub_branch_word hb A smS _ (by omega) (Or.inl (by omega)) (by omega)).trans (c.head rfl).1,
      (h.sub_branch_word hb A smS _ (by omega) (Or.inl (by omega)) (by omega)).trans (c.head rfl).2⟩,
    state_same c.st (offA lv 80 (by omega) (by omega)) (offA w 8 (by omega) (by omega)),
    by omega, fun _ => by simp [c.len rfl],
    fun _ => h.sub_written hb ul hbig (by rw [hA]; exact smS) (c.len rfl) (c.nodes rfl) _ (by rw [hA]; exact root)⟩,
    by rw [rip2, pc1, show 3 + 27 = 30 from rfl, pcOf_next], fun k hk => h.sub_word hb A oLo oHi smS k hk⟩


/-- **One turn of the tree loop**: label 36 to label 36. -/
theorem tree_turn (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used0 : Nat} {acc : List ByteArray}
    {T step q TD base : Nat} {u : Cpu} (hP : P ≤ 1) (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : At36 e m a P lv w i s used0 acc T step q TD base u) (hs : step < T) (hdp : step < TD) :
    ∃ tr v n, BPiece e m a u v tr n ∧ n ≤ 41 + subS (levelsOf (descriptorAt m a.type) i) ∧
      At36 e m a P lv w i s used0
        (acc ++ [sibRoot m a i s (sibLo m a T step q TD base) (TD - (step + 1))])
        T (step + 1) (qNext m a T step q) TD base v := by
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  have hT := c.hT
  have qlt := c.qlt
  have q2 : qNext m a T step q < 2 ^ (step + 1) :=
    MerkleWalkBounds.q_step_lt _ _ _ qlt (Nat.mod_lt _ (by decide))
  obtain ⟨t1, v1, p1, cv, mv, rip1, rax1⟩ := h.tree_go c hs hdp
  obtain ⟨t2, g, p2, -, cg, ripg, raxg, w64, w72, w80, w88, w128⟩ := h.turn_core hb hbig c hs hdp cv mv rip1 rax1
  obtain ⟨t3, g3, p3, a3, rg3, mm3, e3, _⟩ := h.pass_cmp hP l_passC (cg.at h ripg) cg.pass
  have c3 := cg.same a3.live a3.df rg3 mm3
  obtain ⟨t4, g4, p4, l4, pc4, rg4, mm4, fl4⟩ := h.jcc_piece l_j633 (j633_target e.link) (by decide) a3
  have c4 := c3.same l4 (by rw [fl4]; exact a3.df) rg4 mm4
  rw [e3] at pc4
  have mm : g4.mem = g.mem := by rw [mm4, mm3]
  by_cases qP : P = 0
  · rw [decide_eq_true qP, if_pos rfl] at pc4
    exact ⟨_, _, _, ((p1.append p2).append p3).append p4, by omega,
      ⟨c4.cr0 qP _, pc4, by rw [mm]; exact w80, by rw [mm]; exact w88, by rw [mm]; exact w128, by rw [mm]; exact w64,
        by rw [mm]; exact w72, hT, by omega, by omega, q2, c.df, c.bf, c.ok, c.tdl⟩⟩
  rw [decide_eq_false qP, if_neg (by decide)] at pc4
  have q1 : P = 1 := by omega
  subst q1
  have hbig1 := hbig rfl
  have rr := h.room
  have dl := h.d_lt
  have text4 := h.inv_text c4.inv
  have a88 : g4.regs.get .rsp + 0x58 = SP e + BitVec.ofNat 64 88 := by rw [c4.rsp]; rfl
  have a72 : g4.regs.get .rsp + 0x48 = SP e + BitVec.ofNat 64 72 := by rw [c4.rsp]; rfl
  have a128 : g4.regs.get .rsp + 0x80 = SP e + BitVec.ofNat 64 128 := by rw [c4.rsp]; rfl
  obtain ⟨t5, p5⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 635 b635 l_b635 g4 pc4
    (addB_straight g4 c4.live e.link text4) (plain_of _ (by decide)) (by
      rw [addB_access g4 c4.live, a88, a72, a128]
      intro acc' hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl | rfl <;> simp only at hj ⊢
      · left; exact h.stk 88 j (by omega) hj
      · left; exact h.stk 72 j (by omega) hj
      · left; exact h.stk 128 j (by omega) hj)
    (fun y hy => by rw [addB_rsp g4 c4.live y hy, c4.rsp]; exact h.dsp)
  obtain ⟨l5, rip5, mem5, df5, cf5, rax5, rcx5, rest5⟩ := addB_facts g4 c4.live
  generalize hs5 : runBlock b635 g4 = v5 at p5 l5 rip5 mem5 df5 cf5 rax5 rcx5 rest5
  have c5 : Cr1 e m a 1 lv w i s (used0 + step) acc v5 :=
    c4.sameR l5 (by rw [df5]; exact c4.df) (fun r hr => rest5 r (by unfold CrReg at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by unfold CrReg at hr; rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) mem5
  -- the values
  have dp63 : TD - (step + 1) < 64 := by have := c.tdl; omega
  have dpE : g4.mem.readSize .q (g4.regs.get .rsp + 0x58) - g4.mem.readSize .q (g4.regs.get .rsp + 0x48) =
      nv (TD - (step + 1)) := by
    rw [a88, a72, mm, w88, w72]; exact sub_val _ _ (by omega) (by omega)
  have q64 : qNext m a T step q < 2 ^ 64 := Nat.lt_of_lt_of_le q2 (Nat.pow_le_pow_right (by decide) (by have := c.tdl; omega))
  have relT : (qNext m a T step q ^^^ 1) <<< (TD - (step + 1)) < 2 ^ TD :=
    MerkleWalkBounds.sib_lo_lt q step _ _ qlt (Nat.mod_lt _ (by decide)) (by omega)
  have rel64 : (qNext m a T step q ^^^ 1) <<< (TD - (step + 1)) < 2 ^ 64 :=
    Nat.lt_of_lt_of_le relT (Nat.pow_le_pow_right (by decide) c.tdl)
  have l1E : (g4.regs.get .rax ^^^ 0x1) <<< ((g4.mem.readSize .q (g4.regs.get .rsp + 0x58) -
      g4.mem.readSize .q (g4.regs.get .rsp + 0x48)).toNat % 64) = nv ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1))) := by
    rw [dpE, toNat_ofNat_lt (x := TD - (step + 1)) (by omega), Nat.mod_eq_of_lt dp63, rg4, rg3, raxg, xor1_val _ q64]
    exact shl_val _ _ (Nat.xor_lt_two_pow q64 (by decide)) rel64
  have wE : g4.mem.readSize .q (g4.regs.get .rsp + 0x80) = nv base := by rw [a128, mm]; exact w128
  have raxE : v5.regs.get .rax = nv ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1))) + nv base := by
    rw [rax5, l1E, wE]
  have rcxE : v5.regs.get .rcx = nv (TD - (step + 1)) := by rw [rcx5, dpE]
  have cfE : v5.flags.cf = decide (2 ^ 64 ≤ (qNext m a T step q ^^^ 1) <<< (TD - (step + 1)) + base) := by
    rw [cf5, l1E, wE, addCF_nv rel64 c.bf]
  have pc5 : v5.rip = pcAt e.link 660 := by rw [rip5, pc4, pcOf_next]
  obtain ⟨t6, g6, p6, l6, pc6, rg6, mm6, fl6⟩ := h.jcc_piece l_j660 (j660_target e.link) (by decide) (c5.at h pc5)
  have c6 := c5.same l6 (by rw [fl6]; exact c5.df) rg6 mm6
  have z : Cc.b.eval v5.flags = decide (2 ^ 64 ≤ (qNext m a T step q ^^^ 1) <<< (TD - (step + 1)) + base) := by
    show v5.flags.cf = _
    exact cfE
  rw [z] at pc6
  have sibEq : sibLo m a T step q TD base = base + ((qNext m a T step q ^^^ 1) <<< (TD - (step + 1))) := rfl
  have hn : nodeAt m a (used0 + step) = a.branch + 24 + 32 * (dOf m a - 1 - (used0 + step)) := rfl
  have oLo : a.branch + 24 ≤ nodeAt m a (used0 + step) := by have := c4.usedLt; omega
  have oHi : nodeAt m a (used0 + step) + 32 ≤ a.branch + branchSize m a.branch := by
    rw [hn]
    have : 32 * (dOf m a - 1 - (used0 + step)) + 32 ≤ 32 * dOf m a := by
      have := c4.usedLt
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  by_cases cy : 2 ^ 64 ≤ (qNext m a T step q ^^^ 1) <<< (TD - (step + 1)) + base
  · -- the first leaf is past 2^64 - 1: the zero root
    rw [decide_eq_true cy, if_pos rfl] at pc6
    obtain ⟨t7, v7, p7, sb7, cr7, rip7, fw7⟩ := h.sib_zero hb (used0 := used0) (step := step) (dp := TD - (step + 1))
      hbig1 c6 pc6 (by rw [rg6, rcxE]) (by omega)
    obtain ⟨t8, g8, p8, a8, rg8, mm8, _⟩ := h.jmp_piece l_j775 (j775_target e.link) (by decide) (h.Cr_at cr7 rip7)
    have fw (k : Nat) (hk : k + 8 ≤ 200) (h1 : 48 ≤ k) :
        g8.mem.readSize .q (SP e + BitVec.ofNat 64 k) = g.mem.readSize .q (SP e + BitVec.ofNat 64 k) := by
      rw [mm8, fw7 k hk, mm6, mem5, mm]
    have zr : sibRoot m a i s (sibLo m a T step q TD base) (TD - (step + 1)) =
        EthLib.Serialization.Ssz.zeroSubtree (TD - (step + 1)) := by
      unfold sibRoot subtreeRoot
      rw [Ssz.Proofs.Progressive.subtreeWith_zero_of_le]
      have cl : (refL m a i s).count < 2 ^ 64 := by
        rw [← (lv_fields cv.st).2.1]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
      rw [sibEq]; omega
    rw [zr]
    exact ⟨_, _, _, (((((p1.append p2).append p3).append p4).append p5).append p6).append (p7.append p8), by have h5 : b635.length = 5 := rfl; omega,
      ⟨cr7.same a8.live a8.df (fun g' _ => by rw [rg8]) mm8, a8.rip, by rw [fw 80 (by omega) (by omega)]; exact w80,
        by rw [fw 88 (by omega) (by omega)]; exact w88, by rw [fw 128 (by omega) (by omega)]; exact w128,
        by rw [fw 64 (by omega) (by omega)]; exact w64, by rw [fw 72 (by omega) (by omega)]; exact w72,
        hT, by omega, by omega, q2, c.df, c.bf, c.ok, c.tdl⟩⟩
  · rw [decide_eq_false cy, if_neg (by decide)] at pc6
    have lo64 : base + (qNext m a T step q ^^^ 1) <<< (TD - (step + 1)) < 2 ^ 64 := by omega
    have raxE2 : v5.regs.get .rax = nv (sibLo m a T step q TD base) := by
      rw [raxE, ← BitVec.ofNat_add, sibEq, Nat.add_comm]
    have yq : qNext m a T step q ^^^ 1 < 2 ^ (step + 1) := by
      have := Nat.xor_lt_two_pow (n := step + 1) q2 (show 1 < 2 ^ (step + 1) by
        calc 1 < 2 := by decide
          _ ≤ 2 ^ (step + 1) := Nat.le_self_pow (by omega) 2)
      exact this
    have al : Ssz.Contract.L0.RangeStart (refL m a i s).depth (sibLo m a T step q TD base) (TD - (step + 1)) :=
      tree_rs c.ok yq (by omega)
    have dpLe : TD - (step + 1) ≤ (refL m a i s).depth := by
      rcases c.ok with ⟨-, hTD⟩ | ⟨hd, k, hk, hTD, rfl⟩
      · omega
      · rw [hd]; unfold depthSpine; omega
    obtain ⟨t7, v7, p7, sb7, as7, fw7⟩ := h.sib_args hb (used0 := used0) (step := step) hbig1 c6 (by rw [pc6])
      (by rw [rg6, raxE2]) (by rw [rg6, rcxE]) (by omega) dpLe al
    obtain ⟨t8, f, k, kle, p8, cr8, rip8, _, sm8, -⟩ := h.call_sub hb (d := 0xfffffffffffff5ea)
      l_c705 (c705_target e.link) ⟨_, l_j710, rfl⟩ (by decide) v7 as7
    obtain ⟨t9, g9, p9, a9, rg9, mm9, _⟩ := h.jmp_piece l_j710 (j710_target e.link) (by decide) (h.Cr_at cr8 rip8)
    have fw (k : Nat) (hk : k + 8 ≤ 200) (h1 : 48 ≤ k) :
        g9.mem.readSize .q (SP e + BitVec.ofNat 64 k) = g.mem.readSize .q (SP e + BitVec.ofNat 64 k) := by
      rw [mm9, h.sub_word hb _ oLo oHi sm8 k hk, fw7 k h1 hk, mm6, mem5, mm]
    exact ⟨_, _, _, ((((((p1.append p2).append p3).append p4).append p5).append p6).append p7).append (p8.append p9),
      by have h5 : b635.length = 5 := rfl; omega,
      ⟨cr8.same a9.live a9.df (fun g' _ => by rw [rg9]) mm9, a9.rip, by rw [fw 80 (by omega) (by omega)]; exact w80,
        by rw [fw 88 (by omega) (by omega)]; exact w88, by rw [fw 128 (by omega) (by omega)]; exact w128,
        by rw [fw 64 (by omega) (by omega)]; exact w64, by rw [fw 72 (by omega) (by omega)]; exact w72,
        hT, by omega, by omega, q2, c.df, c.bf, c.ok, c.tdl⟩⟩

end Setup

end Ssz.X86_64.ssz_build_proof
