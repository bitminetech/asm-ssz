import SszProofs.X86_64.ssz_build_proof.SpineHead
import SszProofs.X86_64.ssz_build_proof.CallPRun
import SszProofs.X86_64.ssz_build_proof.CallSRun

/-! **The left turn of a spine** (bit 0, offsets 1042 to 529): the node is the spine from the next level
(`proofSpineRoot (lo + 2 ^ d) (d + 2)`): pass 0 skips it; pass 1 calls `ssz_progressive_root` (for `d < 64`) or
writes 32 zero bytes (`d = 64`, where the reference gives `zeroNode` because the count is below 2^64). Then the
tree of the level, label 37 (`At37` with base `lo` and depth `d`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved rip_add plain_of mixMem)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)

theorem spineLo_lt64 (k : Nat) (hk : k ≤ 32) : spineLo k < 2 ^ 64 := by
  have hm : spineLo k ≤ spineLo 32 := spineLo_mono hk
  have h32 := spineLo_spec 32
  have p3 : (4 : Nat) ^ 32 = 2 ^ 64 := by norm_num
  omega

theorem pow_two_mul (k : Nat) : 2 ^ (2 * k) = 4 ^ k := by
  rw [pow_mul]; norm_num

theorem count_lt64 {m : Bytes} {M : Bytes} {a : Args} {lv w i : Nat} {s : SlotRef} (st : LevelState m M a lv w i s) :
    (refL m a i s).count < 2 ^ 64 := by
  rw [← (lv_fields st).2.1]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _

theorem one_shl_val (d : Nat) (hd : d < 64) : (1#64 : BitVec 64) <<< (d % 64) = nv (2 ^ d) := by
  rw [Nat.mod_eq_of_lt hd]
  apply BitVec.eq_of_toNat_eq
  have : 2 ^ d < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) hd
  rw [BitVec.toNat_shiftLeft, toNat_ofNat_lt this]
  show (1 <<< d) % 2 ^ 64 = 2 ^ d
  rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.mod_eq_of_lt this]

theorem mixinBytes_zero : Ssz.Reference.mixinBytes 0 = zeroNode := by
  unfold Ssz.Reference.mixinBytes zeroNode; decide

theorem spineRoot_zero (D : Descriptor) (m : Bytes) (L : Level) (lo : Nat) (hc : L.count < 2 ^ 64) :
    proofSpineRoot D m L (lo + 2 ^ 64) 66 = zeroNode := by
  unfold proofSpineRoot
  rw [spineWith, if_pos (by omega)]

/-- A spine state with a live left bit: the frame words are the machine's. -/
theorem Sp.rel1 {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc : List ByteArray} {lw lo d : Nat} {u : Cpu} (c : Sp e m a P lv w i s used acc lw lo d u)
    (hlt : lw < (refL m a i s).count) : lw = lo ∧ ∃ k, k ≤ 32 ∧ d = 2 * k ∧ lo = spineLo k := by
  have cl := count_lt64 c.st
  rcases c.rel with h1 | ⟨h1, h2⟩
  · exact h1
  · omega

theorem Sp.cr {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc : List ByteArray} {lw lo d : Nat} {u : Cpu} (c : Sp e m a P lv w i s used acc lw lo d u)
    (acc' : List ByteArray) (hl : P = 1 → acc'.length = used + 1) (hn : P = 1 → Written m a u.mem acc') :
    Cr e m a P lv w i s (used + 1) acc' u :=
  ⟨c.live, c.df, c.rsp, c.rbx, c.rbp, c.r15, c.r12, c.r13, c.r14, c.inv, c.pass, c.head, c.st, c.usedLt, hl, hn⟩

theorem mk37 {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc' : List ByteArray} {lo d : Nat} {u : Cpu} (cr : Cr e m a P lv w i s (used + 1) acc' u)
    (rip : u.rip = pcAt e.link 529) (dW : u.mem.readSize .q (SP e + BitVec.ofNat 64 88) = nv d)
    (bW : u.mem.readSize .q (SP e + BitVec.ofNat 64 128) = nv lo) (hk : ∃ k, k ≤ 32 ∧ d = 2 * k ∧ lo = spineLo k)
    (hd : (refL m a i s).depth = depthSpine) : At37 e m a P lv w i s (used + 1) acc' lo d u := by
  obtain ⟨k, hk32, hdk, hlok⟩ := hk
  have lo64 : lo < 2 ^ 64 := by rw [hlok]; exact spineLo_lt64 k hk32
  exact ⟨cr, rip, dW, bW, by omega, lo64, Or.inr ⟨hd, k, hk32, hdk, hlok⟩, by omega⟩

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- Offsets 1096 to 1132 (pass 1, `d < 64`): the range `(lo + 2 ^ d, d + 2)` and the arguments of the call
of `ssz_progressive_root`. -/
theorem left_args (hb : Big m a) {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {lw lo d : Nat}
    {u : Cpu} (hbig : 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Sp e m a 1 lv w i s used acc lw lo d u) (rip : u.rip = pcAt e.link 1096)
    (hlo : lw = lo) (hk : ∃ k, k ≤ 31 ∧ d = 2 * k ∧ lo = spineLo k) :
    ∃ tr v, BPiece e m a u v tr 8 ∧ SameBytes (fun p => u.mem.read p) (fun p => v.mem.read p) lv 80 ∧
      AtP e m a lv w i s used acc (lo + 2 ^ d) (d + 2) 1132 v ∧
      ∀ k, k + 8 ≤ 200 → 48 ≤ k → v.mem.readSize .q (SP e + BitVec.ofNat 64 k) = u.mem.readSize .q (SP e + BitVec.ofNat 64 k) := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  obtain ⟨k, hk31, hdk, hlok⟩ := hk
  have rr := h.room
  have text := h.inv_text c.inv
  obtain ⟨lo', wq, we⟩ := st_fit c.st
  have wg := LevelState.work_ge h.entry c.st
  have a20 : u.regs.get .rsp + 0x20 = SP e + BitVec.ofNat 64 32 := by rw [c.rsp]; rfl
  have a28 : u.regs.get .rsp + 0x28 = SP e + BitVec.ofNat 64 40 := by rw [c.rsp]; rfl
  have a80 : u.regs.get .rsp + 0x80 = SP e + BitVec.ofNat 64 128 := by rw [c.rsp]; rfl
  obtain ⟨t1, p1⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 1096 b1096 l_b1096 u rip
    (leftB_straight u c.live e.link text (by rw [a20, h.sp_add 32 (by omega)]; exact h.textApart_stack _ (by omega) (by omega))
      (by rw [a28, h.sp_add 40 (by omega)]; exact h.textApart_stack _ (by omega) (by omega)))
    (plain_of _ (by decide)) (by
      rw [leftB_access u c.live, a20, a28, a80]
      intro acc' hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl | rfl <;> simp only at hj ⊢
      · left; exact h.stk 128 j (by omega) hj
      · left; exact h.stk 32 j (by omega) hj
      · left; exact h.stk 40 j (by omega) hj)
    (fun x hx => by rw [leftB_rsp u c.live x hx, c.rsp]; exact h.dsp)
  obtain ⟨l1, rip1, mem1, df1, rdi', rsi', rdx', rcx', rest⟩ := leftB_facts u c.live
  generalize hs1 : runBlock b1096 u = v at p1 l1 rip1 mem1 df1 rdi' rsi' rdx' rcx' rest
  have g (r : GPR) (n1 : r ≠ .rdi) (n2 : r ≠ .rsi) (n3 : r ≠ .rdx) (n4 : r ≠ .rcx) : v.regs.get r = u.regs.get r :=
    rest r n1 n2 n3 n4
  have dlt : d < 64 := by omega
  have p2d : 2 ^ d < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) dlt
  have sp1 : spineLo (k + 1) = lo + 2 ^ d := by
    rw [spineLo_succ, ← hlok, hdk, pow_two_mul]
  have lo1 : lo + 2 ^ d < 2 ^ 64 := by rw [← sp1]; exact spineLo_lt64 _ (by omega)
  have lw64 : lw < 2 ^ 64 := c.lf
  have valX : u.regs.get .rdx + u.mem.readSize .q (u.regs.get .rsp + 0x80) = nv (lo + 2 ^ d) := by
    rw [c.rdx, one_shl_val d dlt, a80, c.loW, hlo, ← BitVec.ofNat_add, Nat.add_comm]
  have valY : u.regs.get .rcx + 2 = nv (d + 2) := by
    rw [c.rcx]; exact (BitVec.ofNat_add d 2).symm
  generalize hM1 : u.mem.writeSize .q (SP e + BitVec.ofNat 64 32) (nv (lo + 2 ^ d)) = M1
  have mv : v.mem = M1.writeSize .q (SP e + BitVec.ofNat 64 40) (nv (d + 2)) := by
    rw [mem1, a20, a28, valX, valY, hM1]
  have outW : ∀ p, writable m a p → v.mem.read p = u.mem.read p := fun p wp => by
    have ns := (h.stack_iff p).not.mp (h.writable_not_stack wp)
    rw [mv, h.sp_add 40 (by omega), store_nat_outside _ _ (by omega) _ _ (by omega), ← hM1, h.sp_add 32 (by omega),
      store_nat_outside _ _ (by omega) _ _ (by omega)]
  have inv1 : Inv e m a v.mem := by
    rw [mv, ← hM1]; exact h.inv_store (h.inv_store c.inv hb 32 (by omega) _) hb 40 (by omega) _
  have fw (k : Nat) (hk : k + 8 ≤ 200) (h1 : k + 8 ≤ 32 ∨ 48 ≤ k) :
      v.mem.readSize .q (SP e + BitVec.ofNat 64 k) = u.mem.readSize .q (SP e + BitVec.ofNat 64 k) := by
    rw [mv, h.frame_store 40 k (by omega) hk (by omega), ← hM1, h.frame_store 32 k (by omega) hk (by omega)]
  have bns (y : Nat) (hy : a.branch ≤ y ∧ y + 8 ≤ a.branch + 24) : ∀ j < 8, ¬stack e (nv (y + j)) := fun j hj =>
    h.writable_not_stack (Or.inl (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega))
  have hw (y : Nat) (hy : a.branch ≤ y ∧ y + 8 ≤ a.branch + 24) : v.mem.readSize .q (nv y) = u.mem.readSize .q (nv y) := by
    rw [mv, h.off_store 40 (by omega) _ _ (by omega) (bns y hy), ← hM1, h.off_store 32 (by omega) _ _ (by omega) (bns y hy)]
  have rg32 : nv (rgN e) = SP e + BitVec.ofNat 64 32 := (h.sp_add 32 (by omega)).symm
  have rg40 : nv (rgN e + 8) = SP e + BitVec.ofNat 64 40 := by
    rw [h.sp_add 40 (by omega)]
  have ge (r : GPR) (n1 : r ≠ .rdi) (n2 : r ≠ .rsi) (n3 : r ≠ .rdx) (n4 : r ≠ .rcx) :
      v.regs.get r = u.regs.get r := g r n1 n2 n3 n4
  have dp64 : d + 2 ≤ 64 := by omega
  have sps : Ssz.Contract.L0.SpineStart (lo + 2 ^ d) (d + 2) := ⟨k + 1, by omega, by omega, by rw [← sp1]⟩
  have hdp := c.hd
  refine ⟨_, v, p1, fun j hj => outW _ (h.scr_w _ (by omega) (by omega)), ⟨⟨l1, by rw [df1]; exact c.df, by rw [rip1, rip, pcOf_next],
    by rw [ge _ (by decide) (by decide) (by decide) (by decide)]; exact c.rsp,
    by rw [ge _ (by decide) (by decide) (by decide) (by decide)]; exact c.rbx,
    by rw [ge _ (by decide) (by decide) (by decide) (by decide)]; exact c.rbp,
    by rw [ge _ (by decide) (by decide) (by decide) (by decide)]; exact c.r15,
    by rw [ge _ (by decide) (by decide) (by decide) (by decide)]; exact c.r12,
    by rw [ge _ (by decide) (by decide) (by decide) (by decide)]; exact c.r13,
    by rw [ge _ (by decide) (by decide) (by decide) (by decide)]; exact c.r14,
    inv1, by rw [show (0x38 : Val) = BitVec.ofNat 64 56 from rfl, fw 56 (by omega) (by omega)]; exact c.pass,
    ⟨(hw _ ⟨by omega, by omega⟩).trans (c.head rfl).1, (hw _ ⟨by omega, by omega⟩).trans (c.head rfl).2⟩,
    state_same c.st (fun j hj => outW _ (h.scr_w _ (by omega) (by omega)))
      (fun j hj => outW _ (h.scr_w _ (by omega) (by omega))),
    c.usedLt, c.len rfl,
    h.written_same hbig (fun p wp => outW p (Or.inl wp)) (by rw [c.len rfl]; have := c.usedLt; omega) (c.nodes rfl),
    hbig, by rw [rdi', c.rbx], by rw [rsi', c.r12], by rw [rdx', a20, rg32], by rw [rcx', c.r13],
    by rw [ge _ (by decide) (by decide) (by decide) (by decide), c.r8], ?_, ?_, lo1, by rw [hdp]; unfold depthSpine; exact dp64,
    Or.inr ⟨hdp, k + 1, by omega, by omega, by omega,
      by rw [show d + 2 = 2 * (k + 1) by omega, pow_two_mul, spineLo_succ (k + 1)]; omega,
      by rw [sp1, Nat.sub_self]; simp⟩⟩, hdp, sps⟩, fun k hk h1 => fw k hk (Or.inr h1)⟩
  · rw [rg32, mv, h.frame_store 40 32 (by omega) (by omega) (by omega), ← hM1, load_store]
  · rw [rg40, mv, load_store]

/-- Offsets 1060 to 1091 (pass 1, `d = 64`): the zero node of turn `used`. -/
theorem left_zero (hb : Big m a) {lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {lw lo d : Nat}
    {u : Cpu} (hbig : 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Sp e m a 1 lv w i s used acc lw lo d u) (rip : u.rip = pcAt e.link 1060) :
    ∃ tr v, BPiece e m a u v tr 4 ∧ v.rip = pcAt e.link 1091 ∧
      Cr e m a 1 lv w i s (used + 1) (acc ++ [zeroNode]) v ∧
      ∀ k, k + 8 ≤ 200 → v.mem.readSize .q (SP e + BitVec.ofNat 64 k) = u.mem.readSize .q (SP e + BitVec.ofNat 64 k) := by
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
  have r8v : u.regs.get .r8 = nv A := by rw [c.r8, hA]
  have wB : ∀ t < 32, writable m a (nv (A + t)) := fun t ht =>
    Or.inl (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega)
  have ta (o : Nat) (ho : o + 8 ≤ 32) : TextApart e.link (nv A + BitVec.ofNat 64 o) := by
    rw [← BitVec.ofNat_add]
    exact h.textApart_writable _ (by omega) (fun t ht => by rw [Nat.add_assoc]; exact wB _ (by omega))
  obtain ⟨t1, p1⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 1060 b1060 l_b1060 u rip
    (zeroB_straight u c.live e.link text (by rw [r8v]; exact ta 0 (by omega)) (by rw [r8v]; exact ta 8 (by omega))
      (by rw [r8v]; exact ta 16 (by omega)) (by rw [r8v]; exact ta 24 (by omega)))
    (plain_of _ (by decide)) (by
      rw [zeroB_access u c.live, r8v]
      intro acc' hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl | rfl | rfl <;> simp only at hj ⊢
      · rw [add0, ← BitVec.ofNat_add]; exact safe_w (wB _ (by omega))
      · rw [ofNat_add_lit, ← BitVec.ofNat_add]
        exact safe_w (show writable m a (nv (A + 8 + j)) by rw [Nat.add_assoc]; exact wB _ (by omega))
      · rw [ofNat_add_lit, ← BitVec.ofNat_add]
        exact safe_w (show writable m a (nv (A + 16 + j)) by rw [Nat.add_assoc]; exact wB _ (by omega))
      · rw [ofNat_add_lit, ← BitVec.ofNat_add]
        exact safe_w (show writable m a (nv (A + 24 + j)) by rw [Nat.add_assoc]; exact wB _ (by omega)))
    (fun x hx => by rw [zeroB_rsp u c.live x hx, c.rsp]; exact h.dsp)
  obtain ⟨l1, rip1, mem1, fl1, rg1⟩ := zeroB_facts u c.live
  generalize hs1 : runBlock b1060 u = v at p1 l1 rip1 mem1 fl1 rg1
  have mv : v.mem = mixMem u.mem A 0 := by
    rw [mem1, r8v, add0, ofNat_add_lit, ofNat_add_lit, ofNat_add_lit]
    rfl
  have sm : SameOff (fun p => Within A 32 p) u.mem v.mem := by rw [mv]; exact mix_same _ _ _ (by omega)
  have smS : SameOff (SubMod e m a A) u.mem v.mem := sm.mono (fun p q => Or.inr (Or.inl q))
  have root : rootAt (fun p => v.mem.read p) A = zeroNode := by
    rw [mv, ssz_level_root.mixMem_root _ _ _ (by omega) (by decide), mixinBytes_zero]
  have offA : ∀ x n, a.scratch ≤ x → x + n ≤ a.scratch + scratchSize m a.scratch →
      SameBytes (fun p => u.mem.read p) (fun p => v.mem.read p) x n := fun x n lo hi t ht =>
    sm _ (fun q => by
      have q' : Within A 32 (nv (x + t)) := q
      unfold Within at q'; rw [toNat_ofNat_lt (by omega)] at q'
      unfold Apart at apBS; omega)
  have g (r : GPR) : v.regs.get r = u.regs.get r := by rw [rg1]
  refine ⟨_, v, p1, by rw [rip1, rip, pcOf_next], ⟨l1, by rw [fl1]; exact c.df,
    by rw [g]; exact c.rsp, by rw [g]; exact c.rbx, by rw [g]; exact c.rbp, by rw [g]; exact c.r15,
    by rw [g]; exact c.r12, by rw [g]; exact c.r13, by rw [g]; exact c.r14, h.inv_sub hb A oLo oHi c.inv smS,
    by rw [show (0x38 : Val) = BitVec.ofNat 64 56 from rfl, h.sub_word hb A oLo oHi smS 56 (by omega)]; exact c.pass,
    fun _ => ⟨(h.sub_branch_word hb A smS _ (by omega) (Or.inl (by omega)) (by omega)).trans (c.head rfl).1,
      (h.sub_branch_word hb A smS _ (by omega) (Or.inl (by omega)) (by omega)).trans (c.head rfl).2⟩,
    state_same c.st (offA lv 80 (by omega) (by omega)) (offA w 8 (by omega) (by omega)),
    by omega, fun _ => by simp [c.len rfl],
    fun _ => h.sub_written hb ul hbig (by rw [hA]; exact smS) (c.len rfl) (c.nodes rfl) _ (by rw [hA]; exact root)⟩,
    fun k hk => h.sub_word hb A oLo oHi smS k hk⟩

/-- **The left turn of a spine**, offsets 1042 to 529: node `used` is `proofSpineRoot (lo + 2 ^ d) (d + 2)` (pass 1),
then the tree of the level from leaf `lo`. -/
theorem spine_left (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {lw lo d : Nat}
    {u : Cpu} (hP : P ≤ 1) (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (c : Sp e m a P lv w i s used acc lw lo d u) (rip : u.rip = pcAt e.link 1042)
    (hlt : lw < (refL m a i s).count) :
    ∃ tr v n, BPiece e m a u v tr n ∧ n ≤ 14 + progS (levelsOf (descriptorAt m a.type) i) ∧
      At37 e m a P lv w i s (used + 1)
        (acc ++ [proofSpineRoot (descriptorAt m a.type) m (refL m a i s) (lo + 2 ^ d) (d + 2)]) lo d v := by
  obtain ⟨hlo, k, hk32, hdk, hlok⟩ := c.rel1 hlt
  have cl := count_lt64 c.st
  obtain ⟨t1, g1, p1, a1, rg1, mm1, fl1e, fl1n⟩ := h.pass_cmp hP l_b1042 (h.Sp_at c rip) c.pass
  obtain ⟨t2, g2, p2, l2, pc2, rg2, mm2, fl2⟩ := h.jcc_piece l_j1048 (j1048_target e.link) (by decide) a1
  have c2 : Sp e m a P lv w i s used acc lw lo d g2 :=
    c.same l2 (by rw [fl2]; exact a1.df) (by rw [rg2, rg1]) (by rw [mm2, mm1])
  rw [fl1e] at pc2
  have dW2 : g2.mem.readSize .q (SP e + BitVec.ofNat 64 88) = nv d := c2.dW
  have bW2 : g2.mem.readSize .q (SP e + BitVec.ofNat 64 128) = nv lo := by rw [c2.loW, hlo]
  by_cases hP0 : P = 0
  · rw [decide_eq_true hP0, if_pos rfl] at pc2
    have cr := c2.cr (acc ++ [proofSpineRoot (descriptorAt m a.type) m (refL m a i s) (lo + 2 ^ d) (d + 2)])
      (fun h1 => absurd (hP0.symm.trans h1) (by decide)) (fun h1 => absurd (hP0.symm.trans h1) (by decide))
    exact ⟨_, _, _, p1.append p2, by show 1 + 1 ≤ _; omega,
      mk37 cr pc2 dW2 bW2 ⟨k, hk32, hdk, hlok⟩ c.hd⟩
  have hP1 : P = 1 := by omega
  subst hP1
  rw [decide_eq_false hP0, if_neg (by decide)] at pc2
  have hbg := hbig rfl
  obtain ⟨t3, g3, p3, l3, pc3, mm3, rg3, fl3⟩ := h.cmpRI_piece l_b1054' (h.Sp_at c2 pc2)
  obtain ⟨t4, g4, p4, l4, pc4, rg4, mm4, fl4⟩ := h.jcc_piece l_j1058 (j1058_target e.link) (by decide)
    (by exact ⟨l3, by rw [mm3]; exact h.inv_text c2.inv, by rw [fl3, df_sub]; exact c2.df, pc3, by rw [rg3]; exact c2.rsp,
      by rw [mm3]; exact c2.inv.saved⟩)
  have c4 : Sp e m a 1 lv w i s used acc lw lo d g4 :=
    c2.same l4 (by rw [fl4, fl3, df_sub]; exact c2.df) (by rw [rg4, rg3]) (by rw [mm4, mm3])
  have bz : Cc.b.eval g3.flags = decide (d < 64) := by
    rw [fl3, ssz_get_generalized_index.b_sub, c2.rcx, toNat_ofNat_lt c2.df']
    rfl
  rw [bz] at pc4
  have pp4 := ((p1.append p2).append p3).append p4
  have n4 : 1 + 1 + 1 + 1 ≤ 14 + progS (levelsOf (descriptorAt m a.type) i) := by omega
  have dW4 : g4.mem.readSize .q (SP e + BitVec.ofNat 64 88) = nv d := c4.dW
  by_cases hd : d < 64
  · rw [decide_eq_true hd, if_pos rfl] at pc4
    have hk31 : k ≤ 31 := by omega
    obtain ⟨t5, v5, p5, -, ap, fw5⟩ := h.left_args hb hbg c4 pc4 hlo ⟨k, hk31, hdk, hlok⟩
    obtain ⟨t6, f, kk, kle, p6, cr6, rip6, _, sm6, -⟩ := h.call_prog hb (d := 0xfffffffffffff68f) (d' := 0xfffffffffffffd9b)
      l_c1132 (c1132_target e.link) l_j1137 (by decide) v5 ap
    obtain ⟨t7, g7, p7, a7, rg7, mm7, -⟩ := h.jmp_piece l_j1137 (j1137_target e.link) (by decide) (h.Cr_at cr6 rip6)
    have ul := c.usedLt
    obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
    unfold Fits at bF
    have hn : nodeAt m a used = a.branch + 24 + 32 * (dOf m a - 1 - used) := rfl
    have oLo : a.branch + 24 ≤ nodeAt m a used := by omega
    have oHi : nodeAt m a used + 32 ≤ a.branch + branchSize m a.branch := by
      rw [hn]
      have : 32 * (dOf m a - 1 - used) + 32 ≤ 32 * dOf m a := by
        rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
      omega
    have fwf (k : Nat) (hk : k + 8 ≤ 200) (h1 : 48 ≤ k) :
        g7.mem.readSize .q (SP e + BitVec.ofNat 64 k) = g4.mem.readSize .q (SP e + BitVec.ofNat 64 k) := by
      rw [mm7, h.sub_word hb _ oLo oHi sm6 k hk, fw5 k hk h1]
    exact ⟨_, _, _, (((pp4.append p5).append p6).append p7), by show 1 + 1 + 1 + 1 + 8 + (1 + kk) + 1 ≤ _; omega,
      mk37 (cr6.same a7.live a7.df (fun g' _ => by rw [rg7]) mm7) a7.rip (by rw [fwf 88 (by omega) (by omega)]; exact c4.dW)
        (by rw [fwf 128 (by omega) (by omega), c4.loW, hlo]) ⟨k, hk32, hdk, hlok⟩ c.hd⟩
  · rw [decide_eq_false hd, if_neg (by decide)] at pc4
    have d64 : d = 64 := by omega
    obtain ⟨t5, v5, p5, rip5, cr5, fw5⟩ := h.left_zero hb hbg c4 pc4
    obtain ⟨t6, g6, p6, a6, rg6, mm6, -⟩ := h.jmp_piece l_j1091 (j1091_target e.link) (by decide) (h.Cr_at cr5 rip5)
    have zr : proofSpineRoot (descriptorAt m a.type) m (refL m a i s) (lo + 2 ^ d) (d + 2) = zeroNode := by
      rw [d64]; exact spineRoot_zero _ _ _ _ cl
    rw [zr]
    refine ⟨_, _, _, (pp4.append p5).append p6, by show 1 + 1 + 1 + 1 + 4 + 1 ≤ _; omega,
      mk37 (cr5.same a6.live a6.df (fun g' _ => by rw [rg6]) mm6) a6.rip ?_ ?_ ⟨k, hk32, hdk, hlok⟩ c.hd⟩
    · rw [mm6, fw5 88 (by omega)]; exact c4.dW
    · rw [mm6, fw5 128 (by omega), c4.loW, hlo]

end Setup

end Ssz.X86_64.ssz_build_proof
