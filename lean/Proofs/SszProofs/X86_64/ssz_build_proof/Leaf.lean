import SszProofs.X86_64.ssz_build_proof.Seg38

/-! `seg38`: label 38 of `ssz_build_proof` as pieces, from `At38` to label 70 (895), the
refusals 1272 (`SSZ_PATH_INTO_PACKED`) and 1279 (`SSZ_PATH_INTO_GAP`), or the call of
`ssz_child_level` (`AtC`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_level_root (rip_add plain_of)

/-- The saturating add of two words below `2^64`. -/
theorem sat_val {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    ((nv x + nv y) ||| (if Flags.addCF .q (nv x) (nv y) = true then (-1 : Val) else 0)) =
      nv (min (x + y) (2 ^ 64 - 1)) := by
  have ux : Value.uval .q (nv x) = x := by
    simp [Value.uval, Value.trunc, and_mask_q, toNat_ofNat_lt hx]
  have uy : Value.uval .q (nv y) = y := by
    simp [Value.uval, Value.trunc, and_mask_q, toNat_ofNat_lt hy]
  have cf : Flags.addCF .q (nv x) (nv y) = decide (2 ^ 64 ≤ x + y) := by
    simp [Flags.addCF, ux, uy, Size.bits]
  rw [cf]
  by_cases c : 2 ^ 64 ≤ x + y
  · rw [decide_eq_true c, if_pos rfl, min_eq_right (by omega)]
    have h : ∀ a : Val, a ||| (-1 : Val) = -1 := by
      intro a
      have e : (-1 : Val) = BitVec.allOnes 64 := BitVec.neg_one_eq_allOnes
      rw [e]; exact BitVec.or_allOnes
    rw [h]; decide
  · rw [decide_eq_false c, if_neg (by decide), min_eq_left (by omega)]
    simp [nv, BitVec.ofNat_add]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- `mov d(%b), %rax` at `j`. -/
theorem ld_piece {j : Nat} {b : GPR} {d : Val}
    (l : listed bp j [⟨.mov .q (.reg .rax) (.mem {base := some b, disp := d}), 5⟩] = true) {u : Cpu} (hu : At e j u)
    (safe : ∀ k < 8, stack e (u.regs.get b + d + BitVec.ofNat 64 k) ∨ code e.link (u.regs.get b + d + BitVec.ofNat 64 k) ∨
      Allowed e m a false (u.regs.get b + d + BitVec.ofNat 64 k)) :
    ∃ tr g, BPiece e m a u g tr 1 ∧ g.ms = none ∧ g.rip = pcAt e.link (j + 5) ∧ g.mem = u.mem ∧
      g.flags = u.flags ∧ g.regs = u.regs.set .rax (u.mem.readSize .q (u.regs.get b + d)) := by
  have p := one_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member j _ l u hu.rip hu.live hu.text
    rfl rfl (by
      rw [accessOf_load]
      intro acc hacc k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      exact safe k hk) (by rw [hu.rsp]; exact h.dsp)
  rw [movLoad_step u hu.live] at p
  exact ⟨_, _, p, hu.live, by show u.rip + _ = _; rw [hu.rip, pcOf_next], rfl, rfl, rfl⟩

/-- `cmp d(%b), %rax` at `j`. -/
theorem cmpR_piece {j : Nat} {b : GPR} {d : Val}
    (l : listed bp j [⟨.bin .cmp .q (.reg .rax) (.mem {base := some b, disp := d}), 5⟩] = true) {u : Cpu} (hu : At e j u)
    (safe : ∀ k < 8, stack e (u.regs.get b + d + BitVec.ofNat 64 k) ∨ code e.link (u.regs.get b + d + BitVec.ofNat 64 k) ∨
      Allowed e m a false (u.regs.get b + d + BitVec.ofNat 64 k)) :
    ∃ tr g, BPiece e m a u g tr 1 ∧ g.ms = none ∧ g.rip = pcAt e.link (j + 5) ∧ g.mem = u.mem ∧
      g.regs = u.regs ∧ g.flags = Flags.sub .q (u.regs.get .rax) (u.mem.readSize .q (u.regs.get b + d)) u.flags := by
  have p := one_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member j _ l u hu.rip hu.live hu.text
    rfl rfl (by
      rw [ssz_subtree_root.accessOf_cmpRM]
      intro acc hacc k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      exact safe k hk) (by rw [hu.rsp]; exact h.dsp)
  rw [ssz_subtree_root.cmpRM_step' u hu.live] at p
  exact ⟨_, _, p, hu.live, by show u.rip + _ = _; rw [hu.rip, pcOf_next], rfl, rfl, rfl⟩

/-- `add d(%b), %rax` at `j`. -/
theorem addR_piece {j : Nat} {b : GPR} {d : Val}
    (l : listed bp j [⟨.bin .add .q (.reg .rax) (.mem {base := some b, disp := d}), 8⟩] = true) {u : Cpu} (hu : At e j u)
    (safe : ∀ k < 8, stack e (u.regs.get b + d + BitVec.ofNat 64 k) ∨ code e.link (u.regs.get b + d + BitVec.ofNat 64 k) ∨
      Allowed e m a false (u.regs.get b + d + BitVec.ofNat 64 k)) :
    ∃ tr g, BPiece e m a u g tr 1 ∧ g.ms = none ∧ g.rip = pcAt e.link (j + 8) ∧ g.mem = u.mem ∧
      g.flags.df = u.flags.df ∧ g.regs = u.regs.set .rax (u.regs.get .rax + u.mem.readSize .q (u.regs.get b + d)) := by
  have p := one_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member j _ l u hu.rip hu.live hu.text
    rfl rfl (by
      rw [accessOf_addRMd]
      intro acc hacc k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      exact safe k hk) (by rw [hu.rsp]; exact h.dsp)
  rw [addRMd_step u hu.live] at p
  exact ⟨_, _, p, hu.live, by show u.rip + _ = _; rw [hu.rip, pcOf_next], rfl, by simp [df_add], rfl⟩

theorem nv_eq_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : nv x = nv y ↔ x = y := by
  constructor
  · intro c; have := congrArg BitVec.toNat c; rwa [toNat_ofNat_lt hx, toNat_ofNat_lt hy] at this
  · intro c; rw [c]

/-- Label 38. -/
theorem seg38 (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {q T TD base : Nat}
    {u : Cpu} (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (hu : At38 e m a P lv w i s used acc q T TD base u) :
    ∃ tr v n, BPiece e m a u v tr n ∧ n ≤ 16 ∧
      ((T ≤ TD ∧ Cr e m a P lv w i s used acc v ∧ v.rip = pcAt e.link 895) ∨
       (TD < T ∧ (refL m a i s).mode = modePacked ∧ Cr e m a P lv w i s used acc v ∧
         v.rip = pcAt e.link 1272) ∨
       (TD < T ∧ (refL m a i s).mode ≠ modePacked ∧ (refL m a i s).count ≤ base + q ∧
         Cr e m a P lv w i s used acc v ∧ v.rip = pcAt e.link 1279) ∨
       (TD < T ∧ AtC e m a P lv w i s used acc (base + q) v ∧
         SameBytes (fun p => u.mem.read p) (fun p => v.mem.read p) lv 80)) := by
  have c := hu.cr
  have r := h.room
  obtain ⟨lo, wq, we⟩ := st_fit c.st
  have wg := LevelState.work_ge h.entry c.st
  obtain ⟨fm, fc, fd, _, _⟩ := lv_fields c.st
  have ul : ∀ x : Nat, u64At (fun p => u.mem.read p) x < 2 ^ 64 := fun x => Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have dl : TD < 2 ^ 64 := hu.df
  have ml : (refL m a i s).mode < 2 ^ 64 := by rw [← fm]; exact ul _
  have cl : (refL m a i s).count < 2 ^ 64 := by rw [← fc]; exact ul _
  have stk (k : Nat) (hk : k + 8 ≤ 200) (x : Cpu) (hx : x.regs.get .rsp = SP e) (d : Val) (hd : d = BitVec.ofNat 64 k) :
      ∀ j < 8, stack e (x.regs.get .rsp + d + BitVec.ofNat 64 j) ∨ code e.link (x.regs.get .rsp + d + BitVec.ofNat 64 j) ∨
        Allowed e m a false (x.regs.get .rsp + d + BitVec.ofNat 64 j) := fun j hj => by
    left; rw [hx, hd]; exact h.stk k j hk hj
  have lvr (k : Nat) (hk : k + 8 ≤ 96) (x : Cpu) (hx : x.regs.get .r12 = nv lv) (d : Val) (hd : d = BitVec.ofNat 64 k) :
      ∀ j < 8, stack e (x.regs.get .r12 + d + BitVec.ofNat 64 j) ∨ code e.link (x.regs.get .r12 + d + BitVec.ofNat 64 j) ∨
        Allowed e m a false (x.regs.get .r12 + d + BitVec.ofNat 64 j) := fun j hj => by
    rw [hx, hd, nv_add, toNat_ofNat_lt (by omega), ← BitVec.ofNat_add]
    exact safe_r (Or.inr (by rw [Nat.add_assoc]; exact h.lv_w c (k + j) (by omega)))
  have cro (x : Cpu) (l : x.ms = none) (d : x.flags.df = false) (rg : ∀ g, CrReg g → x.regs.get g = u.regs.get g)
      (mm : x.mem = u.mem) : Cr e m a P lv w i s used acc x := c.same l d rg mm
  -- mov 80(%rsp), %rax; cmp 88(%rsp), %rax; jbe 70
  obtain ⟨t1, g1, p1, l1, pc1, mm1, fl1, rg1⟩ := h.ld_piece l_leaf0 (h.Cr_at c hu.rip)
    (stk 80 (by omega) u c.rsp _ rfl)
  have rg1' : ∀ g, CrReg g → g1.regs.get g = u.regs.get g := fun g hg => by
    rw [rg1, Regs.get_set_ne]; unfold CrReg at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have c1 := cro g1 l1 (by rw [fl1]; exact c.df) rg1' mm1
  have rax1 : g1.regs.get .rax = nv T := by
    rw [rg1, Regs.get_set_same, c.rsp, show (0x50 : Val) = BitVec.ofNat 64 80 from rfl]; exact hu.tW
  obtain ⟨t2, g2, p2, l2, pc2, mm2, rg2, fl2⟩ := h.cmpR_piece l_leaf1 (h.Cr_at c1 pc1)
    (stk 88 (by omega) g1 c1.rsp _ rfl)
  have c2 := cro g2 l2 (by rw [fl2, df_sub]; exact c1.df) (fun g hg => by rw [rg2]; exact rg1' g hg) (by rw [mm2, mm1])
  obtain ⟨t3, g3, p3, l3, pc3, rg3, mm3, fl3⟩ := h.jcc_piece l_j790 (j790_target e.link) (by decide)
    (h.Cr_at c2 pc2)
  have c3 := cro g3 l3 (by rw [fl3]; exact c2.df) (fun g hg => by rw [rg3, rg2]; exact rg1' g hg)
    (by rw [mm3, mm2, mm1])
  have z3 : Cc.be.eval g2.flags = decide (T ≤ TD) := by
    rw [fl2, ssz_get_generalized_index.be_sub, rax1, mm1, c1.rsp, show (0x58 : Val) = BitVec.ofNat 64 88 from rfl,
      hu.dW, toNat_ofNat_lt hu.tf, toNat_ofNat_lt dl]
  by_cases q1 : T ≤ TD
  · rw [z3, decide_eq_true q1, if_pos rfl] at pc3
    exact ⟨_, _, _, (p1.append p2).append p3, by omega, Or.inl ⟨q1, c3, pc3⟩⟩
  rw [z3, decide_eq_false q1, if_neg (by decide)] at pc3
  have dT : TD < T := by omega
  have R3 : ∀ g, CrReg g → g3.regs.get g = u.regs.get g := fun g hg => by rw [rg3, rg2]; exact rg1' g hg
  have M3 : g3.mem = u.mem := by rw [mm3, mm2, mm1]
  -- cmpq $0, 0(%r12); je 84
  obtain ⟨t4, g4, p4, l4, pc4, rg4, mm4, fl4⟩ := h.cmpM_piece l_b792 (h.Cr_at c3 pc3)
    (lvr 0 (by omega) g3 c3.r12 _ rfl)
  have R4 : ∀ g, CrReg g → g4.regs.get g = u.regs.get g := fun g hg => by rw [rg4]; exact R3 g hg
  have M4 : g4.mem = u.mem := by rw [mm4, M3]
  have c4 := cro g4 l4 (by rw [fl4, df_sub]; exact c3.df) R4 M4
  have z4 : Cc.e.eval g4.flags = decide ((refL m a i s).mode = modePacked) := by
    rw [fl4, ssz_get_generalized_index.e_sub, c3.r12, add0, M3, u64_read_local _ u.mem lv (fun _ _ => rfl), fm]
    exact decide_eq_decide.mpr (h.nv_eq_iff ml (by decide))
  obtain ⟨t5, g5, p5, l5, pc5, rg5, mm5, fl5⟩ := h.jcc_piece l_j797 (j797_target e.link) (by decide)
    (h.Cr_at c4 pc4)
  have R5 : ∀ g, CrReg g → g5.regs.get g = u.regs.get g := fun g hg => by rw [rg5]; exact R4 g hg
  have M5 : g5.mem = u.mem := by rw [mm5, M4]
  have c5 := cro g5 l5 (by rw [fl5]; exact c4.df) R5 M5
  by_cases q2 : (refL m a i s).mode = modePacked
  · rw [z4, decide_eq_true q2, if_pos rfl] at pc5
    exact ⟨_, _, _, ((((p1.append p2).append p3).append p4).append p5), by omega, Or.inr (Or.inl ⟨dT, q2, c5, pc5⟩)⟩
  rw [z4, decide_eq_false q2, if_neg (by decide)] at pc5
  -- mov 64(%rsp), %rax; cmp 8(%r12), %rax; jae 85
  obtain ⟨t6, g6, p6, l6, pc6, mm6, fl6, rg6⟩ := h.ld_piece l_gap0 (h.Cr_at c5 pc5)
    (stk 64 (by omega) g5 c5.rsp _ rfl)
  have R6 : ∀ g, CrReg g → g6.regs.get g = u.regs.get g := fun g hg => by
    rw [rg6, Regs.get_set_ne]
    · exact R5 g hg
    · unfold CrReg at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have M6 : g6.mem = u.mem := by rw [mm6, M5]
  have c6 := cro g6 l6 (by rw [fl6]; exact c5.df) R6 M6
  have rax6 : g6.regs.get .rax = nv q := by
    rw [rg6, Regs.get_set_same, c5.rsp, show (0x40 : Val) = BitVec.ofNat 64 64 from rfl, M5]; exact hu.qW
  have rax6' : g6.regs.get .rax = nv q := rax6
  have text6 := h.inv_text c6.inv
  obtain ⟨t6a, p6a⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 808 satB l_satB g6 pc6
    (satB_straight g6 l6 e.link text6) (plain_of _ (by decide)) (by
      rw [satB_access g6 l6]
      intro acc' hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left; rw [c6.rsp, show (0x80 : Val) = BitVec.ofNat 64 128 from rfl]; exact h.stk 128 j (by omega) hj)
    (fun x hx => by rw [satB_rsp g6 l6 x hx, c6.rsp]; exact h.dsp)
  obtain ⟨l6a, rip6a, mem6a, df6a, rax6a', R6a'⟩ := satB_facts g6 l6
  generalize hs6 : runBlock satB g6 = g6a at p6a l6a rip6a mem6a df6a rax6a' R6a'
  have R6a : ∀ g, CrReg g → g6a.regs.get g = u.regs.get g := fun g hg => by rw [R6a' g hg]; exact R6 g hg
  have M6a : g6a.mem = u.mem := by rw [mem6a, M6]
  have c6a := cro g6a l6a (by rw [df6a]; exact c6.df) R6a M6a
  have pc6a : g6a.rip = pcAt e.link 822 := by rw [rip6a, pc6, pcOf_next]
  have rax6a : g6a.regs.get .rax = nv (min (base + q) (2 ^ 64 - 1)) := by
    rw [rax6a', rax6, c6.rsp, show (0x80 : Val) = BitVec.ofNat 64 128 from rfl, M6, hu.bW,
      sat_val hu.qf hu.bf, Nat.add_comm]
  obtain ⟨t7, g7, p7, l7, pc7, mm7, rg7, fl7⟩ := h.cmpR_piece l_gap1 (h.Cr_at c6a pc6a)
    (lvr 8 (by omega) g6a c6a.r12 _ rfl)
  have R7 : ∀ g, CrReg g → g7.regs.get g = u.regs.get g := fun g hg => by rw [rg7]; exact R6a g hg
  have M7 : g7.mem = u.mem := by rw [mm7, M6a]
  have c7 := cro g7 l7 (by rw [fl7, df_sub]; exact c6a.df) R7 M7
  have z7 : Cc.ae.eval g7.flags = decide ((refL m a i s).count ≤ base + q) := by
    rw [fl7, ssz_get_generalized_index.ae_sub, rax6a, c6a.r12, M6a, show (0x8 : Val) = BitVec.ofNat 64 8 from rfl,
      ← BitVec.ofNat_add, lv_word, fc, toNat_ofNat_lt (show min (base + q) (2 ^ 64 - 1) < 2 ^ 64 by omega),
      toNat_ofNat_lt cl]
    exact decide_eq_decide.mpr (by omega)
  obtain ⟨t8, g8, p8, l8, pc8, rg8, mm8, fl8⟩ := h.jcc_piece l_j827 (j827_target e.link) (by decide)
    (h.Cr_at c7 pc7)
  have R8 : ∀ g, CrReg g → g8.regs.get g = u.regs.get g := fun g hg => by rw [rg8]; exact R7 g hg
  have M8 : g8.mem = u.mem := by rw [mm8, M7]
  have c8 := cro g8 l8 (by rw [fl8]; exact c7.df) R8 M8
  by_cases q3 : (refL m a i s).count ≤ base + q
  · rw [z7, decide_eq_true q3, if_pos rfl] at pc8
    exact ⟨_, _, _, ((((((((p1.append p2).append p3).append p4).append p5).append p6).append p6a).append p7).append p8), by simp [satB],
      Or.inr (Or.inr (Or.inl ⟨dT, q2, q3, c8, pc8⟩))⟩
  rw [z7, decide_eq_false q3, if_neg (by decide)] at pc8
  -- b833
  have rax8 : g8.regs.get .rax = nv (base + q) := by rw [rg8, rg7, rax6a, min_eq_left (by omega)]
  have text8 := h.inv_text c8.inv
  obtain ⟨t9, p9⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 833 b833 l_b833 g8 pc8
    (childB_straight g8 l8 e.link text8 (by
      rw [c8.rsp, show (0x30 : Val) = BitVec.ofNat 64 48 from rfl, h.sp_add 48 (by omega)]
      exact h.textApart_stack _ (by have := h.sp_toNat; omega) (by omega)))
    (plain_of _ (by decide)) (by
      rw [childB_access g8 l8]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left; rw [c8.rsp, show (0x30 : Val) = BitVec.ofNat 64 48 from rfl]; exact h.stk 48 j (by omega) hj)
    (fun x hx => by rw [childB_rsp g8 l8 x hx, c8.rsp]; exact h.dsp)
  obtain ⟨l9, rip9, mem9, fl9, rdi9, rsi9, rdx9, rcx9, R9⟩ := childB_facts g8 l8
  generalize hs9 : runBlock b833 g8 = g9 at p9 l9 rip9 mem9 fl9 rdi9 rsi9 rdx9 rcx9 R9
  have e48 : g8.regs.get .rsp + 0x30 = SP e + BitVec.ofNat 64 48 := by rw [c8.rsp]; rfl
  have c9 : Cr e m a P lv w i s used acc g9 := h.cr_store hb hbig c8 48 (by omega) (by omega) _ l9
    (by rw [fl9]; exact c8.df) R9 (by rw [mem9, e48])
  have iN : nv (idxN e) = SP e + BitVec.ofNat 64 48 := (h.sp_add 48 (by omega)).symm
  have lvk : ∀ j < 80, g9.mem.read (nv (lv + j)) = u.mem.read (nv (lv + j)) := fun j hj => by
    have wj := h.scr_w (lv + j) (by omega) (by omega)
    rw [mem9, e48, h.store_w 48 (by omega) _ _ _ wj, M8]
  refine ⟨_, _, _, (((((((((p1.append p2).append p3).append p4).append p5).append p6).append p6a).append p7).append p8).append p9),
    by simp [b833, satB], Or.inr (Or.inr (Or.inr ⟨dT, ⟨c9, by rw [rip9, pc8, pcOf_next], by rw [rdi9]; exact c8.rbx,
      by rw [rsi9]; exact c8.r12, by rw [rdx9, e48, iN], by rw [rcx9, c8.r13, ofNat_add_lit],
      by rw [iN, mem9, e48, load_store, rax8], by omega, q2, by omega⟩,
      lvk⟩))⟩

end Setup

end Ssz.X86_64.ssz_build_proof
