import SszProofs.X86_64.ssz_build_proof.PubTree

/-! Label 38 (offsets 780 to 853) for both runs: `seg38_pt` (the proof of `Setup.seg38` with exact
lengths and `PT`s) and `Pr.seg38`. The four outcomes (loop done, packed, gap, leaf call) are decided by
`T`, `q` and the `Level` fields `mode`, `count`, `depth`, which are the same in both runs. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_level_root (rip_add plain_of)
open Crypto.ARM64.Imported (DataAccess)
open Ssz.X86_64.ssz_child_level (PT)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- Label 38 as exact pieces, one per outcome. -/
theorem seg38_pt (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {q T TD base : Nat}
    {u : Cpu} (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (hu : At38 e m a P lv w i s used acc q T TD base u) :
    ∃ tr v,
      ((T ≤ TD ∧ Cr e m a P lv w i s used acc v ∧ v.rip = pcAt e.link 895 ∧
        PT e u v tr 3 [⟨false, SP e + 0x50, 8⟩, ⟨false, SP e + 0x58, 8⟩] []) ∨
       (TD < T ∧ (refL m a i s).mode = modePacked ∧ Cr e m a P lv w i s used acc v ∧
         v.rip = pcAt e.link 1272 ∧
         PT e u v tr 5 [⟨false, SP e + 0x50, 8⟩, ⟨false, SP e + 0x58, 8⟩, ⟨false, nv lv + 0x0, 8⟩] []) ∨
       (TD < T ∧ (refL m a i s).mode ≠ modePacked ∧ (refL m a i s).count ≤ base + q ∧
         Cr e m a P lv w i s used acc v ∧ v.rip = pcAt e.link 1279 ∧
         PT e u v tr 11 [⟨false, SP e + 0x50, 8⟩, ⟨false, SP e + 0x58, 8⟩, ⟨false, nv lv + 0x0, 8⟩,
           ⟨false, SP e + 0x40, 8⟩, ⟨false, SP e + 0x80, 8⟩, ⟨false, nv lv + 0x8, 8⟩] []) ∨
       (TD < T ∧ AtC e m a P lv w i s used acc (base + q) v ∧ (refL m a i s).mode ≠ modePacked ∧
         ¬(refL m a i s).count ≤ base + q ∧
         PT e u v tr (11 + b833.length) [⟨false, SP e + 0x50, 8⟩, ⟨false, SP e + 0x58, 8⟩, ⟨false, nv lv + 0x0, 8⟩,
           ⟨false, SP e + 0x40, 8⟩, ⟨false, SP e + 0x80, 8⟩, ⟨false, nv lv + 0x8, 8⟩, ⟨true, SP e + 0x30, 8⟩] [] ∧ LvK lv u v)) := by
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
  obtain ⟨t1, g1, p1, l1, pc1, mm1, fl1, rg1⟩ := h.ld_piece l_leaf0 (h.Cr_at c hu.rip)
    (stk 80 (by omega) u c.rsp _ rfl)
  have Q1 := h.ld_pt l_leaf0 (h.Cr_at c hu.rip) p1 (B := SP e) c.rsp
  have rg1' : ∀ g, CrReg g → g1.regs.get g = u.regs.get g := fun g hg => by
    rw [rg1, Regs.get_set_ne]; unfold CrReg at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have c1 := cro g1 l1 (by rw [fl1]; exact c.df) rg1' mm1
  have rax1 : g1.regs.get .rax = nv T := by
    rw [rg1, Regs.get_set_same, c.rsp, show (0x50 : Val) = BitVec.ofNat 64 80 from rfl]; exact hu.tW
  obtain ⟨t2, g2, p2, l2, pc2, mm2, rg2, fl2⟩ := h.cmpR_piece l_leaf1 (h.Cr_at c1 pc1)
    (stk 88 (by omega) g1 c1.rsp _ rfl)
  have Q2 := h.cmpR_pt l_leaf1 (h.Cr_at c1 pc1) p2 (B := SP e) c1.rsp
  have c2 := cro g2 l2 (by rw [fl2, df_sub]; exact c1.df) (fun g hg => by rw [rg2]; exact rg1' g hg) (by rw [mm2, mm1])
  obtain ⟨t3, g3, p3, l3, pc3, rg3, mm3, fl3⟩ := h.jcc_piece l_j790 (j790_target e.link) (by decide)
    (h.Cr_at c2 pc2)
  have Q3 := h.jcc_pt l_j790 (h.Cr_at c2 pc2) p3
  have c3 := cro g3 l3 (by rw [fl3]; exact c2.df) (fun g hg => by rw [rg3, rg2]; exact rg1' g hg)
    (by rw [mm3, mm2, mm1])
  have z3 : Cc.be.eval g2.flags = decide (T ≤ TD) := by
    rw [fl2, ssz_get_generalized_index.be_sub, rax1, mm1, c1.rsp, show (0x58 : Val) = BitVec.ofNat 64 88 from rfl,
      hu.dW, toNat_ofNat_lt hu.tf, toNat_ofNat_lt dl]
  have Q123 : PT e u g3 _ 3 [⟨false, SP e + 0x50, 8⟩, ⟨false, SP e + 0x58, 8⟩] [] :=
    ((Q1.append Q2).append Q3).congr rfl rfl (by simp) (by simp)
  by_cases q1 : T ≤ TD
  · rw [z3, decide_eq_true q1, if_pos rfl] at pc3
    exact ⟨_, _, Or.inl ⟨q1, c3, pc3, Q123⟩⟩
  rw [z3, decide_eq_false q1, if_neg (by decide)] at pc3
  have dT : TD < T := by omega
  have R3 : ∀ g, CrReg g → g3.regs.get g = u.regs.get g := fun g hg => by rw [rg3, rg2]; exact rg1' g hg
  have M3 : g3.mem = u.mem := by rw [mm3, mm2, mm1]
  obtain ⟨t4, g4, p4, l4, pc4, rg4, mm4, fl4⟩ := h.cmpM_piece l_b792 (h.Cr_at c3 pc3)
    (lvr 0 (by omega) g3 c3.r12 _ rfl)
  have Q4 := h.cmpM_pt l_b792 (h.Cr_at c3 pc3) p4 (B := nv lv) c3.r12
  have R4 : ∀ g, CrReg g → g4.regs.get g = u.regs.get g := fun g hg => by rw [rg4]; exact R3 g hg
  have M4 : g4.mem = u.mem := by rw [mm4, M3]
  have c4 := cro g4 l4 (by rw [fl4, df_sub]; exact c3.df) R4 M4
  have z4 : Cc.e.eval g4.flags = decide ((refL m a i s).mode = modePacked) := by
    rw [fl4, ssz_get_generalized_index.e_sub, c3.r12, add0, M3, u64_read_local _ u.mem lv (fun _ _ => rfl), fm]
    exact decide_eq_decide.mpr (h.nv_eq_iff ml (by decide))
  obtain ⟨t5, g5, p5, l5, pc5, rg5, mm5, fl5⟩ := h.jcc_piece l_j797 (j797_target e.link) (by decide)
    (h.Cr_at c4 pc4)
  have Q5 := h.jcc_pt l_j797 (h.Cr_at c4 pc4) p5
  have R5 : ∀ g, CrReg g → g5.regs.get g = u.regs.get g := fun g hg => by rw [rg5]; exact R4 g hg
  have M5 : g5.mem = u.mem := by rw [mm5, M4]
  have c5 := cro g5 l5 (by rw [fl5]; exact c4.df) R5 M5
  have Q12345 : PT e u g5 _ 5 [⟨false, SP e + 0x50, 8⟩, ⟨false, SP e + 0x58, 8⟩, ⟨false, nv lv + 0x0, 8⟩] [] :=
    ((Q123.append Q4).append Q5).congr rfl rfl (by simp) (by simp)
  by_cases q2 : (refL m a i s).mode = modePacked
  · rw [z4, decide_eq_true q2, if_pos rfl] at pc5
    exact ⟨_, _, Or.inr (Or.inl ⟨dT, q2, c5, pc5, Q12345⟩)⟩
  rw [z4, decide_eq_false q2, if_neg (by decide)] at pc5
  obtain ⟨t6, g6, p6, l6, pc6, mm6, fl6, rg6⟩ := h.ld_piece l_gap0 (h.Cr_at c5 pc5)
    (stk 64 (by omega) g5 c5.rsp _ rfl)
  have Q6 := h.ld_pt l_gap0 (h.Cr_at c5 pc5) p6 (B := SP e) c5.rsp
  have R6 : ∀ g, CrReg g → g6.regs.get g = u.regs.get g := fun g hg => by
    rw [rg6, Regs.get_set_ne]
    · exact R5 g hg
    · unfold CrReg at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have M6 : g6.mem = u.mem := by rw [mm6, M5]
  have c6 := cro g6 l6 (by rw [fl6]; exact c5.df) R6 M6
  have rax6 : g6.regs.get .rax = nv q := by
    rw [rg6, Regs.get_set_same, c5.rsp, show (0x40 : Val) = BitVec.ofNat 64 64 from rfl, M5]; exact hu.qW
  have text6 := h.inv_text c6.inv
  obtain ⟨t6a, X6a⟩ := pt_block e 808 satB l_satB g6 pc6 (satB_straight g6 l6 e.link text6) (plain_of _ (by decide))
  obtain ⟨l6a, rip6a, mem6a, df6a, rax6a', R6a'⟩ := satB_facts g6 l6
  generalize hs6 : runBlock satB g6 = g6a at X6a l6a rip6a mem6a df6a rax6a' R6a'
  have R6a : ∀ g, CrReg g → g6a.regs.get g = u.regs.get g := fun g hg => by rw [R6a' g hg]; exact R6 g hg
  have M6a : g6a.mem = u.mem := by rw [mem6a, M6]
  have c6a := cro g6a l6a (by rw [df6a]; exact c6.df) R6a M6a
  have pc6a : g6a.rip = pcAt e.link 822 := by rw [rip6a, pc6, pcOf_next]
  have rax6a : g6a.regs.get .rax = nv (min (base + q) (2 ^ 64 - 1)) := by
    rw [rax6a', rax6, c6.rsp, show (0x80 : Val) = BitVec.ofNat 64 128 from rfl, M6, hu.bW,
      sat_val hu.qf hu.bf, Nat.add_comm]
  have Q6a : PT e g6 g6a t6a 3 [⟨false, SP e + 0x80, 8⟩] [] :=
    X6a.congr rfl (rfl : satB.length = 3) (by rw [satB_access g6 l6, c6.rsp]) rfl
  obtain ⟨t7, g7, p7, l7, pc7, mm7, rg7, fl7⟩ := h.cmpR_piece l_gap1 (h.Cr_at c6a pc6a)
    (lvr 8 (by omega) g6a c6a.r12 _ rfl)
  have Q7 := h.cmpR_pt l_gap1 (h.Cr_at c6a pc6a) p7 (B := nv lv) c6a.r12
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
  have Q8 := h.jcc_pt l_j827 (h.Cr_at c7 pc7) p8
  have R8 : ∀ g, CrReg g → g8.regs.get g = u.regs.get g := fun g hg => by rw [rg8]; exact R7 g hg
  have M8 : g8.mem = u.mem := by rw [mm8, M7]
  have c8 := cro g8 l8 (by rw [fl8]; exact c7.df) R8 M8
  have Q1_8 : PT e u g8 _ 11 [⟨false, SP e + 0x50, 8⟩, ⟨false, SP e + 0x58, 8⟩, ⟨false, nv lv + 0x0, 8⟩,
      ⟨false, SP e + 0x40, 8⟩, ⟨false, SP e + 0x80, 8⟩, ⟨false, nv lv + 0x8, 8⟩] [] :=
    ((((Q12345.append Q6).append Q6a).append Q7).append Q8).congr rfl rfl (by simp) (by simp)
  by_cases q3 : (refL m a i s).count ≤ base + q
  · rw [z7, decide_eq_true q3, if_pos rfl] at pc8
    exact ⟨_, _, Or.inr (Or.inr (Or.inl ⟨dT, q2, q3, c8, pc8, Q1_8⟩))⟩
  rw [z7, decide_eq_false q3, if_neg (by decide)] at pc8
  have rax8 : g8.regs.get .rax = nv (base + q) := by rw [rg8, rg7, rax6a, min_eq_left (by omega)]
  have text8 := h.inv_text c8.inv
  obtain ⟨t9, X9⟩ := pt_block e 833 b833 l_b833 g8 pc8
    (childB_straight g8 l8 e.link text8 (by
      rw [c8.rsp, show (0x30 : Val) = BitVec.ofNat 64 48 from rfl, h.sp_add 48 (by omega)]
      exact h.textApart_stack _ (by have := h.sp_toNat; omega) (by omega)))
    (plain_of _ (by decide))
  obtain ⟨l9, rip9, mem9, fl9, rdi9, rsi9, rdx9, rcx9, R9⟩ := childB_facts g8 l8
  generalize hs9 : runBlock b833 g8 = g9 at X9 l9 rip9 mem9 fl9 rdi9 rsi9 rdx9 rcx9 R9
  have e48 : g8.regs.get .rsp + 0x30 = SP e + BitVec.ofNat 64 48 := by rw [c8.rsp]; rfl
  have c9 : Cr e m a P lv w i s used acc g9 := h.cr_store hb hbig c8 48 (by omega) (by omega) _ l9
    (by rw [fl9]; exact c8.df) R9 (by rw [mem9, e48])
  have iN : nv (idxN e) = SP e + BitVec.ofNat 64 48 := (h.sp_add 48 (by omega)).symm
  have lvk : LvK lv u g9 := fun j hj => by
    have wj := h.scr_w (lv + j) (by omega) (by omega)
    rw [mem9, e48, h.store_w 48 (by omega) _ _ _ wj, M8]
  refine ⟨(((((((((t1 ++ t2) ++ t3) ++ t4) ++ t5) ++ t6) ++ t6a) ++ t7) ++ t8) ++ t9), g9, Or.inr (Or.inr (Or.inr ⟨dT, ⟨c9, by rw [rip9, pc8, pcOf_next], by rw [rdi9]; exact c8.rbx,
      by rw [rsi9]; exact c8.r12, by rw [rdx9, e48, iN], by rw [rcx9, c8.r13, ofNat_add_lit],
      by rw [iN, mem9, e48, load_store, rax8], by omega, q2, by omega⟩, q2, q3, ?_, lvk⟩))⟩
  refine (Q1_8.append X9).congr rfl rfl ?_ rfl
  rw [childB_access g8 l8, c8.rsp]
  rfl

end Setup

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

/-- Label 38 in both runs: the same outcome. -/
theorem Pr.seg38 (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc₁ acc₂ : List ByteArray} {q T TD base : Nat} {u₁ u₂ : Cpu} (sa : Frame.SlotAgree m₁ m₂ a.type i s)
    (hbig₁ : P = 1 → 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch)
    (hbig₂ : P = 1 → 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch)
    (hu₁ : At38 e₁ m₁ a P lv w i s used acc₁ q T TD base u₁) (hu₂ : At38 e₂ m₂ a P lv w i s used acc₂ q T TD base u₂) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧
      ((T ≤ TD ∧ Cr e₁ m₁ a P lv w i s used acc₁ v₁ ∧ v₁.rip = pcAt e₁.link 895 ∧
        Cr e₂ m₂ a P lv w i s used acc₂ v₂ ∧ v₂.rip = pcAt e₂.link 895) ∨
       (TD < T ∧ (refL m₁ a i s).mode = modePacked ∧ Cr e₁ m₁ a P lv w i s used acc₁ v₁ ∧
         v₁.rip = pcAt e₁.link 1272 ∧ Cr e₂ m₂ a P lv w i s used acc₂ v₂ ∧ v₂.rip = pcAt e₂.link 1272) ∨
       (TD < T ∧ (refL m₁ a i s).mode ≠ modePacked ∧ (refL m₁ a i s).count ≤ base + q ∧
         Cr e₁ m₁ a P lv w i s used acc₁ v₁ ∧ v₁.rip = pcAt e₁.link 1279 ∧ Cr e₂ m₂ a P lv w i s used acc₂ v₂ ∧
         v₂.rip = pcAt e₂.link 1279) ∨
       (TD < T ∧ AtC e₁ m₁ a P lv w i s used acc₁ (base + q) v₁ ∧ AtC e₂ m₂ a P lv w i s used acc₂ (base + q) v₂ ∧
         (refL m₁ a i s).mode ≠ modePacked ∧ ¬(refL m₁ a i s).count ≤ base + q ∧ LvK lv u₁ v₁ ∧ LvK lv u₂ v₂)) := by
  have rl := pr.refL_same sa
  obtain ⟨t₁, v₁, k₁⟩ := pr.h₁.seg38_pt hb₁ hbig₁ hu₁
  obtain ⟨t₂, v₂, k₂⟩ := pr.h₂.seg38_pt hb₂ hbig₂ hu₂
  rw [rl] at k₂
  rcases k₁ with ⟨d₁, c₁, r₁, X₁⟩ | ⟨d₁, p₁, c₁, r₁, X₁⟩ | ⟨d₁, p₁, n₁, c₁, r₁, X₁⟩ | ⟨d₁, c₁, p₁, n₁, X₁, K₁⟩ <;>
    rcases k₂ with ⟨d₂, c₂, r₂, X₂⟩ | ⟨d₂, p₂, c₂, r₂, X₂⟩ | ⟨d₂, p₂, n₂, c₂, r₂, X₂⟩ | ⟨d₂, c₂, p₂, n₂, X₂, K₂⟩
  all_goals first | (exfalso; omega) | skip
  · exact ⟨v₁, v₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl (by rw [pr.sp_eq]) rfl), Or.inl ⟨d₁, c₁, r₁, c₂, r₂⟩⟩
  · exact ⟨v₁, v₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl (by rw [pr.sp_eq]) rfl), Or.inr (Or.inl ⟨d₁, p₁, c₁, r₁, c₂, r₂⟩)⟩
  · exact ⟨v₁, v₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl (by rw [pr.sp_eq]) rfl),
      Or.inr (Or.inr (Or.inl ⟨d₁, p₁, n₁, c₁, r₁, c₂, r₂⟩))⟩
  · exact ⟨v₁, v₂, BTwo.of_pt pr.E X₁ (X₂.congr rfl rfl (by rw [pr.sp_eq]) rfl),
      Or.inr (Or.inr (Or.inr ⟨d₁, c₁, c₂, p₁, n₁, K₁, K₂⟩))⟩

end

end Ssz.X86_64.ssz_build_proof
