import SszProofs.X86_64.ssz_build_proof.PubTree

/-! Label 38 (offsets 621 to 680) for both runs: `seg38_pt` (the proof of `Setup.seg38` with exact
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

/-- `mov d(%b), %rax` with its access list. -/
theorem ld_pt {j : Nat} {b : GPR} {d : Val}
    (l : listed bp j [⟨.mov .q (.reg .rax) (.mem {base := some b, disp := d}), 5⟩] = true) {u g : Cpu}
    {tr : List (Val × Instr)} (hu : At e j u) (p : BPiece e m a u g tr 1) {B : Val} (hB : u.regs.get b = B) :
    PT e u g tr 1 [⟨false, B + d, 8⟩] [] :=
  h.pt1 l p hu.rip hu.live hu.text rfl rfl (by rw [accessOf_load, hB])

/-- `cmp d(%b), %rax` with its access list. -/
theorem cmpR_pt {j : Nat} {b : GPR} {d : Val}
    (l : listed bp j [⟨.bin .cmp .q (.reg .rax) (.mem {base := some b, disp := d}), 5⟩] = true) {u g : Cpu}
    {tr : List (Val × Instr)} (hu : At e j u) (p : BPiece e m a u g tr 1) {B : Val} (hB : u.regs.get b = B) :
    PT e u g tr 1 [⟨false, B + d, 8⟩] [] :=
  h.pt1 l p hu.rip hu.live hu.text rfl rfl (by rw [ssz_subtree_root.accessOf_cmpRM, hB])

/-- `cmpq $imm, d(%b)` with its access list. -/
theorem cmpM_pt {j len : Nat} {b : GPR} {d imm : Val}
    (l : listed bp j [⟨.bin .cmp .q (.mem {base := some b, disp := d}) (.imm imm), len⟩] = true) {u g : Cpu}
    {tr : List (Val × Instr)} (hu : At e j u) (p : BPiece e m a u g tr 1) {B : Val} (hB : u.regs.get b = B) :
    PT e u g tr 1 [⟨false, B + d, 8⟩] [] :=
  h.pt1 l p hu.rip hu.live hu.text rfl rfl (by rw [accessOf_cmpMem, hB])

/-- Label 38 as exact pieces, one per outcome. -/
theorem seg38_pt (hb : Big m a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {q T : Nat}
    {u : Cpu} (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    (hu : At38 e m a P lv w i s used acc q T u) :
    ∃ tr v,
      ((T ≤ (refL m a i s).depth ∧ Cr e m a P lv w i s used acc v ∧ v.rip = pcAt e.link 713 ∧
        PT e u v tr 3 [⟨false, SP e + 0x50, 8⟩, ⟨false, SP e + 0x58, 8⟩] []) ∨
       ((refL m a i s).depth < T ∧ (refL m a i s).mode = modePacked ∧ Cr e m a P lv w i s used acc v ∧
         v.rip = pcAt e.link 800 ∧
         PT e u v tr 5 [⟨false, SP e + 0x50, 8⟩, ⟨false, SP e + 0x58, 8⟩, ⟨false, nv lv + 0x0, 8⟩] []) ∨
       ((refL m a i s).depth < T ∧ (refL m a i s).mode ≠ modePacked ∧ (refL m a i s).count ≤ q ∧
         Cr e m a P lv w i s used acc v ∧ v.rip = pcAt e.link 807 ∧
         PT e u v tr 8 [⟨false, SP e + 0x50, 8⟩, ⟨false, SP e + 0x58, 8⟩, ⟨false, nv lv + 0x0, 8⟩,
           ⟨false, SP e + 0x40, 8⟩, ⟨false, nv lv + 0x8, 8⟩] []) ∨
       ((refL m a i s).depth < T ∧ AtC e m a P lv w i s used acc q v ∧ (refL m a i s).mode ≠ modePacked ∧
         ¬(refL m a i s).count ≤ q ∧
         PT e u v tr (8 + childB.length) [⟨false, SP e + 0x50, 8⟩, ⟨false, SP e + 0x58, 8⟩, ⟨false, nv lv + 0x0, 8⟩,
           ⟨false, SP e + 0x40, 8⟩, ⟨false, nv lv + 0x8, 8⟩, ⟨true, SP e + 0x30, 8⟩] [] ∧ LvK lv u v)) := by
  have c := hu.cr
  have r := h.room
  obtain ⟨lo, wq, we⟩ := st_fit c.st
  have wg := LevelState.work_ge h.entry c.st
  obtain ⟨fm, fc, fd, _, _⟩ := lv_fields c.st
  have ul : ∀ x : Nat, u64At (fun p => u.mem.read p) x < 2 ^ 64 := fun x => Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have dl : (refL m a i s).depth < 2 ^ 64 := by rw [← fd]; exact ul _
  have ml : (refL m a i s).mode < 2 ^ 64 := by rw [← fm]; exact ul _
  have cl : (refL m a i s).count < 2 ^ 64 := by rw [← fc]; exact ul _
  have stk (k : Nat) (hk : k + 8 ≤ 184) (x : Cpu) (hx : x.regs.get .rsp = SP e) (d : Val) (hd : d = BitVec.ofNat 64 k) :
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
  obtain ⟨t3, g3, p3, l3, pc3, rg3, mm3, fl3⟩ := h.jcc_piece l_jbe70 (jbe70_target e.link) (by decide)
    (h.Cr_at c2 pc2)
  have Q3 := h.jcc_pt l_jbe70 (h.Cr_at c2 pc2) p3
  have c3 := cro g3 l3 (by rw [fl3]; exact c2.df) (fun g hg => by rw [rg3, rg2]; exact rg1' g hg)
    (by rw [mm3, mm2, mm1])
  have z3 : Cc.be.eval g2.flags = decide (T ≤ (refL m a i s).depth) := by
    rw [fl2, ssz_get_generalized_index.be_sub, rax1, mm1, c1.rsp, show (0x58 : Val) = BitVec.ofNat 64 88 from rfl,
      hu.dW, toNat_ofNat_lt hu.tf, toNat_ofNat_lt dl]
  have Q123 : PT e u g3 _ 3 [⟨false, SP e + 0x50, 8⟩, ⟨false, SP e + 0x58, 8⟩] [] :=
    ((Q1.append Q2).append Q3).congr rfl rfl (by simp) (by simp)
  by_cases q1 : T ≤ (refL m a i s).depth
  · rw [z3, decide_eq_true q1, if_pos rfl] at pc3
    exact ⟨_, _, Or.inl ⟨q1, c3, pc3, Q123⟩⟩
  rw [z3, decide_eq_false q1, if_neg (by decide)] at pc3
  have dT : (refL m a i s).depth < T := by omega
  have R3 : ∀ g, CrReg g → g3.regs.get g = u.regs.get g := fun g hg => by rw [rg3, rg2]; exact rg1' g hg
  have M3 : g3.mem = u.mem := by rw [mm3, mm2, mm1]
  obtain ⟨t4, g4, p4, l4, pc4, rg4, mm4, fl4⟩ := h.cmpM_piece l_packT (h.Cr_at c3 pc3)
    (lvr 0 (by omega) g3 c3.r12 _ rfl)
  have Q4 := h.cmpM_pt l_packT (h.Cr_at c3 pc3) p4 (B := nv lv) c3.r12
  have R4 : ∀ g, CrReg g → g4.regs.get g = u.regs.get g := fun g hg => by rw [rg4]; exact R3 g hg
  have M4 : g4.mem = u.mem := by rw [mm4, M3]
  have c4 := cro g4 l4 (by rw [fl4, df_sub]; exact c3.df) R4 M4
  have z4 : Cc.e.eval g4.flags = decide ((refL m a i s).mode = modePacked) := by
    rw [fl4, ssz_get_generalized_index.e_sub, c3.r12, add0, M3, u64_read_local _ u.mem lv (fun _ _ => rfl), fm]
    exact decide_eq_decide.mpr (h.nv_eq_iff ml (by decide))
  obtain ⟨t5, g5, p5, l5, pc5, rg5, mm5, fl5⟩ := h.jcc_piece l_je84 (je84_target e.link) (by decide)
    (h.Cr_at c4 pc4)
  have Q5 := h.jcc_pt l_je84 (h.Cr_at c4 pc4) p5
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
  obtain ⟨t7, g7, p7, l7, pc7, mm7, rg7, fl7⟩ := h.cmpR_piece l_gap1 (h.Cr_at c6 pc6)
    (lvr 8 (by omega) g6 c6.r12 _ rfl)
  have Q7 := h.cmpR_pt l_gap1 (h.Cr_at c6 pc6) p7 (B := nv lv) c6.r12
  have R7 : ∀ g, CrReg g → g7.regs.get g = u.regs.get g := fun g hg => by rw [rg7]; exact R6 g hg
  have M7 : g7.mem = u.mem := by rw [mm7, M6]
  have c7 := cro g7 l7 (by rw [fl7, df_sub]; exact c6.df) R7 M7
  have z7 : Cc.ae.eval g7.flags = decide ((refL m a i s).count ≤ q) := by
    rw [fl7, ssz_get_generalized_index.ae_sub, rax6, c6.r12, M6, show (0x8 : Val) = BitVec.ofNat 64 8 from rfl,
      ← BitVec.ofNat_add, lv_word, fc, toNat_ofNat_lt hu.qf, toNat_ofNat_lt cl]
  obtain ⟨t8, g8, p8, l8, pc8, rg8, mm8, fl8⟩ := h.jcc_piece l_jae85 (jae85_target e.link) (by decide)
    (h.Cr_at c7 pc7)
  have Q8 := h.jcc_pt l_jae85 (h.Cr_at c7 pc7) p8
  have R8 : ∀ g, CrReg g → g8.regs.get g = u.regs.get g := fun g hg => by rw [rg8]; exact R7 g hg
  have M8 : g8.mem = u.mem := by rw [mm8, M7]
  have c8 := cro g8 l8 (by rw [fl8]; exact c7.df) R8 M8
  have Q1_8 : PT e u g8 _ 8 [⟨false, SP e + 0x50, 8⟩, ⟨false, SP e + 0x58, 8⟩, ⟨false, nv lv + 0x0, 8⟩,
      ⟨false, SP e + 0x40, 8⟩, ⟨false, nv lv + 0x8, 8⟩] [] :=
    (((Q12345.append Q6).append Q7).append Q8).congr rfl rfl (by simp) (by simp)
  by_cases q3 : (refL m a i s).count ≤ q
  · rw [z7, decide_eq_true q3, if_pos rfl] at pc8
    exact ⟨_, _, Or.inr (Or.inr (Or.inl ⟨dT, q2, q3, c8, pc8, Q1_8⟩))⟩
  rw [z7, decide_eq_false q3, if_neg (by decide)] at pc8
  have rax8 : g8.regs.get .rax = nv q := by rw [rg8, rg7]; exact rax6
  have text8 := h.inv_text c8.inv
  obtain ⟨t9, X9⟩ := pt_block e 660 childB l_childB g8 pc8
    (childB_straight g8 l8 e.link text8 (by
      rw [c8.rsp, show (0x30 : Val) = BitVec.ofNat 64 48 from rfl, h.sp_add 48 (by omega)]
      exact h.textApart_stack _ (by have := h.sp_toNat; omega) (by omega)))
    (plain_of _ (by decide))
  obtain ⟨l9, rip9, mem9, fl9, rdi9, rsi9, rdx9, rcx9, R9⟩ := childB_facts g8 l8
  generalize hs9 : runBlock childB g8 = g9 at X9 l9 rip9 mem9 fl9 rdi9 rsi9 rdx9 rcx9 R9
  have e48 : g8.regs.get .rsp + 0x30 = SP e + BitVec.ofNat 64 48 := by rw [c8.rsp]; rfl
  have c9 : Cr e m a P lv w i s used acc g9 := h.cr_store hb hbig c8 48 (by omega) (by omega) _ l9
    (by rw [fl9]; exact c8.df) R9 (by rw [mem9, e48])
  have iN : nv (idxN e) = SP e + BitVec.ofNat 64 48 := (h.sp_add 48 (by omega)).symm
  have lvk : LvK lv u g9 := fun j hj => by
    have wj := h.scr_w (lv + j) (by omega) (by omega)
    rw [mem9, e48, h.store_w 48 (by omega) _ _ _ wj, M8]
  refine ⟨((((((((t1 ++ t2) ++ t3) ++ t4) ++ t5) ++ t6) ++ t7) ++ t8) ++ t9), g9, Or.inr (Or.inr (Or.inr ⟨dT, ⟨c9, by rw [rip9, pc8, pcOf_next], by rw [rdi9]; exact c8.rbx,
      by rw [rsi9]; exact c8.r12, by rw [rdx9, e48, iN], by rw [rcx9, c8.r13, ofNat_add_lit],
      by rw [iN, mem9, e48, load_store, rax8], hu.qf, q2, by omega⟩, q2, q3, ?_, lvk⟩))⟩
  refine (Q1_8.append X9).congr rfl rfl ?_ rfl
  rw [childB_access g8 l8, c8.rsp]
  rfl

end Setup

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

/-- Label 38 in both runs: the same outcome. -/
theorem Pr.seg38 (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc₁ acc₂ : List ByteArray} {q T : Nat} {u₁ u₂ : Cpu} (sa : Frame.SlotAgree m₁ m₂ a.type i s)
    (hbig₁ : P = 1 → 24 + 32 * dOf m₁ a ≤ branchSize m₁ a.branch)
    (hbig₂ : P = 1 → 24 + 32 * dOf m₂ a ≤ branchSize m₂ a.branch)
    (hu₁ : At38 e₁ m₁ a P lv w i s used acc₁ q T u₁) (hu₂ : At38 e₂ m₂ a P lv w i s used acc₂ q T u₂) :
    ∃ v₁ v₂, BTwo e₁ e₂ m₁ m₂ a u₁ v₁ u₂ v₂ ∧
      ((T ≤ (refL m₁ a i s).depth ∧ Cr e₁ m₁ a P lv w i s used acc₁ v₁ ∧ v₁.rip = pcAt e₁.link 713 ∧
        Cr e₂ m₂ a P lv w i s used acc₂ v₂ ∧ v₂.rip = pcAt e₂.link 713) ∨
       ((refL m₁ a i s).depth < T ∧ (refL m₁ a i s).mode = modePacked ∧ Cr e₁ m₁ a P lv w i s used acc₁ v₁ ∧
         v₁.rip = pcAt e₁.link 800 ∧ Cr e₂ m₂ a P lv w i s used acc₂ v₂ ∧ v₂.rip = pcAt e₂.link 800) ∨
       ((refL m₁ a i s).depth < T ∧ (refL m₁ a i s).mode ≠ modePacked ∧ (refL m₁ a i s).count ≤ q ∧
         Cr e₁ m₁ a P lv w i s used acc₁ v₁ ∧ v₁.rip = pcAt e₁.link 807 ∧ Cr e₂ m₂ a P lv w i s used acc₂ v₂ ∧
         v₂.rip = pcAt e₂.link 807) ∨
       ((refL m₁ a i s).depth < T ∧ AtC e₁ m₁ a P lv w i s used acc₁ q v₁ ∧ AtC e₂ m₂ a P lv w i s used acc₂ q v₂ ∧
         (refL m₁ a i s).mode ≠ modePacked ∧ ¬(refL m₁ a i s).count ≤ q ∧ LvK lv u₁ v₁ ∧ LvK lv u₂ v₂)) := by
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
