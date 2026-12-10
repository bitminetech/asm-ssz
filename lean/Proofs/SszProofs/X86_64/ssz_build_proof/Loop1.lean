import SszProofs.X86_64.ssz_build_proof.Steps
import SszProofs.X86_64.ssz_level_leaf.Steps

/-! The in-level state of `ssz_build_proof` (`Cr`: `At31` without RIP) and label 31's head
(offsets 275 to 299): `t := D − used`; `t = 0` ends the pass (895); a level with no mixin
goes down its tree (label 35, 497); else the mixin turn starts (299). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)
open Ssz.X86_64.ssz_level_root (rip_add plain_of)

/-- The reference level of node `i` in slot `s`. -/
abbrev refL (m : Bytes) (a : Args) (i : Nat) (s : SlotRef) : Level :=
  valueLevel (descriptorAt m a.type) m i s

/-- The in-level state (no RIP): `At31` but for RIP, and `used` the turns taken so far. -/
structure Cr (e : Env) (m : Bytes) (a : Args) (P lv w i : Nat) (s : SlotRef) (used : Nat)
    (acc : List ByteArray) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rsp : u.regs.get .rsp = SP e
  rbx : u.regs.get .rbx = nv (a.scratch + 96)
  rbp : u.regs.get .rbp = nv (dOf m a)
  r15 : u.regs.get .r15 = nv (index m a)
  r12 : u.regs.get .r12 = nv lv
  r13 : u.regs.get .r13 = nv w
  r14 : u.regs.get .r14 = nv used
  inv : Inv e m a u.mem
  pass : u.mem.readSize .q (SP e + 0x38) = nv P
  head : P = 1 → u.mem.readSize .q (nv (a.branch + 8)) = nv 24 ∧
    u.mem.readSize .q (nv (a.branch + 16)) = nv (dOf m a)
  st : LevelState m (fun p => u.mem.read p) a lv w i s
  usedLe : used ≤ dOf m a
  len : P = 1 → acc.length = used
  nodes : P = 1 → Written m a u.mem acc

theorem At31.cr {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc : List ByteArray} {u : Cpu} (h : At31 e m a P lv w i s used acc u) : Cr e m a P lv w i s used acc u :=
  ⟨h.live, h.df, h.rsp, h.rbx, h.rbp, h.r15, h.r12, h.r13, h.r14, h.inv, h.pass, h.head, h.st, h.usedLe, h.len,
    h.nodes⟩

theorem Cr.at31 {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc : List ByteArray} {u : Cpu} (h : Cr e m a P lv w i s used acc u) (rip : u.rip = pcAt e.link 275) :
    At31 e m a P lv w i s used acc u :=
  ⟨h.live, h.df, rip, h.rsp, h.rbx, h.rbp, h.r15, h.r12, h.r13, h.r14, h.inv, h.pass, h.head, h.st, h.usedLe, h.len,
    h.nodes⟩

/-- The registers `Cr` names. -/
def CrReg (g : GPR) : Prop := g = .rsp ∨ g = .rbx ∨ g = .rbp ∨ g = .r15 ∨ g = .r12 ∨ g = .r13 ∨ g = .r14

/-- A `Cpu` with the same `Cr` registers, memory, liveness and DF keeps `Cr`. -/
theorem Cr.same {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc : List ByteArray} {u v : Cpu} (h : Cr e m a P lv w i s used acc u) (l : v.ms = none)
    (d : v.flags.df = false) (r : ∀ g, CrReg g → v.regs.get g = u.regs.get g)
    (mm : v.mem = u.mem) : Cr e m a P lv w i s used acc v := by
  refine ⟨l, d, by rw [r _ (by unfold CrReg; simp)]; exact h.rsp,
    by rw [r _ (by unfold CrReg; simp)]; exact h.rbx, by rw [r _ (by unfold CrReg; simp)]; exact h.rbp,
    by rw [r _ (by unfold CrReg; simp)]; exact h.r15, by rw [r _ (by unfold CrReg; simp)]; exact h.r12,
    by rw [r _ (by unfold CrReg; simp)]; exact h.r13, by rw [r _ (by unfold CrReg; simp)]; exact h.r14,
    by rw [mm]; exact h.inv, by rw [mm]; exact h.pass, by rw [mm]; exact h.head, by rw [mm]; exact h.st, h.usedLe, h.len,
    by rw [mm]; exact h.nodes⟩

/-- The `Level` lies in scratch from `scratch + 160`, the work right after it. -/
theorem st_fit {m M : Bytes} {a : Args} {lv w i : Nat} {s : SlotRef} (st : LevelState m M a lv w i s) :
    a.scratch + 160 ≤ lv ∧ w = lv + 96 ∧ w + workSize M w = a.scratch + scratchSize m a.scratch := by
  have := st.lvLo; have := st.wEq; have := st.wEnd
  unfold scrLevel levelSize at *; omega

/-- A field word of the `Level`. -/
theorem lv_word {M : Mem} (lv k : Nat) :
    M.readSize .q (nv (lv + k)) = nv (u64At (fun p => M.read p) (lv + k)) :=
  u64_read_local _ M _ (fun _ _ => rfl)

theorem lv_fields {m : Bytes} {M : Bytes} {a : Args} {lv w i : Nat} {s : SlotRef} (st : LevelState m M a lv w i s) :
    u64At M lv = (refL m a i s).mode ∧ u64At M (lv + 8) = (refL m a i s).count ∧
      u64At M (lv + 40) = (refL m a i s).depth ∧ u64At M (lv + 48) = (refL m a i s).mixin ∧
      u64At M (lv + 56) = (refL m a i s).length := by
  obtain ⟨h0, h1, _, _, h4, h5, h6⟩ := SubtreeContract.walkOf_same _ _ _ st.level.2
  exact ⟨h0, h1, h4, h5, h6⟩

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem Cr_at {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (c : Cr e m a P lv w i s used acc u) {j : Nat} (rip : u.rip = pcAt e.link j) : At e j u :=
  ⟨c.live, h.inv_text c.inv, c.df, rip, c.rsp, c.inv.saved⟩

/-- A `Level` byte is a scratch byte. -/
theorem lv_w {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (c : Cr e m a P lv w i s used acc u) (k : Nat) (hk : k < 96) : writable m a (nv (lv + k)) := by
  obtain ⟨lo, wq, we⟩ := st_fit c.st
  exact h.scr_w _ (by omega) (by omega)

/-- Label 31's head: `t = D − used`; `t = 0` jumps to 895; no mixin jumps to 497; else on to 299
with `rcx = t`. -/
theorem seg31 {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (hu : At31 e m a P lv w i s used acc u) :
    ∃ tr v n, BPiece e m a u v tr n ∧ n ≤ 5 ∧ Cr e m a P lv w i s used acc v ∧
      ((used = dOf m a ∧ v.rip = pcAt e.link 895) ∨
       (used < dOf m a ∧ (refL m a i s).mixin = 0 ∧ v.rip = pcAt e.link 497) ∨
       (used < dOf m a ∧ (refL m a i s).mixin ≠ 0 ∧ v.rip = pcAt e.link 299 ∧
         v.regs.get .rcx = nv (dOf m a - used))) := by
  have c := hu.cr
  have dsp := h.dsp
  have text := h.inv_text hu.inv
  have il := h.index_lt
  have dl : dOf m a < 64 := by
    unfold dOf
    rcases Nat.eq_zero_or_pos (index m a) with q | q
    · rw [q]; decide
    · exact (Nat.log2_lt (by omega)).mpr il
  -- b275
  have rsp1 : ∀ x ∈ observe u b275, x.1.regs.get .rsp = u.regs.get .rsp := by
    simp only [observe, b275]
    simp (config := {decide := true}) [movReg_step, ssz_level_leaf.subRR_step, hu.live, Regs.get_set_ne]
  obtain ⟨tr1, p1⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 275 b275 l_b275 u hu.rip
    (by simp only [Straight, b275]; simp (config := {decide := true}) [movReg_step, ssz_level_leaf.subRR_step,
      hu.live, text])
    (plain_of _ (by decide))
    (by simp only [observe, b275, accessList, List.flatMap_cons, List.flatMap_nil]
        simp [movReg_step, ssz_level_leaf.subRR_step, hu.live, accessOf_movReg, accessOf_binRegReg]
        exact safeAcc_nil _ _)
    (fun x hx => by rw [rsp1 x hx, hu.rsp]; exact dsp)
  have f1 : runBlock b275 u = {u with regs := (u.regs.set .rcx (u.regs.get .rbp)).set .rcx (u.regs.get .rbp - u.regs.get .r14), rip := u.rip + BitVec.ofNat 64 3 + BitVec.ofNat 64 3, flags := Flags.sub .q (u.regs.get .rbp) (u.regs.get .r14) u.flags} := by
    simp only [runBlock, b275, List.foldl, movReg_step u hu.live]
    rw [ssz_level_leaf.subRR_step _ (by exact hu.live)]
    simp [Regs.get_set_same]
  generalize hs1 : runBlock b275 u = s1 at p1 f1
  have l1 : s1.ms = none := by rw [f1]; exact hu.live
  have pc1 : s1.rip = pcAt e.link 281 := by rw [f1]; show u.rip + _ + _ = _; rw [hu.rip, pcOf_next, pcOf_next]
  have r1 : ∀ g, g ≠ .rcx → s1.regs.get g = u.regs.get g := fun g hg => by
    rw [f1]; simp only [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have rcx1 : s1.regs.get .rcx = nv (dOf m a - used) := by
    rw [f1]; simp only [Regs.get_set_same]; rw [hu.rbp, hu.r14]
    have := hu.usedLe
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    omega
  have c1 : Cr e m a P lv w i s used acc s1 := c.same l1 (by rw [f1]; simp only [df_sub]; exact hu.df) (fun g hg => r1 g (by unfold CrReg at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)) (by rw [f1])
  have z1 : Cc.e.eval s1.flags = decide (used = dOf m a) := by
    rw [f1]; show Cc.e.eval (Flags.sub _ _ _ _) = _
    rw [ssz_get_generalized_index.e_sub, hu.rbp, hu.r14]
    have := hu.usedLe
    by_cases q : used = dOf m a
    · rw [q]; simp
    · have : nv (dOf m a) ≠ nv used := fun e' => q (by
        have := congrArg BitVec.toNat e'; rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)] at this; omega)
      simp [this, q]
  obtain ⟨tr2, s2, p2, l2, pc2, rg2, mm2, fl2⟩ := h.jcc_piece l_j281 (j281_target e.link) (by decide)
    (h.Cr_at c1 pc1)
  have c2 : Cr e m a P lv w i s used acc s2 := c1.same l2 (by rw [fl2]; exact c1.df) (fun g _ => by rw [rg2])
    mm2
  by_cases q1 : used = dOf m a
  · rw [z1, decide_eq_true q1, if_pos rfl] at pc2
    exact ⟨_, _, _, p1.append p2, by simp [b275], c2, Or.inl ⟨q1, pc2⟩⟩
  rw [z1, decide_eq_false q1, if_neg (by decide)] at pc2
  have ul : used < dOf m a := by have := hu.usedLe; omega
  -- b287
  obtain ⟨lo, wq, we⟩ := st_fit c.st
  have r12_2 : s2.regs.get .r12 = nv lv := c2.r12
  obtain ⟨tr3, s3, p3, l3, pc3, rg3, mm3, fl3⟩ := h.cmpM_piece l_b287 (h.Cr_at c2 pc2) (fun k hk => by
    rw [r12_2, nv_add, show (0x30 : Val).toNat = 48 from rfl, ← BitVec.ofNat_add]
    exact safe_r (Or.inr (by rw [Nat.add_assoc]; exact h.lv_w c2 (48 + k) (by omega))))
  have c3 : Cr e m a P lv w i s used acc s3 := c2.same l3 (by rw [fl3, df_sub]; exact c2.df)
    (fun g _ => by rw [rg3]) mm3
  have mx : s2.mem.readSize .q (s2.regs.get .r12 + 0x30) = nv (refL m a i s).mixin := by
    rw [r12_2, nv_add, show (0x30 : Val).toNat = 48 from rfl, lv_word, (lv_fields c2.st).2.2.2.1]
  have z3 : Cc.e.eval s3.flags = decide ((refL m a i s).mixin = 0) := by
    have ml : (refL m a i s).mixin < 2 ^ 64 := by
      rw [← (lv_fields c2.st).2.2.2.1]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
    rw [fl3, ssz_get_generalized_index.e_sub, mx]
    by_cases q : (refL m a i s).mixin = 0
    · rw [q]; simp
    · have : nv (refL m a i s).mixin ≠ 0 := fun e' => q (by
        have := congrArg BitVec.toNat e'; rw [toNat_ofNat_lt ml] at this; simpa using this)
      rw [decide_eq_false this, decide_eq_false q]
  obtain ⟨tr4, s4, p4, l4, pc4, rg4, mm4, fl4⟩ := h.jcc_piece l_j293 (j293_target e.link) (by decide)
    (h.Cr_at c3 pc3)
  have c4 : Cr e m a P lv w i s used acc s4 := c3.same l4 (by rw [fl4]; exact c3.df) (fun g _ => by rw [rg4])
    mm4
  by_cases q2 : (refL m a i s).mixin = 0
  · rw [z3, decide_eq_true q2, if_pos rfl] at pc4
    exact ⟨_, _, _, ((p1.append p2).append p3).append p4, by simp [b275], c4, Or.inr (Or.inl ⟨ul, q2, pc4⟩)⟩
  rw [z3, decide_eq_false q2, if_neg (by decide)] at pc4
  refine ⟨_, _, _, ((p1.append p2).append p3).append p4, by simp [b275], c4, Or.inr (Or.inr ⟨ul, q2, pc4, ?_⟩)⟩
  rw [rg4, rg3, rg2, rcx1]

end Setup

end Ssz.X86_64.ssz_build_proof
