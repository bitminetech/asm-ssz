import SszProofs.RISCV64.ssz_build_proof.Inv

/-! `ssz_build_proof`: the state at label 30 (offset 0xbba), the start of each pass (`At30`),
and the run from the entry to label 30 of pass 0 (`start`) when the index is at least 2 and
the scratch check passes. -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_build_proof.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites)

local notation "ofN" => BitVec.ofNat 64

/-- The state at label 30, the start of pass `P`. -/
structure At30 (b : Nat) (e : Env) (m : Bytes) (a : Args) (P : Nat) (u : CPU) : Prop where
  pc : u.pc = e.base + ofN 0xbba
  r2 : u.reg 2 = sp1 e
  r9 : u.reg 9 = ofN (a.scratch + 96)
  r19 : u.reg 19 = ofN a.value
  r20 : u.reg 20 = ofN a.branch
  r21 : u.reg 21 = ofN a.scratch
  r22 : u.reg 22 = ofN (index m a)
  r23 : u.reg 23 = ofN (nd m a)
  r24 : u.reg 24 = ofN (dD m a)
  r8 : u.reg 8 = e.cpu.reg 8
  r27 : u.reg 27 = e.cpu.reg 27
  inv : Inv b e m a u.mem
  pass : u.mem.read64 (sp1 e + 0x38) = ofN P
  p01 : P ≤ 1
  head : P = 1 → u64At (fun p => u.mem.read8 p) (a.branch + 8) = 24 ∧
    u64At (fun p => u.mem.read8 p) (a.branch + 16) = dD m a ∧ 24 + 32 * dD m a ≤ branchSize m a.branch
  auth : Auth e.cpu.mem u.mem
  placed : Placed e.base u.mem
  chg : Chg b e (writable m a) m u.mem

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

theorem fr_eq (S : Addr) {k : Nat} (hk : k ≤ 208) : S + -(ofN 208) + ofN k = S - ofN (208 - k) := by bv_omega

theorem fr_eq2 (S : Addr) {k i : Nat} (hk : k + i ≤ 208) : S + -(ofN 208) + ofN k + ofN i = S - ofN (208 - k - i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, fr_eq S (by omega), Nat.sub_sub]

theorem fr_toNat (S : Addr) (big : 208 ≤ S.toNat) {k : Nat} (hk : k ≤ 208) :
    (S + -(ofN 208) + ofN k).toNat = S.toNat - 208 + k := by bv_omega

/-- A frame word at `sp1 + k` (k + 8 ≤ 112): aligned, writable in `M`, passing the footprint check. -/
theorem st_fr (adm : Adm b e m a) (hb : 208 ≤ b) {M : Memory} (au : Auth e.cpu.mem M) {k : Nat}
    (hk : k + 8 ≤ 112) (hkA : k % 8 = 0) {ad : Addr} (had : ad = sp1 e + ofN k) :
    ad.toNat % 8 = 0 ∧ M.canWrite ad 8 = true ∧ Q b e m a (.write ad .double) := by
  subst had
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have spA := adm.spAligned
  have h1 := fr_toNat (e.cpu.reg 2) (k := k) (by omega) (by omega)
  refine ⟨by unfold sp1; rw [h1]; omega, ?_, ?_⟩
  · apply (Ssz.RISCV64.Bytes.canWrite_of_auth au _ _).trans
    apply Ssz.RISCV64.Bytes.canWrite_of_bytes
    intro i hi
    exact (adm.stackPerm _ (ssz_level_root.stack_below (208 - k - i) (by omega) (by omega) big
      (fr_eq2 _ (by omega)))).2
  · exact ssz_level_root.ok_write_stack (208 - k) (by omega) (by omega) big (fr_eq _ (by omega))

/-- A byte of a frame word below the slots is a `Safe` stack byte. -/
theorem fr_safe (hb : 208 ≤ b) (big : b ≤ (e.cpu.reg 2).toNat) {k i : Nat} (hk : k + 8 ≤ 112) (hi : i < 8) :
    Safe b e m a (sp1 e + ofN k + ofN i) := by
  left
  rw [fr_eq2 _ (by omega)]
  generalize e.cpu.reg 2 = S at big
  constructor <;> bv_omega

theorem fr_stack (hb : 208 ≤ b) (big : b ≤ (e.cpu.reg 2).toNat) {k i : Nat} (hk : k + 8 ≤ 112) (hi : i < 8) :
    Machine.stack b e (sp1 e + ofN k + ofN i) :=
  ssz_level_root.stack_below (208 - k - i) (by omega) (by omega) big (fr_eq2 _ (by omega))

theorem slot_sep (S : Addr) (big : 208 ≤ S.toNat) {k i : Nat} (hk : k < 11) (hi : i < 8) (c : Addr)
    (hc : c.toNat ≤ 104) : 8 ≤ (slot S k + ofN i - (S + -(ofN 208) + c)).toNat := by unfold slot; bv_omega

theorem slot_stack (big : b ≤ (e.cpu.reg 2).toNat) (hb : 96 ≤ b) {k i : Nat} (hk : k < 11) (hi : i < 8) :
    Machine.stack b e (slot (e.cpu.reg 2) k + ofN i) :=
  ssz_level_root.stack_below (96 - 8 * k - i) (by omega) (by omega) big (ssz_hash_tree_root.slot_eq _ hk hi)

/-- A SETUP_CTX byte is not readable. -/
theorem inScr_notReadable (ent : entry m a) (hs : 144 ≤ scr m a) {p : Address} (h : InScr a p) : ¬readable m a p := by
  intro hr
  have F8 := ent.2.2.2.1.2.1
  have hBS := ent.2.2.2.2.1
  rcases rw_inter ent hr (inScr_w hs h) with h1 | h1
  · unfold InScr Within at h; unfold Within at h1; omega
  · unfold InScr Within at h; unfold Within at h1; unfold Apart scratchSize at hBS; unfold scr at hs
    unfold branchSize at F8; omega

/-- The stores before label 30 of pass 0. -/
def W0 (e : Env) (m : Bytes) (a : Args) : List (Addr × Addr) :=
  enterWrites e.cpu ++ scrW e.base m a ++ [(sp1 e + 0x38, 0)]

theorem w0_in (adm : Adm b e m a) (hb : 208 ≤ b) (hF : a.scratch + 144 ≤ 2 ^ 64) :
    ∀ w ∈ W0 e m a, ∀ i < 8, Machine.stack b e (w.1 + ofN i) ∨ InScr a (w.1 + ofN i) := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  intro w hw i hi
  simp only [W0, List.mem_append, List.mem_singleton] at hw
  rcases hw with (hw | hw) | rfl
  · exact Or.inl (ssz_hash_tree_root.enter_stack (by omega) big w hw i hi)
  · exact Or.inr (scrW_in hF e.base w hw i hi)
  · exact Or.inl (fr_stack hb big (k := 56) (by omega) hi)

theorem m0_scr (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a)
    (i : Nat) (hi : i < (scrW e.base m a).length) (x : Nat) (hx : ((scrW e.base m a)[i]'hi).1 = ofN x)
    (hin : ∀ j < 8, InScr a (ofN x + ofN j))
    (apart : ∀ w ∈ (scrW e.base m a).drop (i + 1), ∀ j < 8, 8 ≤ (((scrW e.base m a)[i]'hi).1 + ofN j - w.1).toNat) :
    u64At (fun p => (writes e.cpu.mem (W0 e m a)).read8 p) x = ((scrW e.base m a)[i]'hi).2.toNat := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ (writes e.cpu.mem (W0 e m a)) (fun _ => rfl)]
  unfold W0
  rw [Ssz.RISCV64.Mem.writes_append, Ssz.RISCV64.Mem.writes_read64_outside _ _ _ (fun w hw j hj => ?_),
    Ssz.RISCV64.Mem.writes_append, ← hx, ssz_hash_tree_root.read64_entry _ _ i hi apart]
  simp only [List.mem_singleton] at hw
  subst hw
  refine ssz_hash_tree_root.sep8 (InScr a) (Machine.stack b e) hin
    (fun k hk => fr_stack hb big (k := 56) (by omega) hk)
    (fun p h1 h2 => (adm.stackApart p h2).2.2 (inScr_w hs h1)) j hj

macro "scrApB" : tactic => `(tactic| (simp only [Ssz.RISCV64.ssz_build_proof.scrW, List.drop_succ_cons, List.drop_zero, List.getElem_cons_zero, List.getElem_cons_succ, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, List.forall_mem_nil]; all_goals (try and_intros); all_goals (intro j hj; bv_omega)))

theorem words0 (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a) (hF : a.scratch + 144 ≤ 2 ^ 64) :
    CtxW e m a (fun p => (writes e.cpu.mem (W0 e m a)).read8 p) := by
  have hin : ∀ j, 8 ≤ j → j + 8 ≤ 144 → ∀ i < 8, InScr a (ofN (a.scratch + j) + ofN i) :=
    fun j h1 h2 i hi => inScr_of hF h1 h2 rfl hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [m0_scr adm hb hs 0 (by simp only [scrW, List.length_cons, List.length_nil]; omega) (a.scratch + 96)
      (by simp only [scrW, List.getElem_cons_zero, List.getElem_cons_succ]; addrEqH) (hin 96 (by omega) (by omega))
      (by scrApB)]
    rfl
  · rw [m0_scr adm hb hs 1 (by simp only [scrW, List.length_cons, List.length_nil]; omega) (a.scratch + 104)
      (by simp only [scrW, List.getElem_cons_zero, List.getElem_cons_succ]; addrEqH) (hin 104 (by omega) (by omega))
      (by scrApB)]
    rfl
  · rw [m0_scr adm hb hs 2 (by simp only [scrW, List.length_cons, List.length_nil]; omega) (a.scratch + 112)
      (by simp only [scrW, List.getElem_cons_zero, List.getElem_cons_succ]; addrEqH) (hin 112 (by omega) (by omega))
      (by scrApB)]
    rfl
  · rw [m0_scr adm hb hs 3 (by simp only [scrW, List.length_cons, List.length_nil]; omega) (a.scratch + 120)
      (by simp only [scrW, List.getElem_cons_zero, List.getElem_cons_succ]; addrEqH) (hin 120 (by omega) (by omega))
      (by scrApB)]
    rfl
  · rw [m0_scr adm hb hs 4 (by simp only [scrW, List.length_cons, List.length_nil]; omega) (a.scratch + 128)
      (by simp only [scrW, List.getElem_cons_zero, List.getElem_cons_succ]; addrEqH) (hin 128 (by omega) (by omega))
      (by scrApB)]
    show (ofN (a.scratch + 8)).toNat = _; exact toNat_of (by omega)
  · rw [m0_scr adm hb hs 8 (by simp only [scrW, List.length_cons, List.length_nil]; omega) (a.scratch + 136)
      (by simp only [scrW, List.getElem_cons_zero, List.getElem_cons_succ]; addrEqH) (hin 136 (by omega) (by omega))
      (by scrApB)]
    rfl
  · rw [m0_scr adm hb hs 5 (by simp only [scrW, List.length_cons, List.length_nil]; omega) (a.scratch + 8)
      (by simp only [scrW, List.getElem_cons_zero, List.getElem_cons_succ]; addrEqH) (hin 8 (by omega) (by omega))
      (by scrApB)]
    rfl
  · rw [m0_scr adm hb hs 6 (by simp only [scrW, List.length_cons, List.length_nil]; omega) (a.scratch + 16)
      (by simp only [scrW, List.getElem_cons_zero, List.getElem_cons_succ]; addrEqH) (hin 16 (by omega) (by omega))
      (by scrApB)]
    rfl
  · rw [m0_scr adm hb hs 7 (by simp only [scrW, List.length_cons, List.length_nil]; omega) (a.scratch + 24)
      (by simp only [scrW, List.getElem_cons_zero, List.getElem_cons_succ]; addrEqH) (hin 24 (by omega) (by omega))
      (by scrApB)]
    rfl

/-- The memory at label 30 of pass 0 meets `Inv`. -/
theorem inv0 (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hbig : ¬scr m a < nScr m a) :
    Inv b e m a (writes e.cpu.mem (W0 e m a)) := by
  have F := facts ent adm
  have hs := big_scr ent.1.1 hbig
  have sF := F.sF
  have hF : a.scratch + 144 ≤ 2 ^ 64 := by unfold scr at hs sF; omega
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  refine ⟨fun k hk => ?_, words0 adm hb (by omega) hF, fun p hp => ?_⟩
  · unfold W0
    rw [List.append_assoc, Ssz.RISCV64.Mem.writes_append]
    apply ssz_hash_tree_root.slots_of (b := b) (by omega) _ hk
    intro w hw k' hk' i hi
    rcases List.mem_append.mp hw with hw | hw
    · exact ssz_hash_tree_root.sep8 (Machine.stack b e) (InScr a)
        (fun i hi => slot_stack big (by omega) hk' hi)
        (scrW_in hF e.base w hw) (fun p h1 h2 => (adm.stackApart p h1).2.2 (inScr_w (by omega) h2)) i hi
    · simp only [List.mem_singleton] at hw
      subst hw
      exact slot_sep _ (by omega) hk' hi _ (by decide)
  · rw [writes_read8_keep, adm.memory]
    intro w hw i hi he
    rcases w0_in adm hb hF w hw i hi with h | h
    · rw [← he] at h
      rcases hp with hp | hp
      · exact (adm.stackApart p h).2.1 hp
      · exact (adm.stackApart p h).1 hp
    · rw [← he] at h
      rcases hp with hp | hp
      · exact inScr_notReadable ent (by omega) h hp
      · exact adm.dataApart p (inScr_w (by omega) h) hp

end

end Ssz.RISCV64.ssz_build_proof
