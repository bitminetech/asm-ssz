import SszProofs.RISCV64.ssz_build_proof.Call1
import SszProofs.Reference.CallSiteBuildProof4

/-! `ssz_build_proof`: the state inside a level of a pass (`Cr`): the registers that stay,
`Inv`, the pass word, the branch header (pass 1), the level state of the level at `lv` with
its work at `w`, the `used` index bits taken, and in pass 1 the nodes written so far. Frame
stores below the slots (not the pass word) keep it (`Cr.frame`). -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)

open Ssz.Reference (valueLevel)

local notation "ofN" => BitVec.ofNat 64

/-- The branch node of turn `k` (0 based, in the order written). -/
abbrev nodeAt (m : Bytes) (a : Args) (k : Nat) : Nat := a.branch + 24 + 32 * (dD m a - 1 - k)

/-- In pass 1 the nodes written so far. -/
def Written (m : Bytes) (a : Args) (M : Memory) (acc : List ByteArray) : Prop :=
  ∀ k (hk : k < acc.length), rootAt (fun p => M.read8 p) (nodeAt m a k) = acc[k]

/-- The state inside a level of pass `P`. Inside a turn of pass 1 `used` (s9) may be one ahead of
the nodes written; at the labels the two are equal. -/
structure Cr (b : Nat) (e : Env) (m : Bytes) (a : Args) (P lv w i : Nat) (s : SlotRef) (used : Nat)
    (acc : List ByteArray) (u : CPU) : Prop where
  r2 : u.reg 2 = sp1 e
  r9 : u.reg 9 = ofN (a.scratch + 96)
  r18 : u.reg 18 = ofN lv
  r19 : u.reg 19 = ofN a.value
  r20 : u.reg 20 = ofN a.branch
  r21 : u.reg 21 = ofN a.scratch
  r22 : u.reg 22 = ofN (index m a)
  r23 : u.reg 23 = ofN (nd m a)
  r24 : u.reg 24 = ofN (dD m a)
  r25 : u.reg 25 = ofN used
  r26 : u.reg 26 = ofN w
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
  st : LevelState m (fun p => u.mem.read8 p) a lv w i s
  usedLe : used ≤ dD m a
  len : P = 1 → acc.length ≤ used ∧ used ≤ acc.length + 1
  nodes : P = 1 → Written m a u.mem acc

/-- The registers of `Cr`. -/
def viewK (m : Bytes) (a : Args) (e : Env) (lv w used : Nat) : Regs :=
  regsOf [(0, 0), (2, sp1 e), (9, ofN (a.scratch + 96)), (18, ofN lv), (19, ofN a.value), (20, ofN a.branch),
    (21, ofN a.scratch), (22, ofN (index m a)), (23, ofN (nd m a)), (24, ofN (dD m a)), (25, ofN used),
    (26, ofN w)]

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {u : CPU}

/-- A `Cr` state is the start of a run from itself. -/
theorem Cr.start (h : Cr b e m a P lv w i s used acc u) {N : Nat} (pc : u.pc = e.base + ofN N) :
    St Tr e.base u N [] (viewK m a e lv w used) u := by
  refine ⟨pc, rfl, Ssz.RISCV64.Bytes.Auth.refl _, fun _ _ => rfl, ?_⟩
  intro x v hx
  have := regsOf_weaken (R := fun x => some (u.reg x)) (l := [(0, 0), (2, sp1 e), (9, ofN (a.scratch + 96)),
      (18, ofN lv), (19, ofN a.value), (20, ofN a.branch), (21, ofN a.scratch), (22, ofN (index m a)),
      (23, ofN (nd m a)), (24, ofN (dD m a)), (25, ofN used), (26, ofN w)]) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨⟨by decide, by simp [CPU.reg]⟩, ⟨by decide, by rw [← h.r2]; rfl⟩, ⟨by decide, by rw [← h.r9]; rfl⟩,
      ⟨by decide, by rw [← h.r18]; rfl⟩, ⟨by decide, by rw [← h.r19]; rfl⟩, ⟨by decide, by rw [← h.r20]; rfl⟩,
      ⟨by decide, by rw [← h.r21]; rfl⟩, ⟨by decide, by rw [← h.r22]; rfl⟩, ⟨by decide, by rw [← h.r23]; rfl⟩,
      ⟨by decide, by rw [← h.r24]; rfl⟩, ⟨by decide, by rw [← h.r25]; rfl⟩, ⟨by decide, by rw [← h.r26]; rfl⟩⟩) x v hx
  simpa using this

/-- Bytes in a writable range of 2^64 addresses. -/
theorem wr_range (ent : entry m a) {x n : Nat} (hx : (a.scratch ≤ x ∧ x + n ≤ a.scratch + scratchSize m a.scratch) ∨
    (a.branch ≤ x ∧ x + n ≤ a.branch + branchSize m a.branch)) : ∀ j < n, writable m a (ofN (x + j)) := by
  obtain ⟨-, -, ⟨-, s8, sF⟩, ⟨-, b24, bF⟩, -⟩ := ent
  unfold Fits at sF bF
  intro j hj
  rcases hx with hx | hx
  · right; unfold scratchBytes Within; rw [toNat_of (by omega)]; omega
  · left; unfold Within; rw [toNat_of (by omega)]; omega

/-- Memories that agree on the writable bytes agree on a writable range. -/
theorem same_wr (ent : entry m a) {M M' : Memory} (hs : ∀ p, writable m a p → M'.read8 p = M.read8 p)
    {x n : Nat} (hx : (a.scratch ≤ x ∧ x + n ≤ a.scratch + scratchSize m a.scratch) ∨
      (a.branch ≤ x ∧ x + n ≤ a.branch + branchSize m a.branch)) :
    SameBytes (fun p => M.read8 p) (fun p => M'.read8 p) x n :=
  fun j hj => hs _ (wr_range ent hx j hj)

theorem st_fits (ent : entry m a) {M : Bytes} (st : LevelState m M a lv w i s) :
    a.scratch + 160 ≤ lv ∧ w = lv + 96 ∧ w + 72 ≤ a.scratch + scratchSize m a.scratch := by
  have hv : DescriptorValid m a.type := ent.1.1
  have hw := st.wEnd
  have hn := st.need
  have hl := st.lvLo
  have he := st.wEq
  obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hv
  obtain ⟨_, x, _, hx, _⟩ := hN i st.level.1.1
  have hw' := Ssz.Proofs.Reference.SubtreeContract.info_work_ge _ _ i x hx
  unfold Ssz.Contract.L0.workNeed at hn
  rw [hx] at hn
  unfold Ssz.Reference.subtreeOwnBytes at hw'
  simp only [Option.map_some, Option.getD_some] at hn
  unfold scrLevel at hl
  unfold levelSize at he
  omega

/-- The level state is kept where the writable bytes agree. -/
theorem st_same (ent : entry m a) {M M' : Memory} (st : LevelState m (fun p => M.read8 p) a lv w i s)
    (hs : ∀ p, writable m a p → M'.read8 p = M.read8 p) : LevelState m (fun p => M'.read8 p) a lv w i s := by
  obtain ⟨h1, h2, h3⟩ := st_fits ent st
  have s1 := same_wr ent hs (x := lv) (n := 80) (Or.inl ⟨by omega, by omega⟩)
  have s2 := same_wr ent hs (x := w) (n := 8) (Or.inl ⟨by omega, by omega⟩)
  have ws : workSize (fun p => M'.read8 p) w = workSize (fun p => M.read8 p) w :=
    Ssz.Proofs.Reference.Frame.u64At_same s2
  exact ⟨st.lvLo, st.wEq, st.w8, by rw [ws]; exact st.wEnd, by rw [ws]; exact st.need,
    by rw [Ssz.Proofs.Reference.Frame.levelAt_same s1]; exact st.level, st.sub, st.lev⟩

/-- The nodes are kept where the writable bytes agree. -/
theorem Written.same (ent : entry m a) {M M' : Memory} (hb : 24 + 32 * dD m a ≤ branchSize m a.branch)
    (h : Written m a M acc) (hl : acc.length ≤ dD m a) (hs : ∀ p, writable m a p → M'.read8 p = M.read8 p) :
    Written m a M' acc := by
  intro k hk
  rw [← h k hk]
  apply Ssz.Proofs.Reference.Frame.rootAt_same
  have hk' : k < dD m a := by omega
  exact same_wr ent hs (Or.inr ⟨by unfold nodeAt; omega, by unfold nodeAt; omega⟩)

/-- The header words are kept where the writable bytes agree. -/
theorem head_same (ent : entry m a) {M M' : Memory} (hs : ∀ p, writable m a p → M'.read8 p = M.read8 p) {k : Nat}
    (hk : k + 8 ≤ 24) : u64At (fun p => M'.read8 p) (a.branch + k) = u64At (fun p => M.read8 p) (a.branch + k) := by
  have b24 := ent.2.2.2.1.2.1
  exact Ssz.Proofs.Reference.Frame.u64At_same (same_wr ent hs (Or.inr ⟨by omega, by omega⟩))

/-- A frame store below the slots is not at a writable byte. -/
theorem frame_notW (adm : Adm b e m a) (hb : 208 ≤ b) {k : Nat} (hk : k + 8 ≤ 112) {p : Address}
    (hp : writable m a p) : ∀ i < 8, p ≠ sp1 e + ofN k + ofN i := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  intro i hi he
  exact (adm.stackApart _ (fr_stack hb big hk hi)).2.2 (he ▸ hp)

/-- Frame stores below the slots, none at the pass word, keep `Cr` (with `s9` now `used'`). -/
theorem Cr.frame (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a)
    (h : Cr b e m a P lv w i s used acc u) {N : Nat} {W : List (Addr × Addr)} {R : Regs} {t : CPU} {used' : Nat}
    (st : St Tr e.base u N W R t) (hR : ∀ x v, viewK m a e lv w used' x = some v → R x = some v)
    (hW : ∀ w ∈ W, ∃ k, k + 8 ≤ 112 ∧ k % 8 = 0 ∧ k ≠ 56 ∧ w.1 = sp1 e + ofN k)
    (hu : used' ≤ dD m a) (hl : P = 1 → acc.length ≤ used' ∧ used' ≤ acc.length + 1) :
    Cr b e m a P lv w i s used' acc t := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have spA := adm.spAligned
  have hm : t.mem = writes u.mem W := st.mem
  have hsw : ∀ p, writable m a p → t.mem.read8 p = u.mem.read8 p := by
    intro p hp
    rw [hm]
    apply writes_read8_keep
    intro w hw
    obtain ⟨k, hk, -, -, he⟩ := hW w hw
    rw [he]; exact frame_notW adm hb hk hp
  have K : ∀ x v, viewK m a e lv w used' x = some v → t.reg x = v := fun x v hx => st.known x v (hR x v hx)
  refine ⟨K 2 _ rfl, K 9 _ rfl, K 18 _ rfl, K 19 _ rfl, K 20 _ rfl, K 21 _ rfl, K 22 _ rfl, K 23 _ rfl,
    K 24 _ rfl, K 25 _ rfl, K 26 _ rfl, (st.frame 8 rfl).trans h.r8, (st.frame 27 rfl).trans h.r27,
    ?_, ?_, h.p01, ?_, LocalCallL.Auth.trans h.auth st.auth, ?_, ?_, st_same ent h.st hsw, hu, hl, ?_⟩
  · rw [hm]; exact h.inv.frame ent adm hb hs fun w hw => by
      obtain ⟨k, hk, -, -, he⟩ := hW w hw; exact ⟨k, hk, he⟩
  · rw [hm, Ssz.RISCV64.Mem.writes_read64_outside _ _ _ ?_]
    · exact h.pass
    intro w hw j hj
    obtain ⟨k, hk, k8, k56, he⟩ := hW w hw
    rw [he]
    unfold sp1
    generalize e.cpu.reg 2 = S at big spA
    have : k + 8 ≤ 56 ∨ 64 ≤ k := by omega
    rcases this with h1 | h1 <;> bv_omega
  · intro hP
    obtain ⟨h1, h2, h3⟩ := h.head hP
    exact ⟨(head_same ent hsw (k := 8) (by omega)).trans h1, (head_same ent hsw (k := 16) (by omega)).trans h2, h3⟩
  · have chg : Chg b e (writable m a) m t.mem := by
      rw [hm]
      exact Chg.writesW h.chg fun w hw j hj => by
        obtain ⟨k, hk, -, -, he⟩ := hW w hw
        rw [he]; exact Or.inl (fr_stack hb big hk hj)
    exact placed_of_chg adm (LocalCallL.Auth.trans h.auth st.auth) chg
  · rw [hm]
    exact Chg.writesW h.chg fun w hw j hj => by
      obtain ⟨k, hk, -, -, he⟩ := hW w hw
      rw [he]; exact Or.inl (fr_stack hb big hk hj)
  · intro hP
    obtain ⟨-, -, h3⟩ := h.head hP
    exact (h.nodes hP).same ent h3 (by have := (h.len hP).1; have := h.usedLe; omega) hsw

end

end Ssz.RISCV64.ssz_build_proof
