import SszProofs.ARM64.ssz_build_proof.CallV
import SszProofs.ARM64.ssz_build_proof.Work
import SszProofs.ARM64.ssz_verify_merkle_proof.Bits

/-!
`ssz_build_proof`: the in-level state of a pass (`Cr`) and the label 31 state (`At31`).

`Cr P lv w i s used acc`: pass `P`; the loop registers (X19 ctx, X20 level `lv`, X21..X26 as
at label 30, X27 `used`, X28 work `w`); the memory agrees with label 30 of pass 0 on
`SetKeep`; the pass word; in pass 1 the branch header and the size check; the level state
of node `i` in slot `s` (`LevelState`); `used ≤ D`; in pass 1 the nodes `acc` written so far,
node `k` at `branch + 24 + 32 × (D − 1 − k)` (`brNode`).

`Cr.of_same`: `Cr` holds again at a state with the same loop registers whose memory agrees
on the bytes `Cr` reads (`Prot`).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The branch node address of turn `k` (0 based, in the order written). -/
abbrev brNode (m : Bytes) (a : Args) (k : Nat) : Nat := a.branch + 24 + 32 * (dN m a - 1 - k)

/-- In pass 1: the nodes written so far. -/
def Written (m : Bytes) (a : Args) (M : Bytes) (acc : List ByteArray) : Prop :=
  ∀ k (hk : k < acc.length), rootAt M (brNode m a k) = acc[k]

/-- The in-level state of pass `P` (any pc). -/
structure Cr (e : Env) (m : Bytes) (a : Args) (P lv w i : Nat) (s : SlotRef) (used : Nat)
    (acc : List ByteArray) (t : State) : Prop where
  ctx : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t
  x19 : t.readReg64 (.gpr 19#5) = cA e.state
  x20 : t.readReg64 (.gpr 20#5) = BitVec.ofNat 64 lv
  x21 : t.readReg64 (.gpr 21#5) = rV e.state
  x22 : t.readReg64 (.gpr 22#5) = rB e.state
  x23 : t.readReg64 (.gpr 23#5) = rS e.state
  x24 : t.readReg64 (.gpr 24#5) = gW e.state
  x25 : t.readReg64 (.gpr 25#5) = nodeA e.state
  x26 : t.readReg64 (.gpr 26#5) = dW e.state
  x27 : t.readReg64 (.gpr 27#5) = BitVec.ofNat 64 used
  x28 : t.readReg64 (.gpr 28#5) = BitVec.ofNat 64 w
  keep : AgreeOn (SetKeep m a (e.base.toNat + 9648)) (mC e) (fun p => t.mem.read8 p)
  pass : t.mem.read64 (S0 e.state + BitVec.ofNat 64 152) = BitVec.ofNat 64 P
  p01 : P = 0 ∨ P = 1
  head : P = 1 → Head m a (fun p => t.mem.read8 p)
  st : LevelState m (fun p => t.mem.read8 p) a lv w i s
  usedLe : used ≤ dN m a
  len : P = 1 → acc.length = used
  nodes : P = 1 → Written m a (fun p => t.mem.read8 p) acc

/-- The state at label 31 (3636). -/
structure At31 (e : Env) (m : Bytes) (a : Args) (P lv w i : Nat) (s : SlotRef) (used : Nat)
    (acc : List ByteArray) (t : State) : Prop where
  cr : Cr e m a P lv w i s used acc t
  pc : t.pc = e.base + BitVec.ofNat 64 3636

/-- The bytes `Cr` reads off the level and the work: `SetKeep`, the pass word, the branch
header and, in pass 1, the `n` nodes written. -/
def Prot0 (e : Env) (m : Bytes) (a : Args) (P n : Nat) (p : BitVec 64) : Prop :=
  SetKeep m a (e.base.toNat + 9648) p ∨ Within (S0 e.state + BitVec.ofNat 64 152) 8 p ∨
    Ssz.Layout.Within (a.branch + 8) 16 p ∨
    (P = 1 ∧ Ssz.Layout.Within (a.branch + 24 + 32 * (dN m a - n)) (32 * n) p)

/-- The bytes `Cr` reads: `Prot0`, the level and the work size word. -/
def Prot (e : Env) (m : Bytes) (a : Args) (P lv w n : Nat) (p : BitVec 64) : Prop :=
  Prot0 e m a P n p ∨ Ssz.Layout.Within lv 80 p ∨ Ssz.Layout.Within w 8 p

/-- The loop registers X19 to X28 agree. -/
def LoopRegs (t' t : State) : Prop :=
  ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 28 → t'.readReg64 (.gpr j) = t.readReg64 (.gpr j)

/-- A `Level` that holds keeps holding where its 80 bytes agree. -/
theorem holds_same {M M' : Bytes} {lv : Nat} {L : Level} (h : HoldsLevel M lv L) (hs : SameBytes M M' lv 80) :
    HoldsLevel M' lv L := by
  have q (k : Nat) (hk : k + 8 ≤ 80) : u64At M' (lv + k) = u64At M (lv + k) :=
    u64At_same (fun i hi => by rw [Nat.add_assoc]; exact hs (k + i) (by omega))
  have q0 : u64At M' lv = u64At M lv := by simpa using q 0 (by omega)
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨⟨h0.1, by rw [q0]; exact h0.2⟩, ⟨h1.1, by rw [q 8 (by omega)]; exact h1.2⟩,
    ⟨h2.1, by rw [q 16 (by omega)]; exact h2.2⟩, ⟨h3.1, by rw [q 24 (by omega)]; exact h3.2⟩,
    ⟨h4.1, by rw [q 32 (by omega)]; exact h4.2⟩, ⟨h5.1, by rw [q 40 (by omega)]; exact h5.2⟩,
    ⟨h6.1, by rw [q 48 (by omega)]; exact h6.2⟩, ⟨h7.1, by rw [q 56 (by omega)]; exact h7.2⟩,
    ⟨h8.1, by rw [q 64 (by omega)]; exact h8.2⟩, ⟨h9.1, by rw [q 72 (by omega)]; exact h9.2⟩⟩

/-- `LevelState` keeps holding where the `Level` and the work size word agree. -/
theorem state_same {m M M' : Bytes} {a : Args} {lv w i : Nat} {s : SlotRef} (st : LevelState m M a lv w i s)
    (h1 : SameBytes M M' lv 80) (h2 : SameBytes M M' w 8) : LevelState m M' a lv w i s := by
  have ws : workSize M' w = workSize M w := u64At_same h2
  exact ⟨st.lvLo, st.wEq, st.w8, by rw [ws]; exact st.wEnd, by rw [ws]; exact st.need,
    by rw [levelAt_same h1]; exact st.level, st.sub, st.lev⟩

theorem st_fit {m M : Bytes} {a : Args} {lv w i : Nat} {s : SlotRef} (st : LevelState m M a lv w i s) :
    a.scratch + 160 ≤ lv ∧ w = lv + 96 ∧ w + workSize M w = a.scratch + scratchSize m a.scratch := by
  have := st.lvLo; have := st.wEq; have := st.wEnd
  unfold scrLevel levelSize at *; omega

/-- The work of a node holds at least its size word and a frontier. -/
theorem work_need_ge {m : Bytes} {d i : Nat} (hv : DescriptorValid m d) (hi : i < (descriptorAt m d).nodesCount) :
    72 ≤ Ssz.Contract.L0.workNeed (descriptorAt m d) i := by
  obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hv
  obtain ⟨_, x, _, hx, _⟩ := hN i hi
  have hw := Ssz.Proofs.Reference.SubtreeContract.info_work_ge _ _ i x hx
  unfold Ssz.Contract.L0.workNeed
  rw [hx]
  unfold Ssz.Reference.subtreeOwnBytes at hw
  simp only [Option.map_some, Option.getD_some]
  omega

theorem work_ge {m M : Bytes} {a : Args} {lv w i : Nat} {s : SlotRef}
    (he : entry m a) (st : LevelState m M a lv w i s) : 72 ≤ workSize M w := by
  have hv : DescriptorValid m a.type := he.1.1
  have h1 := work_need_ge hv st.level.1.1
  have h2 := st.need
  omega

/-- The level fields the loop reads are those of `valueLevel` of the node. -/
theorem lv_fields {m M : Bytes} {a : Args} {lv w i : Nat} {s : SlotRef} (st : LevelState m M a lv w i s) :
    u64At M lv = (Ssz.Reference.valueLevel (descriptorAt m a.type) m i s).mode ∧
      u64At M (lv + 8) = (Ssz.Reference.valueLevel (descriptorAt m a.type) m i s).count ∧
      u64At M (lv + 40) = (Ssz.Reference.valueLevel (descriptorAt m a.type) m i s).depth ∧
      u64At M (lv + 48) = (Ssz.Reference.valueLevel (descriptorAt m a.type) m i s).mixin ∧
      u64At M (lv + 56) = (Ssz.Reference.valueLevel (descriptorAt m a.type) m i s).length := by
  obtain ⟨h0, h1, _, _, h4, h5, h6⟩ := Ssz.Proofs.Reference.SubtreeContract.walkOf_same _ _ _ st.level.2
  exact ⟨h0, h1, h4, h5, h6⟩

section
variable {e : Env} {m : Bytes} {a : Args}

theorem dN_lt (h0 : index m a ≠ 0) : dN m a < 64 :=
  (Ssz.Proofs.Reference.MerkleWalkBounds.gindex_bits_lt _ h0 (index_lt m a)).1

theorem dW_val (he : entry m a) (A : Adm e m a) (h0 : index m a ≠ 0) : dW e.state = BitVec.ofNat 64 (dN m a) := by
  have g := gW_val he A
  have hne : gW e.state ≠ 0#64 := fun h => h0 ((gW_zero he A).mp h)
  have d := Ssz.ARM64.ssz_verify_merkle_proof.depth_eq (gW e.state) hne
  rw [g, toNat_ofNat_lt (index_lt m a)] at d
  rw [dW, show ((0x003f#16 : BitVec 16).zeroExtend 64) = BitVec.ofNat 64 63 from rfl, ← d, g]

/-- A frame byte at `SP + c` (`c + 8 ≤ 208`) is not in `Prot0`, but for the pass word. -/
theorem prot_frame (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {P n : Nat} {M : Bytes} (hn : P = 1 → Head m a M) (hnD : n ≤ dN m a) {c : Nat} (hc : c + 8 ≤ 208)
    (hc2 : c + 8 ≤ 152 ∨ 160 ≤ c) {p : BitVec 64}
    (hp : Within (S0 e.state + BitVec.ofNat 64 c) 8 p) : ¬Prot0 e m a P n p := by
  have ns := frame_within A hc hp
  have bf := br_fit he
  rintro (h | h | h | ⟨hP, h⟩)
  · exact setKeep_ns he A big h ns
  · have q1 := (within_S0 A hc p).mp hp
    have q2 := (within_S0 A (c := 152) (n := 8) (by omega) p).mp h
    omega
  · exact notStack A (Or.inr (Or.inl (by unfold Ssz.Layout.Within at h ⊢; omega))) ns
  · obtain ⟨_, _, hb⟩ := hn hP
    apply notStack A (Or.inr (Or.inl _)) ns
    unfold Ssz.Layout.Within at h ⊢
    have : 32 * (dN m a - n) + 32 * n = 32 * dN m a := by rw [← Nat.mul_add]; congr 1; omega
    omega

/-- The nodes written are kept where the bytes agree on `Prot0`. -/
theorem written_of (he : entry m a) {P used : Nat} {acc : List ByteArray} {M M' : Bytes} (hP : P = 1)
    (hb : 24 + 32 * dN m a ≤ branchSize m a.branch) (hl : acc.length = used) (ud : used ≤ dN m a)
    (hw : Written m a M acc) (hs : ∀ p, Prot0 e m a P used p → M' p = M p) : Written m a M' acc := by
  have bf := br_fit he
  intro k hk
  have hn : brNode m a k = a.branch + 24 + 32 * (dN m a - 1 - k) := rfl
  have e1 : 32 * (dN m a - used) + 32 * used = 32 * dN m a := by rw [← Nat.mul_add]; congr 1; omega
  have e2 : 32 * (dN m a - 1 - k) + 32 ≤ 32 * dN m a := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
  have e3 : 32 * (dN m a - used) ≤ 32 * (dN m a - 1 - k) := Nat.mul_le_mul_left _ (by omega)
  rw [← hw k hk]
  apply rootAt_same
  apply sameBytes_of_agree _ (by omega)
  intro p hp
  apply hs p (Or.inr (Or.inr (Or.inr ⟨hP, ?_⟩)))
  unfold Ssz.Layout.Within at hp ⊢
  omega

/-- The nodes written and one more node `x` at turn `used`. -/
theorem written_snoc (he : entry m a) {P used : Nat} {acc : List ByteArray} {M M' : Bytes} (hP : P = 1)
    (hb : 24 + 32 * dN m a ≤ branchSize m a.branch) (hl : acc.length = used) (ud : used ≤ dN m a)
    (hw : Written m a M acc) (hs : ∀ p, Prot0 e m a P used p → M' p = M p) (x : ByteArray)
    (hx : rootAt M' (brNode m a used) = x) : Written m a M' (acc ++ [x]) := by
  intro k hk
  simp only [List.length_append, List.length_cons, List.length_nil] at hk
  by_cases q : k < acc.length
  · rw [List.getElem_append_left q]; exact written_of he hP hb hl ud hw hs k q
  · have hk' : k = acc.length := by omega
    rw [List.getElem_append_right (by omega)]
    simp only [hk', Nat.sub_self, List.getElem_cons_zero]
    rw [hl]; exact hx

/-- `Cr` at a new state `u` from `Cr` at `t`: X19, X21 to X26 as at `t`, the memory agreeing
on `Prot0`, a level state, `used'` and `acc'`. -/
theorem Cr.build (he : entry m a) {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray}
    {t u : State} (c : Cr e m a P lv w i s used acc t) (cu : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) u)
    (rg : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 26 → j ≠ 20#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j))
    {lv' w' i' : Nat} {s' : SlotRef} {used' : Nat} {acc' : List ByteArray}
    (x20 : u.readReg64 (.gpr 20#5) = BitVec.ofNat 64 lv') (x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 used')
    (x28 : u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 w')
    (hs : ∀ p, Prot0 e m a P used p → u.mem.read8 p = t.mem.read8 p)
    (st : LevelState m (fun p => u.mem.read8 p) a lv' w' i' s') (ul : used' ≤ dN m a)
    (len : P = 1 → acc'.length = used') (nodes : P = 1 → Written m a (fun p => u.mem.read8 p) acc') :
    Cr e m a P lv' w' i' s' used' acc' u := by
  have bf := br_fit he
  refine ⟨cu, by rw [rg 19#5 (by decide) (by decide) (by decide), c.x19], x20,
    by rw [rg 21#5 (by decide) (by decide) (by decide), c.x21], by rw [rg 22#5 (by decide) (by decide) (by decide), c.x22],
    by rw [rg 23#5 (by decide) (by decide) (by decide), c.x23], by rw [rg 24#5 (by decide) (by decide) (by decide), c.x24],
    by rw [rg 25#5 (by decide) (by decide) (by decide), c.x25], by rw [rg 26#5 (by decide) (by decide) (by decide), c.x26],
    x27, x28, fun p hp => by rw [← c.keep p hp]; exact hs p (Or.inl hp), ?_, c.p01, ?_, st, ul, len, nodes⟩
  · rw [← c.pass]
    exact read64_congr fun k hk => hs _ (Or.inr (Or.inl (within_offset _ k 8 hk (by omega))))
  · intro hP
    obtain ⟨h8, h16, hb⟩ := c.head hP
    have sb : SameBytes (fun p => t.mem.read8 p) (fun p => u.mem.read8 p) (a.branch + 8) 16 :=
      sameBytes_of_agree (fun p hp => hs p (Or.inr (Or.inr (Or.inl hp)))) (by omega)
    have q := u64_in sb 8 (by omega)
    rw [show a.branch + 8 + 8 = a.branch + 16 by omega] at q
    exact ⟨⟨h8.1, by rw [u64At_same (sb_sub sb (Nat.le_refl _) (by omega))]; exact h8.2⟩,
      ⟨h16.1, by rw [q]; exact h16.2⟩, hb⟩

/-- `Cr` holds again where the loop registers are the same and the memory agrees on `Prot`. -/
theorem Cr.of_same (he : entry m a) (_A : Adm e m a) {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc : List ByteArray} {t t' : State} (c : Cr e m a P lv w i s used acc t)
    (ct : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t') (rg : LoopRegs t' t)
    (hs : ∀ p, Prot e m a P lv w used p → t'.mem.read8 p = t.mem.read8 p) :
    Cr e m a P lv w i s used acc t' := by
  have hf := (scr_fit he).1
  obtain ⟨l1, l2, l3⟩ := st_fit c.st
  have wg := work_ge he c.st
  exact Cr.build he c ct (fun j h1 h2 _ => rg j h1 (by omega))
    (by rw [rg 20#5 (by decide) (by decide), c.x20]) (by rw [rg 27#5 (by decide) (by decide), c.x27])
    (by rw [rg 28#5 (by decide) (by decide), c.x28]) (fun p hp => hs p (Or.inl hp))
    (state_same c.st (sameBytes_of_agree (fun p hp => hs p (Or.inr (Or.inl hp))) (by omega))
      (sameBytes_of_agree (fun p hp => hs p (Or.inr (Or.inr hp))) (by omega)))
    c.usedLe c.len
    (fun hP => written_of he hP (c.head hP).2.2 (c.len hP) c.usedLe (c.nodes hP) (fun p hp => hs p (Or.inl hp)))

end

end Ssz.ARM64.ssz_build_proof
