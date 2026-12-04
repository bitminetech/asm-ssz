import SszProofs.ARM64.ssz_encode_value.PubLeaf

/-!
Label 30 (a `PartRef` at `r`, its base `b`) with exact events, by kind (`part_x`):
a container goes on to label 40, a `ByteList` is copied and reaches label 90, a
`BitList` goes on to 280, any other kind to label 60. The events depend on `r`,
the `PartRef`'s offset and count, the node address and the `Ctx` address only.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At TypeNode kindContainer kindVector kindByteList kindBitList formPlace partOffset partCount)
open Ssz.Reference (nodeRec)
open Ssz.Proofs.Reference.CallSite.EncodeChild (PartAt encBody partBody)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def l30Tr (base sp : BitVec 64) (r : Nat) : List Event :=
  [aev base 3824 sp false (BitVec.ofNat 64 r + 0#64), pev base 3828 sp,
    aev base 3832 sp false (BitVec.ofNat 64 r + 8#64), pev base 3836 sp, pev base 3840 sp]

def partCTr (base sp : BitVec 64) (r : Nat) : List Event := l30Tr base sp r ++ [pev base 3844 sp, pev base 3848 sp]

def partBTr (base sp : BitVec 64) (a : Args) (r src : Nat) (O : BitVec 64) (n : Nat) (wr : BitVec 64) : List Event :=
  l30Tr base sp r ++ ([pev base 3852 sp, pev base 3856 sp] ++
    ([pev base 3860 sp, pev base 3864 sp] ++ copyTr base 3868 sp (Kc a) (Xc a) (BitVec.ofNat 64 src) O n wr ++
      [pev base 3908 sp]))

def partLTr (base sp : BitVec 64) (r : Nat) : List Event :=
  l30Tr base sp r ++ ([pev base 3852 sp, pev base 3856 sp] ++ [pev base 3912 sp, pev base 3916 sp])

def partETr (base sp : BitVec 64) (a : Args) (r : Nat) : List Event :=
  l30Tr base sp r ++ ([pev base 3852 sp, pev base 3856 sp] ++ ([pev base 3912 sp, pev base 3916 sp] ++
    [aev base 4040 sp false (BitVec.ofNat 64 a.node + 16#64), aev base 4044 sp false (Xc a + 0#64),
      pev base 4048 sp, pev base 4052 sp, pev base 4056 sp]))

section
variable {e : Env} {m : Bytes} {a : Args}

/-- Label 30 by kind, with exact events. -/
theorem part_x (he : entry m a) (A : Adm e m a)
    {r b : Nat} {u : State} {evs : List Event} (h : AtW e m a u evs) (pc : u.pc = e.base + BitVec.ofNat 64 3824)
    (x22 : u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 r) (x23 : u.readReg64 (.gpr 23#5) = BitVec.ofNat 64 b)
    (x24 : u.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nd m a).kind)
    (hrb : PartAt (slotRef m a) (nd m a) r b) (hm : u.mem = M1 e m a) :
    ((nd m a).kind = kindContainer → ∃ u', AtW e m a u' (evs ++ partCTr e.base (T0 e).sp r) ∧
      u'.pc = e.base + BitVec.ofNat 64 4060 ∧
      u'.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (b + partOffset m r) ∧ u'.mem = (T0 e).mem) ∧
    ((nd m a).kind = kindByteList → ∃ u', DoneW e m a u' (evs ++ partBTr e.base (T0 e).sp a r
      (b + partOffset m r) (Oc m a) (partCount m r) (wrc m a))) ∧
    ((nd m a).kind = kindBitList → ∃ u', AtW e m a u' (evs ++ partLTr e.base (T0 e).sp r) ∧
      u'.pc = e.base + BitVec.ofNat 64 3920 ∧
      u'.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (partCount m r) ∧
      u'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (b + partOffset m r) ∧ u'.mem = (T0 e).mem) ∧
    ((nd m a).kind ≠ kindContainer → (nd m a).kind ≠ kindByteList → (nd m a).kind ≠ kindBitList →
      ∃ u', AtW e m a u' (evs ++ partETr e.base (T0 e).sp a r) ∧
      u'.pc = e.base + BitVec.ofNat 64 4320 ∧
      u'.readReg64 (.gpr 25#5) = BitVec.ofNat 64 ((D m a).nodeAddr (nd m a).element) ∧
      u'.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (partCount m r) ∧
      u'.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (b + partOffset m r) ∧ u'.mem = (T0 e).mem) := by
  obtain ⟨rf, rr⟩ := partRef_rdv he hrb
  have p0 : BitVec.ofNat 64 r + 0#64 = BitVec.ofNat 64 r := BitVec.add_zero _
  have p8 : BitVec.ofNat 64 r + 8#64 = BitVec.ofNat 64 (r + 8) := ofNat_add _ _
  obtain ⟨okO, vO, fO⟩ := rd3 he A (x := r) (by omega) fun q hq => rr q (by unfold Ssz.Layout.Within at hq ⊢; omega)
  obtain ⟨okC, vC, fC⟩ := rd3 he A (x := r + 8) (by omega) fun q hq => rr q (by unfold Ssz.Layout.Within at hq ⊢; omega)
  rw [← p0] at okO vO fO; rw [← p8] at okC vC fC
  obtain ⟨u1, s1, c1, m1, x27, x26, r1, pc1⟩ := label30 (ret := ret e) h.ctx pc rfl rfl rfl x22 okO okC
  rw [vO, x23, ofNat_add] at x27
  rw [vC] at x26
  have n_lt_k := (nd_lt he).1
  have h1 := h.ext s1 c1 (fun j hj => r1 j (by rcases hj with rfl | rfl | rfl <;> decide)
    (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide))
  have k1 : u1.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nd m a).kind := by rw [r1 _ (by decide) (by decide) (by decide), x24]
  refine ⟨fun hc => ?_, fun h4 => ?_, fun h6 => ?_, fun hc h4 h6 => ?_⟩
  · rw [if_pos (by rw [x24, hc]; rfl)] at pc1
    obtain ⟨u2, s2, c2, pc2, mm2, x22', r2⟩ := at204 (ret := ret e) c1 pc1 rfl
    have h2 := h1.ext s2 c2 (fun j hj => r2 j (by rcases hj with rfl | rfl | rfl <;> decide))
    rw [List.append_assoc] at h2
    exact ⟨u2, h2, pc2, by rw [x22', x27]; rfl, by rw [mm2, m1, hm]⟩
  all_goals have hc' : (nd m a).kind ≠ kindContainer := by
              first | assumption | (intro hh; rw [hh] at h4; exact absurd h4 (by decide)) |
                (intro hh; rw [hh] at h6; exact absurd h6 (by decide))
  all_goals have n9 : u.readReg64 (.gpr 24#5) ≠ 9#64 := by rw [x24]; exact lt64 _ n_lt_k 9 hc' (by decide)
  all_goals rw [if_neg n9] at pc1
  all_goals obtain ⟨u2, s2, c2, t2⟩ := at212 (ret := ret e) c1 pc1
  · have pc2 : u2.pc = e.base + BitVec.ofNat 64 3860 := by
      have := t2.pc; rwa [if_pos (by rw [k1, h4]; rfl)] at this
    obtain ⟨sf, sr⟩ := span_rdv (Ssz.Proofs.Reference.CallSite.EncodeChild.part_byteList (allValid he) (slotValid he)
      hrb h4)
    have hk : partCount m r ≤ encodedLength m a := by rw [len_eq he, wb_bytes hrb h4, Ssz.Layout.bytesAt_size]
    have so := srcOk he A (x := b + partOffset m r) (k := partCount m r) sf sr hk
    have cnt_lt : partCount m r < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
    have m2 : u2.mem = M1 e m a := by rw [t2.mem, m1, hm]
    have x27' : u2.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (b + partOffset m r) := by rw [t2.regs, x27]; rfl
    have x26' : u2.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (partCount m r) := by rw [t2.regs, x26]; rfl
    have nt : (BitVec.ofNat 64 (partCount m r)).toNat = partCount m r := toNat_ofNat_lt cnt_lt
    obtain ⟨u3, s3, c3, pc3, _, _⟩ := bytelist_out (ret := ret e) (O := Oc m a) (wr := wrc m a) c2 pc2 rfl rfl rfl rfl rfl rfl
      (by rw [t2.regs, r1 _ (by decide) (by decide) (by decide), h.x21])
      (by rw [t2.regs, r1 _ (by decide) (by decide) (by decide), h.x19])
      (by rw [m2]; exact out_T0 he A) (by rw [m2]; exact wr_T0 he A) ((curS he A).cur c2)
      (by rw [x27', x26', nt]; exact so)
    rw [x27', x26', nt] at s3
    exact ⟨u3, h.seg.trans (s1.trans (s2.trans s3)), c3, pc3⟩
  · have pc2 : u2.pc = e.base + BitVec.ofNat 64 3912 := by
      have := t2.pc; rwa [if_neg (by rw [k1, h6]; decide)] at this
    obtain ⟨u3, s3, c3, t3⟩ := at272 (ret := ret e) c2 pc2
    have k2 : u2.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nd m a).kind := by rw [t2.regs, k1]
    have pc3 : u3.pc = e.base + BitVec.ofNat 64 3920 := by
      have := t3.pc; rwa [if_pos (by rw [k2, h6]; rfl)] at this
    have h3 := h1.ext (s2.trans s3) c3 (fun j _ => by rw [t3.regs, t2.regs])
    rw [List.append_assoc] at h3
    exact ⟨u3, h3, pc3, by rw [t3.regs, t2.regs, x26]; rfl, by rw [t3.regs, t2.regs, x27]; rfl,
      by rw [t3.mem, t2.mem, m1, hm]⟩
  · have pc2 : u2.pc = e.base + BitVec.ofNat 64 3912 := by
      have := t2.pc; rwa [if_neg (by rw [k1]; exact lt64 _ n_lt_k 4 h4 (by decide))] at this
    obtain ⟨u3, s3, c3, t3⟩ := at272 (ret := ret e) c2 pc2
    have k2 : u2.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nd m a).kind := by rw [t2.regs, k1]
    have x27' : u3.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (b + partOffset m r) := by rw [t3.regs, t2.regs, x27]; rfl
    have x26' : u3.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (partCount m r) := by rw [t3.regs, t2.regs, x26]; rfl
    have pc3 : u3.pc = e.base + BitVec.ofNat 64 4040 := by
      have := t3.pc; rwa [if_neg (by rw [k2]; exact lt64 _ n_lt_k 6 h6 (by decide))] at this
    obtain ⟨okE, vE, fE⟩ := nfld he A 16 (by omega)
    obtain ⟨okD, vD, fD⟩ := nodes_T0 he A
    have r3 : ∀ j : BitVec 5, j ≠ 11#5 → j ≠ 26#5 → j ≠ 27#5 → u3.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
      fun j a1 a2 a3 => by rw [t3.regs, t2.regs, r1 j a1 a2 a3]
    obtain ⟨u4, s4, c4, pc4, mm4, x25, r4⟩ := label33 (ret := ret e) c3 pc3 rfl rfl rfl rfl
      (by rw [r3 _ (by decide) (by decide) (by decide), h.x20])
      (by rw [r3 _ (by decide) (by decide) (by decide), h.x19]) okE okD
    have h4' := h1.ext (s2.trans (s3.trans s4)) c4 (fun j hj => by
      rw [r4 j (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide)
        (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide), t3.regs, t2.regs])
    rw [List.append_assoc] at h4'
    have el : u64At m (a.node + 16) = (nd m a).element := by
      rw [show nd m a = Ssz.Layout.nodeAt m a.node from (node_of he).2.2]; rfl
    rw [vD, vE, el, naddr] at x25
    exact ⟨u4, h4', pc4, x25, by rw [r4 _ (by decide) (by decide) (by decide) (by decide), x26'],
      by rw [r4 _ (by decide) (by decide) (by decide) (by decide), x27'], by rw [mm4, t3.mem, t2.mem, m1, hm]⟩

end

end Ssz.ARM64.ssz_encode_value
