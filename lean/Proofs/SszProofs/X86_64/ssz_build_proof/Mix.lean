import SszProofs.X86_64.ssz_build_proof.CallSRun
import SszProofs.Reference.LevelWalk

/-! The mixin turn of `ssz_build_proof` (offsets 299 to 497): `mix_head` (`t − 1`, bit
`t − 1` of the index, `used + 1`, the node address), `mix_test` (the bit), `mix_left` (a left
turn: in pass 1 the node is the length word `lengthWord length`, then label 35). The state
inside the turn is `Mx`. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved rip_add plain_of mixMem)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)
open EthLib.Serialization.Ssz (lengthWord)

/-- The state inside the mixin turn (offsets 330 to 424): `Cr` with `r14 = used + 1`, `t − 1`
in RCX and the node address of turn `used` in RDX. -/
structure Mx (e : Env) (m : Bytes) (a : Args) (P lv w i : Nat) (s : SlotRef) (used : Nat)
    (acc : List ByteArray) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rsp : u.regs.get .rsp = SP e
  rbx : u.regs.get .rbx = nv (a.scratch + 96)
  rbp : u.regs.get .rbp = nv (dOf m a)
  r15 : u.regs.get .r15 = nv (index m a)
  r12 : u.regs.get .r12 = nv lv
  r13 : u.regs.get .r13 = nv w
  r14 : u.regs.get .r14 = nv (used + 1)
  rcx : u.regs.get .rcx = nv (dOf m a - used - 1)
  rdx : u.regs.get .rdx = nv (nodeAt m a used)
  inv : Inv e m a u.mem
  pass : u.mem.readSize .q (SP e + 0x38) = nv P
  head : P = 1 → u.mem.readSize .q (nv (a.branch + 8)) = nv 24 ∧
    u.mem.readSize .q (nv (a.branch + 16)) = nv (dOf m a)
  st : LevelState m (fun p => u.mem.read p) a lv w i s
  usedLt : used < dOf m a
  len : P = 1 → acc.length = used
  nodes : P = 1 → Written m a u.mem acc
  mx0 : (refL m a i s).mixin ≠ 0

theorem Mx.same {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc : List ByteArray} {u v : Cpu} (h : Mx e m a P lv w i s used acc u) (l : v.ms = none)
    (d : v.flags.df = false) (rg : v.regs = u.regs) (mm : v.mem = u.mem) : Mx e m a P lv w i s used acc v :=
  ⟨l, d, by rw [rg]; exact h.rsp, by rw [rg]; exact h.rbx, by rw [rg]; exact h.rbp, by rw [rg]; exact h.r15,
    by rw [rg]; exact h.r12, by rw [rg]; exact h.r13, by rw [rg]; exact h.r14, by rw [rg]; exact h.rcx,
    by rw [rg]; exact h.rdx, by rw [mm]; exact h.inv, by rw [mm]; exact h.pass, by rw [mm]; exact h.head,
    by rw [mm]; exact h.st, h.usedLt, h.len, by rw [mm]; exact h.nodes, h.mx0⟩

/-- In pass 0 a mixin state is the in-level state of the next turn for any node list. -/
theorem Mx.cr0 {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc : List ByteArray} {u : Cpu} (h : Mx e m a P lv w i s used acc u) (hP : P = 0) (acc' : List ByteArray) :
    Cr e m a P lv w i s (used + 1) acc' u :=
  ⟨h.live, h.df, h.rsp, h.rbx, h.rbp, h.r15, h.r12, h.r13, h.r14, h.inv, h.pass, h.head, h.st, h.usedLt,
    fun h1 => absurd (hP.symm.trans h1) (by decide), fun h1 => absurd (hP.symm.trans h1) (by decide)⟩

/-- The node address: `((D − (used + 1)) << 5) + branch + 24`. -/
theorem node_val (D used B : Nat) (hu : used < D) (hD : D < 64) (hB : B < 2 ^ 64) :
    ((nv D - (nv used + 1#64)) <<< (5 : Nat)) + nv B + 0x18 = nv (B + 24 + 32 * (D - 1 - used)) := by
  have h0 : nv used + 1#64 = nv (used + 1) := (BitVec.ofNat_add used 1).symm
  have h1 : nv D - nv (used + 1) = nv (D - used - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    omega
  have h2 : nv (D - used - 1) <<< (5 : Nat) = nv (32 * (D - 1 - used)) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_shiftLeft, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), Nat.shiftLeft_eq,
      show (2 : Nat) ^ 5 = 32 from rfl]
    omega
  rw [h0, h1, h2, show (0x18 : Val) = nv 24 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  congr 1; omega

theorem ne_e (f : Flags) : Cc.ne.eval f = !Cc.e.eval f := by
  simp [Cc.eval]

/-- Four word stores `len, 0, 0, 0` change only the 32 bytes at `A`. -/
theorem mix_same (M : Mem) (A len : Nat) (hA : A + 32 ≤ 2 ^ 64) :
    SameOff (fun p => Within A 32 p) M (mixMem M A len) := by
  intro p hp
  unfold Within at hp
  unfold mixMem
  rw [store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega),
    store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega)]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem Mx_at {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (c : Mx e m a P lv w i s used acc u) {j : Nat} (rip : u.rip = pcAt e.link j) : At e j u :=
  ⟨c.live, h.inv_text c.inv, c.df, rip, c.rsp, c.inv.saved⟩

/-- Offsets 299 to 330. -/
theorem mix_head {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (c : Cr e m a P lv w i s used acc u) (rip : u.rip = pcAt e.link 299)
    (rcx : u.regs.get .rcx = nv (dOf m a - used)) (ul : used < dOf m a) (hmx : (refL m a i s).mixin ≠ 0) :
    ∃ tr v, BPiece e m a u v tr 9 ∧ Mx e m a P lv w i s used acc v ∧ v.rip = pcAt e.link 330 ∧
      v.regs.get .rax = nv (index m a) >>> (dOf m a - used - 1) := by
  have dl := h.d_lt
  have il := h.index_lt
  have text := h.inv_text c.inv
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  obtain ⟨t1, p1⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 299 mixB l_mixB u rip
    (mixB_straight u c.live e.link text) (plain_of _ (by decide)) (by
      rw [mixB_access u c.live]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      simp only at hj ⊢
      left; rw [c.rsp]; exact h.stk 104 j (by omega) hj)
    (fun x hx => by rw [mixB_rsp u c.live x hx, c.rsp]; exact h.dsp)
  obtain ⟨l1, rip1, mem1, df1, rcx1, rax1, r141, rdx1, rest⟩ := mixB_facts u c.live
  generalize hs1 : runBlock mixB u = v at p1 l1 rip1 mem1 df1 rcx1 rax1 r141 rdx1 rest
  have rc : nv (dOf m a - used) - 1#64 = nv (dOf m a - used - 1) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, toNat_ofNat_lt (x := dOf m a - used) (by omega),
      toNat_ofNat_lt (x := dOf m a - used - 1) (by omega)]
    show (2 ^ 64 - 1 + (dOf m a - used)) % 2 ^ 64 = _
    omega
  have g (r : GPR) (n1 : r ≠ .rax) (n2 : r ≠ .rcx) (n3 : r ≠ .rdx) (n4 : r ≠ .r14) : v.regs.get r = u.regs.get r :=
    rest r n1 n2 n3 n4
  refine ⟨_, v, p1, ⟨l1, by rw [df1]; exact c.df,
    by rw [g _ (by decide) (by decide) (by decide) (by decide)]; exact c.rsp,
    by rw [g _ (by decide) (by decide) (by decide) (by decide)]; exact c.rbx,
    by rw [g _ (by decide) (by decide) (by decide) (by decide)]; exact c.rbp,
    by rw [g _ (by decide) (by decide) (by decide) (by decide)]; exact c.r15,
    by rw [g _ (by decide) (by decide) (by decide) (by decide)]; exact c.r12,
    by rw [g _ (by decide) (by decide) (by decide) (by decide)]; exact c.r13,
    by rw [r141, c.r14]; exact (BitVec.ofNat_add used 1).symm,
    by rw [rcx1, rcx, rc], ?_, by rw [mem1]; exact c.inv, by rw [mem1]; exact c.pass,
    by rw [mem1]; exact c.head, by rw [mem1]; exact c.st, ul, c.len, by rw [mem1]; exact c.nodes, hmx⟩,
    by rw [rip1, rip, pcOf_next], ?_⟩
  · rw [rdx1, c.rbp, c.r14, c.rsp, c.inv.slots.branch]
    exact node_val _ _ _ ul dl (by omega)
  · rw [rax1, rcx, rc, c.r15, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- Offsets 330 to 334/403: the bit `t − 1` of the index. -/
theorem mix_test {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {u : Cpu}
    (c : Mx e m a P lv w i s used acc u) (rip : u.rip = pcAt e.link 330)
    (rax : u.regs.get .rax = nv (index m a) >>> (dOf m a - used - 1)) :
    ∃ tr v, BPiece e m a u v tr 2 ∧ Mx e m a P lv w i s used acc v ∧
      ((idxBit (index m a) (dOf m a - used - 1) = 0 ∧ v.rip = pcAt e.link 334) ∨
       (idxBit (index m a) (dOf m a - used - 1) = 1 ∧ v.rip = pcAt e.link 403)) := by
  have il := h.index_lt
  have text := h.inv_text c.inv
  have p := one_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 330 _ l_testA u rip c.live text
    rfl rfl (by simp [testA, accessOf_binRegImm, safeAcc_nil]) (by rw [c.rsp]; exact h.dsp)
  have e1 : X86.step testA u = {u with
      rip := u.rip + BitVec.ofNat 64 2,
      flags := Flags.logic .b (u.regs.get .rax &&& Size.b.mask &&& (1#64 &&& Size.b.mask) &&& Size.b.mask)
        (u.oracle.bits u.oracle.cursor) u.flags,
      oracle := u.oracle.draw.2} := ssz_subtree_root.testAl_step u c.live 2
  rw [e1] at p
  generalize hs2 : ({u with
      rip := u.rip + BitVec.ofNat 64 2,
      flags := Flags.logic .b (u.regs.get .rax &&& Size.b.mask &&& (1#64 &&& Size.b.mask) &&& Size.b.mask)
        (u.oracle.bits u.oracle.cursor) u.flags,
      oracle := u.oracle.draw.2} : Cpu) = s2 at p
  have l2 : s2.ms = none := by rw [← hs2]; exact c.live
  have pc2 : s2.rip = pcAt e.link 332 := by rw [← hs2]; show u.rip + _ = _; rw [rip, pcOf_next]
  have rg2 : s2.regs = u.regs := by rw [← hs2]
  have mm2 : s2.mem = u.mem := by rw [← hs2]
  have fl2 : s2.flags = Flags.logic .b (u.regs.get .rax &&& Size.b.mask &&& (1#64 &&& Size.b.mask) &&& Size.b.mask)
      (u.oracle.bits u.oracle.cursor) u.flags := by rw [← hs2]
  have d2 : s2.flags.df = false := by rw [fl2, ssz_subtree_root.df_testAl]; exact c.df
  have c2 := c.same l2 d2 rg2 mm2
  obtain ⟨t3, s3, p3, l3, pc3, rg3, mm3, fl3⟩ := h.jcc_piece l_j332 (j332_target e.link) (by decide)
    (h.Mx_at c2 pc2)
  have c3 := c2.same l3 (by rw [fl3]; exact d2) rg3 mm3
  have bit : Cc.ne.eval s2.flags = !decide (idxBit (index m a) (dOf m a - used - 1) = 0) := by
    rw [ne_e, fl2, ssz_subtree_root.testAl_e, rax, BitVec.toNat_ushiftRight, toNat_ofNat_lt il]
    rfl
  have b2 : idxBit (index m a) (dOf m a - used - 1) < 2 := Nat.mod_lt _ (by decide)
  rw [bit] at pc3
  by_cases q : idxBit (index m a) (dOf m a - used - 1) = 0
  · rw [decide_eq_true q] at pc3
    exact ⟨_, _, p.append p3, c3, Or.inl ⟨q, pc3⟩⟩
  · rw [decide_eq_false q] at pc3
    exact ⟨_, _, p.append p3, c3, Or.inr ⟨by omega, pc3⟩⟩

end Setup

end Ssz.X86_64.ssz_build_proof
