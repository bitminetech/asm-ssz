import SszProofs.RISCV64.ssz_subtree_root.Setup3

/-! `ssz_subtree_root`: one leaf turn up to the merge loop (`turnLeaf`): from the loop head
with `k < m`, the index word, the call of `ssz_level_leaf`, `j := 0`, to the merge state `AtM`
at offset 0x14ca. Also the memory state after a store into a local word (`memOk_loc`). -/

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.Reference (Frontier leafLoop leafTurn mergeRun)
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_subtree_root.Listed
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.FrameMacros (slot savedReg)
open Ssz.Proofs.Reference.CallSite.Bounds (leafSteps)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The merge state (label 21): leaf `lo + k` merged up to bit `j`. -/
structure AtM (b : Nat) (e : Env) (m : Bytes) (a : Args) (r0 : Frontier × ByteArray) (k j : Nat) (Fk : Frontier)
    (u : CPU) : Prop where
  pc : u.pc = e.base + ofN 0x14ca
  regs : Regs9 e m a u
  k24 : u.reg 24 = ofN k
  mem : MemOk b e m a u.mem
  hk : k < mm m a
  jslot : u.mem.read64 (sp1 e + 0x18) = ofN j
  hj : k % 2 ^ j = 2 ^ j - 1
  front : Fm m a u.mem = Fk
  inv : mergeRun Fk k j (Hm m a u.mem) = mergeRun Fk k 0 (leafF m a (lo m a + k))
  turn : leafLoop (leafF m a) (lo m a) (mm m a) (k + 1) (leafTurn (leafF m a) (lo m a) k Fk).1
    (leafTurn (leafF m a) (lo m a) k Fk).2 = r0

theorem slot_ne_locw (big : 128 ≤ (e.cpu.reg 2).toNat) (o : Addr) (ho : o.toNat + 8 ≤ 32) {k i j : Nat} (hk : k < 11)
    (hi : i < 8) (hj : j < 8) : slot (e.cpu.reg 2) k + ofN i ≠ sp1 e + o + ofN j := by
  unfold slot sp1
  generalize e.cpu.reg 2 = S at big
  intro h
  have := congrArg BitVec.toNat h
  bv_omega

theorem loc_ne_loc (big : 128 ≤ (e.cpu.reg 2).toNat) (o o' : Addr) (ho : o.toNat + 8 ≤ 32) (ho' : o'.toNat + 8 ≤ 32)
    (hne : o.toNat + 8 ≤ o'.toNat ∨ o'.toNat + 8 ≤ o.toNat) {i j : Nat} (hi : i < 8) (hj : j < 8) :
    sp1 e + o + ofN i ≠ sp1 e + o' + ofN j := by
  unfold sp1
  generalize e.cpu.reg 2 = S at big
  intro h
  have := congrArg BitVec.toNat h
  bv_omega

/-- A store into the local word at `sp1 + o` (index 0, pending 8, j 24) keeps the memory state. -/
theorem memOk_loc (ent : entry m a) (hlt : lo m a < cnt m a) (adm : Adm b e m a) (hb : 128 ≤ b) {M : Memory} (h : MemOk b e m a M) (o : Addr)
    (ho : o.toNat + 8 ≤ 32) (hne : o.toNat ≠ 16) (h8 : o.toNat % 8 = 0) (v : Addr)
    (au : Auth e.cpu.mem (writes M [(sp1 e + o, v)])) : MemOk b e m a (writes M [(sp1 e + o, v)]) := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hst : ∀ w ∈ [(sp1 e + o, v)], ∀ i < 8, Machine.stack b e (w.1 + ofN i) := by
    intro w hw i hi
    rw [List.mem_singleton] at hw; subst hw
    exact loc_stack hb big o (by omega) hi
  have keepNS : ∀ p, ¬Machine.stack b e p → (writes M [(sp1 e + o, v)]).read8 p = M.read8 p :=
    fun p hp => writes_keep_stack hst hp
  refine ⟨au, Chg.writes h.chg hst, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [← h.slots k hk]
    exact Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => writes_read8_keep (fun w hw j hj => by
      rw [List.mem_singleton] at hw; subst hw; exact slot_ne_locw big o ho hk hi hj))
  · rw [← h.lwSlot]
    exact Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => writes_read8_keep (fun w hw j hj => by
      rw [List.mem_singleton] at hw; subst hw
      exact loc_ne_loc big 0x10 o (by decide) ho (by
        have : (0x10 : Addr).toNat = 16 := rfl
        rw [this]; omega) hi hj))
  · rw [Ssz.Proofs.Reference.Frame.levelAt_same (m := fun p => M.read8 p) (fun i hi => keepNS _ ?_)]
    · exact h.walk
    · have lF : a.level + 96 ≤ 2 ^ 64 := ent.2.2.2.1
      exact rd_notStack adm (Or.inr (Or.inl (Ssz.Proofs.Reference.Frame.within_addr _ _ _ (by
        unfold levelSize; omega) (by unfold levelSize; omega))))
  · intro hm
    obtain ⟨v1, v2⟩ := h.lwSize hm
    refine ⟨v1, Eq.trans (Ssz.Proofs.Reference.Frame.u64At_same (m := fun p => M.read8 p) (fun i hi => ?_)) v2⟩
    obtain ⟨wW, wT⟩ := lw_writable ent hlt hm hi
    have : addr (lw m a + i) = ofN (lw m a) + ofN i := BitVec.ofNat_add _ _
    rw [this]
    exact keepNS _ (wr_notStack adm wW)
  · exact Eq.trans (Ssz.Proofs.Reference.Frame.u64At_same (m := fun p => M.read8 p)
      (fun i hi => keepNS _ (wr_notStack adm (ws_byte ent hi).1))) h.wsize

end

end Ssz.RISCV64.ssz_subtree_root
