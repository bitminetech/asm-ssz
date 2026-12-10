import SszProofs.RISCV64.ssz_subtree_root.Loop

/-! `ssz_subtree_root`: the closing loop state `AtC` (label 41, offset 0x5c0), the exit of the
leaf loop into it (`exitLoop`), the bit test of a closing step (`closeTest`) and its last two
instructions (`closePost`). -/

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.Reference (Frontier leafLoop closeRun)
open Ssz.RISCV64 (localAt Alu)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_subtree_root.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.Proofs.Reference.Frame (within_addr)

local notation "ofN" => BitVec.ofNat 64

/-- The `pending` word. -/
def pw (p : Bool) : Addr := if p then 1 else 0

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The state at the head of the closing loop. -/
structure AtC (b : Nat) (e : Env) (m : Bytes) (a : Args) (F1 : Frontier) (c0 : Bool × ByteArray) (j : Nat)
    (pend : Bool) (u : CPU) : Prop where
  pc : u.pc = e.base + ofN 0x5c0
  regs : Regs9 e m a u
  j24 : u.reg 24 = ofN j
  mem : MemOk b e m a u.mem
  hj : j ≤ dp m a
  pslot : u.mem.read64 (sp1 e + 0x8) = pw pend
  front : Fm m a u.mem = F1
  inv : closeRun F1 (mm m a) (dp m a) j pend (Hm m a u.mem) = c0

/-- **The exit of the leaf loop.** -/
theorem exitLoop (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (hlt : lo m a < cnt m a)
    {r0 : Frontier × ByteArray} {u : CPU} (h : AtL b e m a r0 (mm m a) u) :
    ∃ v A, Seg e.base e.cpu.mem u 0 v 0 A 3 [] ∧ (∀ x ∈ A, Q b e m a x) ∧
      AtC b e m a (Fm m a u.mem) (closeRun (Fm m a u.mem) (mm m a) (dp m a) 0 false (Hm m a u.mem)) 0 false v ∧
      ∀ i < 80, v.mem.read8 (addr (a.level + i)) = u.mem.read8 (addr (a.level + i)) := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have hmm := mm_lt ent
  have st0 : St Tr e.base u 0x550 [] (regsOf (cv e m a ++ [(24, ofN (mm m a))])) u :=
    stOf h.pc (cvk_holds h.regs h.k24)
  have B : RQ Tr e.base u (Q b e m a) 0x550 [] (regsOf (cv e m a ++ [(24, ofN (mm m a))])) 0x5bc []
      (regsOf (cv e m a ++ [(24, ofN (mm m a))])) [.fetch (e.base + ofN 0x550) 4] 1 :=
    q1 hf (brT (c := .geu) (vx := ofN (mm m a)) (vy := ofN (mm m a)) at_a0 (by imgS) (by decide) rfl rfl
      (by rw [tk_geu hmm hmm]; exact decide_eq_true (Nat.le_refl _)) (by decide))
  have C := (B.trans (q2 hf (storeZ at_10c (by imgS) (by decide) rfl (loc_al adm.spAligned big 0x8 (by decide) (by decide))
      (loc_perm adm hb h.mem.auth 0x8 (by decide)).2) (loc_q adm hb 0x8 (by decide)).2)).trans
    (q1 hf (liR at_10e (by imgS) (by decide) rfl (by decide)))
  obtain ⟨v, g, stv⟩ := C.1 (placed_of_chg adm h.mem.auth h.mem.chg) u st0
  have hvm : v.mem = writes u.mem [(sp1 e + 0x8, 0)] := stv.mem
  have hW := locW adm hb 0x8 0 (by decide)
  refine ⟨v, _, (Seg.lift h.mem.auth g), C.2, ⟨stv.pc, Regs9.ofSt' stv (by unfold cv; wkr) rfl rfl h.regs,
    stv.known 24 _ rfl, ?_, Nat.zero_le _, ?_, by rw [hvm, Fm_keepS ent adm hW], by rw [hvm, Hm_keepS ent adm hW]⟩, ?_⟩
  · have au := LocalCallL.Auth.trans h.mem.auth stv.auth
    rw [hvm] at au ⊢
    exact memOk_loc ent hlt adm hb h.mem 0x8 (by decide) (by decide) (by decide) _ au
  · rw [hvm]
    exact Ssz.RISCV64.Mem.writes_read64_at u.mem [] [] _ _ (fun w hw => absurd hw List.not_mem_nil)
  · intro i hi
    have lF := (facts ent adm).lF
    have hw : Within a.level 96 (addr (a.level + i)) := within_addr _ _ _ (by omega) (by omega)
    rw [hvm]; exact writes_keep_stack hW (rd_notStack adm (Or.inr (Or.inl hw)))

/-- The view after the closing test. -/
def viewX (e : Env) (m : Bytes) (a : Args) (j : Nat) : Regs :=
  regsOf ((6, Alu.eval .srl (ofN (mm m a)) (ofN j) &&& 0x1) :: cv e m a ++ [(24, ofN j)])

theorem closeTest (ent : entry m a) {u : CPU} {j : Nat} (hj : j < dp m a) :
    ∃ A, RQ Tr e.base u (Q b e m a) 0x5c0 [] (regsOf (cv e m a ++ [(24, ofN j)])) 0x5cc []
      (viewX e m a j) A 3 := by
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have d64 := depth_le64 ent
  have B : RQ Tr e.base u (Q b e m a) 0x5c0 [] (regsOf (cv e m a ++ [(24, ofN j)])) 0x5c4 []
      (regsOf (cv e m a ++ [(24, ofN j)])) [.fetch (e.base + ofN 0x5c0) 4] 1 :=
    q1 hf (brF (c := .geu) (vx := ofN j) (vy := ofN (dp m a)) at_110 (by imgS) (by decide) rfl rfl
      (by rw [tk_geu (by omega) (by omega)]; exact decide_eq_false (by omega)))
  have C := (B.trans (q1 hf (aluR at_114 (by imgS) (by decide) rfl (by decide) rfl rfl))).trans
    (q1 hf (andiR at_118 (by imgS) (by decide) rfl (by decide) rfl))
  refine ⟨_, RQ.weaken C ?_⟩
  unfold viewX cv; wkr

/-- The `ctx.zero` word. -/
theorem zero_rd (ent : entry m a) (adm : Adm b e m a) {M : Memory} (chg : Chg b e (writable m a) m M) :
    M.read64 (ofN a.ctx + 0x28) = ofN (ctxZero m a.ctx) := by
  have cF : a.ctx + 64 ≤ 2 ^ 64 := ent.1.2.2.1
  have e40 : (ofN a.ctx + 0x28 : Addr) = ofN (a.ctx + 40) := by rw [BitVec.ofNat_add]; rfl
  rw [e40, Ssz.RISCV64.Bytes.read64_eq e.cpu.mem M _ (fun i hi => ?_), read64_u64 adm.memory]
  · rfl
  · have hw : Within a.ctx 64 (ofN (a.ctx + 40) + ofN i) := by
      unfold Within; rw [← BitVec.ofNat_add, toNat_of (by omega)]; omega
    rw [keepR adm chg (Or.inl (Or.inr (Or.inl hw))) (notW ent (Or.inr (Or.inl hw))), adm.memory]

theorem zero_addr (ent : entry m a) {j : Nat} (hj : j ≤ 64) :
    (ofN (ctxZero m a.ctx) + ofN j <<< (5 : BitVec 6).toNat : Addr) = ofN (ctxZero m a.ctx + 32 * j) := by
  have zF : ctxZero m a.ctx + 65 * 32 ≤ 2 ^ 64 := ent.1.2.2.2.2.2.2.1.1
  rw [shl5 hj, add_ofN (by omega)]

end

end Ssz.RISCV64.ssz_subtree_root
