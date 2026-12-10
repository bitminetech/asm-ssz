import SszProofs.RISCV64.ssz_subtree_root.Close

/-! `ssz_subtree_root`: the shared pieces of a closing step: the hash call (`closeCall`), the jump
after the first call site (`closeJump`) and `j += 1` back to label 41 (`closeTail`). -/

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
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.Mem (writes)
open Ssz.Proofs.Reference.CallSite.SubtreeCall (Node)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- A closing step after its hash (or with none), at offset `N`, before `j += 1`. -/
structure AtCq (b : Nat) (e : Env) (m : Bytes) (a : Args) (F1 : Frontier) (c0 : Bool × ByteArray) (j : Nat)
    (pend : Bool) (N : Nat) (u : CPU) : Prop where
  pc : u.pc = e.base + ofN N
  regs : Regs9 e m a u
  j24 : u.reg 24 = ofN j
  mem : MemOk b e m a u.mem
  hj : j < dp m a
  pslot : u.mem.read64 (sp1 e + 0x8) = pw pend
  front : Fm m a u.mem = F1
  inv : closeRun F1 (mm m a) (dp m a) (j + 1) pend (Hm m a u.mem) = c0

theorem closeTail (adm : Adm b e m a) {F1 : Frontier} {c0 : Bool × ByteArray} {j : Nat} {p : Bool} {u : CPU}
    (h : AtCq b e m a F1 c0 j p 0x60c u) :
    ∃ v A, Seg e.base e.cpu.mem u 0 v 0 A 2 [] ∧ (∀ x ∈ A, Q b e m a x) ∧ AtC b e m a F1 c0 (j + 1) p v ∧
      v.mem = u.mem := by
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have st0 : St Tr e.base u 0x60c [] (regsOf (cv e m a ++ [(24, ofN j)])) u := stOf h.pc (cvk_holds h.regs h.j24)
  have B : RQ Tr e.base u (Q b e m a) 0x60c [] (regsOf (cv e m a ++ [(24, ofN j)])) 0x60e []
      (Function.update (regsOf (cv e m a ++ [(24, ofN j)])) 24 (some (ofN j + 0x1)))
      [.fetch (e.base + ofN 0x60c) 2] 1 :=
    q1 hf (addiR at_15c (by imgS) (by decide) rfl (by decide) rfl)
  have C := B.trans (q1 hf (jumpR at_15e (by imgS) (by decide) (T := 0x5c0) (by decide)))
  obtain ⟨v, g, stv⟩ := C.1 (placed_of_chg adm h.mem.auth h.mem.chg) u st0
  have hvm : v.mem = u.mem := stv.mem
  refine ⟨v, _, Seg.lift h.mem.auth g, C.2, ⟨stv.pc, Regs9.ofSt' stv (by unfold cv; wkr) rfl rfl h.regs, ?_,
    by rw [hvm]; exact h.mem, by have := h.hj; omega, by rw [hvm]; exact h.pslot, by rw [hvm]; exact h.front,
    by rw [hvm]; exact h.inv⟩, hvm⟩
  rw [stv.known 24 _ rfl, BitVec.ofNat_add]; rfl

theorem closeJump (adm : Adm b e m a) {F1 : Frontier} {c0 : Bool × ByteArray} {j : Nat} {p : Bool} {u : CPU}
    (h : AtCq b e m a F1 c0 j p 0x5f2 u) :
    ∃ v A, Seg e.base e.cpu.mem u 0 v 0 A 1 [] ∧ (∀ x ∈ A, Q b e m a x) ∧ AtCq b e m a F1 c0 j p 0x60c v ∧
      v.mem = u.mem := by
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have st0 : St Tr e.base u 0x5f2 [] (regsOf (cv e m a ++ [(24, ofN j)])) u := stOf h.pc (cvk_holds h.regs h.j24)
  have B : RQ Tr e.base u (Q b e m a) 0x5f2 [] (regsOf (cv e m a ++ [(24, ofN j)])) 0x60c []
      (regsOf (cv e m a ++ [(24, ofN j)])) [.fetch (e.base + ofN 0x5f2) 2] 1 :=
    q1 hf (jumpR at_142 (by imgS) (by decide) (T := 0x60c) (by decide))
  obtain ⟨v, g, stv⟩ := B.1 (placed_of_chg adm h.mem.auth h.mem.chg) u st0
  have hvm : v.mem = u.mem := stv.mem
  exact ⟨v, _, Seg.lift h.mem.auth g, B.2, ⟨stv.pc, Regs9.ofSt stv rfl rfl h.regs, stv.known 24 _ rfl,
    by rw [hvm]; exact h.mem, h.hj, by rw [hvm]; exact h.pslot, by rw [hvm]; exact h.front, by rw [hvm]; exact h.inv⟩, hvm⟩

/-- **The hash call of a closing step.** -/
theorem closeCall (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 576 ≤ b) (hlt : lo m a < cnt m a)
    {F1 : Frontier} {c0 : Bool × ByteArray} {j : Nat} {p : Bool} {s : CPU} {N : Nat} {rel : Addr}
    (pc : s.pc = e.base + ofN N) (listed : localAt N = some (.base (.jal 1 rel))) (hN' : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (target : ofN N + rel = ofN Image.ssz_hash_pair.offset)
    (R9 : Regs9 e m a s) (M : MemOk b e m a s.mem) (j24 : s.reg 24 = ofN j) (hj : j < dp m a)
    (ps : s.mem.read64 (sp1 e + 0x8) = pw p) (fr1 : Fm m a s.mem = F1)
    {left right : Nat} (hl : Node m a left) (hr : Node m a right)
    (r10 : s.reg 10 = ofN a.ctx) (r11 : s.reg 11 = ofN left) (r12 : s.reg 12 = ofN right)
    (r13 : s.reg 13 = ofN (hN m a))
    (hc : closeRun F1 (mm m a) (dp m a) (j + 1) p
      (Ssz.Reference.hashPair (rootAt (fun q => s.mem.read8 q) left) (rootAt (fun q => s.mem.read8 q) right)) = c0) :
    ∃ out A n cs, Seg e.base e.cpu.mem s 0 out 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      n ≤ 1 + ssz_hash_pair.steps ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧ AtCq b e m a F1 c0 j p (N + 4) out := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  obtain ⟨out, A, n, cs, g, q, hn, hcs, P, hroot⟩ := hashCall ent adm hb hlt pc listed hN' even target R9 M hl hr
    r10 r11 r12 r13
  refine ⟨out, A, n, cs, g, q, hn, hcs, ⟨pc4 P.pc pc, P.regs, (P.saved 24 (by decide)).trans j24, P.mem, hj, ?_,
    ?_, ?_⟩⟩
  · rw [← ps]
    exact Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => P.frame _ (loc_frame big 0x8 (by decide) hi))
  · rw [Fm_congr P.front, fr1]
  · show closeRun F1 (mm m a) (dp m a) (j + 1) p (rootAt _ (hN m a)) = c0
    rw [hroot]; exact hc

end

end Ssz.RISCV64.ssz_subtree_root
