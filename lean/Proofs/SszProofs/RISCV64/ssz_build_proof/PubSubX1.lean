import SszProofs.RISCV64.ssz_hash_tree_root.PubNSub2
import SszProofs.RISCV64.ssz_subtree_root.PubAcc

/-! `ssz_build_proof` public trace on RISC-V: the `Level` bytes at the exit of `ssz_subtree_root`.
Copies of the post-loop blocks of `ssz_subtree_root` (the exit of the leaf loop, the closing steps,
the end, the zero path) that also say the first 80 bytes of `level` are as before the block.
Names end in `Lx`. -/

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.Reference (subtreeOwnBytes subtreeSlotAt subtreeNodeAt subtreeLeafWorkAt subtreeLeafWorkSize subtreeLeaves
  valueLevel leafRoot)
open Ssz.RISCV64 (localAt routineBase Event runCall)
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.MachineL (EqualAt Admissible)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)
open Ssz.Proofs.Reference.Frame (AgreeOn sameBytes_of_agree within_addr)
open Ssz.Proofs.Reference.CallSite (L0Agree)
open Ssz.Proofs.Reference.CallSite.SubtreeCall (LeafSetup leafArgs levelLeaf_call Node HashSetup hashArgs hashPair_call zero_root)
open Ssz.RISCV64 (Alu)
open Ssz.Proofs.Reference.CallSite.Bounds (leafSteps)
open Ssz.Reference (Frontier leafLoop leafTurn mergeRun setSlot hashPair closeRun)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.VL
open Ssz.RISCV64.ssz_subtree_root.Listed

local notation "ofN" => BitVec.ofNat 64
open Ssz.RISCV64.Seg (Done)
open Ssz.RISCV64.ssz_level_root (stack_below)

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The first 80 bytes of `level` are not in `out`. -/
theorem lv_apartOut (ent : entry m a) (adm : Adm b e m a) {i : Nat} (hi : i < 80) :
    ¬Within a.out 32 (addr (a.level + i)) := by
  have F := facts ent adm
  have lF := F.lF
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -, h13, -⟩ := id ent
  have hp : (addr (a.level + i)).toNat = a.level + i := toNat_of (by omega)
  intro hw; unfold Within at hw; rw [hp] at hw
  unfold Apart levelSize at h13; omega

/-- The first 80 bytes of `level` are not on the stack. -/
theorem lv_notStack (ent : entry m a) (adm : Adm b e m a) {i : Nat} (hi : i < 80) :
    ¬Machine.stack b e (addr (a.level + i)) := by
  have lF := (facts ent adm).lF
  have hw : Within a.level 96 (addr (a.level + i)) := within_addr _ _ _ (by omega) (by omega)
  exact rd_notStack adm (Or.inr (Or.inl hw))

/-- A copy into `out` keeps the first 80 bytes of `level`. -/
theorem lv_keepOut (ent : entry m a) (adm : Adm b e m a) {M N : Memory}
    (tkeep : ∀ p, ¬Within a.out 32 p → N.read8 p = M.read8 p) :
    ∀ i < 80, N.read8 (addr (a.level + i)) = M.read8 (addr (a.level + i)) :=
  fun i hi => tkeep _ (lv_apartOut ent adm hi)

theorem closeTailLx (adm : Adm b e m a) {F1 : Frontier} {c0 : Bool × ByteArray} {j : Nat} {p : Bool} {u : CPU}
    (h : AtCq b e m a F1 c0 j p 0x55c u) :
    ∃ v A, Seg e.base e.cpu.mem u 0 v 0 A 2 [] ∧ (∀ x ∈ A, Q b e m a x) ∧ AtC b e m a F1 c0 (j + 1) p v ∧ v.mem = u.mem := by
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have st0 : St Tr e.base u 0x55c [] (regsOf (cv e m a ++ [(24, ofN j)])) u := stOf h.pc (cvk_holds h.regs h.j24)
  have B : RQ Tr e.base u (Q b e m a) 0x55c [] (regsOf (cv e m a ++ [(24, ofN j)])) 0x55e []
      (Function.update (regsOf (cv e m a ++ [(24, ofN j)])) 24 (some (ofN j + 0x1)))
      [.fetch (e.base + ofN 0x55c) 2] 1 :=
    q1 hf (addiR at_15c (by imgS) (by decide) rfl (by decide) rfl)
  have C := B.trans (q1 hf (jumpR at_15e (by imgS) (by decide) (T := 0x510) (by decide)))
  obtain ⟨v, g, stv⟩ := C.1 (placed_of_chg adm h.mem.auth h.mem.chg) u st0
  have hvm : v.mem = u.mem := stv.mem
  refine ⟨v, _, Seg.lift h.mem.auth g, C.2, ⟨stv.pc, Regs9.ofSt' stv (by unfold cv; wkr) rfl rfl h.regs, ?_,
    by rw [hvm]; exact h.mem, by have := h.hj; omega, by rw [hvm]; exact h.pslot, by rw [hvm]; exact h.front,
    by rw [hvm]; exact h.inv⟩, hvm⟩
  rw [stv.known 24 _ rfl, BitVec.ofNat_add]; rfl

theorem closeJumpLx (adm : Adm b e m a) {F1 : Frontier} {c0 : Bool × ByteArray} {j : Nat} {p : Bool} {u : CPU}
    (h : AtCq b e m a F1 c0 j p 0x542 u) :
    ∃ v A, Seg e.base e.cpu.mem u 0 v 0 A 1 [] ∧ (∀ x ∈ A, Q b e m a x) ∧ AtCq b e m a F1 c0 j p 0x55c v ∧ v.mem = u.mem := by
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have st0 : St Tr e.base u 0x542 [] (regsOf (cv e m a ++ [(24, ofN j)])) u := stOf h.pc (cvk_holds h.regs h.j24)
  have B : RQ Tr e.base u (Q b e m a) 0x542 [] (regsOf (cv e m a ++ [(24, ofN j)])) 0x55c []
      (regsOf (cv e m a ++ [(24, ofN j)])) [.fetch (e.base + ofN 0x542) 2] 1 :=
    q1 hf (jumpR at_142 (by imgS) (by decide) (T := 0x55c) (by decide))
  obtain ⟨v, g, stv⟩ := B.1 (placed_of_chg adm h.mem.auth h.mem.chg) u st0
  have hvm : v.mem = u.mem := stv.mem
  exact ⟨v, _, Seg.lift h.mem.auth g, B.2, ⟨stv.pc, Regs9.ofSt stv rfl rfl h.regs, stv.known 24 _ rfl,
    by rw [hvm]; exact h.mem, h.hj, by rw [hvm]; exact h.pslot, by rw [hvm]; exact h.front, by rw [hvm]; exact h.inv⟩, hvm⟩

theorem closeCallLx (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 576 ≤ b) (hlt : lo m a < cnt m a)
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
    ∃ (out : CPU) (ec : Env) (trace : List Event), ec.base = e.base ∧ ec.cpu.reg 2 = sp1 e ∧
      ssz_hash_pair.Adm ec (fun p => s.mem.read8 p) (hashArgs m a left right) ∧
      Ssz.Contract.HashPair.entry (fun p => s.mem.read8 p) (hashArgs m a left right) ∧
      Ssz.Contract.HashPair.sha (fun p => s.mem.read8 p) (hashArgs m a left right) = ctxSha m a.ctx ∧
      runCall e.base ec.cpu 0 trace.length = some (out, trace) ∧
      Seg e.base e.cpu.mem s 0 out 0 ([.fetch s.pc 4] ++ Machine.accesses trace) (1 + trace.length)
        (Machine.calleeName e.base (routineBase e.base Image.ssz_hash_pair) :: Machine.calls e.base trace) ∧ AtCq b e m a F1 c0 j p (N + 4) out ∧
      (∀ i < 80, out.mem.read8 (addr (a.level + i)) = s.mem.read8 (addr (a.level + i))) := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  obtain ⟨out, ec, trace, heb, hsp, admc, hE, hsha, hrun, g, lvc, P, hroot⟩ := hashCallT ent adm hb hlt pc listed hN' even target R9 M hl hr
    r10 r11 r12 r13
  refine ⟨out, ec, trace, heb, hsp, admc, hE, hsha, hrun, g, ⟨pc4 P.pc pc, P.regs, (P.saved 24 (by decide)).trans j24, P.mem, hj, ?_,
    ?_, ?_⟩, lvc⟩
  · rw [← ps]
    exact Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => P.frame _ (loc_frame big 0x8 (by decide) hi))
  · rw [Fm_congr P.front, fr1]
  · show closeRun F1 (mm m a) (dp m a) (j + 1) p (rootAt _ (hN m a)) = c0
    rw [hroot]; exact hc

theorem closeATLx (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 576 ≤ b) (hlt : lo m a < cnt m a)
    {F1 : Frontier} {c0 : Bool × ByteArray} {j : Nat} {u : CPU} (h : AtC b e m a F1 c0 j false u) (hj : j < dp m a)
    (hbit : mm m a / 2 ^ j % 2 = 1) :
    ∃ (v : CPU) (A : List Access) (n : Nat) (cs : List String), Seg e.base e.cpu.mem u 0 v 0 A n cs ∧
      AtC b e m a F1 c0 (j + 1) true v ∧
      ∀ i < 80, v.mem.read8 (addr (a.level + i)) = u.mem.read8 (addr (a.level + i)) := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have spA := adm.spAligned
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have d64 := depth_le64 ent
  have hmm := mm_lt ent
  have hx := ent.1
  have c40 := ctx_rd ent (o := 40) (by omega)
  have e40 : (ofN a.ctx + 0x28 : Addr) = ofN (a.ctx + 40) := by rw [BitVec.ofNat_add]; rfl
  obtain ⟨A1, R1⟩ := closeTest (b := b) (u := u) ent hj
  have st0 : St Tr e.base u 0x510 [] (regsOf (cv e m a ++ [(24, ofN j)])) u := stOf h.pc (cvk_holds h.regs h.j24)
  have rvz : (writes u.mem []).read64 (ofN a.ctx + 0x28) = ofN (ctxZero m a.ctx) := zero_rd ent adm h.mem.chg
  have B : RQ Tr e.base u (Q b e m a) 0x51c [] (viewX e m a j) 0x520 [] (viewX e m a j)
      [.fetch (e.base + ofN 0x51c) 4] 1 :=
    q1 hf (brF (c := .eq) (vx := Alu.eval .srl (ofN (mm m a)) (ofN j) &&& 0x1) (vy := 0) at_11c (by imgS) (by decide)
      rfl rfl (by rw [bitv hmm (by omega), tk_eq0 (bit_lt _ j)]; exact decide_eq_false (by omega)))
  have C := ((((B.trans (q1 hf (slliR at_120 (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (addR at_124 (by imgS) (by decide) rfl (by decide) rfl rfl))).trans
    (q2 hf (load at_128 (by imgS) (by decide) rfl (by decide) rfl (loc_al spA big 0x8 (by decide) (by decide))
      (loc_perm adm (by omega) h.mem.auth 0x8 (by decide)).1 h.pslot) (loc_q adm (by omega) 0x8 (by decide)).1)).trans
    (q1 hf (brF (c := .ne) (vx := pw false) (vy := 0) at_12a (by imgS) (by decide) rfl rfl (by decide)))).trans
    (q2 hf (load at_12e (by imgS) (by decide) rfl (by decide) rfl
      (by rw [e40]; exact al8 (by have := hx.2.1; omega) (by have := hx.2.2.1; unfold Fits at this; omega))
      (by rw [e40]; exact h.mem.auth.read _ _ (rd_perm adm c40)) rvz) (by rw [e40]; exact rd_q c40))
  have C2 := (((((C.trans (q1 hf (addR at_130 (by imgS) (by decide) rfl (by decide) rfl rfl))).trans
    (q1 hf (liR at_132 (by imgS) (by decide) rfl (by decide)))).trans
    (q2 hf (store at_134 (by imgS) (by decide) rfl rfl (loc_al spA big 0x8 (by decide) (by decide))
      (loc_perm adm (by omega) h.mem.auth 0x8 (by decide)).2) (loc_q adm (by omega) 0x8 (by decide)).2)).trans
    (q1 hf (jumpR at_136 (by imgS) (by decide) (T := 0x53a) (by decide)))).trans
    (q1 hf (mvR at_13a (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_13c (by imgS) (by decide) rfl (by decide) rfl))
  have R := R1.trans (RQ.weaken C2 (by unfold viewA cv; wkr) : RQ Tr e.base u (Q b e m a) 0x51c [] (viewX e m a j)
    0x53e ([] ++ [(sp1 e + 0x8, 0x1)]) (viewA e m a j) _ _)
  obtain ⟨s, g1, st⟩ := R.1 (placed_of_chg adm h.mem.auth h.mem.chg) u st0
  have st' : St Tr e.base u 0x53e [(sp1 e + 0x8, 0x1)] (regsOf (cv e m a ++ [(24, ofN j), (10, ofN a.ctx),
      (11, ofN (a.work + 8) + ofN j <<< (5 : BitVec 6).toNat),
      (12, ofN (ctxZero m a.ctx) + ofN j <<< (5 : BitVec 6).toNat), (13, ofN (hN m a))])) s := st
  have hsm : s.mem = writes u.mem [(sp1 e + 0x8, 0x1)] := st'.mem
  have hW := locW adm (by omega) 0x8 0x1 (by decide)
  have Ms : MemOk b e m a s.mem := by
    have au := LocalCallL.Auth.trans h.mem.auth st'.auth
    rw [hsm] at au ⊢
    exact memOk_loc ent hlt adm (by omega) h.mem 0x8 (by decide) (by decide) (by decide) _ au
  have hjd : j ≤ dp m a := by omega
  have hZ : rootAt (fun q => s.mem.read8 q) (ctxZero m a.ctx + 32 * j) = EthLib.Serialization.Ssz.zeroSubtree j :=
    zero_root ent ⟨l0agree ent adm Ms.chg⟩ j (by omega)
  have hF : rootAt (fun q => s.mem.read8 q) (fr a j) = F1 j := by
    rw [← h.front, Fm_at hjd, hsm]; exact rootKeepS ent adm hW (fr_in ent hjd).1 (fr_in ent hjd).2
  obtain ⟨out, ec, trace, heb, hsp, admc, hE, hsha, hrun, g3, P, lvc⟩ := closeCallLx ent adm hb hlt (F1 := F1) (c0 := c0) (N := 0x53e) (p := true) st'.pc at_13e
    (by imgS) (by decide) (by decide) (Regs9.ofSt st' rfl rfl h.regs) Ms (st'.known 24 _ rfl) hj
    (by rw [hsm]; exact Ssz.RISCV64.Mem.writes_read64_at u.mem [] [] _ _ (fun w hw => absurd hw List.not_mem_nil))
    (by rw [hsm, Fm_keepS ent adm hW]; exact h.front) (left := fr a j) (right := ctxZero m a.ctx + 32 * j)
    (Or.inl ⟨j, hjd, rfl⟩) (Or.inr (Or.inr ⟨j, by omega, rfl⟩)) (st'.known 10 _ rfl)
    ((st'.known 11 _ rfl).trans (frv' ent hjd)) ((st'.known 12 _ rfl).trans (zero_addr ent (by omega)))
    (st'.known 13 _ rfl) (by
      rw [hF, hZ]
      have hi := h.inv
      rw [closeRun_step hj, if_pos ((testBit_iff _ _).mpr hbit), if_neg (by decide)] at hi
      exact hi)
  obtain ⟨w, A4, g4, q4, P4, m4⟩ := closeJumpLx adm P
  obtain ⟨v, A5, g5, q5, P5, m5⟩ := closeTailLx adm P4
  exact ⟨v, _, _, _, (Seg.lift h.mem.auth g1).trans (g3.trans (g4.trans g5)), P5, fun i hi => by
    rw [m5, m4, lvc i hi, hsm]; exact lvl_keepW ent adm hW i hi⟩

theorem closeBTLx (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 576 ≤ b) (hlt : lo m a < cnt m a)
    {F1 : Frontier} {c0 : Bool × ByteArray} {j : Nat} {u : CPU} (h : AtC b e m a F1 c0 j true u) (hj : j < dp m a)
    (hbit : mm m a / 2 ^ j % 2 = 1) :
    ∃ (v : CPU) (A : List Access) (n : Nat) (cs : List String), Seg e.base e.cpu.mem u 0 v 0 A n cs ∧
      AtC b e m a F1 c0 (j + 1) true v ∧
      ∀ i < 80, v.mem.read8 (addr (a.level + i)) = u.mem.read8 (addr (a.level + i)) := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have spA := adm.spAligned
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have d64 := depth_le64 ent
  have hmm := mm_lt ent
  obtain ⟨A1, R1⟩ := closeTest (b := b) (u := u) ent hj
  have st0 : St Tr e.base u 0x510 [] (regsOf (cv e m a ++ [(24, ofN j)])) u := stOf h.pc (cvk_holds h.regs h.j24)
  have B : RQ Tr e.base u (Q b e m a) 0x51c [] (viewX e m a j) 0x520 [] (viewX e m a j)
      [.fetch (e.base + ofN 0x51c) 4] 1 :=
    q1 hf (brF (c := .eq) (vx := Alu.eval .srl (ofN (mm m a)) (ofN j) &&& 0x1) (vy := 0) at_11c (by imgS) (by decide)
      rfl rfl (by rw [bitv hmm (by omega), tk_eq0 (bit_lt _ j)]; exact decide_eq_false (by omega)))
  have C := ((((((B.trans (q1 hf (slliR at_120 (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (addR at_124 (by imgS) (by decide) rfl (by decide) rfl rfl))).trans
    (q2 hf (load at_128 (by imgS) (by decide) rfl (by decide) rfl (loc_al spA big 0x8 (by decide) (by decide))
      (loc_perm adm (by omega) h.mem.auth 0x8 (by decide)).1 h.pslot) (loc_q adm (by omega) 0x8 (by decide)).1)).trans
    (q1 hf (brT (c := .ne) (vx := pw true) (vy := 0) at_12a (by imgS) (by decide) rfl rfl (by decide)
      (T := 0x538) (by decide)))).trans
    (q1 hf (mvR at_138 (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_13a (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_13c (by imgS) (by decide) rfl (by decide) rfl))
  have R := R1.trans (RQ.weaken C (by unfold viewB2 cv; wkr) : RQ Tr e.base u (Q b e m a) 0x51c [] (viewX e m a j)
    0x53e [] (viewB2 e m a j) _ _)
  obtain ⟨s, g1, st⟩ := R.1 (placed_of_chg adm h.mem.auth h.mem.chg) u st0
  have st' : St Tr e.base u 0x53e [] (regsOf (cv e m a ++ [(24, ofN j), (10, ofN a.ctx),
      (11, ofN (a.work + 8) + ofN j <<< (5 : BitVec 6).toNat), (12, ofN (hN m a)), (13, ofN (hN m a))])) s := st
  have hsm : s.mem = u.mem := st'.mem
  have hjd : j ≤ dp m a := by omega
  obtain ⟨out, ec, trace, heb, hsp, admc, hE, hsha, hrun, g3, P, lvc⟩ := closeCallLx ent adm hb hlt (F1 := F1) (c0 := c0) (N := 0x53e)
    (p := true) st'.pc at_13e (by imgS) (by decide) (by decide) (Regs9.ofSt st' rfl rfl h.regs) (by rw [hsm]; exact h.mem)
    (st'.known 24 _ rfl) hj (by rw [hsm]; exact h.pslot) (by rw [hsm]; exact h.front) (left := fr a j)
    (right := hN m a) (Or.inl ⟨j, hjd, rfl⟩) (Or.inr (Or.inl rfl)) (st'.known 10 _ rfl)
    ((st'.known 11 _ rfl).trans (frv' ent hjd)) (st'.known 12 _ rfl) (st'.known 13 _ rfl) (by
      have hF : rootAt (fun q => s.mem.read8 q) (fr a j) = F1 j := by rw [← h.front, Fm_at hjd, hsm]
      rw [hF]
      have hi := h.inv
      rw [closeRun_step hj, if_pos ((testBit_iff _ _).mpr hbit), if_pos rfl] at hi
      rw [hsm]; exact hi)
  obtain ⟨w, A4, g4, q4, P4, m4⟩ := closeJumpLx adm P
  obtain ⟨v, A5, g5, q5, P5, m5⟩ := closeTailLx adm P4
  exact ⟨v, _, _, _, (Seg.lift h.mem.auth g1).trans (g3.trans (g4.trans g5)), P5, fun i hi => by
    rw [m5, m4, lvc i hi, hsm]⟩

theorem closeCTLx (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 576 ≤ b) (hlt : lo m a < cnt m a)
    {F1 : Frontier} {c0 : Bool × ByteArray} {j : Nat} {u : CPU} (h : AtC b e m a F1 c0 j true u) (hj : j < dp m a)
    (hbit : mm m a / 2 ^ j % 2 = 0) :
    ∃ (v : CPU) (A : List Access) (n : Nat) (cs : List String), Seg e.base e.cpu.mem u 0 v 0 A n cs ∧
      AtC b e m a F1 c0 (j + 1) true v ∧
      ∀ i < 80, v.mem.read8 (addr (a.level + i)) = u.mem.read8 (addr (a.level + i)) := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have spA := adm.spAligned
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have d64 := depth_le64 ent
  have hmm := mm_lt ent
  have hx := ent.1
  have c40 := ctx_rd ent (o := 40) (by omega)
  have e40 : (ofN a.ctx + 0x28 : Addr) = ofN (a.ctx + 40) := by rw [BitVec.ofNat_add]; rfl
  obtain ⟨A1, R1⟩ := closeTest (b := b) (u := u) ent hj
  have st0 : St Tr e.base u 0x510 [] (regsOf (cv e m a ++ [(24, ofN j)])) u := stOf h.pc (cvk_holds h.regs h.j24)
  have rvz : (writes u.mem []).read64 (ofN a.ctx + 0x28) = ofN (ctxZero m a.ctx) := zero_rd ent adm h.mem.chg
  have B : RQ Tr e.base u (Q b e m a) 0x51c [] (viewX e m a j) 0x544 [] (viewX e m a j)
      [.fetch (e.base + ofN 0x51c) 4] 1 :=
    q1 hf (brT (c := .eq) (vx := Alu.eval .srl (ofN (mm m a)) (ofN j) &&& 0x1) (vy := 0) at_11c (by imgS) (by decide)
      rfl rfl (by rw [bitv hmm (by omega), tk_eq0 (bit_lt _ j)]; exact decide_eq_true hbit) (by decide))
  have C := ((((((B.trans
    (q2 hf (load at_144 (by imgS) (by decide) rfl (by decide) rfl (loc_al spA big 0x8 (by decide) (by decide))
      (loc_perm adm (by omega) h.mem.auth 0x8 (by decide)).1 h.pslot) (loc_q adm (by omega) 0x8 (by decide)).1)).trans
    (q1 hf (brF (c := .eq) (vx := pw true) (vy := 0) at_146 (by imgS) (by decide) rfl rfl (by decide)))).trans
    (q1 hf (mvR at_14a (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_14c (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q2 hf (load at_14e (by imgS) (by decide) rfl (by decide) rfl
      (by rw [e40]; exact al8 (by have := hx.2.1; omega) (by have := hx.2.2.1; unfold Fits at this; omega))
      (by rw [e40]; exact h.mem.auth.read _ _ (rd_perm adm c40)) rvz) (by rw [e40]; exact rd_q c40))).trans
    (q1 hf (slliR at_150 (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (addR at_154 (by imgS) (by decide) rfl (by decide) rfl rfl))
  have C2 := C.trans (q1 hf (mvR at_156 (by imgS) (by decide) rfl (by decide) rfl))
  have R := R1.trans (RQ.weaken C2 (by unfold viewC2 cv; wkr) : RQ Tr e.base u (Q b e m a) 0x51c [] (viewX e m a j)
    0x558 [] (viewC2 e m a j) _ _)
  obtain ⟨s, g1, st⟩ := R.1 (placed_of_chg adm h.mem.auth h.mem.chg) u st0
  have st' : St Tr e.base u 0x558 [] (regsOf (cv e m a ++ [(24, ofN j), (10, ofN a.ctx), (11, ofN (hN m a)),
      (12, ofN (ctxZero m a.ctx) + ofN j <<< (5 : BitVec 6).toNat), (13, ofN (hN m a))])) s := st
  have hsm : s.mem = u.mem := st'.mem
  have hjd : j ≤ dp m a := by omega
  have Ms : MemOk b e m a s.mem := by rw [hsm]; exact h.mem
  have hZ : rootAt (fun q => s.mem.read8 q) (ctxZero m a.ctx + 32 * j) = EthLib.Serialization.Ssz.zeroSubtree j :=
    zero_root ent ⟨l0agree ent adm Ms.chg⟩ j (by omega)
  obtain ⟨out, ec, trace, heb, hsp, admc, hE, hsha, hrun, g3, P, lvc⟩ := closeCallLx ent adm hb hlt (F1 := F1) (c0 := c0) (N := 0x558)
    (p := true) st'.pc at_158 (by imgS) (by decide) (by decide) (Regs9.ofSt st' rfl rfl h.regs) Ms
    (st'.known 24 _ rfl) hj (by rw [hsm]; exact h.pslot) (by rw [hsm]; exact h.front) (left := hN m a)
    (right := ctxZero m a.ctx + 32 * j) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr ⟨j, by omega, rfl⟩))
    (st'.known 10 _ rfl) (st'.known 11 _ rfl) ((st'.known 12 _ rfl).trans (zero_addr ent (by omega)))
    (st'.known 13 _ rfl) (by
      rw [hZ]
      have hi := h.inv
      have hb0 : (mm m a).testBit j = false := by
        cases hh : (mm m a).testBit j
        · rfl
        · have := (testBit_iff _ _).mp hh; omega
      rw [closeRun_step hj, hb0, if_neg (by decide), if_pos rfl] at hi
      rw [hsm]; exact hi)
  obtain ⟨v, A5, g5, q5, P5, m5⟩ := closeTailLx adm P
  exact ⟨v, _, _, _, (Seg.lift h.mem.auth g1).trans (g3.trans g5), P5, fun i hi => by
    rw [m5, lvc i hi, hsm]⟩

theorem closeDLx (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b)
    {F1 : Frontier} {c0 : Bool × ByteArray} {j : Nat} {u : CPU} (h : AtC b e m a F1 c0 j false u) (hj : j < dp m a)
    (hbit : mm m a / 2 ^ j % 2 = 0) :
    ∃ v A, Seg e.base e.cpu.mem u 0 v 0 A 8 [] ∧ (∀ x ∈ A, Q b e m a x) ∧ AtC b e m a F1 c0 (j + 1) false v ∧
      ∀ i < 80, v.mem.read8 (addr (a.level + i)) = u.mem.read8 (addr (a.level + i)) := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have spA := adm.spAligned
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have hmm := mm_lt ent
  have d64 := depth_le64 ent
  obtain ⟨A1, R1⟩ := closeTest (b := b) (u := u) ent hj
  have st0 : St Tr e.base u 0x510 [] (regsOf (cv e m a ++ [(24, ofN j)])) u := stOf h.pc (cvk_holds h.regs h.j24)
  have B : RQ Tr e.base u (Q b e m a) 0x51c [] (viewX e m a j) 0x544 [] (viewX e m a j)
      [.fetch (e.base + ofN 0x51c) 4] 1 :=
    q1 hf (brT (c := .eq) (vx := Alu.eval .srl (ofN (mm m a)) (ofN j) &&& 0x1) (vy := 0) at_11c (by imgS) (by decide)
      rfl rfl (by rw [bitv hmm (by omega), tk_eq0 (bit_lt _ j)]; exact decide_eq_true hbit) (by decide))
  have C := (B.trans
    (q2 hf (load at_144 (by imgS) (by decide) rfl (by decide) rfl (loc_al spA big 0x8 (by decide) (by decide))
      (loc_perm adm hb h.mem.auth 0x8 (by decide)).1 h.pslot) (loc_q adm hb 0x8 (by decide)).1)).trans
    (q1 hf (brT (c := .eq) (vx := pw false) (vy := 0) at_146 (by imgS) (by decide) rfl rfl (by decide)
      (T := 0x55c) (by decide)))
  have R := R1.trans (RQ.weaken C (by unfold cv; wkr) : RQ Tr e.base u (Q b e m a) 0x51c [] (viewX e m a j)
    0x55c [] (regsOf (cv e m a ++ [(24, ofN j)])) _ _)
  obtain ⟨s, g1, st⟩ := R.1 (placed_of_chg adm h.mem.auth h.mem.chg) u st0
  have hsm : s.mem = u.mem := st.mem
  have hq : AtCq b e m a F1 c0 j false 0x55c s := by
    refine ⟨st.pc, Regs9.ofSt st rfl rfl h.regs, st.known 24 _ rfl, by rw [hsm]; exact h.mem, hj,
      by rw [hsm]; exact h.pslot, by rw [hsm]; exact h.front, ?_⟩
    have hi := h.inv
    have hb0 : (mm m a).testBit j = false := by
      cases hh : (mm m a).testBit j
      · rfl
      · have := (testBit_iff _ _).mp hh; omega
    rw [closeRun_step hj, hb0, if_neg (by decide), if_neg (by decide)] at hi
    rw [hsm]; exact hi
  obtain ⟨v, A5, g5, q5, P5, m5⟩ := closeTailLx adm hq
  refine ⟨v, _, ((Seg.lift h.mem.auth g1).trans g5).cast rfl (by rfl) rfl, ?_, P5, fun i hi => by rw [m5, hsm]⟩
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact R.2 x hx
  · exact q5 x hx

theorem exitLoopLx (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (hlt : lo m a < cnt m a)
    {r0 : Frontier × ByteArray} {u : CPU} (h : AtL b e m a r0 (mm m a) u) :
    ∃ v A, Seg e.base e.cpu.mem u 0 v 0 A 3 [] ∧ (∀ x ∈ A, Q b e m a x) ∧
      AtC b e m a (Fm m a u.mem) (closeRun (Fm m a u.mem) (mm m a) (dp m a) 0 false (Hm m a u.mem)) 0 false v ∧
      ∀ i < 80, v.mem.read8 (addr (a.level + i)) = u.mem.read8 (addr (a.level + i)) := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have hmm := mm_lt ent
  have st0 : St Tr e.base u 0x4a0 [] (regsOf (cv e m a ++ [(24, ofN (mm m a))])) u :=
    stOf h.pc (cvk_holds h.regs h.k24)
  have B : RQ Tr e.base u (Q b e m a) 0x4a0 [] (regsOf (cv e m a ++ [(24, ofN (mm m a))])) 0x50c []
      (regsOf (cv e m a ++ [(24, ofN (mm m a))])) [.fetch (e.base + ofN 0x4a0) 4] 1 :=
    q1 hf (brT (c := .geu) (vx := ofN (mm m a)) (vy := ofN (mm m a)) at_a0 (by imgS) (by decide) rfl rfl
      (by rw [tk_geu hmm hmm]; exact decide_eq_true (Nat.le_refl _)) (by decide))
  have C := (B.trans (q2 hf (storeZ at_10c (by imgS) (by decide) rfl (loc_al adm.spAligned big 0x8 (by decide) (by decide))
      (loc_perm adm hb h.mem.auth 0x8 (by decide)).2) (loc_q adm hb 0x8 (by decide)).2)).trans
    (q1 hf (liR at_10e (by imgS) (by decide) rfl (by decide)))
  obtain ⟨v, g, stv⟩ := C.1 (placed_of_chg adm h.mem.auth h.mem.chg) u st0
  have hvm : v.mem = writes u.mem [(sp1 e + 0x8, 0)] := stv.mem
  have hW := locW adm hb 0x8 0 (by decide)
  refine ⟨v, _, (Seg.lift h.mem.auth g), C.2, ⟨stv.pc, Regs9.ofSt' stv (by unfold cv; wkr) rfl rfl h.regs,
    stv.known 24 _ rfl, ?_, Nat.zero_le _, ?_, by rw [hvm, Fm_keepS ent adm hW], by rw [hvm, Hm_keepS ent adm hW]⟩, fun i hi => by rw [hvm]; exact lvl_keepW ent adm hW i hi⟩
  · have au := LocalCallL.Auth.trans h.mem.auth stv.auth
    rw [hvm] at au ⊢
    exact memOk_loc ent hlt adm hb h.mem 0x8 (by decide) (by decide) (by decide) _ au
  · rw [hvm]
    exact Ssz.RISCV64.Mem.writes_read64_at u.mem [] [] _ _ (fun w hw => absurd hw List.not_mem_nil)

theorem pathEndLx (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) {F1 : Frontier} {c0 : Bool × ByteArray}
    {p : Bool} {u : CPU} (h : AtC b e m a F1 c0 (dp m a) p u) :
    ∃ v A n, Seg e.base e.cpu.mem u 0 v 0 A n [] ∧ (∀ x ∈ A, Q b e m a x) ∧ n ≤ 14 ∧ AtE b e m a v ∧
      rootAt (fun q => v.mem.read8 q) a.out = (if p then Hm m a u.mem else F1 (dp m a)) ∧
      ∀ i < 80, v.mem.read8 (addr (a.level + i)) = u.mem.read8 (addr (a.level + i)) := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have spA := adm.spAligned
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have F := facts ent adm
  have d64 := F.d64
  have LY := lay ent
  have eS : sz m a = workSize m a.work := rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -⟩ := id ent
  unfold Apart at h11
  have st0 : St Tr e.base u 0x510 [] (regsOf (cv e m a ++ [(24, ofN (dp m a))])) u :=
    stOf h.pc (cvk_holds h.regs h.j24)
  have B : RQ Tr e.base u (Q b e m a) 0x510 [] (regsOf (cv e m a ++ [(24, ofN (dp m a))])) 0x560 []
      (regsOf (cv e m a ++ [(24, ofN (dp m a))])) [.fetch (e.base + ofN 0x510) 4] 1 :=
    q1 hf (brT (c := .geu) (vx := ofN (dp m a)) (vy := ofN (dp m a)) at_110 (by imgS) (by decide) rfl rfl
      (by rw [tk_geu (by omega) (by omega)]; exact decide_eq_true (Nat.le_refl _)) (by decide))
  have C := B.trans (q2 hf (load at_160 (by imgS) (by decide) rfl (by decide) rfl (loc_al spA big 0x8 (by decide) (by decide))
      (loc_perm adm hb h.mem.auth 0x8 (by decide)).1 h.pslot) (loc_q adm hb 0x8 (by decide)).1)
  have hpl := placed_of_chg adm h.mem.auth h.mem.chg
  have hD : ∀ q, Within a.out 32 q → writable m a q := fun q hq => Or.inl hq
  cases p with
  | true =>
    have C2 := C.trans (q1 hf (brT (c := .ne) (vx := pw true) (vy := 0) at_162 (by imgS) (by decide) rfl rfl (by decide)
      (T := 0x58e) (by decide)))
    obtain ⟨s, g1, st⟩ := C2.1 hpl u st0
    have hsm : s.mem = u.mem := st.mem
    have R9s : Regs9 e m a s := Regs9.ofSt' st (by unfold cv; wkr) rfl rfl h.regs
    obtain ⟨t, A3, g3, q3, tpc, treg, tau, tchg, tkeep, troot⟩ := copyStep adm st.pc (by imgS) (by decide)
      (src := 26) (dst := 22) (by decide) (by decide) at_18e at_192 at_196 at_19a at_19e at_1a2 at_1a6 at_1aa R9s.s10 R9s.s6
      (by omega) F.oF (by have := F.w8; omega) F.oA (by omega)
      (fun q hq => Or.inr (inWork ent (hN_in ent).1 (hN_in ent).2 hq)) hD
      (LocalCallL.Auth.trans h.mem.auth st.auth) (by rw [hsm]; exact h.mem.chg)
    refine ⟨t, _, _, (Seg.lift h.mem.auth g1).trans g3, ?_, by omega,
      atE_of ent adm hb (Regs9.copy R9s treg) (by rw [hsm]; exact h.mem) (by rw [tpc]) tau tchg tkeep, ?_,
      fun i hi => by rw [lv_keepOut ent adm tkeep i hi, hsm]⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · exact C2.2 x hx
      · exact q3 x hx
    · rw [troot, hsm]; rfl
  | false =>
    have C2 := (((C.trans (q1 hf (brF (c := .ne) (vx := pw false) (vy := 0) at_162 (by imgS) (by decide) rfl rfl
      (by decide)))).trans
      (q1 hf (slliR at_166 (by imgS) (by decide) rfl (by decide) rfl))).trans
      (q1 hf (addR at_16a (by imgS) (by decide) rfl (by decide) rfl rfl)))
    obtain ⟨s, g1, st⟩ := C2.1 hpl u st0
    have hsm : s.mem = u.mem := st.mem
    have R9s : Regs9 e m a s := Regs9.ofSt' st (by unfold cv; wkr) rfl rfl h.regs
    have r6 : s.reg 6 = ofN (fr a (dp m a)) := (st.known 6 _ rfl).trans (frv ent (Nat.le_refl _))
    have hfr := fr_in ent (Nat.le_refl (dp m a))
    have e1 : fr a (dp m a) = a.work + 8 + 32 * dp m a := rfl
    obtain ⟨t, A3, g3, q3, tpc, treg, tau, tchg, tkeep, troot⟩ := copyStep adm st.pc (by imgS) (by decide)
      (src := 6) (dst := 22) (by decide) (by decide) at_16c at_170 at_174 at_178 at_17c at_180 at_184 at_188 r6 R9s.s6
      (by omega) F.oF (by have := F.w8; omega) F.oA (by omega)
      (fun q hq => Or.inr (inWork ent hfr.1 hfr.2 hq)) hD
      (LocalCallL.Auth.trans h.mem.auth st.auth) (by rw [hsm]; exact h.mem.chg)
    have R9t := Regs9.copy R9s treg
    have st1 : St Tr e.base t (0x56c + 32) [] (regsOf (cv e m a)) t := stOf tpc (cv_holds R9t)
    have J : RQ Tr e.base t (Q b e m a) (0x56c + 32) [] (regsOf (cv e m a)) 0x5ae [] (regsOf (cv e m a))
        [.fetch (e.base + ofN (0x56c + 32)) 2] 1 :=
      q1 hf (jumpR at_18c (by imgS) (by decide) (T := 0x5ae) (by decide))
    obtain ⟨v, g4, stv⟩ := J.1 (placed_of_chg adm tau tchg) t st1
    have hvm : v.mem = t.mem := stv.mem
    have atE := atE_of ent adm hb (s := s) (t := v) (Regs9.ofSt' stv (by unfold cv; wkr) rfl rfl R9t)
      (by rw [hsm]; exact h.mem) stv.pc (by rw [hvm]; exact tau) (by rw [hvm]; exact tchg)
      (fun q hq => by rw [hvm]; exact tkeep q hq)
    refine ⟨v, _, _, ((Seg.lift h.mem.auth g1).trans g3).trans (Seg.lift tau g4), ?_, by omega, atE, ?_,
      fun i hi => by rw [hvm, lv_keepOut ent adm tkeep i hi, hsm]⟩
    · intro x hx
      rcases List.mem_append.mp hx with hx | hx
      · rcases List.mem_append.mp hx with hx | hx
        · exact C2.2 x hx
        · exact q3 x hx
      · exact J.2 x hx
    · show rootAt (fun q => v.mem.read8 q) a.out = F1 (dp m a)
      rw [hvm, troot, hsm, ← h.front, Fm_at (Nat.le_refl _)]

theorem pathZeroLx (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (hle : cnt m a ≤ lo m a) {s : CPU}
    (st : St Tr e.base e.cpu 0x42c (enterWrites e.cpu) (viewB e m a) s) :
    ∃ u A, Seg e.base e.cpu.mem s 0 u 0 A 13 [] ∧ (∀ x ∈ A, Q b e m a x) ∧ AtFin b e m a u ∧
      ∀ i < 80, u.mem.read8 (addr (a.level + i)) = m (addr (a.level + i)) := by
  have F := facts ent adm
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := F.sp; omega
  have hx := ent.1
  have zF : ctxZero m a.ctx + 65 * 32 ≤ 2 ^ 64 := hx.2.2.2.2.2.2.1.1
  have zA : ctxZero m a.ctx % 8 = 0 := (Ssz.Proofs.Reference.CallSite.SubtreeCall.extraOf ent).2.1
  have hZT := hx.2.2.2.2.2.2.1.2
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12, h13, -, -, -, h17, -⟩ := id ent
  have oZ := h17.2.2.2
  obtain ⟨A1, R1⟩ := zeroPre ent adm hb hle
  obtain ⟨s1, g1, st1⟩ := R1.1 adm.placed s st
  have k6 : s1.reg 6 = ofN (ctxZero m a.ctx + 32 * dp m a) := by
    rw [st1.known 6 _ rfl, shl5 F.d64, add_ofN (by have := F.d64; omega)]
  have k22 : s1.reg 22 = ofN a.out := st1.known 22 _ rfl
  have d64 := F.d64
  have chg1 : Chg b e (writable m a) m s1.mem := by
    rw [st1.mem]; exact Chg.writes (Chg.entry adm) (enter_stack adm hb)
  obtain ⟨t, A2, g2, q2, tpc, treg, tau, tchg, tkeep, troot⟩ := copyStep adm st1.pc (by imgS) (by decide)
    (by decide) (by decide) at_3a at_3e at_42 at_46 at_4a at_4e at_52 at_56 k6 k22 (by omega) F.oF
    (by omega) F.oA (by unfold Apart at oZ; omega)
    (fun p hp => Or.inl (Or.inl (Or.inr (Or.inr (Or.inr (by unfold Within at hp ⊢; omega))))))
    (fun p hp => Or.inl hp) (st1.auth) chg1
  have stJ : St Tr e.base t (0x43a + 32) [] (regsOf [(2, sp1 e)]) t := stOf tpc (by
    simp only [List.mem_singleton, forall_eq]
    exact ⟨by decide, (treg 2 (by decide) (by decide)).trans (st1.known 2 _ rfl)⟩)
  obtain ⟨u, g3, st3⟩ := (jumpR (c0 := t) (W := []) (R := regsOf [(2, sp1 e)]) (T := 0x5ae) at_5a (by imgS) (by decide)
    (by decide)) (placed_of_chg adm tau tchg) t stJ
  -- every byte off `out` and the stack keeps its entry value
  have keep : ∀ p, ¬Within a.out 32 p → ¬Machine.stack b e p → u.mem.read8 p = m p := by
    intro p h1 h2
    rw [st3.mem]
    show t.mem.read8 p = m p
    rw [tkeep p h1, st1.mem, writes_keep_stack (enter_stack adm hb) h2, adm.memory]
  refine ⟨u, A1 ++ (A2 ++ [_]), ((Seg.lift (Ssz.RISCV64.Bytes.Auth.refl _) g1).trans
    (g2.trans (Seg.lift tau g3))).cast rfl (by omega) rfl, ?_, ⟨st3.pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, fun i hi => keep _ (lv_apartOut ent adm hi) (lv_notStack ent adm hi)⟩
  · intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | hx | hx
    · exact R1.2 x hx
    · exact q2 x hx
    · subst hx; exact Footprint.ok_fetch _ _
  · exact st3.known 2 _ rfl
  · rw [st3.frame 8 rfl, treg 8 (by decide) (by decide), st1.frame 8 rfl]
  · rw [st3.frame 27 rfl, treg 27 (by decide) (by decide), st1.frame 27 rfl]
  · intro k hk
    rw [st3.mem]
    show t.mem.read64 _ = _
    rw [Ssz.RISCV64.Bytes.read64_eq s1.mem t.mem _ (fun i hi => tkeep _ (fun hw =>
      wr_notStack adm (Or.inl hw) (frame_stack (by omega) (slot_frame big hk hi)))), st1.mem]
    exact Ssz.RISCV64.FrameMacros.enter_read64 _ _ (by omega) hk
  · rw [st3.mem]; exact tau
  · rw [st3.mem]; exact tchg
  · refine ⟨rfl, ?_, ?_, ?_⟩
    · rw [show (fun p => u.mem.read8 p) = (fun p => t.mem.read8 p) by rw [st3.mem]; rfl, troot]
      have h0 : rootAt (fun p => s1.mem.read8 p) (ctxZero m a.ctx + 32 * dp m a) =
          rootAt m (ctxZero m a.ctx + 32 * dp m a) := by
        apply Ssz.Proofs.Reference.Frame.rootAt_same
        intro i hi
        have hw : Within (ctxZero m a.ctx) (65 * 32) (addr (ctxZero m a.ctx + 32 * dp m a + i)) :=
          by unfold Within addr; rw [toNat_of (by omega)]; omega
        show s1.mem.read8 _ = m _
        rw [st1.mem, writes_keep_stack (enter_stack adm hb)
          (rd_notStack adm (Or.inl (Or.inr (Or.inr (Or.inr hw))))), adm.memory]
      rw [h0]
      show bytesAt m _ 32 = _
      rw [hZT _ d64]
      unfold Ssz.Reference.subtreeRoot
      exact (Ssz.Proofs.Reference.SubtreeWalk.t_zero _ _ _ _ hle).symm
    · rw [Ssz.Proofs.Reference.Frame.levelAt_same (m := m) (fun i hi => ?_)]
      · exact ent.2.1.2
      · have lF := F.lF
        have hw : Within a.level 96 (addr (a.level + i)) := within_addr _ _ _ (by omega) (by omega)
        refine keep _ (fun ho => ?_) (rd_notStack adm (Or.inr (Or.inl hw)))
        unfold Apart levelSize at h13; unfold Within at ho hw; omega
    · apply Ssz.Proofs.Reference.Frame.u64At_same (m := m)
      intro i hi
      have LY := lay ent
      have eS : sz m a = workSize m a.work := rfl
      have hw : Within a.work (workSize m a.work) (addr (a.work + i)) := within_addr _ _ _ (by omega) (by omega)
      refine keep _ (fun ho => ?_) (wr_notStack adm (Or.inr (Or.inl hw)))
      obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, -⟩ := id ent
      unfold Apart at h11; unfold Within at ho hw; omega

/-- The end state with the epilogue: the final state keeps the memory. -/
theorem finishM (adm : Adm b e m a) (hb : 128 ≤ b) {u : CPU} (h : AtFin b e m a u) :
    ∃ t, Done e.base u t (finAcc e.base (e.cpu.reg 2)) 14 [] ∧ t.mem = u.mem := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have canR : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canRead (e.cpu.reg 2 - BitVec.ofNat 64 j) 1 = true :=
    fun j h0 hj => (adm.stackPerm _ (stack_below j h0 (by omega) big rfl)).1
  obtain ⟨t, d, tpc, t2, tk, t10, tx, tm⟩ := fin (base := e.base) adm.placed h.auth h.pc (e.cpu.reg 2) h.sp (by omega)
    adm.spAligned canR
  exact ⟨t, d, tm⟩

end

end Ssz.RISCV64.ssz_subtree_root
