import SszProofs.RISCV64.ssz_subtree_root.PubLoopT

/-! `ssz_subtree_root`: copies of the closing blocks with a hash call (`closeCallT`, `closeAT`,
`closeBT`, `closeCT`): the call's callee run, its arguments and the pieces around it. -/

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
open Ssz.Reference (Frontier leafLoop leafTurn mergeRun setSlot hashPair closeRun)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.VL
open Ssz.RISCV64.ssz_subtree_root.Listed

local notation "ofN" => BitVec.ofNat 64

extract_lists closeJump as closeJump_x
extract_lists closeTail as closeTail_x

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

theorem closeCallT (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 576 ≤ b) (hlt : lo m a < cnt m a)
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
        (Machine.calleeName e.base (routineBase e.base Image.ssz_hash_pair) :: Machine.calls e.base trace) ∧
      (∀ i < 80, out.mem.read8 (addr (a.level + i)) = s.mem.read8 (addr (a.level + i))) ∧ AtCq b e m a F1 c0 j p (N + 4) out := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  obtain ⟨out, ec, trace, heb, hsp, admc, hE, hsha, hrun, g, lv80, P, hroot⟩ := hashCallT ent adm hb hlt pc listed hN' even target R9 M hl hr
    r10 r11 r12 r13
  refine ⟨out, ec, trace, heb, hsp, admc, hE, hsha, hrun, g, lv80, ⟨pc4 P.pc pc, P.regs, (P.saved 24 (by decide)).trans j24, P.mem, hj, ?_,
    ?_, ?_⟩⟩
  · rw [← ps]
    exact Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => P.frame _ (loc_frame big 0x8 (by decide) hi))
  · rw [Fm_congr P.front, fr1]
  · show closeRun F1 (mm m a) (dp m a) (j + 1) p (rootAt _ (hN m a)) = c0
    rw [hroot]; exact hc


theorem closeAT (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 576 ≤ b) (hlt : lo m a < cnt m a)
    {F1 : Frontier} {c0 : Bool × ByteArray} {j : Nat} {u : CPU} (h : AtC b e m a F1 c0 j false u) (hj : j < dp m a)
    (hbit : mm m a / 2 ^ j % 2 = 1) :
    ∃ (s out v : CPU) (ec : Env) (trace : List Event) (left right Npc : Nat) (A1 : List Access) (n1 : Nat)
      (A3 : List Access) (n3 : Nat), ec.base = e.base ∧ ec.cpu.reg 2 = sp1 e ∧
      ssz_hash_pair.Adm ec (fun p => s.mem.read8 p) (hashArgs m a left right) ∧
      Ssz.Contract.HashPair.entry (fun p => s.mem.read8 p) (hashArgs m a left right) ∧
      Ssz.Contract.HashPair.sha (fun p => s.mem.read8 p) (hashArgs m a left right) = ctxSha m a.ctx ∧
      runCall e.base ec.cpu 0 trace.length = some (out, trace) ∧
      s.pc = e.base + ofN Npc ∧ Seg e.base e.cpu.mem u 0 s 0 A1 n1 [] ∧
      Seg e.base e.cpu.mem s 0 out 0 ([.fetch s.pc 4] ++ Machine.accesses trace) (1 + trace.length)
        (Machine.calleeName e.base (routineBase e.base Image.ssz_hash_pair) :: Machine.calls e.base trace) ∧
      Seg e.base e.cpu.mem out 0 v 0 A3 n3 [] ∧ AtC b e m a F1 c0 (j + 1) true v ∧
      (∀ i < 80, v.mem.read8 (addr (a.level + i)) = u.mem.read8 (addr (a.level + i))) := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have spA := adm.spAligned
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have d64 := depth_le64 ent
  have hmm := mm_lt ent
  have hx := ent.1
  have c40 := ctx_rd ent (o := 40) (by omega)
  have e40 : (ofN a.ctx + 0x28 : Addr) = ofN (a.ctx + 40) := by rw [BitVec.ofNat_add]; rfl
  obtain ⟨A1, R1⟩ := closeTest (b := b) (u := u) ent hj
  have st0 : St Tr e.base u 0x5c0 [] (regsOf (cv e m a ++ [(24, ofN j)])) u := stOf h.pc (cvk_holds h.regs h.j24)
  have rvz : (writes u.mem []).read64 (ofN a.ctx + 0x28) = ofN (ctxZero m a.ctx) := zero_rd ent adm h.mem.chg
  have B : RQ Tr e.base u (Q b e m a) 0x5cc [] (viewX e m a j) 0x5d0 [] (viewX e m a j)
      [.fetch (e.base + ofN 0x5cc) 4] 1 :=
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
    (q1 hf (jumpR at_136 (by imgS) (by decide) (T := 0x5ea) (by decide)))).trans
    (q1 hf (mvR at_13a (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_13c (by imgS) (by decide) rfl (by decide) rfl))
  have R := R1.trans (RQ.weaken C2 (by unfold viewA cv; wkr) : RQ Tr e.base u (Q b e m a) 0x5cc [] (viewX e m a j)
    0x5ee ([] ++ [(sp1 e + 0x8, 0x1)]) (viewA e m a j) _ _)
  obtain ⟨s, g1, st⟩ := R.1 (placed_of_chg adm h.mem.auth h.mem.chg) u st0
  have st' : St Tr e.base u 0x5ee [(sp1 e + 0x8, 0x1)] (regsOf (cv e m a ++ [(24, ofN j), (10, ofN a.ctx),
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
  obtain ⟨out, ec, trace, heb, hsp, admc, hE, hsha, hrun, g3, lv80, P⟩ := closeCallT ent adm hb hlt (F1 := F1) (c0 := c0) (N := 0x5ee) (p := true) st'.pc at_13e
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
  obtain ⟨w, g4, q4, P4, M4⟩ := closeJump_x adm P
  obtain ⟨v, g5, q5, P5, M5⟩ := closeTail_x adm P4
  exact ⟨s, out, v, ec, trace, _, _, _, _, _, _, _, heb, hsp, admc, hE, hsha, hrun, st.pc, Seg.lift h.mem.auth g1, g3,
    (g4.trans g5), P5, fun i hi => by
      rw [M5, M4, lv80 i hi, hsm, lvl_keepW ent adm (locW adm (by omega) 0x8 _ (by decide)) i hi]⟩

theorem closeBT (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 576 ≤ b) (hlt : lo m a < cnt m a)
    {F1 : Frontier} {c0 : Bool × ByteArray} {j : Nat} {u : CPU} (h : AtC b e m a F1 c0 j true u) (hj : j < dp m a)
    (hbit : mm m a / 2 ^ j % 2 = 1) :
    ∃ (s out v : CPU) (ec : Env) (trace : List Event) (left right Npc : Nat) (A1 : List Access) (n1 : Nat)
      (A3 : List Access) (n3 : Nat), ec.base = e.base ∧ ec.cpu.reg 2 = sp1 e ∧
      ssz_hash_pair.Adm ec (fun p => s.mem.read8 p) (hashArgs m a left right) ∧
      Ssz.Contract.HashPair.entry (fun p => s.mem.read8 p) (hashArgs m a left right) ∧
      Ssz.Contract.HashPair.sha (fun p => s.mem.read8 p) (hashArgs m a left right) = ctxSha m a.ctx ∧
      runCall e.base ec.cpu 0 trace.length = some (out, trace) ∧
      s.pc = e.base + ofN Npc ∧ Seg e.base e.cpu.mem u 0 s 0 A1 n1 [] ∧
      Seg e.base e.cpu.mem s 0 out 0 ([.fetch s.pc 4] ++ Machine.accesses trace) (1 + trace.length)
        (Machine.calleeName e.base (routineBase e.base Image.ssz_hash_pair) :: Machine.calls e.base trace) ∧
      Seg e.base e.cpu.mem out 0 v 0 A3 n3 [] ∧ AtC b e m a F1 c0 (j + 1) true v ∧
      (∀ i < 80, v.mem.read8 (addr (a.level + i)) = u.mem.read8 (addr (a.level + i))) := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have spA := adm.spAligned
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have d64 := depth_le64 ent
  have hmm := mm_lt ent
  obtain ⟨A1, R1⟩ := closeTest (b := b) (u := u) ent hj
  have st0 : St Tr e.base u 0x5c0 [] (regsOf (cv e m a ++ [(24, ofN j)])) u := stOf h.pc (cvk_holds h.regs h.j24)
  have B : RQ Tr e.base u (Q b e m a) 0x5cc [] (viewX e m a j) 0x5d0 [] (viewX e m a j)
      [.fetch (e.base + ofN 0x5cc) 4] 1 :=
    q1 hf (brF (c := .eq) (vx := Alu.eval .srl (ofN (mm m a)) (ofN j) &&& 0x1) (vy := 0) at_11c (by imgS) (by decide)
      rfl rfl (by rw [bitv hmm (by omega), tk_eq0 (bit_lt _ j)]; exact decide_eq_false (by omega)))
  have C := ((((((B.trans (q1 hf (slliR at_120 (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (addR at_124 (by imgS) (by decide) rfl (by decide) rfl rfl))).trans
    (q2 hf (load at_128 (by imgS) (by decide) rfl (by decide) rfl (loc_al spA big 0x8 (by decide) (by decide))
      (loc_perm adm (by omega) h.mem.auth 0x8 (by decide)).1 h.pslot) (loc_q adm (by omega) 0x8 (by decide)).1)).trans
    (q1 hf (brT (c := .ne) (vx := pw true) (vy := 0) at_12a (by imgS) (by decide) rfl rfl (by decide)
      (T := 0x5e8) (by decide)))).trans
    (q1 hf (mvR at_138 (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_13a (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_13c (by imgS) (by decide) rfl (by decide) rfl))
  have R := R1.trans (RQ.weaken C (by unfold viewB2 cv; wkr) : RQ Tr e.base u (Q b e m a) 0x5cc [] (viewX e m a j)
    0x5ee [] (viewB2 e m a j) _ _)
  obtain ⟨s, g1, st⟩ := R.1 (placed_of_chg adm h.mem.auth h.mem.chg) u st0
  have st' : St Tr e.base u 0x5ee [] (regsOf (cv e m a ++ [(24, ofN j), (10, ofN a.ctx),
      (11, ofN (a.work + 8) + ofN j <<< (5 : BitVec 6).toNat), (12, ofN (hN m a)), (13, ofN (hN m a))])) s := st
  have hsm : s.mem = u.mem := st'.mem
  have hjd : j ≤ dp m a := by omega
  obtain ⟨out, ec, trace, heb, hsp, admc, hE, hsha, hrun, g3, lv80, P⟩ := closeCallT ent adm hb hlt (F1 := F1) (c0 := c0) (N := 0x5ee)
    (p := true) st'.pc at_13e (by imgS) (by decide) (by decide) (Regs9.ofSt st' rfl rfl h.regs) (by rw [hsm]; exact h.mem)
    (st'.known 24 _ rfl) hj (by rw [hsm]; exact h.pslot) (by rw [hsm]; exact h.front) (left := fr a j)
    (right := hN m a) (Or.inl ⟨j, hjd, rfl⟩) (Or.inr (Or.inl rfl)) (st'.known 10 _ rfl)
    ((st'.known 11 _ rfl).trans (frv' ent hjd)) (st'.known 12 _ rfl) (st'.known 13 _ rfl) (by
      have hF : rootAt (fun q => s.mem.read8 q) (fr a j) = F1 j := by rw [← h.front, Fm_at hjd, hsm]
      rw [hF]
      have hi := h.inv
      rw [closeRun_step hj, if_pos ((testBit_iff _ _).mpr hbit), if_pos rfl] at hi
      rw [hsm]; exact hi)
  obtain ⟨w, g4, q4, P4, M4⟩ := closeJump_x adm P
  obtain ⟨v, g5, q5, P5, M5⟩ := closeTail_x adm P4
  exact ⟨s, out, v, ec, trace, _, _, _, _, _, _, _, heb, hsp, admc, hE, hsha, hrun, st.pc, Seg.lift h.mem.auth g1, g3,
    (g4.trans g5), P5, fun i hi => by rw [M5, M4, lv80 i hi, hsm]⟩

theorem closeCT (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 576 ≤ b) (hlt : lo m a < cnt m a)
    {F1 : Frontier} {c0 : Bool × ByteArray} {j : Nat} {u : CPU} (h : AtC b e m a F1 c0 j true u) (hj : j < dp m a)
    (hbit : mm m a / 2 ^ j % 2 = 0) :
    ∃ (s out v : CPU) (ec : Env) (trace : List Event) (left right Npc : Nat) (A1 : List Access) (n1 : Nat)
      (A3 : List Access) (n3 : Nat), ec.base = e.base ∧ ec.cpu.reg 2 = sp1 e ∧
      ssz_hash_pair.Adm ec (fun p => s.mem.read8 p) (hashArgs m a left right) ∧
      Ssz.Contract.HashPair.entry (fun p => s.mem.read8 p) (hashArgs m a left right) ∧
      Ssz.Contract.HashPair.sha (fun p => s.mem.read8 p) (hashArgs m a left right) = ctxSha m a.ctx ∧
      runCall e.base ec.cpu 0 trace.length = some (out, trace) ∧
      s.pc = e.base + ofN Npc ∧ Seg e.base e.cpu.mem u 0 s 0 A1 n1 [] ∧
      Seg e.base e.cpu.mem s 0 out 0 ([.fetch s.pc 4] ++ Machine.accesses trace) (1 + trace.length)
        (Machine.calleeName e.base (routineBase e.base Image.ssz_hash_pair) :: Machine.calls e.base trace) ∧
      Seg e.base e.cpu.mem out 0 v 0 A3 n3 [] ∧ AtC b e m a F1 c0 (j + 1) true v ∧
      (∀ i < 80, v.mem.read8 (addr (a.level + i)) = u.mem.read8 (addr (a.level + i))) := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have spA := adm.spAligned
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have d64 := depth_le64 ent
  have hmm := mm_lt ent
  have hx := ent.1
  have c40 := ctx_rd ent (o := 40) (by omega)
  have e40 : (ofN a.ctx + 0x28 : Addr) = ofN (a.ctx + 40) := by rw [BitVec.ofNat_add]; rfl
  obtain ⟨A1, R1⟩ := closeTest (b := b) (u := u) ent hj
  have st0 : St Tr e.base u 0x5c0 [] (regsOf (cv e m a ++ [(24, ofN j)])) u := stOf h.pc (cvk_holds h.regs h.j24)
  have rvz : (writes u.mem []).read64 (ofN a.ctx + 0x28) = ofN (ctxZero m a.ctx) := zero_rd ent adm h.mem.chg
  have B : RQ Tr e.base u (Q b e m a) 0x5cc [] (viewX e m a j) 0x5f4 [] (viewX e m a j)
      [.fetch (e.base + ofN 0x5cc) 4] 1 :=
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
  have R := R1.trans (RQ.weaken C2 (by unfold viewC2 cv; wkr) : RQ Tr e.base u (Q b e m a) 0x5cc [] (viewX e m a j)
    0x608 [] (viewC2 e m a j) _ _)
  obtain ⟨s, g1, st⟩ := R.1 (placed_of_chg adm h.mem.auth h.mem.chg) u st0
  have st' : St Tr e.base u 0x608 [] (regsOf (cv e m a ++ [(24, ofN j), (10, ofN a.ctx), (11, ofN (hN m a)),
      (12, ofN (ctxZero m a.ctx) + ofN j <<< (5 : BitVec 6).toNat), (13, ofN (hN m a))])) s := st
  have hsm : s.mem = u.mem := st'.mem
  have hjd : j ≤ dp m a := by omega
  have Ms : MemOk b e m a s.mem := by rw [hsm]; exact h.mem
  have hZ : rootAt (fun q => s.mem.read8 q) (ctxZero m a.ctx + 32 * j) = EthLib.Serialization.Ssz.zeroSubtree j :=
    zero_root ent ⟨l0agree ent adm Ms.chg⟩ j (by omega)
  obtain ⟨out, ec, trace, heb, hsp, admc, hE, hsha, hrun, g3, lv80, P⟩ := closeCallT ent adm hb hlt (F1 := F1) (c0 := c0) (N := 0x608)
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
  obtain ⟨v, g5, q5, P5, M5⟩ := closeTail_x adm P
  exact ⟨s, out, v, ec, trace, _, _, _, _, _, _, _, heb, hsp, admc, hE, hsha, hrun, st.pc, Seg.lift h.mem.auth g1, g3,
    g5, P5, fun i hi => by rw [M5, lv80 i hi, hsm]⟩

end

end Ssz.RISCV64.ssz_subtree_root
