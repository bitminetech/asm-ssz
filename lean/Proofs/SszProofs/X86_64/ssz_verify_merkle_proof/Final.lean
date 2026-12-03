import SszProofs.X86_64.ssz_verify_merkle_proof.Exit

/-! The four whole runs of `ssz_verify_merkle_proof`: index 0, depth 0, branch length,
and the success path through the loop. Each is a finished run from the entry with
its accesses, length, status and final memory. -/
namespace Ssz.X86_64.ssz_verify_merkle_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.VerifyMerkleProof Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

theorem e81_one : listed vmp 367 [e81] = true := by decide +kernel
theorem j81_one : listed vmp 372 [j81] = true := by decide +kernel
theorem e82_one : listed vmp 374 [e82] = true := by decide +kernel
theorem j82_one : listed vmp 379 [j82] = true := by decide +kernel

/-- A finished run from the entry. -/
structure Final (e : Env) (m : Bytes) (a : Args) (f : Cpu) (trace : List (Val × Instr)) (A : List DataAccess)
    (n c : Nat) : Prop where
  run : Ssz.X86_64.Run e.link e.cpu trace f
  closes : Machine.closes 0 trace = true
  acc : accessList (observe e.cpu (trace.map Prod.snd)) = A
  len : trace.length = n
  depth : ∀ x ∈ observe e.cpu (trace.map Prod.snd), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 704
  calls : ∀ c ∈ Machine.calls e.link (observe e.cpu (trace.map Prod.snd)), c = "crypto_sha256"
  ncalls : (Machine.calls e.link (observe e.cpu (trace.map Prod.snd))).length = c
  safe : Safe e m a A
  returned : Returned e f

/-- The accesses of `ret`. -/
def retAcc (sp : Val) : List DataAccess := [⟨false, sp, 8⟩]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem enter_safe : Safe e m a (enterAcc (e.cpu.regs.get .rsp)) := by
  have room := h.room
  intro acc hacc j hj
  left
  have st (k : Nat) (hk : 8 ≤ k ∧ k ≤ 48) (hj : j < 8) :
      stack e (e.cpu.regs.get .rsp - BitVec.ofNat 64 k + BitVec.ofNat 64 j) := by
    rw [h.rsp_sub k (by omega), ← BitVec.ofNat_add, h.stack_iff, toNat_ofNat_lt (by omega)]; omega
  simp only [enterAcc, List.mem_cons, List.not_mem_nil, or_false] at hacc
  rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hj ⊢
  · exact st 8 (by omega) hj
  · exact st 16 (by omega) hj
  · exact st 24 (by omega) hj
  · exact st 32 (by omega) hj
  · exact st 40 (by omega) hj
  · exact st 48 (by omega) hj

theorem ret_safe : Safe e m a (retAcc (e.cpu.regs.get .rsp)) := by
  have room := h.room
  intro acc hacc j hj
  simp only [retAcc, List.mem_cons, List.not_mem_nil, or_false] at hacc
  subst hacc
  simp only at hj ⊢
  left
  rw [h.stack_iff, BitVec.toNat_add, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega

theorem read_safe (x : Nat) (hx : ∀ j < 8, readable m a (BitVec.ofNat 64 (x + j))) :
    Safe e m a [⟨false, BitVec.ofNat 64 x, 8⟩] := by
  intro acc hacc j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
  subst hacc
  simp only [Bool.false_eq_true, if_false] at hj ⊢
  right; right; rw [← BitVec.ofNat_add]; exact hx j hj

/-- LEAVE and `ret` after a piece from the entry. -/
theorem finish {Z : Cpu} {tr : List (Val × Instr)} {A : List DataAccess} {n c : Nat}
    (pc : Piece e e.cpu Z tr A n c) (sf : Safe e m a A) (lZ : Z.ms = none) (pZ : Z.rip = pcAt e.link 386)
    (rZ : Z.regs.get .rsp = SP (e := e)) (sv : Saved e Z.mem) (tZ : TextLoaded e.link Z.mem) :
    ∃ f trace, Final e m a f trace (A ++ leaveAcc (SP (e := e)) ++ retAcc (e.cpu.regs.get .rsp)) (n + 8) c ∧
      (f.regs.get .rax) = Z.regs.get .rax ∧ f.mem = Z.mem := by
  obtain ⟨trL, pcL, sfL, lW, pW, rW, gW, aW, mW⟩ := h.leave_tail Z lZ pZ rZ sv tZ
  generalize hW : runBlock (leaveCode 0x88 7) Z = W at pcL lW pW rW gW aW mW
  have svW : Saved e W.mem := by rw [mW]; exact sv
  have tW : TextLoaded e.link W.mem := by rw [mW]; exact tZ
  obtain ⟨runR, pF, rF, gF, mF⟩ := h.ret_tail W lW pW rW svW tW
  have P := pc.append pcL
  refine ⟨_, tr ++ trL ++ [(W.rip, retI)], ⟨P.run.append runR, ?_, ?_, ?_, ?_, ?_, ?_, (sf.append sfL).append h.ret_safe, ?_⟩,
    by rw [gF .rax (by decide), aW], by rw [mF, mW]⟩
  · rw [P.closes]; rfl
  · rw [List.map_append, observe_append, Run.final P.run, accessList_append, P.acc]
    simp only [List.map_cons, List.map_nil, observe, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show accessOf retI W = _ from accessOf_ret _ _, rW]; rfl
  · rw [List.length_append, P.len]; rfl
  · intro x hx
    rw [List.map_append, observe_append, Run.final P.run] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact P.depth x hx
    · simp only [List.map_cons, List.map_nil, observe, List.mem_cons, List.not_mem_nil, or_false] at hx
      subst hx
      show (_ - W.regs.get .rsp).toNat ≤ 704
      rw [rW, show e.cpu.regs.get .rsp + 8 - e.cpu.regs.get .rsp = BitVec.ofNat 64 8 by bv_omega]; decide
  · intro c hc
    rw [List.map_append, observe_append, Run.final P.run, calls_append] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact P.calls c hc
    · simp [observe, Machine.calls, callName, retI] at hc
  · rw [List.map_append, observe_append, Run.final P.run, calls_append, List.length_append, P.ncalls]
    simp [observe, Machine.calls, callName, retI]
  · exact ⟨pF, rF, fun g hg => by
      rw [gF g (by simp [calleeSaved] at hg; rcases hg with rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
      exact gW g hg, ((P.run.append runR).df).trans h.adm.direction⟩

/-! ## The four paths -/

/-- Index 0. -/
theorem path_zero (g0 : gOf m a = 0) :
    ∃ f trace, Final e m a f trace (enterAcc (e.cpu.regs.get .rsp) ++ [⟨false, BitVec.ofNat 64 a.gindex, 8⟩] ++ [] ++ [] ++ [] ++
      leaveAcc (SP (e := e)) ++ retAcc (e.cpu.regs.get .rsp)) (7 + 2 + 1 + 1 + 1 + 8) 0 ∧
      (f.regs.get .rax) = BitVec.ofNat 64 Ssz.Status.NOT_A_GINDEX ∧ f.mem = F (e := e) := by
  obtain ⟨tr0, pc0⟩ := h.enter_piece
  obtain ⟨tr1, pc1⟩ := h.chk1_piece
  have pc2 := h.jz1_piece
  obtain ⟨l1, -, r1, -, -, m1, -⟩ := h.t1_facts
  have e2 := h.t2_eq
  rw [if_pos g0] at e2
  have l2 : (T2 (e := e)).ms = none := by rw [e2]; exact l1
  have t2 : TextLoaded e.link (T2 (e := e)).mem := by rw [e2]; simp only; rw [m1]; exact h.keep_text keep_F
  have r2 : (T2 (e := e)).regs.get .rsp = SP (e := e) := by rw [e2]; exact r1
  obtain ⟨pc3, l3, p3, a3, r3, m3⟩ := h.err_move _ l2 367 0x18 (by decide) e81_one (by rw [e2]) r2 t2
  obtain ⟨pc4, s4⟩ := h.err_jump _ l3 372 386 0xc (by omega) j81_one p3 (by decide) r3 (by rw [m3]; exact t2)
  have mZ : (X86.step ⟨.jmp (.rel 0xc), 2⟩ (X86.step ⟨.mov .d (.reg .rax) (.imm 0x18), 5⟩ (T2 (e := e)))).mem =
      F (e := e) := by rw [s4]; simp only; rw [m3, e2]; exact m1
  obtain ⟨f, trace, fin, ax, mf⟩ := h.finish (((((pc0.append pc1).append pc2).append pc3).append pc4).congr rfl rfl (c' := 0))
    ((((h.enter_safe.append (h.read_safe _ (fun j hj => h.readable_gindex j hj))).append (Safe.nil e m a)).append
      (Safe.nil e m a)).append (Safe.nil e m a))
    (by rw [s4]; exact l3) (by rw [s4]) (by rw [s4]; exact r3) (by rw [mZ]; exact saved_of_keep keep_F)
    (by rw [mZ]; exact h.keep_text keep_F)
  exact ⟨f, trace, fin, by rw [ax, s4]; exact a3, by rw [mf, mZ]⟩

/-- Depth 0. -/
theorem path_root (g0 : gOf m a ≠ 0) (d0 : Nat.log2 (gOf m a) = 0) :
    ∃ f trace, Final e m a f trace (enterAcc (e.cpu.regs.get .rsp) ++ [⟨false, BitVec.ofNat 64 a.gindex, 8⟩] ++ [] ++ [] ++
      [] ++ [] ++ [] ++ leaveAcc (SP (e := e)) ++ retAcc (e.cpu.regs.get .rsp)) (7 + 2 + 1 + 2 + 1 + 1 + 1 + 8) 0 ∧
      (f.regs.get .rax) = BitVec.ofNat 64 Ssz.Status.ROOT_HAS_NO_BRANCH ∧ f.mem = F (e := e) := by
  obtain ⟨tr0, pc0⟩ := h.enter_piece
  obtain ⟨tr1, pc1⟩ := h.chk1_piece
  have pc2 := h.jz1_piece
  obtain ⟨tr3, pc3⟩ := h.chk2_piece g0
  have pc4 := h.jz2_piece g0
  obtain ⟨l3, -, r3, -, -, -, m3, -⟩ := h.t3_facts g0
  have e4 := h.t4_eq g0
  rw [if_pos d0] at e4
  have l4 : (T4 (e := e)).ms = none := by rw [e4]; exact l3
  have t4 : TextLoaded e.link (T4 (e := e)).mem := by rw [e4]; simp only; rw [m3]; exact h.keep_text keep_F
  have r4 : (T4 (e := e)).regs.get .rsp = SP (e := e) := by rw [e4]; exact r3
  obtain ⟨pc5, l5, p5, a5, r5, m5⟩ := h.err_move _ l4 374 0x1d (by decide) e82_one (by rw [e4]) r4 t4
  obtain ⟨pc6, s6⟩ := h.err_jump _ l5 379 386 5 (by omega) j82_one p5 (by decide) r5 (by rw [m5]; exact t4)
  have mZ : (X86.step ⟨.jmp (.rel 5), 2⟩ (X86.step ⟨.mov .d (.reg .rax) (.imm 0x1d), 5⟩ (T4 (e := e)))).mem =
      F (e := e) := by rw [s6]; simp only; rw [m5, e4]; exact m3
  obtain ⟨f, trace, fin, ax, mf⟩ := h.finish (((((((pc0.append pc1).append pc2).append pc3).append pc4).append pc5).append pc6).congr rfl rfl (c' := 0))
    ((((((h.enter_safe.append (h.read_safe _ (fun j hj => h.readable_gindex j hj))).append (Safe.nil e m a)).append
      (Safe.nil e m a)).append (Safe.nil e m a)).append (Safe.nil e m a)).append (Safe.nil e m a))
    (by rw [s6]; exact l5) (by rw [s6]) (by rw [s6]; exact r5) (by rw [mZ]; exact saved_of_keep keep_F)
    (by rw [mZ]; exact h.keep_text keep_F)
  exact ⟨f, trace, fin, by rw [ax, s6]; exact a5, by rw [mf, mZ]⟩

/-- Branch length. -/
theorem path_length (g0 : gOf m a ≠ 0) (d0 : Nat.log2 (gOf m a) ≠ 0) (dl : dOf m a ≠ Nat.log2 (gOf m a)) :
    ∃ f trace, Final e m a f trace (enterAcc (e.cpu.regs.get .rsp) ++ [⟨false, BitVec.ofNat 64 a.gindex, 8⟩] ++ [] ++ [] ++
      [] ++ [⟨false, BitVec.ofNat 64 a.branch + 0x10, 8⟩] ++ [] ++ [] ++ leaveAcc (SP (e := e)) ++
      retAcc (e.cpu.regs.get .rsp)) (7 + 2 + 1 + 2 + 1 + 2 + 1 + 1 + 8) 0 ∧
      (f.regs.get .rax) = BitVec.ofNat 64 Ssz.Status.BRANCH_LENGTH ∧ f.mem = F (e := e) := by
  obtain ⟨tr0, pc0⟩ := h.enter_piece
  obtain ⟨tr1, pc1⟩ := h.chk1_piece
  have pc2 := h.jz1_piece
  obtain ⟨tr3, pc3⟩ := h.chk2_piece g0
  have pc4 := h.jz2_piece g0
  obtain ⟨tr5, pc5⟩ := h.chk3_piece g0 d0
  have pc6 := h.jne3_piece g0 d0
  obtain ⟨l5, -, r5, -, -, -, m5, -⟩ := h.t5_facts g0 d0
  have e6 := h.t6_eq g0 d0
  rw [if_pos dl] at e6
  have l6 : (T6 (e := e)).ms = none := by rw [e6]; exact l5
  have t6 : TextLoaded e.link (T6 (e := e)).mem := by rw [e6]; simp only; rw [m5]; exact h.keep_text keep_F
  have r6 : (T6 (e := e)).regs.get .rsp = SP (e := e) := by rw [e6]; exact r5
  obtain ⟨pc7, l7, p7, a7, r7, m7⟩ := h.err_move _ l6 381 0x1e (by decide) e83_listed (by rw [e6]) r6 t6
  have mZ : (X86.step ⟨.mov .d (.reg .rax) (.imm 0x1e), 5⟩ (T6 (e := e))).mem = F (e := e) := by
    rw [m7, e6]; exact m5
  have hdr : ∀ j < 8, readable m a (BitVec.ofNat 64 (a.branch + 16 + j)) := fun j hj => by
    rw [Nat.add_assoc]; exact h.readable_header _ (by omega)
  obtain ⟨f, trace, fin, ax, mf⟩ := h.finish
    ((((((((pc0.append pc1).append pc2).append pc3).append pc4).append pc5).append pc6).append pc7).congr rfl rfl (c' := 0))
    (((((((h.enter_safe.append (h.read_safe _ (fun j hj => h.readable_gindex j hj))).append (Safe.nil e m a)).append
      (Safe.nil e m a)).append (Safe.nil e m a)).append
        (by have := h.read_safe _ hdr; rwa [show BitVec.ofNat 64 (a.branch + 16) = BitVec.ofNat 64 a.branch + 0x10 from
          (ofNat_add_lit _ _).symm] at this)).append (Safe.nil e m a)).append (Safe.nil e m a))
    l7 (by rw [p7]) r7 (by rw [mZ]; exact saved_of_keep keep_F) (by rw [mZ]; exact h.keep_text keep_F)
  exact ⟨f, trace, fin, by rw [ax]; exact a7, by rw [mf, mZ]⟩

theorem init_safe : Safe e m a (initAcc (SP (e := e)) a.branch a.leaf) := by
  have room := h.room
  have lf := h.leafFits
  unfold initAcc
  refine (Safe.append ?_ ?_).append ?_
  · have := h.read_safe (a.branch + 8) (fun j hj => by rw [Nat.add_assoc]; exact h.readable_header _ (by omega))
    rwa [show BitVec.ofNat 64 (a.branch + 8) = BitVec.ofNat 64 a.branch + 8 from (ofNat_add_lit _ _).symm] at this
  · rw [h.sp_word 88 (by omega) (0x58 : Val) rfl]
    exact h.copyAcc_safe _ _ (fun j hj => h.stack_nat _ (by omega) (by omega))
      (fun j hj => Or.inr (h.readable_leaf j hj))
  · intro acc hacc j hj
    left
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl | rfl <;> simp only at hj ⊢
    · rw [← BitVec.ofNat_add]; exact h.stack_nat _ (by omega) (by omega)
    · rw [h.sp_word 8 (by omega) (8 : Val) rfl, ← BitVec.ofNat_add]; exact h.stack_nat _ (by omega) (by omega)
    · rw [h.sp_word 16 (by omega) (0x10 : Val) rfl, ← BitVec.ofNat_add]; exact h.stack_nat _ (by omega) (by omega)

set_option maxHeartbeats 2000000 in
/-- The success path. -/
theorem path_ok (g0 : gOf m a ≠ 0) (d0 : Nat.log2 (gOf m a) ≠ 0) (dl : dOf m a = Nat.log2 (gOf m a)) :
    ∃ f trace M, Final e m a f trace (enterAcc (e.cpu.regs.get .rsp) ++ [⟨false, BitVec.ofNat 64 a.gindex, 8⟩] ++ [] ++
      [] ++ [] ++ [⟨false, BitVec.ofNat 64 a.branch + 0x10, 8⟩] ++ [] ++ initAcc (SP (e := e)) a.branch a.leaf ++
      loopAcc (SP (e := e)) (bOf m a) (gOf m a) (shaAcc e.link (e.cpu.regs.get .rsp).toNat) (dOf m a) ++
      exitAcc (SP (e := e)) a.root a.valid ++ leaveAcc (SP (e := e)) ++ retAcc (e.cpu.regs.get .rsp))
      (7 + 2 + 1 + 2 + 1 + 2 + 1 + 17 + loopLen (gOf m a) (dOf m a) + 18 + 8) (dOf m a) ∧
      (f.regs.get .rax) = 0 ∧ Keep e M ∧
      f.mem = M.writeSize .q (BitVec.ofNat 64 a.valid)
        (validOf (decide (verifyClimb (gOf m a) 0 (leafOf m a) (nodesOf m a) = rootAt m a.root))) := by
  obtain ⟨tr0, pc0⟩ := h.enter_piece
  obtain ⟨tr1, pc1⟩ := h.chk1_piece
  have pc2 := h.jz1_piece
  obtain ⟨tr3, pc3⟩ := h.chk2_piece g0
  have pc4 := h.jz2_piece g0
  obtain ⟨tr5, pc5⟩ := h.chk3_piece g0 d0
  have pc6 := h.jne3_piece g0 d0
  obtain ⟨⟨tr7, pc7⟩, hd0⟩ := h.init_piece g0 d0 dl
  obtain ⟨s, tr8, cur, pc8, sf8, hd⟩ := h.loop hd0 (dOf m a) (Nat.le_refl _)
  have wc := h.walk_done hd
  subst wc
  obtain ⟨Z, tr9, pc9, sf9, lZ, pZ, rZ, aZ, mZ⟩ := h.exit_ok hd
  have hdr : ∀ j < 8, readable m a (BitVec.ofNat 64 (a.branch + 16 + j)) := fun j hj => by
    rw [Nat.add_assoc]; exact h.readable_header _ (by omega)
  have vf := h.validFits
  have apart : TextApart e.link (BitVec.ofNat 64 a.valid) := by
    apply textApart_nat _ _ vf
    intro p lo hi
    exact h.data_not_code p ⟨lo, hi⟩
  have room := h.room
  have vs := h.off_stack (BitVec.ofNat 64 a.valid) (Or.inr (within_of vf (by omega) (by omega)))
  rw [toNat_ofNat_lt (by omega)] at vs
  obtain ⟨f, trace, fin, ax, mf⟩ := h.finish
    ((((((((((pc0.append pc1).append pc2).append pc3).append pc4).append pc5).append pc6).append pc7).append pc8).append pc9).congr
      rfl rfl (c' := dOf m a) (by simp))
    (((((((((h.enter_safe.append (h.read_safe _ (fun j hj => h.readable_gindex j hj))).append (Safe.nil e m a)).append
      (Safe.nil e m a)).append (Safe.nil e m a)).append
        (by have := h.read_safe _ hdr; rwa [show BitVec.ofNat 64 (a.branch + 16) = BitVec.ofNat 64 a.branch + 0x10 from
          (ofNat_add_lit _ _).symm] at this)).append (Safe.nil e m a)).append h.init_safe).append sf8).append sf9)
    lZ pZ rZ
    (by
      rw [mZ]; intro p lo hi
      rw [store_nat_outside _ _ vf _ _ (by omega)]
      exact saved_of_keep hd.keep p lo hi)
    (by rw [mZ]; exact (textLoaded_store apart).mpr (h.keep_text hd.keep))
  exact ⟨f, trace, s.mem, fin, by rw [ax, aZ], hd.keep, by rw [mf, mZ]⟩

end Setup

end Ssz.X86_64.ssz_verify_merkle_proof
