import SszProofs.RISCV64.ssz_deserialize_size.Gen

/-! The code after the call: from the state `out` after the callee, an `RF` block to LEAVE,
then LEAVE and the return. -/

namespace Ssz.RISCV64.ssz_deserialize_size

open Crypto.RISCV64
open Ssz.Contract.DeserializeSize
open Ssz.Layout
open Ssz.RISCV64 (Op localAt Event runCall routineBase)
open Ssz.RISCV64.VL
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites leaveAcc)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt regsOf regsOf_weaken)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem aligned_ret (addr : Addr) (even : addr.toNat % 2 = 0) : addr &&& ~~~(1 : Addr) = addr := by
  have bit0 : addr &&& (1 : Addr) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change addr.toNat &&& (2^1-1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact even
  have ones : (1 : Addr) ||| ~~~(1 : Addr) = BitVec.allOnes 64 := by decide
  calc
    addr &&& ~~~(1 : Addr) = (addr &&& (1 : Addr)) ||| (addr &&& ~~~(1 : Addr)) := by
      rw [bit0]
      exact BitVec.zero_or.symm
    _ = addr &&& ((1 : Addr) ||| ~~~(1 : Addr)) := BitVec.and_or_distrib_left.symm
    _ = addr := by rw [ones, BitVec.and_allOnes]

/-- The state at the return. -/
structure Ends (e : Env) (t : CPU) : Prop where
  pc : t.pc = e.cpu.reg 1
  sp : t.reg 2 = e.cpu.reg 2
  saved : ∀ r ∈ Machine.calleeSaved, t.reg r = e.cpu.reg r

theorem saved_regs {e : Env} {t : CPU} {M : Memory} (big : 96 ≤ (e.cpu.reg 2).toNat)
    (hk : ∀ k, k < 11 → t.reg (savedReg k) = M.read64 (slot (e.cpu.reg 2) k))
    (hM : ∀ k, k < 11 → M.read64 (slot (e.cpu.reg 2) k) = e.cpu.reg (savedReg k))
    (h8 : t.reg 8 = e.cpu.reg 8) (h27 : t.reg 27 = e.cpu.reg 27) :
    ∀ r ∈ Machine.calleeSaved, t.reg r = e.cpu.reg r := by
  intro r hr
  simp only [Machine.calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h8
  · rw [show (9 : Reg) = savedReg 1 from rfl, hk 1 (by omega), hM 1 (by omega)]
  · rw [show (18 : Reg) = savedReg 2 from rfl, hk 2 (by omega), hM 2 (by omega)]
  · rw [show (19 : Reg) = savedReg 3 from rfl, hk 3 (by omega), hM 3 (by omega)]
  · rw [show (20 : Reg) = savedReg 4 from rfl, hk 4 (by omega), hM 4 (by omega)]
  · rw [show (21 : Reg) = savedReg 5 from rfl, hk 5 (by omega), hM 5 (by omega)]
  · rw [show (22 : Reg) = savedReg 6 from rfl, hk 6 (by omega), hM 6 (by omega)]
  · rw [show (23 : Reg) = savedReg 7 from rfl, hk 7 (by omega), hM 7 (by omega)]
  · rw [show (24 : Reg) = savedReg 8 from rfl, hk 8 (by omega), hM 8 (by omega)]
  · rw [show (25 : Reg) = savedReg 9 from rfl, hk 9 (by omega), hM 9 (by omega)]
  · rw [show (26 : Reg) = savedReg 10 from rfl, hk 10 (by omega), hM 10 (by omega)]
  · exact h27

/-- The registers after the call hold the view `viewA`. -/
theorem known_after {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} {xn : List (Addr × Addr)} {J : Nat}
    {out : CPU} {trace : List Event} {e' : Env} (O : Out base e m a P xn J out trace e') (c : Nat)
    (h10 : out.reg 10 = ofN c) : ∀ x v, viewA a P c x = some v → out.reg x = v := by
  intro x v hx
  have := regsOf_weaken (R := fun x => some (out.reg x)) (l := [(10, ofN c), (0, 0), (2, spc P),
    (9, ofN (a.scratch + 96)), (18, ofN (ndP a P)), (20, ofN a.size), (22, 0)]) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨⟨by decide, congrArg some h10⟩, ⟨by decide, by simp [CPU.reg]⟩, ⟨by decide, congrArg some O.sp⟩,
      ⟨by decide, congrArg some O.r9⟩, ⟨by decide, congrArg some O.r18⟩, ⟨by decide, congrArg some O.r20⟩,
      ⟨by decide, congrArg some O.r22⟩⟩) x v hx
  simpa using this

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} {xn : List (Addr × Addr)} {J : Nat}
  {out : CPU} {trace : List Event} {e' : Env}

/-- From `out`: an `RF` block to LEAVE (0x1a5c), LEAVE, and the return. -/
theorem finishOut (g : Good base e m a P) (hp : P.nScr ≤ P.scr) (hx : XN P xn)
    (O : Out base e m a P xn J out trace e') {c : Nat} (h10 : out.reg 10 = ofN c) {c' : Nat} {k : Nat}
    {W' : List (Addr × Addr)} (hW' : ∀ w ∈ W', ∀ k < 11, ∀ i < 8, 8 ≤ (slot P.sp k + ofN i - w.1).toNat)
    (post : ∃ AA n, n ≤ k ∧ RF base out (Q e m a) (J + 4) [] (viewA a P c) 0x1a5c W' (viewF P c') AA n) :
    ∃ t AF nF, nF ≤ k + 13 ∧ Done base out t AF nF [] ∧ (∀ x ∈ AF, Q e m a x) ∧ Ends e t ∧
      t.reg 10 = ofN c' ∧ t.mem = writes out.mem W' := by
  obtain ⟨AA, n, hn, hRF, QA⟩ := post
  have C := callFacts g hp
  have F := facts g.ent g.adm
  have V := pubv g
  have adm := g.adm
  have placed : Placed base e.cpu.mem := g.base ▸ adm.placed
  have st : St Tr2 base out (J + 4) [] (viewA a P c) out :=
    ⟨O.pc, rfl, Auth.refl _, fun _ _ => rfl, known_after O c h10⟩
  obtain ⟨u, seg, stu⟩ := hRF O.placed out st
  have authU : Auth e.cpu.mem u.mem := Auth.trans' O.auth stu.auth
  have big : 160 ≤ P.sp.toNat := by have := C.spR; unfold bound at this; omega
  have stkN : ∀ q : Addr, 0 < (P.sp - q).toNat → (P.sp - q).toNat ≤ 4384 → Machine.stack bound e q := by
    intro q h1 h2; rw [stk_iff g C]; exact ⟨h1, h2⟩
  have canR : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canRead (P.sp - BitVec.ofNat 64 j) 1 = true := by
    intro j h0 hj
    exact (adm.stackPerm _ (stkN _ (by generalize P.sp = sp at *; bv_omega) (by generalize P.sp = sp at *; bv_omega))).1
  have u2 : u.reg 2 = spc P := stu.known 2 _ rfl
  obtain ⟨t, dT, tpc, t2, tk, tx, tm⟩ := leaveRun placed authU stu.pc P.sp (by rw [u2]; rfl) big C.spA canR
  have hM : ∀ k, k < 11 → u.mem.read64 (slot P.sp k) = e.cpu.reg (savedReg k) := by
    intro k hk
    rw [stu.mem, Ssz.RISCV64.Mem.writes_read64_outside _ _ _ (fun w hw i hi => hW' w hw k hk i hi)]
    exact O.slots k hk
  have u10 : u.reg 10 = ofN c' := stu.known 10 _ rfl
  refine ⟨t, AA ++ leaveAcc base 0x1a5c P.sp, n + 13, by omega, seg.done dT |>.cast rfl rfl rfl, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact QA x hx
    · simp only [leaveAcc, List.mem_append, List.mem_flatMap, List.mem_range'_1, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with ⟨k, hk, rfl | rfl⟩ | rfl | rfl
      · exact Footprint.ok_fetch _ _
      · apply Footprint.ok_read
        intro i hi hs
        have hi' : i < 8 := hi
        exact absurd (stkN _ (by unfold slot; generalize P.sp = sp at *; bv_omega)
          (by unfold slot; generalize P.sp = sp at *; bv_omega)) hs
      · exact Footprint.ok_fetch _ _
      · exact Footprint.ok_fetch _ _
  · rw [tpc, hM 0 (by omega)]; exact aligned_ret _ adm.raEven
  · rw [t2, V.1]
  · refine saved_regs (by have := F.sp; unfold bound at this; omega) (fun k hk => by rw [tk k hk, V.1])
      (fun k hk => by rw [← V.1]; exact hM k hk) ?_ ?_
    · rw [tx 8 (by decide) (by decide), stu.frame 8 (by decide), O.r8]
    · rw [tx 27 (by decide) (by decide), stu.frame 27 (by decide), O.r27]
  · rw [tx 10 (by decide) (by decide)]; exact u10
  · rw [tm, stu.mem]

end

end Ssz.RISCV64.ssz_deserialize_size
