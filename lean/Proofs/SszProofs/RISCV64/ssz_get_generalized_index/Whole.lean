import SszProofs.RISCV64.ssz_get_generalized_index.Pro
import SszProofs.RISCV64.FrameMacros

/-! The whole call: ENTER, the code before the loop, the loop, the code after it,
and LEAVE. The access list and the instruction count are fixed by the public data. -/

namespace Ssz.RISCV64.GG

open Crypto.RISCV64
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (runCall localAt)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites leaveAcc InTop)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.ssz_get_generalized_index.Listed

set_option maxHeartbeats 4000000
set_option linter.constructorNameAsVariable false
set_option linter.unusedVariables false

/-- What the machine proof needs of an entry: placement, argument registers, the
stack, and the public readable fields. -/
structure Link (P : Pub) (sp : Addr) (e : Machine.Env) : Prop where
  lb : e.base = P.base
  pl : Placed P.base e.cpu.mem
  pc : e.cpu.pc = P.base + BitVec.ofNat 64 0x16d0
  r10 : e.cpu.reg 10 = BitVec.ofNat 64 P.d
  r11 : e.cpu.reg 11 = BitVec.ofNat 64 P.path
  r12 : e.cpu.reg 12 = BitVec.ofNat 64 P.gix
  raEven : (e.cpu.reg 1).toNat % 2 = 0
  rsp : e.cpu.reg 2 = sp
  spA : sp.toNat % 16 = 0
  spBig : 96 ≤ sp.toNat
  stk : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canRead (sp - BitVec.ofNat 64 j) 1 = true ∧
    e.cpu.mem.canWrite (sp - BitVec.ofNat 64 j) 1 = true
  rd : ∀ q, ReadQ P q → e.cpu.mem.canRead (BitVec.ofNat 64 q) 8 = true ∧
    e.cpu.mem.read64 (BitVec.ofNat 64 q) = BitVec.ofNat 64 (u64At P.V q)
  rdTop : ∀ q, ReadQ P q → ∀ k < 12, ∀ i < 8, 8 ≤ (BitVec.ofNat 64 q + BitVec.ofNat 64 i - slot sp k).toNat
  gW : e.cpu.mem.canWrite (BitVec.ofNat 64 P.gix + 0x0) 8 = true
  gTop : ∀ k < 12, ∀ i < 8, 8 ≤ (slot sp k + BitVec.ofNat 64 i - (BitVec.ofNat 64 P.gix + 0x0)).toNat

/-- The memory after ENTER. -/
def mE (e : Machine.Env) : Memory := writes e.cpu.mem (enterWrites e.cpu)

/-- The ABI at return, for an entry `e`. -/
def RetOk (e : Machine.Env) (out : CPU) : Prop :=
  out.pc = e.cpu.reg 1 ∧ out.reg 2 = e.cpu.reg 2 ∧ ∀ r ∈ Machine.calleeSaved, out.reg r = e.cpu.reg r

theorem saved_cover : ∀ r ∈ Machine.calleeSaved, r = 8 ∨ r = 27 ∨ ∃ k, k < 11 ∧ r = savedReg k := by
  intro r hr
  simp only [Machine.calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr (.inr ⟨1, by decide, rfl⟩)
  · exact .inr (.inr ⟨2, by decide, rfl⟩)
  · exact .inr (.inr ⟨3, by decide, rfl⟩)
  · exact .inr (.inr ⟨4, by decide, rfl⟩)
  · exact .inr (.inr ⟨5, by decide, rfl⟩)
  · exact .inr (.inr ⟨6, by decide, rfl⟩)
  · exact .inr (.inr ⟨7, by decide, rfl⟩)
  · exact .inr (.inr ⟨8, by decide, rfl⟩)
  · exact .inr (.inr ⟨9, by decide, rfl⟩)
  · exact .inr (.inr ⟨10, by decide, rfl⟩)
  · exact .inr (.inl rfl)

theorem not_saved8 : ∀ k, k < 11 → (8 : Reg) ≠ savedReg k := by decide
theorem not_saved27 : ∀ k, k < 11 → (27 : Reg) ≠ savedReg k := by decide

theorem and_not_one {a : Addr} (h : a.toNat % 2 = 0) : a &&& ~~~(1 : Addr) = a := by
  have bit0 : a &&& (1 : Addr) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change a.toNat &&& (2^1-1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact h
  have ones : (1 : Addr) ||| ~~~(1 : Addr) = BitVec.allOnes 64 := by decide
  calc
    a &&& ~~~(1 : Addr) = (a &&& (1 : Addr)) ||| (a &&& ~~~(1 : Addr)) := by
      rw [bit0]
      exact BitVec.zero_or.symm
    _ = a &&& ((1 : Addr) ||| ~~~(1 : Addr)) := BitVec.and_or_distrib_left.symm
    _ = a := by rw [ones, BitVec.and_allOnes]

section
variable {P : Pub} {sp : Addr} {e : Machine.Env}

theorem enter_part (lk : Link P sp e) :
    ∃ t1, Seg P.base e.cpu.mem e.cpu 0 t1 0 (enterAcc P.base 0x16d0 sp) 12 [] ∧
      St P.base e.cpu.mem (mE e) (fun x => t1.reg x) 0x16e8 (entryR P) t1 ∧
      t1.reg 2 = sp + -(BitVec.ofNat 64 96) ∧ (∀ x, x ≠ 2 → t1.reg x = e.cpu.reg x) ∧
      Ctx P e.cpu.mem (mE e) ∧ ∀ k, k < 11 → (mE e).read64 (slot sp k) = e.cpu.reg (savedReg k) := by
  have big : 96 ≤ (e.cpu.reg 2).toNat := by rw [lk.rsp]; exact lk.spBig
  obtain ⟨t1, g, pc1, r2, rx, m1⟩ := Ssz.RISCV64.FrameMacros.enter (N := 0x16d0) (F := 96) 0 lk.pl
    (Ssz.RISCV64.Bytes.Auth.refl _) lk.pc (by img) (by decide) (by decide) (by decide) big
    (by rw [lk.rsp]; exact lk.spA) (by rw [at_0]; rfl)
    (by
      intro k hk
      match k, hk with
      | 0, _ => exact at_2
      | 1, _ => exact at_4
      | 2, _ => exact at_6
      | 3, _ => exact at_8
      | 4, _ => exact at_a
      | 5, _ => exact at_c
      | 6, _ => exact at_e
      | 7, _ => exact at_10
      | 8, _ => exact at_12
      | 9, _ => exact at_14
      | 10, _ => exact at_16)
    (fun j h0 h1 => by rw [lk.rsp]; exact (lk.stk j h0 h1).2)
  rw [lk.rsp] at g r2
  refine ⟨t1, g, ⟨pc1, m1, g.auth, fun _ _ => rfl, ?_⟩, r2, rx, ?_, ?_⟩
  · intro x v hx
    unfold entryR regsOf at hx
    simp only [List.lookup_cons] at hx
    split at hx
    · next e0 => simp at hx e0; subst hx; have : x = 0 := by rw [← BitVec.toNat_inj]; simpa using e0
                 subst this; simp [CPU.reg]
    split at hx
    · next e10 => simp at hx e10; subst hx; have : x = 10 := by rw [← BitVec.toNat_inj]; simpa using e10
                  subst this; rw [rx _ (by decide), lk.r10]
    split at hx
    · next e11 => simp at hx e11; subst hx; have : x = 11 := by rw [← BitVec.toNat_inj]; simpa using e11
                  subst this; rw [rx _ (by decide), lk.r11]
    · simp at hx
  · intro q hq
    refine ⟨(lk.rd q hq).1, ?_⟩
    unfold mE
    rw [Ssz.RISCV64.Mem.writes_read64_outside, (lk.rd q hq).2]
    intro w hw i hi
    simp only [enterWrites, List.mem_map, List.mem_range'_1] at hw
    obtain ⟨k, hk, rfl⟩ := hw
    rw [lk.rsp]
    exact lk.rdTop q hq k (by omega) i hi
  · intro k hk
    unfold mE
    rw [← lk.rsp]
    exact Ssz.RISCV64.FrameMacros.enter_read64 _ _ big hk

theorem leave_part (lk : Link P sp e) {M : Memory} {G : Reg → Addr} {R : Regs} {t : CPU}
    (st : St P.base e.cpu.mem M G 0x1860 R t) (hG2 : G 2 = sp + -(BitVec.ofNat 64 96))
    (hG : ∀ x, x ≠ 2 → G x = e.cpu.reg x)
    (slots : ∀ k, k < 11 → M.read64 (slot sp k) = e.cpu.reg (savedReg k)) :
    ∃ out, Done P.base t out (leaveAcc P.base 0x1860 sp) 13 [] ∧ RetOk e out ∧
      (∀ x, x ≠ 2 → (∀ k, k < 11 → x ≠ savedReg k) → out.reg x = t.reg x) ∧ out.mem = M := by
  obtain ⟨out, d, opc, o2, osv, oth, om⟩ := Ssz.RISCV64.FrameMacros.leave (N := 0x1860) (F := 96) sp lk.pl st.auth
    st.pc (by img) (by decide) (by decide) (by decide) lk.spBig lk.spA
    (by rw [st.frame 2 (by decide), hG2])
    (by
      intro k hk
      match k, hk with
      | 0, _ => exact at_190
      | 1, _ => exact at_192
      | 2, _ => exact at_194
      | 3, _ => exact at_196
      | 4, _ => exact at_198
      | 5, _ => exact at_19a
      | 6, _ => exact at_19c
      | 7, _ => exact at_19e
      | 8, _ => exact at_1a0
      | 9, _ => exact at_1a2
      | 10, _ => exact at_1a4)
    at_1a6 at_1a8 (fun j h0 h1 => (lk.stk j h0 h1).1)
  rw [st.mem] at opc osv om
  refine ⟨out, d, ⟨?_, by rw [o2, lk.rsp], ?_⟩, oth, om⟩
  · rw [opc, slots 0 (by decide), show savedReg 0 = 1 from rfl, and_not_one lk.raEven]
  · intro r hr
    rcases saved_cover r hr with rfl | rfl | ⟨k, hk, rfl⟩
    · rw [oth _ (by decide) not_saved8, st.frame _ (by decide), hG _ (by decide)]
    · rw [oth _ (by decide) not_saved27, st.frame _ (by decide), hG _ (by decide)]
    · rw [osv k hk, slots k hk]

theorem run_to_leave (lk : Link P sp e) {R' : Regs} {A : List Access} {n c : Nat}
    (r : Run P.base (Ctx P) (RdOk P) 0x16e8 (entryR P) 0x1860 R' A n) (h10 : R' 10 = some (BitVec.ofNat 64 c)) :
    ∃ out evs, runCall e.base e.cpu 0 (12 + n + 13) = some (out, evs) ∧
      evs.flatMap (·.1) = enterAcc P.base 0x16d0 sp ++ A ++ leaveAcc P.base 0x1860 sp ∧
      evs.length = 12 + n + 13 ∧ Machine.calls e.base evs = [] ∧ RetOk e out ∧
      out.reg 10 = BitVec.ofNat 64 c ∧ out.mem = mE e := by
  obtain ⟨t1, g1, st1, h2, hx, cx, sl⟩ := enter_part lk
  obtain ⟨t2, g2, st2⟩ := r.2 e.cpu.mem (mE e) _ t1 lk.pl cx st1
  obtain ⟨out, d, ret, oth, om⟩ := leave_part lk st2 h2 (fun x hx' => hx x hx') sl
  obtain ⟨evs, run, acc, len, calls⟩ := (g1.trans g2).done d
  rw [lk.lb]
  refine ⟨out, evs, run, acc, len, by rw [calls]; rfl, ret, ?_, om⟩
  rw [oth 10 (by decide) (by decide), st2.known 10 _ h10]

theorem run_to_store (hg : Good P) (lk : Link P sp e) {R' : Regs} {A : List Access} {n x : Nat}
    (r : Run P.base (Ctx P) (RdOk P) 0x16e8 (entryR P) 0x1844 R' A n) (h10 : R' 10 = some (BitVec.ofNat 64 x))
    (h0 : R' 0 = some 0) :
    ∃ out evs, runCall e.base e.cpu 0 (12 + n + 3 + 13) = some (out, evs) ∧
      evs.flatMap (·.1) = enterAcc P.base 0x16d0 sp ++ A ++
        ([.fetch (P.base + BitVec.ofNat 64 0x1844) 2, .write (BitVec.ofNat 64 P.gix + 0x0) .double] ++
          ([.fetch (P.base + BitVec.ofNat 64 0x1846) 2] ++ [.fetch (P.base + BitVec.ofNat 64 0x1848) 2])) ++
        leaveAcc P.base 0x1860 sp ∧
      evs.length = 12 + n + 3 + 13 ∧ Machine.calls e.base evs = [] ∧ RetOk e out ∧
      out.reg 10 = 0 ∧ out.mem = (mE e).write64 (BitVec.ofNat 64 P.gix + 0x0) (BitVec.ofNat 64 x) := by
  obtain ⟨t1, g1, st1, h2, hx, cx, sl⟩ := enter_part lk
  obtain ⟨t2, g2, st2⟩ := r.2 e.cpu.mem (mE e) _ t1 lk.pl cx st1
  have r12 : t2.reg 12 = BitVec.ofNat 64 P.gix := by
    rw [st2.frame 12 (by decide), hx 12 (by decide), lk.r12]
  have gA := hg.gA
  have gF := hg.gF
  obtain ⟨t3, g3, pc3, rg3, m3⟩ := Ssz.RISCV64.Ops.sd (N := 0x1844) (k := 2) 0 lk.pl st2.auth st2.pc (by img)
    (by decide) at_174 (by rw [r12, addr_imm _ _ (by simp; omega)]; simp; omega) (by rw [r12]; exact lk.gW)
  rw [r12] at g3
  rw [r12, st2.known 10 _ h10, st2.mem] at m3
  have st3 : St P.base e.cpu.mem ((mE e).write64 (BitVec.ofNat 64 P.gix + 0x0) (BitVec.ofNat 64 x))
      (fun x => t1.reg x) 0x1846 (regsOf [(0, 0)]) t3 :=
    ⟨pc3, m3, g3.auth, fun y hy => by rw [rg3, st2.frame y hy], fun y v hy => by
      rw [rg3]; exact st2.known y v (regsOf_weaken (R := R') (fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp; subst hp; exact ⟨by decide, h0⟩) y v hy)⟩
  have tl := ((addiR (base := P.base) (Ctx := fun _ _ => True) (Rd := fun _ => True) (R := regsOf [(0, 0)]) at_176 (by img)
    (by decide) rfl (by decide) rfl).trans (jumpR (T := 0x1860) at_178 (by img) (by decide) (by decide)))
  obtain ⟨t4, g4, st4⟩ := tl.2 e.cpu.mem _ _ t3 lk.pl trivial st3
  have sl' : ∀ k, k < 11 → ((mE e).write64 (BitVec.ofNat 64 P.gix + 0x0) (BitVec.ofNat 64 x)).read64 (slot sp k) =
      e.cpu.reg (savedReg k) := by
    intro k hk
    rw [Ssz.RISCV64.Bytes.read64_eq (mE e) _ _ (fun i hi =>
      Ssz.RISCV64.Bytes.read8_write64_outside _ _ _ _ (lk.gTop k (by omega) i hi)), sl k hk]
  obtain ⟨out, d, ret, oth, om⟩ := leave_part lk st4 h2 (fun x hx' => hx x hx') sl'
  obtain ⟨evs, run, acc, len, calls⟩ := ((g1.trans g2).trans (g3.trans g4)).done d
  rw [lk.lb]
  refine ⟨out, evs, run, acc, len, by rw [calls]; rfl, ret, ?_, om⟩
  rw [oth 10 (by decide) (by decide), st4.known 10 (0 + 0) (by simp)]
  rfl

end

/-! ## The whole call -/

/-- One access of the whole call. -/
def AccG (P : Pub) (sp : Addr) (x : Access) : Prop :=
  AccOk (RdOk P) x ∨ (∃ k, k < 11 ∧ (x = .write (slot sp k) .double ∨ x = .read (slot sp k) .double)) ∨
    x = .write (BitVec.ofNat 64 P.gix + 0x0) .double

/-- The status of a loop result. -/
def statusA : Except Nat GState → Nat
  | .error c => c
  | .ok st => if st.over then Status.GINDEX_TOO_LARGE else Status.OK

/-- The memory after the call, from the memory after ENTER. -/
def memA (P : Pub) (M : Memory) : Except Nat GState → Memory
  | .error _ => M
  | .ok st => if st.over then M else M.write64 (BitVec.ofNat 64 P.gix + 0x0) (BitVec.ofNat 64 st.index)

/-- The instruction bound. -/
def bound (cnt : Nat) : Nat := 60 + (cnt + 1) * turnBound

theorem enter_accG (P : Pub) (sp : Addr) : ∀ x ∈ enterAcc P.base 0x16d0 sp, AccG P sp x := by
  intro x hx
  simp only [enterAcc, List.mem_cons, List.mem_flatMap, List.mem_range'_1, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | ⟨k, hk, rfl | rfl⟩
  · exact .inl trivial
  · exact .inl trivial
  · exact .inr (.inl ⟨k, by omega, .inl rfl⟩)

theorem leave_accG (P : Pub) (sp : Addr) : ∀ x ∈ leaveAcc P.base 0x1860 sp, AccG P sp x := by
  intro x hx
  simp only [leaveAcc, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range'_1, List.not_mem_nil,
    or_false] at hx
  rcases hx with ⟨k, hk, rfl | rfl⟩ | rfl | rfl
  · exact .inl trivial
  · exact .inr (.inl ⟨k, by omega, .inr rfl⟩)
  · exact .inl trivial
  · exact .inl trivial

theorem whole (P : Pub) (sp : Addr) (hg : Good P) :
    ∃ A n, n ≤ bound P.cnt ∧ (∀ x ∈ A, AccG P sp x) ∧
      (∀ st, runA P.D (start P) P.steps = .ok st → st.index < 2 ^ 64) ∧ ∀ e, Link P sp e →
      ∃ out evs, runCall e.base e.cpu 0 n = some (out, evs) ∧ evs.flatMap (·.1) = A ∧ evs.length = n ∧
        Machine.calls e.base evs = [] ∧ RetOk e out ∧
        out.reg 10 = BitVec.ofNat 64 (statusA (runA P.D (start P) P.steps)) ∧
        out.mem = memA P (mE e) (runA P.D (start P) P.steps) := by
  have PRO := pro_seg hg
  have LP := loop hg P.cnt 0 (start P) (by omega) hg.root (by show 1 < 2 ^ 64; norm_num)
  rw [List.drop_zero] at LP
  revert LP
  cases hr : runA P.D (start P) P.steps with
  | error c =>
    intro LP
    obtain ⟨A1, n1, hn1, r1⟩ := PRO.trans LP
    refine ⟨enterAcc P.base 0x16d0 sp ++ A1 ++ leaveAcc P.base 0x1860 sp, 12 + n1 + 13, ?_, ?_,
      fun st h => by simp at h, ?_⟩
    · unfold bound; omega
    · simp only [List.mem_append]
      rintro x ((hx | hx) | hx)
      · exact enter_accG P sp x hx
      · exact .inl (r1.1 x hx)
      · exact leave_accG P sp x hx
    · intro e lk
      obtain ⟨out, evs, run, acc, len, calls, ret, r10, mem⟩ := run_to_leave lk r1 (c := c) rfl
      exact ⟨out, evs, run, acc, len, calls, ret, r10, mem⟩
  | ok st =>
    intro LP
    obtain ⟨L1, ix⟩ := LP
    have IX : ∀ st', Except.ok st = Except.ok (ε := Nat) st' → st'.index < 2 ^ 64 := fun st' h => by
      cases h; exact ix
    cases ov : st.over
    · rw [ov] at L1
      obtain ⟨A1, n1, hn1, r1⟩ := (PRO.trans L1).trans (ok_store P st.index)
      refine ⟨enterAcc P.base 0x16d0 sp ++ A1 ++
        ([.fetch (P.base + BitVec.ofNat 64 0x1844) 2, .write (BitVec.ofNat 64 P.gix + 0x0) .double] ++
          ([.fetch (P.base + BitVec.ofNat 64 0x1846) 2] ++ [.fetch (P.base + BitVec.ofNat 64 0x1848) 2])) ++
        leaveAcc P.base 0x1860 sp, 12 + n1 + 3 + 13, ?_, ?_, IX, ?_⟩
      · unfold bound; omega
      · simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
        rintro x (((hx | hx) | (hx | hx) | hx | hx) | hx)
        · exact enter_accG P sp x hx
        · exact .inl (r1.1 x hx)
        · subst hx; exact .inl trivial
        · subst hx; exact .inr (.inr rfl)
        · subst hx; exact .inl trivial
        · subst hx; exact .inl trivial
        · exact leave_accG P sp x hx
      · intro e lk
        obtain ⟨out, evs, run, acc, len, calls, ret, r10, mem⟩ := run_to_store hg lk r1 (x := st.index) rfl rfl
        refine ⟨out, evs, run, acc, len, calls, ret, ?_, ?_⟩
        · rw [r10]; simp [statusA, ov, Status.OK]
        · rw [mem]; simp [memA, ov]
    · rw [ov] at L1
      obtain ⟨A1, n1, hn1, r1⟩ := (PRO.trans L1).trans (over_exit P st.index)
      refine ⟨enterAcc P.base 0x16d0 sp ++ A1 ++ leaveAcc P.base 0x1860 sp, 12 + n1 + 13, ?_, ?_, IX, ?_⟩
      · unfold bound; omega
      · simp only [List.mem_append]
        rintro x ((hx | hx) | hx)
        · exact enter_accG P sp x hx
        · exact .inl (r1.1 x hx)
        · exact leave_accG P sp x hx
      · intro e lk
        obtain ⟨out, evs, run, acc, len, calls, ret, r10, mem⟩ := run_to_leave lk r1 (c := 23) rfl
        refine ⟨out, evs, run, acc, len, calls, ret, ?_, ?_⟩
        · rw [r10]; simp [statusA, ov, Status.GINDEX_TOO_LARGE]
        · rw [mem]; simp [memA, ov]

end Ssz.RISCV64.GG
