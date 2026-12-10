import SszProofs.ARM64.ssz_serialize_size.Call

/-!
`ssz_serialize_size` and `ssz_serialize` from the entry to the size check: ENTER 48 and the
head (`head_all`), under `Ctx` with only the slot and the cursor writable (`W0`). The frame
helpers, and the ends: label 80 (MOV X0, #1) and LEAVE (`tail_small`), LEAVE alone
(`tail_end`).
-/

namespace Ssz.ARM64.ssz_serialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L2
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next RegOut JumpOut)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The writes of the head: none outside the frame. -/
abbrev W0 (e : Env) : BitVec 64 → Prop := Wr e.state (fun _ => False) 0

/-- LEAVE: `o0 + 232` or `o0 + 288`. -/
def lvO (o0 : Nat) : Nat := if o0 = 5856 then 232 else 288

theorem enterC {o0 : Nat} (h : Off o0) : EnterCode o0 144 := by
  rcases h with rfl | rfl
  · exact enter_code4608
  · exact enter_code4880

theorem leaveC {o0 : Nat} (h : Off o0) : LeaveCode (o0 + lvO o0) 144 := by
  rcases h with rfl | rfl
  · exact leave_code4840
  · exact leave_code5168

theorem c_small {o0 : Nat} (h : Off o0) :
    instrAt (o0 + smO o0) = some (.moveWide .W64 .MOVZ (.gpr 0x00#5) 0x0001#16 0) := by
  rcases h with rfl | rfl
  · exact i6084
  · exact i6412

theorem small_lv {o0 : Nat} (h : Off o0) : o0 + smO o0 + 4 = o0 + lvO o0 := by
  rcases h with rfl | rfl <;> rfl

theorem bc_tgt {o0 : Nat} (h : Off o0) : BitVec.ofNat 64 (o0 + 72) + bcO o0 = BitVec.ofNat 64 (o0 + smO o0) := by
  rcases h with rfl | rfl <;> rfl

theorem lv_plain {o0 : Nat} (h : Off o0) : ZPlain (o0 + smO o0) := by
  rcases h with rfl | rfl <;> decide

section
variable {o0 t v sc x3 : Nat} {R W : Address → Prop} {e : Env} {m : Bytes}

theorem frame_byte (A : Adm o0 t v sc x3 R W e m) {k : Nat} (hk : k < 144) :
    stack e (e.state.sp + (0 - BitVec.ofNat 64 144) + BitVec.ofNat 64 k) := by
  rw [← S0_eq']
  apply frame_within A (c := k) (k := 1) (by omega)
  unfold Within; simp

/-- A range above the frame base, as natural numbers. -/
theorem within_S0 (A : Adm o0 t v sc x3 R W e m) {c n : Nat} (h : c + n ≤ 144) (p : BitVec 64) :
    Within (S0 e.state + BitVec.ofNat 64 c) n p ↔
      (S0 e.state).toNat + c ≤ p.toNat ∧ p.toNat < (S0 e.state).toNat + c + n := by
  have r := room A
  have hsp := e.state.sp.isLt
  have S := S0_toNat r.1
  have ha : (S0 e.state + BitVec.ofNat 64 c).toNat = (S0 e.state).toNat + c := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c < 2 ^ 64)]
    exact Nat.mod_eq_of_lt (by omega)
  have hp := p.isLt
  unfold Within
  rw [BitVec.toNat_sub, ha]
  constructor
  · intro w
    by_cases le : (S0 e.state).toNat + c ≤ p.toNat
    · rw [show 2 ^ 64 - ((S0 e.state).toNat + c) + p.toNat = 2 ^ 64 + (p.toNat - ((S0 e.state).toNat + c)) by omega,
        Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at w
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at w
      omega
  · rintro ⟨h1, h2⟩
    rw [show 2 ^ 64 - ((S0 e.state).toNat + c) + p.toNat = 2 ^ 64 + (p.toNat - ((S0 e.state).toNat + c)) by omega,
      Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
    omega

/-- The frame record is outside `Wr` when the caller's set has no stack byte. -/
theorem frame_out (A : Adm o0 t v sc x3 R W e m) {Wc : BitVec 64 → Prop} {B : Nat} (hWc : ∀ p, Wc p → ¬stack e p) :
    ∀ p, Within (e.state.sp + (0 - BitVec.ofNat 64 144)) 96 p → ¬Wr e.state Wc B p := by
  intro p hp
  have h0 : Within (S0 e.state + BitVec.ofNat 64 0) 96 p := by rw [BitVec.add_zero, S0_eq']; exact hp
  have hs : stack e p := frame_within A (by omega) h0
  have hn := (within_S0 A (by omega) p).mp h0
  rintro (h | h | h)
  · exact hWc p h hs
  · omega
  · have := (within_S0 A (c := 96) (n := 48) (by omega) p).mp h
    omega

theorem frame_perm (A : Adm o0 t v sc x3 R W e m) :
    ∀ k, k < 96 → e.state.mem.canRead (e.state.sp + (0 - BitVec.ofNat 64 144) + BitVec.ofNat 64 k) 1 = true :=
  fun _ hk => (A.stackPerm _ (frame_byte A (by omega))).1

theorem al0 (A : Adm o0 t v sc x3 R W e m) : (S0 e.state).toNat % 16 = 0 := S0_aligned A.spAligned (room A).1

/-- A byte neither writable nor on the stack is outside `Wr`. -/
theorem notWr (A : Adm o0 t v sc x3 R W e m) {Wc : BitVec 64 → Prop} {B : Nat} (hB : B ≤ 1872) {p : BitVec 64}
    (hw : ¬Wc p) (hs : ¬stack e p) : ¬Wr e.state Wc B p := by
  have r := room A
  have S := S0_toNat r.1
  rintro (h | h | h)
  · exact hw h
  · exact hs ((stack_iff A p).mpr ⟨by omega, by omega⟩)
  · exact hs (frame_within A (c := 96) (k := 48) (by omega) h)

theorem notW0 (A : Adm o0 t v sc x3 R W e m) {p : BitVec 64} (hp : R p) : ¬W0 e p :=
  notWr A (by omega) id (notStack A (Or.inl hp))

theorem rdokR (A : Adm o0 t v sc x3 R W e m) {N : Nat} (hN : N + 8 ≤ 2 ^ 64) (h : ∀ p, Ssz.Layout.Within N 8 p → R p) :
    RdOk (s0 e.state) (W0 e) (BitVec.ofNat 64 N) :=
  rdok0 A hN h fun p hp => notW0 A (h p hp)

theorem head_all (h : Off o0) (L : L2In m t v sc R W) (A : Adm o0 t v sc x3 R W e m) {ret : BitVec 64} :
    ∃ u, Seg e.base e.sha ret e.state u (enterTrace e.base o0 e.state.sp 144 ++ headTr o0 e.base e.state) ∧
      Ctx e.base e.sha (s0 e.state) F18 (W0 e) u ∧ HeadOut o0 e.base e.state u := by
  have r := room A
  have df := dfacts L
  have nd := node_in L
  have sf := scr_fit L
  have ready : EnterReady e.base e.sha o0 144 e.state :=
    ⟨A.linked, A.running, A.pc, A.spAligned, by decide, by decide, r.1,
      fun k hk => (A.stackPerm _ (frame_byte A (by omega))).2⟩
  obtain ⟨_, l7, st7⟩ := enter_run (enterC h) ready
  obtain ⟨_, pc7, _⟩ := enter_regs e.state 144
  have pc0 : (s0 e.state).pc = e.base + BitVec.ofNat 64 (o0 + 28) := by
    rw [pc7, A.pc]; simp only [pc_next]
  have c0 : Ctx e.base e.sha (s0 e.state) F18 (W0 e) (s0 e.state) := Ctx.start l7 st7
  have ok8 : RdOk (s0 e.state) (W0 e) (rT e.state + 8#64) := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, rT_add A]
    exact rdokR A (desc_fit L (k := 8) (by omega)) (desc_rd L (by omega))
  have ok40 : RdOk (s0 e.state) (W0 e) (rT e.state + 40#64) := by
    rw [show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, rT_add A]
    exact rdokR A (desc_fit L (k := 40) (by omega)) (desc_rd L (by omega))
  have okS : RdOk (s0 e.state) (W0 e) (rS e.state + 0#64) := by
    rw [BitVec.add_zero, reg2 A]
    exact rdokR A (by omega) fun p hp => L.rS p hp
  have okN : RdOk (s0 e.state) (W0 e) (nodeA e.state + 64#64) := by
    rw [nodeA_val L A, show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ofNat_add64]
    exact rdokR A (by omega) fun p hp => L.rD p (by unfold descriptorBytes Ssz.Layout.Within at *; omega)
  obtain ⟨u, sg, cu, ho⟩ := head_steps (ret := ret) h c0 pc0 ok8 ok40 okS okN
  exact ⟨u, (enter_seg (enterC h) ready).trans sg, cu, ho⟩

end

/-- What the end of a run gives. -/
structure EndOut (s u f : State) (st : BitVec 64) : Prop where
  sp : f.sp = s.sp
  regs : ∀ n, 19 ≤ n → n ≤ 30 → f.readReg64 (x n) = s.readReg64 (x n)
  x18 : f.readReg64 (x 18) = s.readReg64 (x 18)
  x0 : f.readReg64 (x 0) = st
  mem : f.mem = u.mem
  pc : f.pc = s.readReg64 (x 30)

section
variable {o0 : Nat} {base sha : BitVec 64} {s : State} {W : BitVec 64 → Prop}

theorem tail_end (h : Off o0) {u : State} (c : Ctx base sha (s0 s) F18 W u)
    (pc : u.pc = base + BitVec.ofNat 64 (o0 + lvO o0))
    (al : (S0 s).toNat % 16 = 0)
    (frameOut : ∀ p, Within (s.sp + (0 - BitVec.ofNat 64 144)) 96 p → ¬W p)
    (perm : ∀ k, k < 96 → s.mem.canRead (s.sp + (0 - BitVec.ofNat 64 144) + BitVec.ofNat 64 k) 1 = true) :
    ∃ f, Walk base sha (s.readReg64 (x 30)) u f (leaveTrace base (o0 + lvO o0) (S0 s) 144) ∧
      EndOut s u f (u.readReg64 (x 0)) := by
  obtain ⟨w, sp, regs, r18, r0, mem⟩ := leave_ctx (leaveC h) c pc al frameOut perm rfl
  exact ⟨_, w, ⟨sp, regs, r18, r0, mem, w.2⟩⟩

theorem tail_small (h : Off o0) {u : State} (c : Ctx base sha (s0 s) F18 W u)
    (pc : u.pc = base + BitVec.ofNat 64 (o0 + smO o0))
    (al : (S0 s).toNat % 16 = 0)
    (frameOut : ∀ p, Within (s.sp + (0 - BitVec.ofNat 64 144)) 96 p → ¬W p)
    (perm : ∀ k, k < 96 → s.mem.canRead (s.sp + (0 - BitVec.ofNat 64 144) + BitVec.ofNat 64 k) 1 = true) :
    ∃ f, Walk base sha (s.readReg64 (x 30)) u f
      (pev base (o0 + smO o0) (S0 s) :: leaveTrace base (o0 + lvO o0) (S0 s) 144) ∧
      EndOut s u f 1#64 := by
  obtain ⟨u1, s1, c1, r1⟩ := zstep_movz (ret := s.readReg64 (x 30)) c pc (lv_plain h) (c_small h) (by decide) (by decide)
  have pc1 : u1.pc = base + BitVec.ofNat 64 (o0 + lvO o0) := by rw [r1.pc, small_lv h]
  obtain ⟨f, w, out⟩ := tail_end h c1 pc1 al frameOut perm
  refine ⟨f, ?_, ⟨out.sp, out.regs, out.x18, ?_, by rw [out.mem, r1.mem], out.pc⟩⟩
  · have h := s1.walk w
    simpa only [List.cons_append, List.nil_append, List.singleton_append] using h
  · rw [out.x0]; show u1.readReg64 (.gpr 0#5) = _
    rw [r1.val]; rfl

end

end Ssz.ARM64.ssz_serialize_size
