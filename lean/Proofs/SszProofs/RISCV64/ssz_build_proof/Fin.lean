import SszProofs.RISCV64.ssz_build_proof.Pre

/-! `ssz_build_proof` at LEAVE 96 (offset 0xe60): the state every path reaches (`AtL`), the end
of the run from it (`finish`), and the three refusals before SETUP_CTX: index 0
(`NOT_A_GINDEX`), index 1 (`ROOT_HAS_NO_BRANCH`) and the scratch check (`BUFFER_TOO_SMALL`),
each closed against the contract result through `buildProofWalk`. -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_build_proof.Listed
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg leaveAcc enterWrites)

local notation "ofN" => BitVec.ofNat 64

theorem listed_leave : ∀ k, k < 11 → localAt (0xe60 + 2 * k) =
    some (.base (.scalar ⟨.load .double (savedReg k) 2 (BitVec.ofNat 64 (208 - 96 + 8 * k)), 2⟩)) := by
  intro k hk
  match k, hk with
  | 0, _ => exact at_350
  | 1, _ => exact at_352
  | 2, _ => exact at_354
  | 3, _ => exact at_356
  | 4, _ => exact at_358
  | 5, _ => exact at_35a
  | 6, _ => exact at_35c
  | 7, _ => exact at_35e
  | 8, _ => exact at_360
  | 9, _ => exact at_362
  | 10, _ => exact at_364

/-- The state at LEAVE with status `st`. -/
structure AtL (b : Nat) (e : Env) (m : Bytes) (a : Args) (st : Nat) (u : CPU) : Prop where
  pc : u.pc = e.base + ofN 0xe60
  sp : u.reg 2 = sp1 e
  r8 : u.reg 8 = e.cpu.reg 8
  r27 : u.reg 27 = e.cpu.reg 27
  a0 : u.reg 10 = ofN st
  slots : ∀ k, k < 11 → u.mem.read64 (slot (e.cpu.reg 2) k) = e.cpu.reg (savedReg k)
  auth : Auth e.cpu.mem u.mem
  placed : Placed e.base u.mem
  chg : Chg b e (writable m a) m u.mem
  res : result m a st (fun p => u.mem.read8 p)

/-- The state at the return. -/
structure Ends (e : Env) (m : Bytes) (a : Args) (st : Nat) (t : CPU) : Prop where
  pc : t.pc = e.cpu.reg 1
  sp : t.reg 2 = e.cpu.reg 2
  saved : ∀ x ∈ calleeSaved, t.reg x = e.cpu.reg x
  st : (t.reg 10).toNat = st
  res : result m a (t.reg 10).toNat (fun p => t.mem.read8 p)

/-- The accesses of LEAVE. -/
def finAcc (base : Addr) (sp : Addr) : List Access := leaveAcc base 0xe60 sp

theorem finish {b : Nat} {e : Env} {m : Bytes} {a : Args} (adm : Adm b e m a) (hb : 208 ≤ b) {st : Nat}
    (hst : st < 2 ^ 64) {u : CPU} (h : AtL b e m a st u) :
    ∃ t, Done e.base u t (finAcc e.base (e.cpu.reg 2)) 13 [] ∧ (∀ x ∈ finAcc e.base (e.cpu.reg 2), Q b e m a x) ∧
      Ends e m a st t ∧ Chg b e (writable m a) m t.mem := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have canR : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canRead (e.cpu.reg 2 - BitVec.ofNat 64 j) 1 = true :=
    fun j h0 hj => (adm.stackPerm _ (ssz_level_root.stack_below j h0 (by omega) big rfl)).1
  obtain ⟨t, d, tpc, t2, tk, tx, tm⟩ := Ssz.RISCV64.FrameMacros.leave (F := 208) (e.cpu.reg 2) adm.placed h.auth h.pc
    (by imgB) (by decide) (by decide) (by decide) (by omega) adm.spAligned h.sp listed_leave at_366 at_368 canR
  have ne : ∀ k, k < 11 → (10 : Reg) ≠ savedReg k := by decide
  have t10 : t.reg 10 = ofN st := by rw [tx 10 (by decide) ne, h.a0]
  have s10 : (t.reg 10).toNat = st := by rw [t10, toNat_of hst]
  refine ⟨t, d, ?_, ⟨?_, t2, ?_, s10, ?_⟩, by rw [tm]; exact h.chg⟩
  · intro x hx
    simp only [finAcc, leaveAcc, List.mem_append, List.mem_cons, List.mem_flatMap, List.mem_range'_1,
      List.not_mem_nil, or_false] at hx
    rcases hx with ⟨k, hk, hx⟩ | hx | hx
    · rcases hx with rfl | rfl
      · exact Footprint.ok_fetch _ _
      · exact ssz_level_root.ok_read_stack (96 - 8 * k) (by omega) (by omega) big (by unfold slot; rfl)
    · subst hx; exact Footprint.ok_fetch _ _
    · subst hx; exact Footprint.ok_fetch _ _
  · rw [tpc, h.slots 0 (by omega)]
    exact aligned_return _ adm.raEven
  · intro x hx
    simp only [calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [tx 8 (by decide) (by decide), h.r8]
    · rw [show (9 : Reg) = savedReg 1 from rfl, tk 1 (by omega), h.slots 1 (by omega)]
    · rw [show (18 : Reg) = savedReg 2 from rfl, tk 2 (by omega), h.slots 2 (by omega)]
    · rw [show (19 : Reg) = savedReg 3 from rfl, tk 3 (by omega), h.slots 3 (by omega)]
    · rw [show (20 : Reg) = savedReg 4 from rfl, tk 4 (by omega), h.slots 4 (by omega)]
    · rw [show (21 : Reg) = savedReg 5 from rfl, tk 5 (by omega), h.slots 5 (by omega)]
    · rw [show (22 : Reg) = savedReg 6 from rfl, tk 6 (by omega), h.slots 6 (by omega)]
    · rw [show (23 : Reg) = savedReg 7 from rfl, tk 7 (by omega), h.slots 7 (by omega)]
    · rw [show (24 : Reg) = savedReg 8 from rfl, tk 8 (by omega), h.slots 8 (by omega)]
    · rw [show (25 : Reg) = savedReg 9 from rfl, tk 9 (by omega), h.slots 9 (by omega)]
    · rw [show (26 : Reg) = savedReg 10 from rfl, tk 10 (by omega), h.slots 10 (by omega)]
    · rw [tx 27 (by decide) (by decide), h.r27]
  · rw [s10, tm]; exact h.res

/-! ## The status loads before LEAVE -/

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {W : List (Addr × Addr)} {R : Regs}

theorem hfq : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k

/-- 0xe40: `li a0, 0`, `j` LEAVE. -/
theorem exOk : RQ Tr e.base e.cpu (Q b e m a) 0xe40 W R 0xe60 W (Function.update R 10 (some 0x0))
    [.fetch (e.base + ofN 0xe40) 2, .fetch (e.base + ofN 0xe42) 2] 2 :=
  (q1 hfq (liR at_330 (by imgB) (by decide) rfl (by decide))).trans
    (q1 hfq (jumpR at_332 (by imgB) (by decide) (T := 0xe60) (by decide)))

/-- 0xe44: `li a0, BUFFER_TOO_SMALL`, `j` LEAVE. -/
theorem exSmall : RQ Tr e.base e.cpu (Q b e m a) 0xe44 W R 0xe60 W (Function.update R 10 (some 0x1))
    [.fetch (e.base + ofN 0xe44) 2, .fetch (e.base + ofN 0xe46) 2] 2 :=
  (q1 hfq (liR at_334 (by imgB) (by decide) rfl (by decide))).trans
    (q1 hfq (jumpR at_336 (by imgB) (by decide) (T := 0xe60) (by decide)))

/-- 0xe48: `li a0, ROOT_HAS_NO_BRANCH`, `j` LEAVE. -/
theorem exRoot : RQ Tr e.base e.cpu (Q b e m a) 0xe48 W R 0xe60 W (Function.update R 10 (some 0x1d))
    [.fetch (e.base + ofN 0xe48) 2, .fetch (e.base + ofN 0xe4a) 2] 2 :=
  (q1 hfq (liR at_338 (by imgB) (by decide) rfl (by decide))).trans
    (q1 hfq (jumpR at_33a (by imgB) (by decide) (T := 0xe60) (by decide)))

/-- 0xe4c: `li a0, NOT_A_GINDEX`, `j` LEAVE. -/
theorem exGindex : RQ Tr e.base e.cpu (Q b e m a) 0xe4c W R 0xe60 W (Function.update R 10 (some 0x18))
    [.fetch (e.base + ofN 0xe4c) 2, .fetch (e.base + ofN 0xe4e) 2] 2 :=
  (q1 hfq (liR at_33c (by imgB) (by decide) rfl (by decide))).trans
    (q1 hfq (jumpR at_33e (by imgB) (by decide) (T := 0xe60) (by decide)))

/-- 0xe50: `li a0, PATH_INTO_MIXIN`, `j` LEAVE. -/
theorem exMixin : RQ Tr e.base e.cpu (Q b e m a) 0xe50 W R 0xe60 W (Function.update R 10 (some 0x19))
    [.fetch (e.base + ofN 0xe50) 2, .fetch (e.base + ofN 0xe52) 2] 2 :=
  (q1 hfq (liR at_340 (by imgB) (by decide) rfl (by decide))).trans
    (q1 hfq (jumpR at_342 (by imgB) (by decide) (T := 0xe60) (by decide)))

/-- 0xe54: `li a0, PATH_INTO_PACKED`, `j` LEAVE. -/
theorem exPacked : RQ Tr e.base e.cpu (Q b e m a) 0xe54 W R 0xe60 W (Function.update R 10 (some 0x1a))
    [.fetch (e.base + ofN 0xe54) 2, .fetch (e.base + ofN 0xe56) 2] 2 :=
  (q1 hfq (liR at_344 (by imgB) (by decide) rfl (by decide))).trans
    (q1 hfq (jumpR at_346 (by imgB) (by decide) (T := 0xe60) (by decide)))

/-- 0xe58: `li a0, PATH_INTO_GAP`, `j` LEAVE. -/
theorem exGap : RQ Tr e.base e.cpu (Q b e m a) 0xe58 W R 0xe60 W (Function.update R 10 (some 0x1b))
    [.fetch (e.base + ofN 0xe58) 2, .fetch (e.base + ofN 0xe5a) 2] 2 :=
  (q1 hfq (liR at_348 (by imgB) (by decide) rfl (by decide))).trans
    (q1 hfq (jumpR at_34a (by imgB) (by decide) (T := 0xe60) (by decide)))

/-- 0xe5c: `li a0, PATH_PAST_SPINE`, falls into LEAVE. -/
theorem exPast : RQ Tr e.base e.cpu (Q b e m a) 0xe5c W R 0xe60 W (Function.update R 10 (some 0x20))
    [.fetch (e.base + ofN 0xe5c) 4] 1 :=
  q1 hfq (liR at_34c (by imgB) (by decide) rfl (by decide))

end

/-! ## The refusals before SETUP_CTX -/

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- A run from the entry with only the stores of ENTER ends in an `AtL` state. -/
theorem atL_of_enter (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) {st : Nat} {u : CPU} {R : Regs}
    (su : St Tr e.base e.cpu 0xe60 (enterWrites e.cpu) R u) (h2 : R 2 = some (sp1 e))
    (h10 : R 10 = some (ofN st)) (hres : walk m a = .error st) : AtL b e m a st u := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have chg : Chg b e (writable m a) m u.mem := by
    rw [su.mem]; exact Chg.writes (Chg.entry adm) (ssz_hash_tree_root.enter_stack (by omega) big)
  refine ⟨su.pc, su.known 2 _ h2, su.frame 8 rfl, su.frame 27 rfl, su.known 10 _ h10,
    fun k hk => ?_, su.auth, placed_of_chg adm su.auth chg, chg, result_err ent hres _⟩
  rw [su.mem]; exact Ssz.RISCV64.FrameMacros.enter_read64 _ _ (by omega) hk

/-- Index 0: from the entry to LEAVE with status `NOT_A_GINDEX`. -/
theorem pathZero (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (h0 : index m a = 0) :
    ∃ u A, Seg e.base e.cpu.mem e.cpu 0 u 0 A 26 [] ∧ (∀ x ∈ A, Q b e m a x) ∧
      AtL b e m a Status.NOT_A_GINDEX u := by
  obtain ⟨A0, R0⟩ := pre ent adm hb
  have R := (R0.trans (brZero h0)).trans exGindex
  obtain ⟨u, g, su⟩ := R.1 adm.placed e.cpu (st0 ent adm)
  exact ⟨u, _, g, R.2, atL_of_enter ent adm hb su rfl rfl (walk_zero h0)⟩

/-- Index 1: from the entry to LEAVE with status `ROOT_HAS_NO_BRANCH`. -/
theorem pathOne (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (h0 : index m a ≠ 0) (h1 : index m a = 1) :
    ∃ u A, Seg e.base e.cpu.mem e.cpu 0 u 0 A 28 [] ∧ (∀ x ∈ A, Q b e m a x) ∧
      AtL b e m a Status.ROOT_HAS_NO_BRANCH u := by
  obtain ⟨A0, R0⟩ := pre ent adm hb
  have R := ((R0.trans (brZeroF h0)).trans (brOne h1)).trans exRoot
  obtain ⟨u, g, su⟩ := R.1 adm.placed e.cpu (st0 ent adm)
  exact ⟨u, _, g, R.2, atL_of_enter ent adm hb su rfl rfl (walk_one h1)⟩

/-- From the entry to SETUP_CTX or to the scratch refusal: the run to the scratch check. -/
theorem toCheck (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (h0 : index m a ≠ 0) (h1 : index m a ≠ 1) :
    ∃ A, RQ Tr e.base e.cpu (Q b e m a) 0xb10 [] (view0 a e.cpu) 0xb5a (enterWrites e.cpu) (viewC m a e) A 28 := by
  obtain ⟨A0, R0⟩ := pre ent adm hb
  obtain ⟨A2, R2⟩ := ldC ent adm hb
  exact ⟨_, ((R0.trans (brZeroF h0)).trans (brOneF h1)).trans R2⟩

/-- The scratch check fails: from the entry to LEAVE with status `BUFFER_TOO_SMALL`. -/
theorem pathSmall (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (h0 : index m a ≠ 0) (h1 : index m a ≠ 1)
    (hsm : scr m a < nScr m a) :
    ∃ u A, Seg e.base e.cpu.mem e.cpu 0 u 0 A 31 [] ∧ (∀ x ∈ A, Q b e m a x) ∧
      AtL b e m a Status.BUFFER_TOO_SMALL u := by
  obtain ⟨A0, R0⟩ := toCheck ent adm hb h0 h1
  have R := (R0.trans (brSmall hsm)).trans exSmall
  obtain ⟨u, g, su⟩ := R.1 adm.placed e.cpu (st0 ent adm)
  exact ⟨u, _, g, R.2, atL_of_enter ent adm hb su rfl rfl (walk_small ent.1.1 h0 h1 hsm)⟩

end

end Ssz.RISCV64.ssz_build_proof
