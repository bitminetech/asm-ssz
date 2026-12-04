import SszProofs.X86_64.ssz_verify_merkle_proof.Piece
import SszProofs.X86_64.ssz_verify_merkle_proof.Tail
import SszProofs.Reference.VerifyWalk

/-! `ssz_verify_merkle_proof` from its entry through the three checks: ENTER, the
`gindex` load and test, `bsr` and the depth test, the branch count compare. Each
stage is a piece of the run with its state facts. -/
namespace Ssz.X86_64.ssz_verify_merkle_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.VerifyMerkleProof
open Crypto.ARM64.Imported (DataAccess)

theorem readLE_lt (m : Bytes) : ∀ (a n : Nat), readLE m a n < 256 ^ n
  | _, 0 => by simp [readLE]
  | a, n + 1 => by
    have := readLE_lt m (a + 1) n
    have b : (byteAt m a).toNat < 256 := (byteAt m a).toNat_lt
    rw [readLE, Nat.pow_succ]
    omega

theorem u64At_lt (m : Bytes) (a : Nat) : u64At m a < 2 ^ 64 := readLE_lt m a 8

/-- A conditional jump, taken or not. -/
theorem jcc_eq (s : Cpu) (live : s.ms = none) (c : Cc) (d : Val) (len : Nat)
    (can : canonical (s.rip + BitVec.ofNat 64 len + d) = true) :
    X86.step ⟨.jcc c d, len⟩ s =
      {s with rip := if c.eval s.flags then s.rip + BitVec.ofNat 64 len + d else s.rip + BitVec.ofNat 64 len} := by
  cases hc : c.eval s.flags
  · rw [jcc_not s live c d len hc]; simp
  · rw [jcc_taken s live c d len hc can]; simp

theorem jmp_eq (s : Cpu) (live : s.ms = none) (d : Val) (len : Nat)
    (can : canonical (s.rip + BitVec.ofNat 64 len + d) = true) :
    X86.step ⟨.jmp (.rel d), len⟩ s = {s with rip := s.rip + BitVec.ofNat 64 len + d} :=
  jmp_step s live d len can

/-- The ENTER accesses: six pushes below the entry RSP. -/
def enterAcc (sp : Val) : List DataAccess :=
  [⟨true, sp - 8, 8⟩, ⟨true, sp - 16, 8⟩, ⟨true, sp - 24, 8⟩, ⟨true, sp - 32, 8⟩, ⟨true, sp - 40, 8⟩,
   ⟨true, sp - 48, 8⟩]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The RSP of the body: 184 bytes below the entry RSP. -/
abbrev SP : Val := BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 184)

theorem sp_eq : e.cpu.regs.get .rsp - 48 - 0x88 = SP (e := e) := by
  rw [BitVec.sub_sub, show (48 : Val) + 0x88 = BitVec.ofNat 64 184 from rfl, h.rsp_sub 184 (by omega)]

theorem depth_sp : (e.cpu.regs.get .rsp + 8 - SP (e := e)).toNat ≤ 704 :=
  depth_of h.room.1 184 (by omega) rfl

theorem readable_gindex (j : Nat) (hj : j < 8) : readable m a (BitVec.ofNat 64 (a.gindex + j)) :=
  Or.inr (Or.inl (within_of h.gindexFits (by omega) (by omega)))

theorem readable_header (j : Nat) (hj : j < 24) : readable m a (BitVec.ofNat 64 (a.branch + j)) :=
  Or.inr (Or.inr (Or.inr (Or.inl (within_of h.headerFits (by omega) (by omega)))))

theorem gindex_load {M : Mem} (hk : Setup.Keep e M) :
    M.readSize .q (BitVec.ofNat 64 a.gindex) = BitVec.ofNat 64 (gOf m a) :=
  h.keep_u64 hk _ h.gindexFits (fun j hj => h.readable_not_stack (h.readable_gindex j hj))

theorem header_load {M : Mem} (hk : Setup.Keep e M) (k : Nat) (hk8 : k + 8 ≤ 24) :
    M.readSize .q (BitVec.ofNat 64 (a.branch + k)) = BitVec.ofNat 64 (u64At m (a.branch + k)) :=
  h.keep_u64 hk _ (by have := h.headerFits; omega)
    (fun j hj => by rw [Nat.add_assoc]; exact h.readable_not_stack (h.readable_header (k + j) (by omega)))

/-! ## ENTER -/

/-- The state after ENTER. -/
abbrev T0 : Cpu := runBlock (enterCode 0x88 7) e.cpu

theorem t0_facts :
    (T0 (e := e)).ms = none ∧ (T0 (e := e)).rip = pcAt e.link 17 ∧ (T0 (e := e)).regs.get .rsp = SP (e := e) ∧
    (∀ g, g ≠ .rsp → (T0 (e := e)).regs.get g = e.cpu.regs.get g) ∧ (T0 (e := e)).mem = F (e := e) := by
  obtain ⟨l0, p0, r0, g0, m0⟩ := enter_final e.cpu h.adm.live 0x88 7
  refine ⟨l0, ?_, by rw [r0, h.sp_eq], g0, m0⟩
  rw [p0, h.adm.pc]; exact pc_next e.link 0 17

theorem enter_piece : ∃ tr, Piece e e.cpu (T0 (e := e)) tr (enterAcc (e.cpu.regs.get .rsp)) 7 0 := by
  have st : Straight e.link (enterCode 0x88 7) e.cpu := by
    apply enter_straight e.cpu h.adm.live 0x88 7 e.link h.adm.loaded.text
    intro d lo hi
    have hd : d = BitVec.ofNat 64 d.toNat := by simp
    rw [hd, h.rsp_sub _ (by omega)]
    exact h.textApart_stack _ (by omega) (by omega)
  exact block_piece e 0 _ enter_listed e.cpu (by rw [h.adm.pc]; rfl) st (enter_plain _ _) _
    (by rw [enter_access e.cpu h.adm.live]; rfl)
    (by
      intro x hx
      have := List.mem_map_of_mem (f := fun x : Cpu × Instr => x.1.regs.get .rsp) hx
      rw [enter_rsp e.cpu h.adm.live] at this
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      have room := h.room.1
      rcases this with c | c | c | c | c | c | c <;> rw [c]
      · exact depth_of room 0 (by omega) (by simp)
      all_goals first
        | exact depth_of room 8 (by omega) (h.rsp_sub 8 (by omega))
        | exact depth_of room 16 (by omega) (h.rsp_sub 16 (by omega))
        | exact depth_of room 24 (by omega) (h.rsp_sub 24 (by omega))
        | exact depth_of room 32 (by omega) (h.rsp_sub 32 (by omega))
        | exact depth_of room 40 (by omega) (h.rsp_sub 40 (by omega))
        | exact depth_of room 48 (by omega) (h.rsp_sub 48 (by omega)))

/-! ## The `gindex` test -/

abbrev T1 : Cpu := runBlock chk1 (T0 (e := e))

theorem t1_facts :
    (T1 (e := e)).ms = none ∧ (T1 (e := e)).rip = pcAt e.link 23 ∧ (T1 (e := e)).regs.get .rsp = SP (e := e) ∧
    (T1 (e := e)).regs.get .r12 = BitVec.ofNat 64 (gOf m a) ∧
    (∀ g, g ≠ .rsp → g ≠ .r12 → (T1 (e := e)).regs.get g = e.cpu.regs.get g) ∧
    (T1 (e := e)).mem = F (e := e) ∧ (T1 (e := e)).flags.zf = decide (gOf m a = 0) := by
  obtain ⟨l0, p0, r0, g0, m0⟩ := h.t0_facts
  obtain ⟨l1, p1, r1, g1, m1, z1⟩ := chk1_facts _ l0
  have ld : (T0 (e := e)).mem.readSize .q ((T0 (e := e)).regs.get .rdx) = BitVec.ofNat 64 (gOf m a) := by
    rw [g0 .rdx (by decide), h.rdx, m0]; exact h.gindex_load (keep_F)
  have lt : gOf m a < 2 ^ 64 := u64At_lt m a.gindex
  refine ⟨l1, by rw [p1, p0, pc_next], by rw [g1 .rsp (by decide), r0], by rw [r1, ld],
    fun g hg hg' => by rw [g1 g hg', g0 g hg], by rw [m1, m0], ?_⟩
  rw [z1, ld]
  apply decide_eq_decide.mpr
  constructor
  · intro c; have := congrArg BitVec.toNat c; rw [toNat_ofNat_lt lt] at this; simpa [gOf] using this
  · intro c; rw [c]; rfl

theorem chk1_piece : ∃ tr, Piece e (T0 (e := e)) (T1 (e := e)) tr [⟨false, BitVec.ofNat 64 a.gindex, 8⟩] 2 0 := by
  obtain ⟨l0, p0, r0, g0, m0⟩ := h.t0_facts
  apply block_piece e 17 chk1 chk1_listed _ p0
  · have t : TextLoaded e.link (T0 (e := e)).mem := by rw [m0]; exact h.keep_text keep_F
    simp only [Straight, chk1, ld]
    simp only [movLoad_step, testRR_step, l0]
    simp [t]
  · decide
  · rw [chk1_access _ l0, g0 .rdx (by decide), h.rdx]
  · have rsp : ∀ x ∈ observe (T0 (e := e)) chk1, x.1.regs.get .rsp = SP (e := e) := by
      simp only [observe, chk1, ld]
      simp only [movLoad_step, l0]
      simp (config := {decide := true}) [Regs.get_set_ne, r0]
    intro x hx; rw [rsp x hx]; exact h.depth_sp

/-- After the `gindex` jump. -/
abbrev T2 : Cpu := X86.step jz1 (T1 (e := e))

theorem t2_eq : (T2 (e := e)) = {(T1 (e := e)) with
    rip := if gOf m a = 0 then pcAt e.link 367 else pcAt e.link 29} := by
  obtain ⟨l1, p1, -, -, -, -, z1⟩ := h.t1_facts
  have j : pcAt e.link 23 + BitVec.ofNat 64 6 + 0x152 = pcAt e.link 367 := pc_jump e.link 23 6 367 _ (by decide)
  rw [show (T2 (e := e)) = X86.step ⟨.jcc .e 0x152, 6⟩ (T1 (e := e)) from rfl,
    jcc_eq _ l1 _ _ _ (by rw [p1, j]; exact pc_canonical e.link h.adm.valid 367 (by omega))]
  simp only [Cc.eval, z1, decide_eq_true_eq]
  rw [p1, j, pc_next]

theorem jz1_piece : Piece e (T1 (e := e)) (T2 (e := e)) [((T1 (e := e)).rip, jz1)] [] 1 0 := by
  obtain ⟨l1, p1, r1, -, -, m1, -⟩ := h.t1_facts
  have := one_piece e 23 jz1 jz1_listed _ p1 l1 (by rw [m1]; exact h.keep_text keep_F) rfl rfl
    (by rw [r1]; exact h.depth_sp)
  rwa [show accessOf jz1 (T1 (e := e)) = [] from accessOf_jcc _ _ _ _] at this

/-! ## The depth test -/

abbrev T3 : Cpu := runBlock chk2 (T2 (e := e))

theorem t3_facts (g0 : gOf m a ≠ 0) :
    (T3 (e := e)).ms = none ∧ (T3 (e := e)).rip = pcAt e.link 36 ∧ (T3 (e := e)).regs.get .rsp = SP (e := e) ∧
    (T3 (e := e)).regs.get .r12 = BitVec.ofNat 64 (gOf m a) ∧
    (T3 (e := e)).regs.get .rax = BitVec.ofNat 64 (Nat.log2 (gOf m a)) ∧
    (∀ g, g ≠ .rsp → g ≠ .r12 → g ≠ .rax → (T3 (e := e)).regs.get g = e.cpu.regs.get g) ∧
    (T3 (e := e)).mem = F (e := e) ∧ (T3 (e := e)).flags.zf = decide (Nat.log2 (gOf m a) = 0) := by
  obtain ⟨l1, p1, r1, q1, g1, m1, -⟩ := h.t1_facts
  have lt : gOf m a < 2 ^ 64 := u64At_lt m a.gindex
  have e2 := h.t2_eq
  have r12 : (T2 (e := e)).regs.get .r12 = BitVec.ofNat 64 (gOf m a) := by rw [e2]; exact q1
  have nz : (T2 (e := e)).regs.get .r12 ≠ 0 := by
    rw [r12]; intro c; have := congrArg BitVec.toNat c; rw [toNat_ofNat_lt lt] at this; exact g0 this
  have l2 : (T2 (e := e)).ms = none := by rw [e2]; exact l1
  obtain ⟨l3, p3, a3, g3, m3, z3⟩ := chk2_facts _ l2 nz
  rw [r12, toNat_ofNat_lt lt] at a3 z3
  have hl : Nat.log2 (gOf m a) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.log2_le_self _) lt
  refine ⟨l3, ?_, ?_, ?_, a3, ?_, ?_, ?_⟩
  · rw [p3, e2]; simp only [g0, if_false]; rw [pc_next]
  · rw [g3 .rsp (by decide), e2]; exact r1
  · rw [g3 .r12 (by decide)]; exact r12
  · intro g hg hg' hg''; rw [g3 g hg'', e2]; exact g1 g hg hg'
  · rw [m3, e2]; exact m1
  · rw [z3]; apply decide_eq_decide.mpr
    constructor
    · intro c; have := congrArg BitVec.toNat c; rw [toNat_ofNat_lt hl] at this; simpa using this
    · intro c; simp [c]

theorem chk2_piece (g0 : gOf m a ≠ 0) : ∃ tr, Piece e (T2 (e := e)) (T3 (e := e)) tr [] 2 0 := by
  obtain ⟨l1, p1, r1, q1, g1, m1, -⟩ := h.t1_facts
  have lt : gOf m a < 2 ^ 64 := u64At_lt m a.gindex
  have e2 := h.t2_eq
  have r12 : (T2 (e := e)).regs.get .r12 = BitVec.ofNat 64 (gOf m a) := by rw [e2]; exact q1
  have nz : (T2 (e := e)).regs.get .r12 ≠ 0 := by
    rw [r12]; intro c; have := congrArg BitVec.toNat c; rw [toNat_ofNat_lt lt] at this; exact g0 this
  have l2 : (T2 (e := e)).ms = none := by rw [e2]; exact l1
  have rs : (T2 (e := e)).regs.get .rsp = SP (e := e) := by rw [e2]; exact r1
  apply block_piece e 29 chk2 chk2_listed _ (by rw [e2]; simp only [g0, if_false])
  · have t : TextLoaded e.link (T2 (e := e)).mem := by rw [e2]; simp only; rw [m1]; exact h.keep_text keep_F
    simp only [Straight, chk2]
    rw [bsr_step _ l2 _ _ _ nz]
    simp only [testRR_step, l2]
    simp [t]
  · decide
  · exact chk2_access _ l2 nz
  · have rsp : ∀ x ∈ observe (T2 (e := e)) chk2, x.1.regs.get .rsp = SP (e := e) := by
      simp only [observe, chk2]
      rw [bsr_step _ l2 _ _ _ nz]
      simp (config := {decide := true}) [Regs.get_set_ne, rs]
    intro x hx; rw [rsp x hx]; exact h.depth_sp

abbrev T4 : Cpu := X86.step jz2 (T3 (e := e))

theorem t4_eq (g0 : gOf m a ≠ 0) : (T4 (e := e)) = {(T3 (e := e)) with
    rip := if Nat.log2 (gOf m a) = 0 then pcAt e.link 374 else pcAt e.link 42} := by
  obtain ⟨l3, p3, -, -, -, -, -, z3⟩ := h.t3_facts g0
  have j : pcAt e.link 36 + BitVec.ofNat 64 6 + 0x14c = pcAt e.link 374 := pc_jump e.link 36 6 374 _ (by decide)
  rw [show (T4 (e := e)) = X86.step ⟨.jcc .e 0x14c, 6⟩ (T3 (e := e)) from rfl,
    jcc_eq _ l3 _ _ _ (by rw [p3, j]; exact pc_canonical e.link h.adm.valid 374 (by omega))]
  simp only [Cc.eval, z3, decide_eq_true_eq]
  rw [p3, j, pc_next]

theorem jz2_piece (g0 : gOf m a ≠ 0) : Piece e (T3 (e := e)) (T4 (e := e)) [((T3 (e := e)).rip, jz2)] [] 1 0 := by
  obtain ⟨l3, p3, r3, -, -, -, m3, -⟩ := h.t3_facts g0
  have := one_piece e 36 jz2 jz2_listed _ p3 l3 (by rw [m3]; exact h.keep_text keep_F) rfl rfl
    (by rw [r3]; exact h.depth_sp)
  rwa [show accessOf jz2 (T3 (e := e)) = [] from accessOf_jcc _ _ _ _] at this

/-! ## The branch length test -/

abbrev T5 : Cpu := runBlock chk3 (T4 (e := e))

theorem t5_facts (g0 : gOf m a ≠ 0) (d0 : Nat.log2 (gOf m a) ≠ 0) :
    (T5 (e := e)).ms = none ∧ (T5 (e := e)).rip = pcAt e.link 49 ∧ (T5 (e := e)).regs.get .rsp = SP (e := e) ∧
    (T5 (e := e)).regs.get .r12 = BitVec.ofNat 64 (gOf m a) ∧
    (T5 (e := e)).regs.get .rbp = BitVec.ofNat 64 (dOf m a) ∧
    (∀ g, g ≠ .rsp → g ≠ .r12 → g ≠ .rax → g ≠ .rbp → (T5 (e := e)).regs.get g = e.cpu.regs.get g) ∧
    (T5 (e := e)).mem = F (e := e) ∧ (T5 (e := e)).flags.zf = decide (dOf m a = Nat.log2 (gOf m a)) := by
  obtain ⟨l3, p3, r3, q3, a3, g3, m3, -⟩ := h.t3_facts g0
  have e4 := h.t4_eq g0
  have l4 : (T4 (e := e)).ms = none := by rw [e4]; exact l3
  obtain ⟨l5, p5, b5, g5, m5, z5⟩ := chk3_facts _ l4
  have rsi : (T4 (e := e)).regs.get .rsi = BitVec.ofNat 64 a.branch := by
    rw [e4]; exact (g3 .rsi (by decide) (by decide) (by decide)).trans h.rsi
  have mm : (T4 (e := e)).mem = F (e := e) := by rw [e4]; exact m3
  have ld : (T4 (e := e)).mem.readSize .q ((T4 (e := e)).regs.get .rsi + 0x10) = BitVec.ofNat 64 (dOf m a) := by
    rw [rsi, mm, ofNat_add_lit]; exact h.header_load keep_F 16 (by omega)
  have lt : gOf m a < 2 ^ 64 := u64At_lt m a.gindex
  have dl := u64At_lt m (a.branch + 16)
  have hl : Nat.log2 (gOf m a) < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.log2_le_self _) lt
  refine ⟨l5, ?_, ?_, ?_, by rw [b5, ld], ?_, by rw [m5, mm], ?_⟩
  · rw [p5, e4]; simp only [d0, if_false]; rw [pc_next]
  · rw [g5 .rsp (by decide), e4]; exact r3
  · rw [g5 .r12 (by decide), e4]; exact q3
  · intro g hg hg' hg'' hg'''; rw [g5 g hg''', e4]; exact g3 g hg hg' hg''
  · have a4 : (T4 (e := e)).regs.get .rax = BitVec.ofNat 64 (Nat.log2 (gOf m a)) := by rw [e4]; exact a3
    rw [z5, ld, a4]
    apply decide_eq_decide.mpr
    constructor
    · intro c; have := congrArg BitVec.toNat c
      rw [toNat_ofNat_lt hl, toNat_ofNat_lt (by unfold dOf branchCount; exact dl)] at this; exact this
    · intro c; rw [c]

theorem chk3_piece (g0 : gOf m a ≠ 0) (d0 : Nat.log2 (gOf m a) ≠ 0) :
    ∃ tr, Piece e (T4 (e := e)) (T5 (e := e)) tr [⟨false, BitVec.ofNat 64 a.branch + 0x10, 8⟩] 2 0 := by
  obtain ⟨l3, p3, r3, q3, a3, g3, m3, -⟩ := h.t3_facts g0
  have e4 := h.t4_eq g0
  have l4 : (T4 (e := e)).ms = none := by rw [e4]; exact l3
  have rs : (T4 (e := e)).regs.get .rsp = SP (e := e) := by rw [e4]; exact r3
  apply block_piece e 42 chk3 chk3_listed _ (by rw [e4]; simp only [d0, if_false])
  · have t : TextLoaded e.link (T4 (e := e)).mem := by rw [e4]; simp only; rw [m3]; exact h.keep_text keep_F
    simp only [Straight, chk3, ld]
    simp only [movLoad_step, cmpRegReg_step, l4]
    simp [t]
  · decide
  · rw [chk3_access _ l4, e4]; simp only; rw [g3 .rsi (by decide) (by decide) (by decide), h.rsi]
  · have rsp : ∀ x ∈ observe (T4 (e := e)) chk3, x.1.regs.get .rsp = SP (e := e) := by
      simp only [observe, chk3, ld]
      simp only [movLoad_step, l4]
      simp (config := {decide := true}) [Regs.get_set_ne, rs]
    intro x hx; rw [rsp x hx]; exact h.depth_sp

abbrev T6 : Cpu := X86.step jne3 (T5 (e := e))

theorem t6_eq (g0 : gOf m a ≠ 0) (d0 : Nat.log2 (gOf m a) ≠ 0) : (T6 (e := e)) = {(T5 (e := e)) with
    rip := if dOf m a ≠ Nat.log2 (gOf m a) then pcAt e.link 381 else pcAt e.link 55} := by
  obtain ⟨l5, p5, -, -, -, -, -, z5⟩ := h.t5_facts g0 d0
  have j : pcAt e.link 49 + BitVec.ofNat 64 6 + 0x146 = pcAt e.link 381 := pc_jump e.link 49 6 381 _ (by decide)
  rw [show (T6 (e := e)) = X86.step ⟨.jcc .ne 0x146, 6⟩ (T5 (e := e)) from rfl,
    jcc_eq _ l5 _ _ _ (by rw [p5, j]; exact pc_canonical e.link h.adm.valid 381 (by omega))]
  by_cases c : dOf m a = Nat.log2 (gOf m a)
  · simp [Cc.eval, z5, p5, j, pc_next, c]
  · simp [Cc.eval, z5, p5, j, pc_next, c]

theorem jne3_piece (g0 : gOf m a ≠ 0) (d0 : Nat.log2 (gOf m a) ≠ 0) :
    Piece e (T5 (e := e)) (T6 (e := e)) [((T5 (e := e)).rip, jne3)] [] 1 0 := by
  obtain ⟨l5, p5, r5, -, -, -, m5, -⟩ := h.t5_facts g0 d0
  have := one_piece e 49 jne3 jne3_listed _ p5 l5 (by rw [m5]; exact h.keep_text keep_F) rfl rfl
    (by rw [r5]; exact h.depth_sp)
  rwa [show accessOf jne3 (T5 (e := e)) = [] from accessOf_jcc _ _ _ _] at this

end Setup

end Ssz.X86_64.ssz_verify_merkle_proof
