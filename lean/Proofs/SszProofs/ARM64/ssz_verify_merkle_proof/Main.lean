import SszProofs.ARM64.ssz_verify_merkle_proof.Setup

/-!
The whole call of `ssz_verify_merkle_proof` from `MEntry`: ENTER, the three
checks with their exits (`NOT_A_GINDEX`, `ROOT_HAS_NO_BRANCH`,
`BRANCH_LENGTH`), or the setup, the loop over all levels and the comparison
with `root`. `run_all` gives the call (`Walk`), its asm-ssz events `ownTrace`
up to the events inside `crypto_sha256`, its length, and the `Outcome`.
-/

namespace Ssz.ARM64.ssz_verify_merkle_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

variable {base sha : BitVec 64} {s : State}

/-- The state at return. -/
structure Done (s f : State) (code : BitVec 64) (W : BitVec 64 → Prop) : Prop where
  sp : f.sp = s.sp
  pc : f.pc = s.readReg64 (x 30)
  regs : ∀ n, 19 ≤ n → n ≤ 30 → f.readReg64 (x n) = s.readReg64 (x n)
  x18 : f.readReg64 (x 18) = s.readReg64 (x 18)
  x0 : f.readReg64 (x 0) = code
  same : ∀ p, ¬InStack s.sp p → ¬W p → f.mem.read8 p = s.mem.read8 p

/-- The depth `floor(log2 g)`. -/
def depthOf (s : State) : Nat := Nat.log2 (gOf s).toNat

/-- The success path: index not 0, depth not 0, `count` equal to the depth. -/
def OkPath (s : State) : Prop := gOf s ≠ 0#64 ∧ depthOf s ≠ 0 ∧ cntOf s = BitVec.ofNat 64 (depthOf s)

/-- The asm-ssz events of a call, from its public values: the placement, SP, the five
argument registers, and the index, `offset` and `count` that it reads. -/
def ownTraceOf (base sha S L B G R V g off cnt : BitVec 64) : List Event :=
  if g = 0#64 then
    preTrace base S G ++ [plainEv base 4828 S, plainEv base 4832 S] ++ leaveTrace base 4848 (frameOf S) 224
  else if Nat.log2 g.toNat = 0 then
    preTrace base S G ++ depthTrace base S ++ [plainEv base 4836 S, plainEv base 4840 S] ++
      leaveTrace base 4848 (frameOf S) 224
  else if cnt ≠ BitVec.ofNat 64 (Nat.log2 g.toNat) then
    preTrace base S G ++ depthTrace base S ++ countTrace base S B ++ [plainEv base 4844 S] ++
      leaveTrace base 4848 (frameOf S) 224
  else
    preTrace base S G ++ depthTrace base S ++ countTrace base S B ++ setupTrace base S L B ++
      loopTrace base sha S B off g 0 cnt.toNat ++ finalTrace base S R V

/-- The number of `crypto_sha256` calls, from the index and `count`. -/
def callsOfV (g cnt : BitVec 64) : Nat :=
  if g = 0#64 then 0 else if Nat.log2 g.toNat = 0 then 0
  else if cnt ≠ BitVec.ofNat 64 (Nat.log2 g.toNat) then 0 else cnt.toNat

def ownTrace (base sha : BitVec 64) (s : State) : List Event :=
  ownTraceOf base sha s.sp (argL s) (argB s) (argG s) (argR s) (argV s) (gOf s) (offOf s) (cntOf s)

def callsOf (s : State) : Nat := callsOfV (gOf s) (cntOf s)

/-- The outcome of the call by path. -/
def Outcome (s f : State) : Prop :=
  if gOf s = 0#64 then Done s f 24#64 (fun _ => False)
  else if depthOf s = 0 then Done s f 29#64 (fun _ => False)
  else if cntOf s ≠ BitVec.ofNat 64 (depthOf s) then Done s f 30#64 (fun _ => False)
  else Done s f 0#64 (fun p => Within (argV s + 0#64) 8 p) ∧
    f.mem.read64 (argV s + 0#64) = if nodeOf s (cntOf s).toNat = rootOf s then 1#64 else 0#64

/-! ## Pieces -/

theorem pre_run (E : MEntry base sha s) :
    ∃ t, Seg base sha (s.readReg64 (x 30)) s t
        (enterTrace base 4512 s.sp 224 ++ [oneEv base 4540 s.sp false (argG s + 0#64)]) ∧
      Ctx base sha s (fun _ => False) t ∧ t.pc = base + BitVec.ofNat 64 4544 ∧ t.readReg64 (x 21) = gOf s ∧
      ∀ j : BitVec 5, j ≠ 21#5 → j ≠ 29#5 → t.readReg64 (.gpr j) = s.readReg64 (.gpr j) := by
  obtain ⟨seg0, c0, pc0, regs0⟩ := enter_start (ret := s.readReg64 (x 30)) (W := fun _ => False) E.frame
    E.linked E.running E.pc
  have x2 : (enterState s 224).readReg64 (.gpr 2#5) = argG s := regs0 _ (by decide)
  obtain ⟨t1, s1, k1, r1⟩ := step_ldr c0 pc0 (by decide) check_code.1 (by decide) (by decide)
    (by rw [x2]; exact read_ok c0 _ E.gRead)
  refine ⟨t1, ?_, k1, r1.pc, ?_, ?_⟩
  · have h := seg0.trans s1
    rw [x2] at h
    exact h
  · rw [x, r1.val, x2, read_out c0 _ (fun i hi => E.gOut _ (within_offset _ i 8 hi (by omega)))]; rfl
  · intro j h21 h29
    rw [r1.other j h21, regs0 j h29]

/-- MOV X0, #code, B 4848, LEAVE and RET. -/
theorem exit_b {t : State} {W : BitVec 64 → Prop} {o : Nat} {imm : BitVec 16} {off : BitVec 64}
    (E : MEntry base sha s) (c : Ctx base sha s W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (ho4 : Plain (o + 4)) (code : instrAt o = some (.moveWide .W64 .MOVZ (x 0) imm 0))
    (codeB : instrAt (o + 4) = some (.b off)) (hd : BitVec.ofNat 64 (o + 4) + off = BitVec.ofNat 64 4848) :
    ∃ f, Walk base sha (s.readReg64 (x 30)) t f
        ([plainEv base o s.sp, plainEv base (o + 4) s.sp] ++ leaveTrace base 4848 (frameOf s.sp) 224) ∧
      Done s f (imm.zeroExtend 64) W := by
  obtain ⟨u1, s1, k1, r1⟩ := step_movz (ret := s.readReg64 (x 30)) c pc ho code (by decide) (by decide)
  obtain ⟨u2, s2, k2, j2⟩ := step_b k1 r1.pc ho4 codeB hd
  obtain ⟨walk, sp, pcF, regs, x18, x0, mem⟩ := leave_end E.frame k2 j2.pc
  refine ⟨_, (s1.trans s2).walk walk, sp, pcF, regs, x18, ?_, ?_⟩
  · rw [x0, x, j2.regs, r1.val]
  · intro p h1 h2; rw [mem]; exact k2.same p h1 h2

/-- MOV X0, #code at 4844, LEAVE and RET. -/
theorem exit_fall {t : State} {W : BitVec 64 → Prop} {imm : BitVec 16}
    (E : MEntry base sha s) (c : Ctx base sha s W t) (pc : t.pc = base + BitVec.ofNat 64 4844)
    (code : instrAt 4844 = some (.moveWide .W64 .MOVZ (x 0) imm 0)) :
    ∃ f, Walk base sha (s.readReg64 (x 30)) t f
        ([plainEv base 4844 s.sp] ++ leaveTrace base 4848 (frameOf s.sp) 224) ∧
      Done s f (imm.zeroExtend 64) W := by
  obtain ⟨u1, s1, k1, r1⟩ := step_movz (ret := s.readReg64 (x 30)) c pc (by decide) code (by decide) (by decide)
  obtain ⟨walk, sp, pcF, regs, x18, x0, mem⟩ := leave_end E.frame k1 r1.pc
  refine ⟨_, s1.walk walk, sp, pcF, regs, x18, ?_, ?_⟩
  · rw [x0, x, r1.val]
  · intro p h1 h2; rw [mem]; exact k1.same p h1 h2

theorem depth_lt (s : State) : depthOf s < 64 := log2_lt _

/-! ## The paths -/

/-- The result of one path: the call, its events up to `crypto_sha256` events, its length. -/
def PathRun (base sha : BitVec 64) (s : State) (own : List Event) (calls : Nat) (P : State → Prop) : Prop :=
  ∃ f evs, Walk base sha (s.readReg64 (x 30)) s f evs ∧ evs.filter (ownS sha) = own.filter (ownS sha) ∧
    evs.length = own.length + calls * 6264 ∧ P f

theorem path_zero (E : MEntry base sha s) (hg : gOf s = 0#64) :
    PathRun base sha s (preTrace base s.sp (argG s) ++ [plainEv base 4828 s.sp, plainEv base 4832 s.sp] ++
      leaveTrace base 4848 (frameOf s.sp) 224) 0 (fun f => Done s f 24#64 (fun _ => False)) := by
  obtain ⟨-, c1, -⟩ := check_code
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, f16, f17, -⟩ := final_code
  obtain ⟨t1, s1, k1, pc1, x21_1, -⟩ := pre_run E
  obtain ⟨t2, s2, k2, j2⟩ := step_cbz_taken (d := 4828) k1 pc1 (by decide) c1 (by decide)
    (by rw [x21_1]; exact hg)
  obtain ⟨f, walk, done⟩ := exit_b (o := 4828) E k2 j2.pc (by decide) (by decide) f16 f17 (by decide)
  have w := (s1.trans s2).walk walk
  refine ⟨f, _, w, ?_, ?_, done⟩
  · simp only [preTrace, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
  · simp only [preTrace, List.append_assoc, List.singleton_append, List.cons_append, List.nil_append,
      Nat.zero_mul, Nat.add_zero]

end Ssz.ARM64.ssz_verify_merkle_proof
