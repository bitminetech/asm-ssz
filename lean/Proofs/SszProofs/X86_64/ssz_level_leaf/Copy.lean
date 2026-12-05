import SszProofs.X86_64.ssz_level_leaf.Steps

/-! The `rep movsb` loop at any listed offset of any routine: with RCX = n it runs `n + 1`
steps at one RIP (one byte per step, then the step at RCX = 0), moves `n` bytes, and its
accesses are the `n` byte reads and writes in order. (The same lemmas as
`ssz_encode_value/Copy.lean`, over any routine.) -/
namespace Ssz.X86_64.ssz_level_leaf
open X86 Ssz.X86_64 Machine MerkleRec
open Crypto.ARM64.Imported (DataAccess)

section
variable (s : Cpu) (live : s.ms = none)
include live

/-- One iteration of `rep movsb` with RCX not 0 and DF clear: one byte moves, RSI and RDI
advance, RCX drops, RIP stays. -/
theorem movsb_step (len : Nat) (nz : s.regs.get .rcx ≠ 0) (df : s.flags.df = false) :
    X86.step ⟨.repstrop .rep .movs .b, len⟩ s = {s with
      regs := ((s.regs.set .rsi (s.regs.get .rsi + 1#64)).set .rdi (s.regs.get .rdi + 1#64)).set .rcx
        (s.regs.get .rcx - 1#64),
      mem := s.mem.writeSize .b (s.regs.get .rdi) (s.mem.readSize .b (s.regs.get .rsi))} := by
  have nz' : (s.regs.get .rcx = 0#64) = False := eq_false nz
  simp (config := {decide := true}) [X86.step, Cpu.stopped, live, stringIter, Cpu.readMem, Cpu.writeMem,
    Cpu.setReg, Cpu.setRip, Value.writeView, Op.lockIllegal, repApplies, RepPrefix.terminates, df, nz', Size.bytes]

/-- `rep movsb` with RCX = 0: no access, RIP moves on. -/
theorem movsb_done (len : Nat) (z : s.regs.get .rcx = 0) :
    X86.step ⟨.repstrop .rep .movs .b, len⟩ s = {s with rip := s.rip + BitVec.ofNat 64 len} := by
  simp (config := {decide := true}) [X86.step, Cpu.stopped, live, stringIter, Cpu.readMem, Cpu.writeMem,
    Cpu.setReg, Cpu.setRip, Value.writeView, Op.lockIllegal, repApplies, RepPrefix.terminates, z, Size.bytes]

end

section
variable (s : Cpu) (len : Nat)

theorem movsb_acc (nz : s.regs.get .rcx ≠ 0) :
    accessOf ⟨.repstrop .rep .movs .b, len⟩ s = [⟨false, s.regs.get .rsi, 1⟩, ⟨true, s.regs.get .rdi, 1⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset, Size.bytes]
  exact nz

theorem movsb_acc_done (z : s.regs.get .rcx = 0) : accessOf ⟨.repstrop .rep .movs .b, len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset, Size.bytes, z]

end

/-- The memory after `n` byte moves from `src` to `dst`. -/
def copyMem (M : Mem) (src dst : Val) : Nat → Mem
  | 0 => M
  | n + 1 => copyMem (M.writeSize .b dst (M.readSize .b src)) (src + 1#64) (dst + 1#64) n

/-- The accesses of `n` byte moves. -/
def copyAcc (src dst : Val) : Nat → List DataAccess
  | 0 => []
  | n + 1 => ⟨false, src, 1⟩ :: ⟨true, dst, 1⟩ :: copyAcc (src + 1#64) (dst + 1#64) n

theorem byte_outside (M : Mem) (a v p : Val) (h : p ≠ a) : (M.writeSize .b a v).read p = M.read p := by
  apply writeN_read_outside
  show 1 ≤ (p - a).toNat
  by_contra c
  have z : p - a = 0 := BitVec.eq_of_toNat_eq (by show _ = 0; omega)
  exact h (by bv_omega)

/-- The copy loop at offset `j`. -/
theorem copy_run (r : Routine) (member : r ∈ routines) (link : Link) (j : Nat)
    (ok : listed r j [movsbI] = true) :
    ∀ n (s : Cpu), s.ms = none → s.rip = pcOf r link j → s.flags.df = false →
      s.regs.get .rcx = BitVec.ofNat 64 n → n < 2 ^ 64 → TextLoaded link s.mem →
      (∀ k < n, ∀ p : Val, (p - link.base).toNat < textSize → p ≠ s.regs.get .rdi + BitVec.ofNat 64 k) →
      ∃ tr t, Ssz.X86_64.Run link s tr t ∧ tr.length = n + 1 ∧ (∀ x ∈ tr, x.2 = movsbI) ∧
        accessList (observe s (tr.map Prod.snd)) = copyAcc (s.regs.get .rsi) (s.regs.get .rdi) n ∧
        t.ms = none ∧ t.rip = pcOf r link (j + 2) ∧ t.flags = s.flags ∧
        t.mem = copyMem s.mem (s.regs.get .rsi) (s.regs.get .rdi) n ∧
        t.regs.get .rsi = s.regs.get .rsi + BitVec.ofNat 64 n ∧
        t.regs.get .rdi = s.regs.get .rdi + BitVec.ofNat 64 n ∧ t.regs.get .rcx = 0 ∧
        (∀ g, g ≠ .rsi → g ≠ .rdi → g ≠ .rcx → t.regs.get g = s.regs.get g) := by
  intro n
  induction n with
  | zero =>
    intro s live pc df rcx _ text _
    have z : s.regs.get .rcx = 0 := by rw [rcx]; rfl
    have r := one_run r member link j movsbI ok s pc live text
    have st : X86.step movsbI s = {s with rip := s.rip + BitVec.ofNat 64 2} := movsb_done s live 2 z
    rw [st] at r
    refine ⟨_, _, r, rfl, by simp, ?_, live, by show s.rip + _ = _; rw [pc, pcOf_next], rfl, rfl,
      by simp, by simp, z, fun _ _ _ _ => rfl⟩
    simp [observe, accessList, movsbI, movsb_acc_done s 2 z, copyAcc]
  | succ n ih =>
    intro s live pc df rcx lt text apart
    have nz : s.regs.get .rcx ≠ 0 := by
      rw [rcx]; intro c
      have := congrArg BitVec.toNat c
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt] at this; simp at this
    have st := movsb_step s live 2 nz df
    have fetched := fetch_listed r member link j movsbI ok s pc live text
    set s1 := X86.step movsbI s with hs1
    have l1 : s1.ms = none := by rw [hs1, movsbI, st]; exact live
    have p1 : s1.rip = pcOf r link j := by rw [hs1, movsbI, st]; exact pc
    have d1 : s1.flags.df = false := by rw [hs1, movsbI, st]; exact df
    have g1 : ∀ g, s1.regs.get g = (((s.regs.set .rsi (s.regs.get .rsi + 1#64)).set .rdi (s.regs.get .rdi + 1#64)).set .rcx
        (s.regs.get .rcx - 1#64)).get g := by intro g; rw [hs1, movsbI, st]
    have m1 : s1.mem = s.mem.writeSize .b (s.regs.get .rdi) (s.mem.readSize .b (s.regs.get .rsi)) := by
      rw [hs1, movsbI, st]
    have c1 : s1.regs.get .rcx = BitVec.ofNat 64 n := by
      rw [g1, Regs.get_set_same, rcx]; bv_omega
    have si1 : s1.regs.get .rsi = s.regs.get .rsi + 1#64 := by
      rw [g1]; simp [Regs.get_set_ne]
    have di1 : s1.regs.get .rdi = s.regs.get .rdi + 1#64 := by
      rw [g1]; simp [Regs.get_set_ne]
    have t1 : TextLoaded link s1.mem := by
      rw [m1]
      apply TextLoaded.frame _ text
      intro p hp
      exact byte_outside _ _ _ _ (by have := apart 0 (by omega) p hp; simpa using this)
    obtain ⟨tr, t, run, len, ins, acc, lt', pt, ft, mt, rsi, rdi, rcxt, others⟩ :=
      ih s1 l1 p1 d1 c1 (by omega) t1 (fun k hk p hp => by
        rw [di1, BitVec.add_assoc, ← BitVec.ofNat_add]
        have := apart (1 + k) (by omega) p hp
        rwa [show (1 : Nat) + k = 1 + k from rfl] at this)
    refine ⟨(s.rip, movsbI) :: tr, t, .step live fetched run, by simp [len], ?_, ?_, lt', pt, ?_, ?_, ?_, ?_, rcxt, ?_⟩
    · intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · rfl
      · exact ins x hx
    · show accessOf movsbI s ++ accessList (observe s1 (tr.map Prod.snd)) = _
      rw [acc, si1, di1, movsbI, movsb_acc s 2 nz]; rfl
    · rw [ft, hs1, movsbI, st]
    · rw [mt, m1, si1, di1]; rfl
    · rw [rsi, si1, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 n]
    · rw [rdi, di1, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_comm 1 n]
    · intro g n1 n2 n3
      rw [others g n1 n2 n3, g1, Regs.get_set_ne _ _ _ _ (Ne.symm n3), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
        Regs.get_set_ne _ _ _ _ (Ne.symm n1)]

end Ssz.X86_64.ssz_level_leaf
