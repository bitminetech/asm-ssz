import SszProofs.X86_64.ssz_level_leaf.Step
import SszProofs.X86_64.ssz_level_root.Pub

/-! The local parts of `ssz_level_leaf` with their exact access lists, for the two-run proof:
ENTER and the pre block (12), `cmp`/`jne` (2), the child block (5), the root block (7), the
post part (8) and `ret`. Each list is a function of the entry RSP and the arguments. Method of
`ssz_level_root/PubHead.lean`: rebuild the run of the listed blocks and identify it with the
existing piece (`run_unique`). -/
namespace Ssz.X86_64.ssz_level_leaf
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelLeaf Ssz.Contract.L0 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved cmpMI cmpMId_step accessOf_cmpMId zeroD retI)
open Crypto.ARM64.Imported (DataAccess)

/-- The accesses of ENTER from entry RSP `R` (the pre block has none). -/
def preAcc (R : Val) : List DataAccess :=
  [⟨true, R - 8, 8⟩, ⟨true, R - 16, 8⟩, ⟨true, R - 24, 8⟩, ⟨true, R - 32, 8⟩, ⟨true, R - 40, 8⟩,
    ⟨true, R - 48, 8⟩]

/-- The accesses of the post part: the six pops of LEAVE 8. -/
def postAccL (S : Val) : List DataAccess :=
  [⟨false, S + 0x8, 8⟩, ⟨false, S + 0x8 + 8, 8⟩, ⟨false, S + 0x8 + 16, 8⟩, ⟨false, S + 0x8 + 24, 8⟩,
    ⟨false, S + 0x8 + 32, 8⟩, ⟨false, S + 0x8 + 40, 8⟩]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

/-- ENTER and the pre block with their access list. -/
theorem pre_acc : ∃ tr u, LPiece e m a N e.cpu u tr 12 ∧ AtJ e m a 0x1d u ∧
    accessList (observe e.cpu (tr.map Prod.snd)) = preAcc (e.cpu.regs.get .rsp) ∧
    Machine.calls e.link (observe e.cpu (tr.map Prod.snd)) = [] := by
  have r := h.room
  have := h.big
  have live := h.adm.live
  have small := routines_end ll member
  have ts : textSize < 2 ^ 64 := by decide
  obtain ⟨tr, u, P, hA⟩ := h.pre
  have st1 : Straight e.link (enterCode 0x8 4) e.cpu :=
    enter_straight e.cpu live 0x8 4 e.link h.adm.loaded.text (fun d d8 d48 => by
      have : e.cpu.regs.get .rsp - d = nv ((e.cpu.regs.get .rsp).toNat - d.toNat) := by
        rw [← h.rsp_sub d.toNat (by omega)]; simp
      rw [this]; exact h.textApart_stack _ (by omega) (by omega))
  obtain ⟨T1, R1, E1⟩ := run_block_instrs e.link ll member (enterCode 0x8 4) 0 e.cpu
    (blockOk_of_straight e.link ll (fun j hj => routineAt_member member j hj) (by omega) _ 0 e.cpu l_enter
      (by rw [h.adm.pc]; rfl) st1)
  obtain ⟨l1, rip1, rsp1, g1, mem1⟩ := enter_final e.cpu live 0x8 4
  generalize hs1 : runBlock (enterCode 0x8 4) e.cpu = s1 at R1 l1 rip1 rsp1 g1 mem1
  have k1 : Keep0 e s1.mem := by rw [mem1]; exact h.keep0_M1
  have t1 : TextLoaded e.link s1.mem := h.keep0_text k1
  have pc1 : s1.rip = pcAt e.link 0x0e := by
    rw [rip1, h.adm.pc]; exact pcOf_next ll e.link 0 14
  obtain ⟨T2, R2, E2⟩ := run_block_instrs e.link ll member preB 0x0e s1
    (blockOk_of_straight e.link ll (fun j hj => routineAt_member member j hj) (by omega) _ 0x0e s1 l_pre pc1
      (pre_straight s1 l1 e.link t1))
  have len : tr.length = (T1 ++ T2).length := by
    rw [P.len, List.length_append, ← List.length_map (f := Prod.snd) (as := T1),
      ← List.length_map (f := Prod.snd) (as := T2), E1, E2]; rfl
  obtain ⟨rfl, -⟩ := ssz_child_level.run_unique P.run (R1.append R2) len
  refine ⟨T1 ++ T2, u, P, hA, ?_, ?_⟩
  · rw [List.map_append, E1, E2, observe_append, hs1, accessList_append, enter_access e.cpu live, pre_access s1,
      List.append_nil]
    rfl
  · apply MerkleRec.calls_none
    intro x hx
    have hi : x.2 ∈ enterCode 0x8 4 ++ preB := by
      rw [← MerkleRec.observe_instr (enterCode 0x8 4 ++ preB) e.cpu, ← E1, ← E2, ← List.map_append]
      exact List.mem_map_of_mem hx
    rcases List.mem_append.mp hi with hi | hi
    · exact (enter_plain _ _ x.2 hi).2
    · exact (pre_plain x.2 hi).2

/-- `cmp`/`jne` with its access list: one read of the mode word. -/
theorem dispatch_acc {u : Cpu} (hu : AtJ e m a 0x1d u) :
    ∃ tr v, LPiece e m a N u v tr 2 ∧ AtJ e m a (if (L m a).mode = modePacked then 0x24 else 0x6e) v ∧
      accessList (observe u (tr.map Prod.snd)) = [⟨false, nv a.level + 0, 8⟩] ∧
      Machine.calls e.link (observe u (tr.map Prod.snd)) = [] := by
  obtain ⟨tr, v, P, A⟩ := h.dispatch hu
  have text : TextLoaded e.link u.mem := by rw [hu.mem]; exact h.keep0_text h.keep0_M1
  have R1 := one_run ll member e.link 0x1d (cmpMI .r12 0 0 5) l_cmp u hu.rip hu.live text
  generalize hg : X86.step (cmpMI .r12 0 0 5) u = g at R1
  have st := cmpMId_step u hu.live .r12 0 0 5
  rw [hg] at st
  have gl : g.ms = none := by rw [st]; exact hu.live
  have gp : g.rip = pcAt e.link 0x22 := by rw [st]; show u.rip + _ = _; rw [hu.rip, pcOf_next]
  have gt : TextLoaded e.link g.mem := by rw [st]; exact text
  have R2 := one_run ll member e.link 0x22 jneI l_jne g gp gl gt
  obtain ⟨rfl, -⟩ := ssz_child_level.run_unique P.run (R1.append R2) (by rw [P.len]; rfl)
  refine ⟨_, v, P, A, ?_, ?_⟩
  · simp only [List.singleton_append, List.map_cons, List.map_nil, observe, accessList, List.flatMap_cons,
      List.flatMap_nil, accessOf_cmpMId, hg, jneI, accessOf_jcc, hu.r12, List.append_nil]
  · apply MerkleRec.calls_none
    intro x hx
    simp only [List.singleton_append, List.map_cons, List.map_nil, observe, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl <;> rfl

/-- The child block: no access. -/
theorem childb_acc {u : Cpu} (hu : AtJ e m a 0x6e u) :
    ∃ tr v, LPiece e m a N u v tr 5 ∧ AtC e m a v ∧ accessList (observe u (tr.map Prod.snd)) = [] ∧
      Machine.calls e.link (observe u (tr.map Prod.snd)) = [] := by
  have small := routines_end ll member
  have ts : textSize < 2 ^ 64 := by decide
  obtain ⟨tr, v, P, A⟩ := h.child_block hu
  have text : TextLoaded e.link u.mem := by rw [hu.mem]; exact h.keep0_text h.keep0_M1
  obtain ⟨T, R, E⟩ := run_block_instrs e.link ll member childB 0x6e u
    (blockOk_of_straight e.link ll (fun j hj => routineAt_member member j hj) (by omega) _ 0x6e u l_child hu.rip
      (child_straight u hu.live e.link text))
  obtain ⟨rfl, -⟩ := ssz_child_level.run_unique P.run R (by
    rw [P.len, ← List.length_map (f := Prod.snd) (as := T), E]; rfl)
  refine ⟨_, v, P, A, ?_, ?_⟩
  · rw [E, child_access]
  · apply MerkleRec.calls_none
    intro x hx
    rw [E] at hx
    have hi : x.2 ∈ childB := by
      rw [← MerkleRec.observe_instr childB u]; exact List.mem_map_of_mem hx
    exact (child_plain x.2 hi).2

/-- `test`/`je` after the child call: no access and no call, on either branch. -/
theorem branch_acc {f : Cpu} (hf : AfterC e m a f) :
    (childGap (D m a) (L m a) (idx m a) = false → ∃ tr g, LPiece e m a N f g tr 2 ∧ AtB e m a g ∧
      accessList (observe f (tr.map Prod.snd)) = [] ∧ Machine.calls e.link (observe f (tr.map Prod.snd)) = []) ∧
    (childGap (D m a) (L m a) (idx m a) = true → ∃ tr g, LPiece e m a N f g tr 2 ∧ AtG e m a g ∧
      accessList (observe f (tr.map Prod.snd)) = [] ∧ Machine.calls e.link (observe f (tr.map Prod.snd)) = []) := by
  obtain ⟨b1, b2⟩ := h.branch hf
  have key : ∀ (tr : List (Val × Instr)) (g : Cpu), LPiece e m a N f g tr 2 →
      accessList (observe f (tr.map Prod.snd)) = [] ∧ Machine.calls e.link (observe f (tr.map Prod.snd)) = [] := by
    intro tr g P
    have R1 := one_run ll member e.link 0x83 testRax l_test f hf.rip hf.live hf.text
    have st : X86.step testRax f = ({f with rip := f.rip + BitVec.ofNat 64 3, flags := Flags.logic .q (f.regs.get .rax) (f.oracle.bits f.oracle.cursor) f.flags, oracle := f.oracle.draw.2} : Cpu) :=
      ssz_get_generalized_index.testRR_step f hf.live .rax 3
    generalize hs2 : X86.step testRax f = s2 at R1 st
    have l2 : s2.ms = none := by rw [st]; exact hf.live
    have m2 : s2.mem = f.mem := by rw [st]
    have rp2 : s2.rip = pcAt e.link 0x86 := by rw [st]; show f.rip + _ = _; rw [hf.rip, pcOf_next]
    have R2 := one_run ll member e.link 0x86 jeG l_jeG s2 rp2 l2 (by rw [m2]; exact hf.text)
    obtain ⟨rfl, -⟩ := ssz_child_level.run_unique P.run (R1.append R2) (by rw [P.len]; rfl)
    constructor
    · simp only [List.singleton_append, List.map_cons, List.map_nil, observe, accessList, List.flatMap_cons,
        List.flatMap_nil, hs2]
      simp [testRax, jeG, accessOf_binRegReg, accessOf_jcc]
    · apply MerkleRec.calls_none
      intro x hx
      simp only [List.singleton_append, List.map_cons, List.map_nil, observe, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl <;> rfl
  exact ⟨fun hg => by
      obtain ⟨tr, g, P, A⟩ := b1 hg
      exact ⟨tr, g, P, A, key tr g P⟩,
    fun hg => by
      obtain ⟨tr, g, P, A⟩ := b2 hg
      exact ⟨tr, g, P, A, key tr g P⟩⟩

/-- The gap path with its access list. -/
theorem gap_acc {u : Cpu} (hu : AtG e m a u) (hm : (L m a).mode ≠ modePacked) :
    ∃ tr g, LPiece e m a N u g tr 5 ∧ Exit e g ∧
      (∀ p, ¬stack e p → ¬writable m a p → g.mem.read p = m p) ∧ result m a Status.OK g.mem.read ∧
      (∀ i < 8, g.mem.read (addr (a.work + i)) = m (addr (a.work + i))) ∧
      accessList (observe u (tr.map Prod.snd)) = gapAcc a.out ∧
      Machine.calls e.link (observe u (tr.map Prod.snd)) = [] := h.gap_path_acc hu hm

/-- The root block: the read of the work size word and the store of the child work size. -/
theorem rootb_acc {f : Cpu} (hf : AtB e m a f) (hm : (L m a).mode ≠ modePacked) :
    ∃ tr u, LPiece e m a N f u tr 7 ∧ AtR e m a u ∧
      accessList (observe f (tr.map Prod.snd)) = [⟨false, nv a.work + 0, 8⟩, ⟨true, nv (a.work + 8) + 0x60 + 0, 8⟩] ∧
      Machine.calls e.link (observe f (tr.map Prod.snd)) = [] := by
  have small := routines_end ll member
  have ts : textSize < 2 ^ 64 := by decide
  obtain ⟨tr, u, P, A⟩ := h.root_block hf hm
  obtain ⟨wr1, wr2⟩ := h.work_room hm
  have wr176 := work_big h.entry hm hf.ng
  have r8 : f.regs.get .rbp + 0x60 + 0 = nv (a.work + 104) := by
    have : (0x60 : Val).toNat = 96 := rfl
    rw [hf.rbp, nv_add, this, show a.work + 8 + 96 = a.work + 104 by omega]; exact BitVec.add_zero _
  have ta0 : TextApart e.link (nv (a.work + 104)) := by
    apply textApart_nat _ _ (by omega)
    intro p lo hi c
    exact h.adm.dataApart p (h.work_writable hm p ⟨by omega, by omega⟩) c
  have ta : TextApart e.link (f.regs.get .rbp + 0x60 + 0) := by rw [r8]; exact ta0
  obtain ⟨T, R, E⟩ := run_block_instrs e.link ll member rootB 0xa9 f
    (blockOk_of_straight e.link ll (fun j hj => routineAt_member member j hj) (by omega) _ 0xa9 f l_root hf.rip
      (root_straight f hf.live e.link hf.text ta))
  obtain ⟨rfl, -⟩ := ssz_child_level.run_unique P.run R (by
    rw [P.len, ← List.length_map (f := Prod.snd) (as := T), E]; rfl)
  refine ⟨_, u, P, A, ?_, ?_⟩
  · rw [E, root_access f hf.live, hf.r14, hf.rbp]
  · apply MerkleRec.calls_none
    intro x hx
    rw [E] at hx
    have hi : x.2 ∈ rootB := by
      rw [← MerkleRec.observe_instr rootB f]; exact List.mem_map_of_mem hx
    exact (root_plain x.2 hi).2

/-- The post part with its access list. -/
theorem post_acc {f : Cpu} (hf : Exit e f) :
    ∃ tr W, LPiece e m a N f W tr 8 ∧ W.ms = none ∧ W.rip = pcAt e.link 0xd5 ∧ W.flags.df = false ∧
      W.regs.get .rsp = e.cpu.regs.get .rsp ∧ (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧
      W.regs.get .rax = 0 ∧ W.mem = f.mem ∧
      accessList (observe f (tr.map Prod.snd)) = postAccL (SP e) ∧
      Machine.calls e.link (observe f (tr.map Prod.snd)) = [] := by
  have small := routines_end ll member
  have ts : textSize < 2 ^ 64 := by decide
  obtain ⟨tr, W, P, rest⟩ := h.post hf
  have R1 := one_run ll member e.link 0xc5 zeroD l_zero f hf.rip hf.live hf.text
  have st := zeroEax_step f hf.live 2
  generalize hZ : X86.step zeroD f = Z at R1
  have eZ : Z = X86.step zeroD f := hZ.symm
  have lZ : Z.ms = none := by rw [eZ, zeroD, st]; exact hf.live
  have pZ : Z.rip = pcAt e.link 0xc7 := by rw [eZ, zeroD, st]; show f.rip + _ = _; rw [hf.rip, pcOf_next]
  have rZ : Z.regs.get .rsp = SP e := by rw [eZ, zeroD, st]; show (f.regs.set .rax 0).get .rsp = _; simp [hf.rsp]
  have mZ : Z.mem = f.mem := by rw [eZ, zeroD, st]
  obtain ⟨T, R2, E⟩ := run_block_instrs e.link ll member (leaveCode 0x8 4) 0xc7 Z
    (blockOk_of_straight e.link ll (fun j hj => routineAt_member member j hj) (by omega) _ 0xc7 Z l_leave pZ
      (leave_straight Z lZ _ _ _ (by rw [mZ]; exact hf.text)))
  obtain ⟨rfl, -⟩ := ssz_child_level.run_unique P.run (R1.append R2) (by
    rw [P.len, List.length_append, ← List.length_map (f := Prod.snd) (as := T), E]; rfl)
  refine ⟨_, W, P, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2.1, rest.2.2.2.2.2.1,
    rest.2.2.2.2.2.2, ?_, ?_⟩
  · rw [List.map_append, E, List.map_cons, List.map_nil, List.singleton_append]
    show accessOf zeroD f ++ accessList (observe (X86.step zeroD f) (leaveCode 0x8 4)) = _
    rw [hZ, leave_access Z lZ, rZ]
    simp [zeroD, accessOf_binRegReg, postAccL]
  · apply MerkleRec.calls_none
    intro x hx
    rw [List.map_append, E, List.map_cons, List.map_nil, List.singleton_append] at hx
    simp only [observe, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · rw [hZ] at hx
      have hi : x.2 ∈ leaveCode 0x8 4 := by
        rw [← MerkleRec.observe_instr (leaveCode 0x8 4) Z]; exact List.mem_map_of_mem hx
      exact (leave_plain _ _ x.2 hi).2

end Setup

/-- From the two exits at label 90: the post part and `ret`. -/
theorem tail_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {N₁ N₂ : Nat} (h₁ : Setup e₁ m₁ a N₁)
    (h₂ : Setup e₂ m₂ a N₂) (E : SameEnv e₁ e₂) {g₁ g₂ : Cpu} (x₁ : Exit e₁ g₁) (x₂ : Exit e₂ g₂) :
    ∃ y₁ F₁ y₂ F₂, Ssz.X86_64.Run e₁.link g₁ y₁ F₁ ∧ closes 0 y₁ = true ∧
      Ssz.X86_64.Run e₂.link g₂ y₂ F₂ ∧ closes 0 y₂ = true ∧
      SameObs e₁ e₂ (observe g₁ (y₁.map Prod.snd)) (observe g₂ (y₂.map Prod.snd)) ∧ y₁.length = y₂.length := by
  obtain ⟨t₁, W₁, P₁, l₁, p₁, -, r₁, -, -, mW₁, acc₁, c₁⟩ := h₁.post_acc x₁
  obtain ⟨t₂, W₂, P₂, l₂, p₂, -, r₂, -, -, mW₂, acc₂, c₂⟩ := h₂.post_acc x₂
  have tW₁ : TextLoaded e₁.link W₁.mem := by rw [mW₁]; exact x₁.text
  have tW₂ : TextLoaded e₂.link W₂.mem := by rw [mW₂]; exact x₂.text
  have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
  refine ⟨_, _, _, _, P₁.run.append (one_run ll member e₁.link 0xd5 retI l_ret W₁ p₁ l₁ tW₁),
    by rw [P₁.closes 0 _]; rfl, P₂.run.append (one_run ll member e₂.link 0xd5 retI l_ret W₂ p₂ l₂ tW₂),
    by rw [P₂.closes 0 _]; rfl, ?_, by simp [P₁.len, P₂.len]⟩
  refine SameObs.run_app P₁.run P₂.run (SameObs.of_access E (by rw [acc₁, acc₂, sp]) (by rw [c₁, c₂])) ?_
  refine SameObs.of_access E ?_ ?_
  · simp only [List.map_cons, List.map_nil, observe, accessList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, retI, accessOf_ret]
    rw [r₁, r₂, E.rsp]
  · simp [Machine.calls, observe, callName, retI]

end Ssz.X86_64.ssz_level_leaf
