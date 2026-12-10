import SszProofs.X86_64.ssz_level_leaf.CallRRun
import SszProofs.X86_64.ssz_level_leaf.PackedMem
import SszProofs.X86_64.ssz_child_level.Trace

/-! The gap path of `ssz_level_leaf`: after `ssz_child_level` returns (0x83) the `test`/`je`
pair (0x83, 0x86) takes the value path at 0xa9 when the status is 0, and falls to the gap block
at 0x88 otherwise; the gap block zeroes `out` (four stores) and `jmp`s from 0xa7 to label 90 (0xc5). -/
namespace Ssz.X86_64.ssz_level_leaf
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelLeaf Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite.LeafCall Ssz.Proofs.Reference.Frame
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved leaI zeroD mixMem mixMem_root rip_add plain_of stI)
open Crypto.ARM64.Imported (DataAccess)

theorem gap_plain : ∀ i ∈ gapB, Crypto.X86_64.isReturn i = false ∧ isCall i = false := plain_of _ (by decide)

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem gap_facts :
    (runBlock gapB s).ms = none ∧ (runBlock gapB s).rip = s.rip + BitVec.ofNat 64 31 ∧
    (runBlock gapB s).mem = packZ s ∧ (runBlock gapB s).flags = s.flags ∧ (runBlock gapB s).regs = s.regs := by
  simp only [runBlock, gapB, List.foldl, stI]
  simp only [stImm_step, live]
  refine ⟨trivial, by simp [rip_add], by simp [packZ], trivial, trivial⟩

theorem gap_access :
    accessList (observe s gapB) = [⟨true, s.regs.get .r15 + 0, 8⟩, ⟨true, s.regs.get .r15 + 8, 8⟩,
      ⟨true, s.regs.get .r15 + 0x10, 8⟩, ⟨true, s.regs.get .r15 + 0x18, 8⟩] := by
  simp only [observe, gapB, stI, accessList, List.flatMap_cons, List.flatMap_nil]
  simp (config := {decide := true}) only [stImm_step, live]
  simp (config := {decide := true}) [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    extraAccesses, Ea.addr, Ea.offset, Size.bytes, Regs.get_set_ne]

theorem gap_rsp : ∀ x ∈ observe s gapB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, gapB, stI]
  simp (config := {decide := true}) only [stImm_step, live]
  simp

theorem gap_straight (link : Link) (text : TextLoaded link s.mem)
    (ta : ∀ d : Val, d ∈ [(0 : Val), 8, 0x10, 0x18] → TextApart link (s.regs.get .r15 + d)) :
    Straight link gapB s := by
  have t0 : TextApart link (s.regs.get .r15) := by simpa using ta 0 (by simp)
  have t1 : TextApart link (s.regs.get .r15 + 8#64) := ta 8 (by simp)
  have t2 : TextApart link (s.regs.get .r15 + 16#64) := ta 0x10 (by simp)
  have t3 : TextApart link (s.regs.get .r15 + 24#64) := ta 0x18 (by simp)
  simp only [Straight, gapB, stI]
  simp (config := {decide := true}) only [stImm_step, live]
  simp [text, Regs.get_set_ne, textLoaded_store t0, textLoaded_store t1, textLoaded_store t2, textLoaded_store t3]

end

def gapAcc (o : Nat) : List DataAccess :=
  [⟨true, nv o + 0, 8⟩, ⟨true, nv o + 8, 8⟩, ⟨true, nv o + 0x10, 8⟩, ⟨true, nv o + 0x18, 8⟩]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

/-- `test %rax, %rax` and `je` after the child call. -/
theorem branch {f : Cpu} (hf : AfterC e m a f) :
    (childGap (D m a) (L m a) (idx m a) = false → ∃ tr g, LPiece e m a N f g tr 2 ∧ AtB e m a g) ∧
    (childGap (D m a) (L m a) (idx m a) = true → ∃ tr g, LPiece e m a N f g tr 2 ∧ AtG e m a g) := by
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ N := by rw [h.depth_sp]; have := h.big; omega
  have p1 := one_piece (N := N) (Al := Allowed m a) (C := CallOk) ll member 0x83 testRax l_test f hf.rip hf.live hf.text
    rfl rfl (by simp [testRax, accessOf_binRegReg, safeAcc_nil]) (by rw [hf.rsp]; exact dsp)
  rw [testRax, ssz_get_generalized_index.testRR_step f hf.live .rax 3] at p1
  generalize hs2 : ({f with rip := f.rip + BitVec.ofNat 64 3, flags := Flags.logic .q (f.regs.get .rax) (f.oracle.bits f.oracle.cursor) f.flags, oracle := f.oracle.draw.2} : Cpu) = s2 at p1
  have l2 : s2.ms = none := by rw [← hs2]; exact hf.live
  have m2 : s2.mem = f.mem := by rw [← hs2]
  have d2 : s2.flags.df = false := by rw [← hs2]; show (Flags.logic _ _ _ _).df = _; rw [df_logic]; exact hf.df
  have rp2 : s2.rip = pcAt e.link 0x86 := by rw [← hs2]; show f.rip + _ = _; rw [hf.rip, pcOf_next]
  have rg2 : ∀ q, s2.regs.get q = f.regs.get q := by intro q; rw [← hs2]
  have ze : Cc.e.eval s2.flags = decide (f.regs.get .rax = 0) := by
    rw [← hs2]
    show Cc.e.eval (Flags.logic .q (f.regs.get .rax) _ _) = _
    rw [ssz_value_level.e_logic]
  have d2' : (e.cpu.regs.get .rsp + 8 - s2.regs.get .rsp).toNat ≤ N := by rw [rg2, hf.rsp]; exact dsp
  have p2 := jccL (e := e) (N := N) (Al := Allowed m a) (C := CallOk) 0x86 2 0xa9 .e 0x21 l_jeG (jeG_target e.link)
    (by rw [size_eq]; decide) h.adm.valid s2 rp2 l2 (by rw [m2]; exact hf.text) d2'
  constructor
  · intro hg
    have hz : Cc.e.eval s2.flags = true := by rw [ze]; exact decide_eq_true (hf.okRax hg)
    refine ⟨_, _, (p1.append p2).congr rfl rfl, ?_⟩
    simp only [hz, ↓reduceIte]
    exact ⟨l2, by rw [m2]; exact hf.text, d2, rfl, by rw [rg2]; exact hf.rsp, by rw [rg2]; exact hf.rbx,
      by rw [rg2]; exact hf.rbp, by rw [rg2]; exact hf.r12, by rw [rg2]; exact hf.r13, by rw [rg2]; exact hf.r14,
      by rw [rg2]; exact hf.r15, by rw [m2]; exact hf.saved, by rw [m2]; exact hf.keepW, by rw [m2]; exact hf.hold hg,
      by rw [m2]; exact hf.walkI, by rw [m2]; exact hf.walkV, hg⟩
  · intro hg
    have hn : (f.regs.get .rax) ≠ 0 := fun c => hf.gapRax hg (by rw [c]; rfl)
    have hz : Cc.e.eval s2.flags = false := by rw [ze]; exact decide_eq_false hn
    refine ⟨_, _, (p1.append p2).congr rfl rfl, ?_⟩
    simp only [hz, Bool.false_eq_true, ↓reduceIte]
    exact ⟨l2, by rw [m2]; exact hf.text, d2, rfl, by rw [rg2]; exact hf.rsp, by rw [rg2]; exact hf.r12,
      by rw [rg2]; exact hf.r15, by rw [m2]; exact hf.saved, by rw [m2]; exact hf.keepW,
      by rw [m2]; exact hf.walkI, by rw [m2]; exact hf.walkV, hg⟩

/-- The work size word is kept by any memory that agrees with `m` off the footprint of the callee
and the stack. -/
theorem work_word_keep (hm : (L m a).mode ≠ modePacked) {M : Mem}
    (kw : ∀ p, ¬stack e p → ¬Within (a.work + 8) 96 p → ¬walkBytes a.level p → M.read p = m p) :
    ∀ i < 8, M.read (addr (a.work + i)) = m (addr (a.work + i)) := by
  obtain ⟨wr1, wr2⟩ := h.work_room hm
  obtain ⟨_, _, wl, _, _, _⟩ := h.work_imp hm
  unfold Apart levelSize at wl
  intro i hi
  apply kw
  · exact h.writable_not_stack (h.work_writable hm _ ⟨by rw [toNat_ofNat_lt (by omega)]; omega,
      by rw [toNat_ofNat_lt (by omega)]; omega⟩)
  · intro w; unfold Within at w; rw [toNat_ofNat_lt (by omega)] at w; omega
  · intro w; unfold walkBytes Within at w; rw [toNat_ofNat_lt (by omega)] at w; omega

/-- The gap path: the four zero stores and the `jmp`, to label 90, with the access list (the
four stores of `out`) and no calls. -/
theorem gap_path_acc {u : Cpu} (hu : AtG e m a u) (hm : (L m a).mode ≠ modePacked) :
    ∃ tr g, LPiece e m a N u g tr 5 ∧ Exit e g ∧
      (∀ p, ¬stack e p → ¬writable m a p → g.mem.read p = m p) ∧ result m a Status.OK g.mem.read ∧
      (∀ i < 8, g.mem.read (addr (a.work + i)) = m (addr (a.work + i))) ∧
      accessList (observe u (tr.map Prod.snd)) = gapAcc a.out ∧
      Machine.calls e.link (observe u (tr.map Prod.snd)) = [] := by
  have of := h.outFits
  have lf := h.levelFits
  have ol := h.out_level
  have wr := h.work_room hm
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ N := by rw [h.depth_sp]; have := h.big; omega
  have z : packZ u = mixMem u.mem a.out 0 := by
    have e0 : nv a.out + (0 : Val) = nv a.out := BitVec.add_zero _
    have e8 : nv a.out + (8 : Val) = nv (a.out + 8) := by rw [nv_add]; rfl
    have e16 : nv a.out + (16 : Val) = nv (a.out + 16) := by rw [nv_add]; rfl
    have e24 : nv a.out + (24 : Val) = nv (a.out + 24) := by rw [nv_add]; rfl
    unfold packZ mixMem; rw [hu.r15, e0, e8, e16, e24]; rfl
  have safe : SafeAcc e (Allowed m a) (accessList (observe u gapB)) := by
    rw [gap_access u hu.live, hu.r15]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    right; right
    rcases hacc with rfl | rfl | rfl | rfl <;> simp only at hj ⊢
    · exact h.allow_out 0 j (by show 0 + j < 32; omega)
    · exact h.allow_out 8 j (by show 8 + j < 32; omega)
    · exact h.allow_out 0x10 j (by show 16 + j < 32; omega)
    · exact h.allow_out 0x18 j (by show 24 + j < 32; omega)
  have ta : ∀ d : Val, d ∈ [(0 : Val), 8, 0x10, 0x18] → TextApart e.link (u.regs.get .r15 + d) := by
    intro d hd
    have hd' : d.toNat + 8 ≤ 32 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl | rfl <;> decide
    rw [hu.r15, nv_add]
    apply textApart_nat _ _ (by omega)
    intro p lo hi c
    exact h.adm.dataApart p (Or.inl ⟨by omega, by omega⟩) c
  obtain ⟨tr1, p1⟩ := block_piece (N := N) (Al := Allowed m a) (C := CallOk) ll member 0x88 gapB l_gap u hu.rip
    (gap_straight u hu.live e.link hu.text ta) gap_plain safe
    (fun x hx => by rw [gap_rsp u hu.live x hx, hu.rsp]; exact dsp)
  have small := routines_end ll member
  have ts : textSize < 2 ^ 64 := by decide
  obtain ⟨T, RT, ET⟩ := run_block_instrs e.link ll member gapB 0x88 u
    (blockOk_of_straight e.link ll (fun j hj => routineAt_member member j hj) (by omega) _ 0x88 u l_gap hu.rip
      (gap_straight u hu.live e.link hu.text ta))
  obtain ⟨rfl, -⟩ := ssz_child_level.run_unique p1.run RT (by
    rw [p1.len, ← List.length_map (f := Prod.snd) (as := T), ET])
  obtain ⟨l1, rip1, mem1, fl1, rg1⟩ := gap_facts u hu.live
  generalize hs1 : runBlock gapB u = s1 at p1 l1 rip1 mem1 fl1 rg1
  have off : ∀ p : Val, ¬Within a.out 32 p → s1.mem.read p = u.mem.read p := by
    intro p hp
    rw [mem1, z, mixMem_outside _ _ _ of p (by unfold Within at hp; omega)]
  have sp1 : s1.regs.get .rsp = SP e := by rw [rg1, hu.rsp]
  have pc1 : s1.rip = pcAt e.link 0xa7 := by rw [rip1, hu.rip, pcOf_next]
  have text1 : TextLoaded e.link s1.mem := hu.text.frame (fun p hp => by
    have c : code e.link p := Or.inl hp
    exact off p (fun w => h.adm.dataApart p (Or.inl w) c))
  have p2 := jmpL (e := e) (N := N) (Al := Allowed m a) (C := CallOk) 0xa7 2 0xc5 0x1c l_jmpG (jmpG_target e.link)
    (by rw [size_eq]; decide) h.adm.valid s1 pc1 l1 text1 (by rw [sp1]; exact dsp)
  have kp : ∀ p, ¬stack e p → ¬writable m a p → s1.mem.read p = m p := by
    intro p ns nw
    rw [off p (fun w => nw (Or.inl w))]
    apply hu.keepW p ns
    · intro w; exact nw (h.work_writable hm p ⟨by unfold Within at w; omega, by unfold Within at w; omega⟩)
    · intro w; exact nw (Or.inr (Or.inr (Or.inl w)))
  have kw : ∀ i < 8, s1.mem.read (addr (a.work + i)) = m (addr (a.work + i)) := by
    intro i hi
    obtain ⟨wr1, wr2⟩ := h.work_room hm
    obtain ⟨_, wo, _⟩ := h.work_imp hm
    unfold Apart at wo
    have := h.work_word_keep hm (M := u.mem) hu.keepW i hi
    rw [off _ (by intro w; unfold Within at w; rw [toNat_ofNat_lt (by omega)] at w; omega), this]
  refine ⟨_, {s1 with rip := pcAt e.link 0xc5}, (p1.append p2).congr rfl rfl, ⟨l1, text1, by rw [fl1, hu.df], rfl, sp1, ?_⟩,
    kp, ?_, kw, ?_, ?_⟩
  · intro p lo hi
    rw [off p (fun w => h.out_not_stack p w (h.stack_frame p (by omega) hi))]
    exact hu.saved p lo hi
  · have hgap := hu.g
    have hw : ∀ k, k + 8 ≤ 96 → ∀ i < 8, s1.mem.read (addr (a.level + k + i)) = u.mem.read (addr (a.level + k + i)) := by
      intro k hk i hi
      apply off
      intro w; unfold Within at w; rw [toNat_ofNat_lt (by omega)] at w; omega
    have mixin0 : Ssz.Reference.mixinBytes 0 = zeroNode := by
      unfold Ssz.Reference.mixinBytes zeroNode; congr 1
    refine ⟨rfl, ?_, ?_, ?_, fun _ => ?_⟩
    · rw [leafRoot_of_gap _ _ _ _ _ hm hgap, mem1, z]
      exact (mixMem_root u.mem a.out 0 of (by decide)).trans mixin0
    · rw [if_neg hm]
      exact holdsU64_same hu.walkI (fun i hi => hw 64 (by omega) i hi)
    · rw [if_neg hm]
      exact holdsU64_same hu.walkV (fun i hi => hw 72 (by omega) i hi)
    · exact u64At_same kw
  · rw [List.map_append, ET, List.map_cons, List.map_nil, observe_append, hs1, accessList_append, gap_access u hu.live,
      hu.r15]
    simp [observe, accessList, jmpG, accessOf_jmp, gapAcc]
  · apply MerkleRec.calls_none
    intro x hx
    rw [List.map_append, ET, List.map_cons, List.map_nil] at hx
    have hi := List.mem_map_of_mem (f := Prod.snd) hx
    rw [MerkleRec.observe_instr] at hi
    rcases List.mem_append.mp hi with hi | hi
    · exact (gap_plain x.2 hi).2
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rw [hi]; rfl

theorem gap_path {u : Cpu} (hu : AtG e m a u) (hm : (L m a).mode ≠ modePacked) :
    ∃ tr g, LPiece e m a N u g tr 5 ∧ Exit e g ∧
      (∀ p, ¬stack e p → ¬writable m a p → g.mem.read p = m p) ∧ result m a Status.OK g.mem.read ∧
      (∀ i < 8, g.mem.read (addr (a.work + i)) = m (addr (a.work + i))) := by
  obtain ⟨tr, g, P, x, kp, res, kw, -, -⟩ := h.gap_path_acc hu hm
  exact ⟨tr, g, P, x, kp, res, kw⟩

end Setup

end Ssz.X86_64.ssz_level_leaf
