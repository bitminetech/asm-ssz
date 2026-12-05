import SszProofs.X86_64.ssz_serialize_size.PubAgree

/-! The pieces of the two-run proof of the public trace shared by `ssz_serialize_size` and
`ssz_serialize`: the public values of two entries that agree on the readable bytes, the two
exits at label 90 (`tail_same`), and the size word, `xor` and `jmp` of `ssz_serialize_size`
with their instructions. -/
namespace Ssz.X86_64.SerTop
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 MerkleRec Ssz.Reference Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved zeroD retI)
open Ssz.X86_64.ssz_hash_tree_root (preB slot_facts slot_access movE jmpI)

section
variable {r : Routine} {e₁ : Env} {m₁ m₂ : Bytes} {G : Args} {R₁ : Address → Prop} (h₁ : Setup r e₁ m₁ G R₁)
  (agD : ∀ p, descriptorBytes m₁ G.type p → m₁ p = m₂ p) (agS : ∀ p, Within G.scratch 8 p → m₁ p = m₂ p)
include h₁ agD

theorem descSame' : Frame.DescSame (descriptorAt m₁ G.type) (descriptorAt m₂ G.type) :=
  desc_agree h₁.desc_valid agD

theorem rootAddr_same' : rootAddr m₂ G = rootAddr m₁ G := by
  have hD := descSame' h₁ agD
  unfold rootAddr; rw [Frame.nodeAddr_same hD, hD.root]

theorem rootNode_same' : rootNode m₂ G.type = rootNode m₁ G.type := by
  have hD := descSame' h₁ agD
  unfold rootNode; rw [hD.root, hD.node]

include agS in
theorem scratchSize_same' : scratchSize m₂ G.scratch = scratchSize m₁ G.scratch := by
  have sf := h₁.scratch_fits
  obtain ⟨s8, s8', _⟩ := h₁.scr
  unfold scratchSize
  exact Frame.u64At_same (Frame.sameBytes_of_agree (fun p hp => (agS p hp).symm)
    (by unfold Fits at *; omega))

end

/-- The instructions of `call_x` have no calls. -/
theorem call_plain : ∀ i ∈ ssz_hash_tree_root.slotB ++ [curI] ++ argB, isCall i = false := by
  intro i hi
  simp only [List.mem_append, List.mem_singleton] at hi
  rcases hi with (hi | hi) | hi
  · exact (ssz_hash_tree_root.slot_plain i hi).2
  · rw [hi]; rfl
  · exact (arg_plain i hi).2

theorem chk_plain (d : Val) : ∀ i ∈ [testI, jneI d], isCall i = false := by
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl <;> rfl

theorem zj_access (s : Cpu) : accessList (observe s [zeroD, jmpI]) = [] := by
  simp [observe, accessList, zeroD, jmpI, accessOf_binRegReg, accessOf_jmp]

/-- From the two exits at label 90: LEAVE and `ret`. -/
theorem tail_same {r : Routine} (C : TopCode r) {e₁ e₂ : Env} {m₁ m₂ : Bytes} {G : Args}
    {R₁ R₂ : Address → Prop} (h₁ : Setup r e₁ m₁ G R₁) (h₂ : Setup r e₂ m₂ G R₂) (E : SameEnv e₁ e₂)
    {g₁ g₂ : Cpu} (x₁ : Exit r e₁ (C.jE + 5) g₁) (x₂ : Exit r e₂ (C.jE + 5) g₂) :
    ∃ y₁ F₁ y₂ F₂, Ssz.X86_64.Run e₁.link g₁ y₁ F₁ ∧ closes 0 y₁ = true ∧
      Ssz.X86_64.Run e₂.link g₂ y₂ F₂ ∧ closes 0 y₂ = true ∧
      SameObs e₁ e₂ (observe g₁ (y₁.map Prod.snd)) (observe g₂ (y₂.map Prod.snd)) ∧ y₁.length = y₂.length := by
  obtain ⟨t₁, W₁, P₁, l₁, p₁, -, r₁, -, -, mW₁, E₁⟩ := h₁.post_x C x₁
  obtain ⟨t₂, W₂, P₂, l₂, p₂, -, r₂, -, -, mW₂, E₂⟩ := h₂.post_x C x₂
  have tW₁ : TextLoaded e₁.link W₁.mem := by rw [mW₁]; exact x₁.text
  have tW₂ : TextLoaded e₂.link W₂.mem := by rw [mW₂]; exact x₂.text
  have sp : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
  refine ⟨_, _, _, _, P₁.run.append (one_run r C.member e₁.link (C.jE + 19) retI C.l_ret W₁ p₁ l₁ tW₁),
    by rw [P₁.closes 0 _]; rfl, P₂.run.append (one_run r C.member e₂.link (C.jE + 19) retI C.l_ret W₂ p₂ l₂ tW₂),
    by rw [P₂.closes 0 _]; rfl, ?_, by simp [P₁.len, P₂.len]⟩
  refine SameObs.run_app P₁.run P₂.run (ssz_subtree_root.sameObs_block (s₁ := g₁) (s₂ := g₂) E E₁ E₂
    (fun i hi => (leave_plain _ _ i hi).2) (by
      rw [leave_access g₁ x₁.live, leave_access g₂ x₂.live, x₁.rsp, x₂.rsp, sp])) ?_
  refine SameObs.of_access E ?_ ?_
  · simp only [List.map_cons, List.map_nil, observe, accessList, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, retI, accessOf_ret]
    rw [r₁, r₂, E.rsp]
  · simp [Machine.calls, observe, callName, retI]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {R : Address → Prop} (h : Setup serialize_size e m a R)
include h

/-- The size word, `xor` and `jmp` with their instructions. -/
theorem size_tail_x {f : Cpu} (n : Nat) (hn : n + 24 < 2 ^ 64) (live : f.ms = none) (text : TextLoaded e.link f.mem)
    (df : f.flags.df = false) (rip : f.rip = pcOf serialize_size e.link 0xc4) (rsp : f.regs.get .rsp = SP e)
    (r15 : f.regs.get .r15 = nv a.out) (cur : HoldsU64 (fun p => f.mem.read p) (curN e) n) (sv : Saved e f.mem) :
    ∃ tr g, SPiece e m a R f g tr 5 ∧ Exit serialize_size e (212 + 5) g ∧ g.regs.get .rax = 0 ∧
      tr.map Prod.snd = sizeTail ++ [zeroD, jmpI] ∧
      accessList (observe f (tr.map Prod.snd)) = [⟨false, nv ((e.cpu.regs.get .rsp).toNat - 104) + 0x20, 8⟩, ⟨true, nv a.out, 8⟩] := by
  have rm := h.room
  have oF := h.outFit
  have o8 := h.outN8
  have spv : SP e = nv ((e.cpu.regs.get .rsp).toNat - 104) := rfl
  obtain ⟨tr, g, P, X, ga, -⟩ := h.size_tail n hn live text df rip rsp r15 cur sv
  have ta : TextApart e.link (f.regs.get .r15) := by
    rw [r15]
    exact h.textApart_writable _ (by omega) (fun k hk => Or.inl (within_nv oF (by omega)))
  obtain ⟨T1, R1, E1⟩ := rebuild serialize_size sizeCode.member e.link 0xc4 sizeTail l_sizeTail f rip
    (tail_straight f live e.link text ta)
  obtain ⟨l1, rip1, mem1, df1, g1⟩ := tail_facts f live
  generalize hs1 : runBlock sizeTail f = s1 at R1 l1 rip1 mem1 df1 g1
  have text1 : TextLoaded e.link s1.mem := by rw [mem1, textLoaded_store ta]; exact text
  have pc1 : s1.rip = pcOf serialize_size e.link 0xd0 := by rw [rip1, rip, pcOf_next]
  have R2 := one_run serialize_size sizeCode.member e.link 0xd0 zeroD l_sizeZero s1 pc1 l1 text1
  have st := zeroEax_step s1 l1 2
  rw [show X86.step zeroD s1 = _ from st] at R2
  generalize hz : ({s1 with regs := s1.regs.set .rax 0, rip := s1.rip + BitVec.ofNat 64 2, flags := Flags.logic .d 0 (s1.oracle.bits s1.oracle.cursor) s1.flags, oracle := s1.oracle.draw.2} : Cpu) = z at R2
  have zl : z.ms = none := by rw [← hz]; exact l1
  have zp : z.rip = pcOf serialize_size e.link 0xd2 := by rw [← hz]; show s1.rip + _ = _; rw [pc1, pcOf_next]
  have zm : z.mem = s1.mem := by rw [← hz]
  have R3 := one_run serialize_size sizeCode.member e.link 0xd2 jmpI l_sizeJmp z zp zl (by rw [zm]; exact text1)
  obtain rfl := instrs_of P ((R1.append R2).append R3) (by
    simp only [List.length_append, List.length_singleton]
    rw [← List.length_map (f := Prod.snd) (as := T1), E1]; rfl)
  have hm : (T1 ++ [(s1.rip, zeroD)] ++ [(z.rip, jmpI)]).map Prod.snd = sizeTail ++ [zeroD, jmpI] := by
    simp only [List.map_append, E1, List.map_cons, List.map_nil]; rfl
  refine ⟨_, g, P, X, ga, hm, ?_⟩
  rw [hm, observe_append, accessList_append, zj_access, List.append_nil, tail_access f live, rsp, r15, spv]

end Setup

end Ssz.X86_64.SerTop
