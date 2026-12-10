import SszProofs.X86_64.ssz_hash_tree_root.Mem
import SszProofs.Reference.HashTreeRootWalk
import SszProofs.Reference.SubtreeContract

/-! SETUP_CTX, TOP_SLOT and the arguments of `ssz_value_level`: from the head state at
0x35 to the `call` at 0xb6, 28 instructions (`AtV`). -/
namespace Ssz.X86_64.ssz_hash_tree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.HashTreeRoot Ssz.Contract.L2 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)

theorem nv_nv (x y : Nat) : nv x + nv y = nv (x + y) := (BitVec.ofNat_add x y).symm

/-- The state at the call of `ssz_value_level` (offset 0xb6). -/
structure AtV (e : Env) (m : Bytes) (a : Args) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rip : u.rip = pcAt e.link 0xb6
  rsp : u.regs.get .rsp = SP e
  rbx : u.regs.get .rbx = nv (a.scratch + 96)
  r12 : u.regs.get .r12 = nv (rootAddr m a)
  r13 : u.regs.get .r13 = nv (a.scratch + 160)
  r15 : u.regs.get .r15 = nv a.root
  rbp : u.regs.get .rbp = nv a.scratch
  rdi : u.regs.get .rdi = nv (a.scratch + 96)
  rsi : u.regs.get .rsi = nv (rootAddr m a)
  rdx : u.regs.get .rdx = SP e
  rcx : u.regs.get .rcx = nv (a.scratch + 160)
  keep : ∀ p, ¬stack e p → ¬CtxBytes a p → u.mem.read p = m p
  saved : Saved e u.mem
  ctx : CtxWords e m a u.mem
  slot : SlotWords e m a u.mem

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem scr_big (hb : Big m a) :
    328 ≤ scratchSize m a.scratch ∧ a.scratch + scratchSize m a.scratch < 2 ^ 64 ∧ a.scratch % 8 = 0 := by
  have := Ssz.Proofs.Reference.HashTreeRootWalk.scratchNeed_eq m a.type h.desc_valid
  obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := h.desc_valid
  have own := Ssz.Proofs.Reference.SubtreeContract.own_le_need m a.type _ h.desc_valid hr
  unfold subtreeOwnBytes at own
  unfold scratchNeed scrWork at this
  exact ⟨by omega, h.scratch_fits, h.entry.2.1.1⟩

theorem scr_w (x : Nat) (lo : a.scratch ≤ x) (hi : x < a.scratch + scratchSize m a.scratch) : writable m a (nv x) := by
  have := h.scratch_fits
  right; show Within a.scratch (scratchSize m a.scratch) _
  unfold Within; rw [toNat_ofNat_lt (by omega)]; omega

theorem desc_r (x : Nat) (lo : a.type ≤ x) (hi : x < a.type + (descriptorAt m a.type).size) : readable m a (nv x) := by
  obtain ⟨_, fit, _⟩ := h.desc_facts
  left; show Within a.type (descriptorAt m a.type).size _
  unfold Within; rw [toNat_ofNat_lt (by omega)]; omega

/-- Every stack byte lies outside the scratch, the descriptor and the root. -/
theorem stack_out (p : Val) (hp : stack e p) :
    ¬(a.scratch ≤ p.toNat ∧ p.toNat < a.scratch + scratchSize m a.scratch) ∧
    ¬(a.type ≤ p.toNat ∧ p.toNat < a.type + (descriptorAt m a.type).size) := by
  refine ⟨fun c => h.writable_not_stack (Or.inr c) hp, fun c => h.readable_not_stack (Or.inl c) hp⟩

theorem sp_toNat : (SP e).toNat = (e.cpu.regs.get .rsp).toNat - 88 := by
  have := h.room; unfold SP; rw [toNat_ofNat_lt (by omega)]

theorem zero_nv : pcAt e.link 0x35 + BitVec.ofNat 64 0x48 + BitVec.ofNat 64 7 + 0x1ccc =
    nv (e.link.base.toNat + zeroHashesOffset) := by
  rw [pcOf_next, zero_addr]
  have t := h.adm.valid.text
  have : zeroHashesOffset < textSize := by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_ofNat_lt (by decide), toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]

/-- The memory after SETUP_CTX, over the memory `M` before it. -/
def ctxMem (e : Env) (m : Bytes) (a : Args) (M : Mem) : Mem :=
  ((((((((M.writeSize .q (nv (a.scratch + 96)) (nv (a.type + (descriptorAt m a.type).nodesOffset))).writeSize .q
    (nv (a.scratch + 104)) (nv (a.type + (descriptorAt m a.type).fieldsOffset))).writeSize .q (nv (a.scratch + 112)) 0).writeSize .q
    (nv (a.scratch + 120)) 0).writeSize .q (nv (a.scratch + 128)) (nv (a.scratch + 8))).writeSize .q
    (nv (a.scratch + 8)) 0x58).writeSize .q (nv (a.scratch + 16)) 0x18).writeSize .q
    (nv (a.scratch + 24)) 0x40).writeSize .q (nv (a.scratch + 136)) (nv (e.link.base.toNat + zeroHashesOffset))

theorem ctxM_eq {u : Cpu} (hu : Mid e m a 0x35 u) (hb : Big m a) : ctxM u = ctxMem e m a (M1 e) := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  have apS := h.entry.2.2.2.2.2.1.1
  unfold Apart at apS
  have k1 := h.keep0_M1
  have wN : (M1 e).readSize .q (nv (a.type + 8)) = nv (descriptorAt m a.type).nodesOffset :=
    h.desc_u64 k1 8 (by omega)
  have wF : (M1 e).readSize .q (nv (a.type + 24)) = nv (descriptorAt m a.type).fieldsOffset :=
    h.desc_u64 k1 24 (by omega)
  have zz := h.zero_nv
  simp only [ctxM, ctxM1, ctxF, ctxN, ctxMem, hu.rbp, hu.rdi, hu.mem, hu.rip, zz]
  simp only [ofNat_add_lit]
  rw [wN, rd_over _ _ _ _ (by omega) (by omega) (by omega), wF, nv_nv, nv_nv, Nat.add_comm (descriptorAt m a.type).nodesOffset,
    Nat.add_comm (descriptorAt m a.type).fieldsOffset]

end Setup

theorem ctx_words {e : Env} {m : Bytes} {a : Args} (M : Mem) (fit : a.scratch + 144 ≤ 2 ^ 64) :
    CtxWords e m a (Setup.ctxMem e m a M) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp (disch := omega) only [Setup.ctxMem, rd_over, load_store] <;> rfl

theorem ctx_keep {e : Env} {m : Bytes} {a : Args} (M : Mem) (fit : a.scratch + 144 ≤ 2 ^ 64) (p : Val)
    (hp : ¬CtxBytes a p) : (Setup.ctxMem e m a M).read p = M.read p := by
  unfold CtxBytes Within at hp
  simp (disch := omega) only [Setup.ctxMem, store_nat_outside]

end Ssz.X86_64.ssz_hash_tree_root

namespace Ssz.X86_64.ssz_hash_tree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.HashTreeRoot Ssz.Contract.L2 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)

/-- The state after SETUP_CTX (offset 0x88). -/
structure AtC (e : Env) (m : Bytes) (a : Args) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rip : u.rip = pcAt e.link 0x88
  rsp : u.regs.get .rsp = SP e
  rbx : u.regs.get .rbx = nv (a.scratch + 96)
  r12 : u.regs.get .r12 = nv (rootAddr m a)
  r14 : u.regs.get .r14 = nv a.value
  r15 : u.regs.get .r15 = nv a.root
  rbp : u.regs.get .rbp = nv a.scratch
  mem : u.mem = Setup.ctxMem e m a (M1 e)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem ctx_part {u : Cpu} (hu : Mid e m a 0x35 u) (hb : Big m a) :
    ∃ tr v, HPiece e m a u v tr 16 ∧ AtC e m a v := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  have r := h.room
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ 5792 := by rw [h.depth_sp]; omega
  have text : TextLoaded e.link u.mem := by rw [hu.mem]; exact h.keep0_text h.keep0_M1
  have tw (k : Nat) (hk : k ∈ [8, 16, 24, 96, 104, 112, 120, 128, 136]) :
      TextApart e.link (u.regs.get .rbp + BitVec.ofNat 64 k) := by
    have k8 : 8 ≤ k ∧ k ≤ 136 := by simp at hk; omega
    rw [hu.rbp, nv_nv]
    exact h.textApart_writable _ (by omega) (fun j hj => h.scr_w _ (by omega) (by omega))
  obtain ⟨tr, p⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) htr member 0x35 ctxB l_ctx u hu.rip
    (ctx_straight u hu.live e.link text tw) ctx_plain (by
      rw [ctx_access u hu.live, hu.rbp, hu.rdi]
      intro acc hacc j hj
      right; right
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [Allowed, Bool.false_eq_true, if_false, if_true] at hj ⊢ <;>
        simp only [ofNat_add_lit, nv_nv]
      · exact Or.inl (h.desc_r _ (by omega) (by omega))
      · exact h.scr_w _ (by omega) (by omega)
      · exact Or.inl (h.desc_r _ (by omega) (by omega))
      all_goals exact h.scr_w _ (by omega) (by omega))
    (fun x hx => by rw [ctx_rsp u hu.live x hx, hu.rsp]; exact dsp)
  obtain ⟨l, rip, mem, df, rbx, rsp, rbp, r12, r14, r15⟩ := ctx_facts u hu.live
  refine ⟨tr, _, p, ⟨l, by rw [df, hu.df], by rw [rip, hu.rip, pcOf_next], by rw [rsp, hu.rsp],
    by rw [rbx, hu.rbp, ofNat_add_lit], by rw [r12, hu.r12], by rw [r14, hu.r14], by rw [r15, hu.r15],
    by rw [rbp, hu.rbp], by rw [mem, h.ctxM_eq hu hb]⟩⟩

theorem form_eq {v : Cpu} (hv : AtC e m a v) (hb : Big m a) : formV v = nv (topForm m a) := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  have r := h.room
  have apS := h.entry.2.2.2.2.2.1.1
  unfold Apart at apS
  have sp := h.sp_toNat
  have rd : (slotM0 v).readSize .q (v.regs.get .r12 + 0x18) = nv (rootNode m a.type).sszSize := by
    rw [hv.r12, ofNat_add_lit]
    unfold slotM0
    rw [hv.rsp, hv.mem, show SP e = nv ((e.cpu.regs.get .rsp).toNat - 88) from rfl, ofNat_add_lit, ofNat_add_lit]
    have nst : ∀ j < 8, ¬stack e (nv (rootAddr m a + 24 + j)) := fun j hj st =>
      (h.stack_out _ st).2 (by rw [toNat_ofNat_lt (by omega)]; omega)
    have hR : (e.cpu.regs.get .rsp).toNat - 88 + 0 + 8 ≤ rootAddr m a + 24 ∨ rootAddr m a + 24 + 8 ≤ (e.cpu.regs.get .rsp).toNat - 88 + 0 := by
      by_contra c
      exact nst 0 (by omega) (h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega))
    have hR8 : (e.cpu.regs.get .rsp).toNat - 88 + 8 + 8 ≤ rootAddr m a + 24 ∨ rootAddr m a + 24 + 8 ≤ (e.cpu.regs.get .rsp).toNat - 88 + 8 := by
      by_contra c
      exact nst 0 (by omega) (h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega))
    rw [rd_over _ (rootAddr m a + 24) ((e.cpu.regs.get .rsp).toNat - 88 + 8) _ (by omega) (by omega) (by omega),
      rd_over _ (rootAddr m a + 24) ((e.cpu.regs.get .rsp).toNat - 88 + 0) _ (by omega) (by omega) (by omega)]
    rw [read_same _ (by omega) (fun j hj => ctx_keep _ (by omega) _ (by
      unfold CtxBytes Within; rw [toNat_ofNat_lt (by omega)]; omega)), h.rootNode_eq]
    show _ = nv (u64At m (rootAddr m a + 24))
    rw [show rootAddr m a + 24 = a.type + (rootAddr m a + 24 - a.type) by omega]
    exact h.desc_u64 h.keep0_M1 _ (by omega)
  have lt : (rootNode m a.type).sszSize < 2 ^ 64 := by
    rw [h.rootNode_eq]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  unfold formV topForm
  rw [rd]
  by_cases hz : (rootNode m a.type).sszSize = 0
  · rw [if_pos (by rw [hz]; rfl), if_neg (by simp [hz])]; rfl
  · rw [if_neg (fun c => hz (by have := congrArg BitVec.toNat c; rwa [toNat_ofNat_lt lt] at this)), if_pos hz]; rfl

theorem to_callV {v : Cpu} (hv : AtC e m a v) (hb : Big m a) :
    ∃ tr w, HPiece e m a v w tr 12 ∧ AtV e m a w := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  have r := h.room
  have sp := h.sp_toNat
  have spv : SP e = nv ((e.cpu.regs.get .rsp).toNat - 88) := rfl
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ 5792 := by rw [h.depth_sp]; omega
  have text : TextLoaded e.link v.mem := by
    rw [hv.mem]
    exact h.adm.loaded.text.frame (fun p hp => by
      have cd : code e.link p := Or.inl hp
      have nc : ¬CtxBytes a p := fun c => by
        have w : writable m a p := by
          right; show Within a.scratch (scratchSize m a.scratch) p
          rcases c with c | c <;> (unfold Within at c ⊢; omega)
        exact h.adm.dataApart p w cd
      rw [ctx_keep _ (by omega) p nc]
      exact h.keep0_M1 p (h.code_not_stack cd))
  -- TOP_SLOT
  obtain ⟨tr1, p1⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) htr member 0x88 slotB l_slot v hv.rip
    (slot_straight v hv.live e.link text (fun k hk => by
      have : k ≤ 16 := by simp at hk; omega
      rw [hv.rsp, spv, nv_nv]; exact h.textApart_stack _ (by omega) (by omega)))
    slot_plain (by
      rw [slot_access v hv.live, hv.rsp, hv.r12, spv]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl | rfl | rfl <;> simp only at hj ⊢ <;> simp only [ofNat_add_lit, nv_nv]
      · left; exact h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega)
      · left; exact h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega)
      · right; right; simp only [Allowed, Bool.false_eq_true, if_false]; left; exact h.desc_r _ (by omega) (by omega)
      · left; exact h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega))
    (fun x hx => by rw [slot_rsp v hv.live x hx, hv.rsp]; exact dsp)
  obtain ⟨l1, rip1, mem1, df1, g1⟩ := slot_facts v hv.live
  generalize hw1 : runBlock slotB v = w1 at p1 l1 rip1 mem1 df1 g1
  have text1 : TextLoaded e.link w1.mem := by
    rw [mem1]; unfold slotM slotM0
    rw [hv.rsp, spv]
    simp only [ofNat_add_lit]
    rw [textLoaded_store (h.textApart_stack ((e.cpu.regs.get .rsp).toNat - 88 + 16) (by omega) (by omega)),
      textLoaded_store (h.textApart_stack ((e.cpu.regs.get .rsp).toNat - 88 + 8) (by omega) (by omega)),
      textLoaded_store (h.textApart_stack ((e.cpu.regs.get .rsp).toNat - 88 + 0) (by omega) (by omega))]
    exact text
  -- the arguments
  obtain ⟨tr2, p2⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) htr member 0xa3 argB l_arg w1
    (by rw [rip1, hv.rip, pcOf_next]) (arg_straight w1 l1 e.link text1) arg_plain
    (by rw [arg_access]; exact safeAcc_nil _ _)
    (fun x hx => by rw [arg_rsp w1 l1 x hx, g1 .rsp (by decide), hv.rsp]; exact dsp)
  obtain ⟨l2, rip2, mem2, fl2, r13, rdi, rsi, rdx, rcx, g2⟩ := arg_facts w1 l1
  have gg (q : GPR) (n1 : q ≠ .r13) (n2 : q ≠ .rdi) (n3 : q ≠ .rsi) (n4 : q ≠ .rdx) (n5 : q ≠ .rcx) (n6 : q ≠ .rax) :
      (runBlock argB w1).regs.get q = v.regs.get q := by rw [g2 q n1 n2 n3 n4 n5, g1 q n6]
  -- memory facts
  have M_eq : (runBlock argB w1).mem = (((Setup.ctxMem e m a (M1 e)).writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 88 + 0))
      (nv a.value)).writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 88 + 8)) (nv a.value)).writeSize .q
      (nv ((e.cpu.regs.get .rsp).toNat - 88 + 16)) (nv (topForm m a)) := by
    rw [mem2, mem1, ← h.form_eq hv hb]
    unfold slotM slotM0
    rw [hv.rsp, hv.r14, hv.mem, spv]
    simp only [ofNat_add_lit]
  have stk_out (p : Val) (hp : ¬stack e p) : p.toNat < (e.cpu.regs.get .rsp).toNat + 8 - 5792 ∨
      (e.cpu.regs.get .rsp).toNat + 8 ≤ p.toNat := by
    rw [h.stack_iff] at hp; omega
  refine ⟨tr1 ++ tr2, _, p1.append p2, ⟨l2, by rw [fl2, df1, hv.df], by rw [rip2, rip1, hv.rip, pcOf_next, pcOf_next],
    by rw [gg .rsp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hv.rsp],
    by rw [gg .rbx (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hv.rbx],
    by rw [gg .r12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hv.r12],
    by rw [r13, g1 .rbp (by decide), hv.rbp, ofNat_add_lit],
    by rw [gg .r15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hv.r15],
    by rw [gg .rbp (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hv.rbp],
    by rw [rdi, g1 .rbx (by decide), hv.rbx], by rw [rsi, g1 .r12 (by decide), hv.r12],
    by rw [rdx, g1 .rsp (by decide), hv.rsp], by rw [rcx, g1 .rbp (by decide), hv.rbp, ofNat_add_lit], ?_, ?_, ?_, ?_⟩⟩
  · intro p ns nc
    have o := stk_out p ns
    rw [M_eq, store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega),
      store_nat_outside _ _ (by omega) _ _ (by omega), ctx_keep _ (by omega) p nc, h.keep0_M1 p ns, h.adm.memory]
  · intro p lo hi
    have st := h.stack_frame p (by omega) hi
    have nc : ¬CtxBytes a p := fun c => (h.stack_out p st).1 (by rcases c with c | c <;> (unfold Within at c; omega))
    rw [M_eq, store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega),
      store_nat_outside _ _ (by omega) _ _ (by omega), ctx_keep _ (by omega) p nc]
  · apply (ctx_words (e := e) (m := m) (a := a) (M1 e) (by omega)).transfer (by omega)
    intro p hp
    have ns : ¬stack e p := fun st => (h.stack_out p st).1 (by rcases hp with c | c <;> (unfold Within at c; omega))
    have o := stk_out p ns
    rw [M_eq, store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega),
      store_nat_outside _ _ (by omega) _ _ (by omega)]
  · rw [M_eq]
    refine ⟨?_, ?_, ?_⟩ <;> rw [spv] <;> (try simp only [ofNat_add_lit]) <;> simp only [Nat.add_zero] <;>
      simp (disch := omega) only [rd_over, load_store]

end Setup

end Ssz.X86_64.ssz_hash_tree_root
