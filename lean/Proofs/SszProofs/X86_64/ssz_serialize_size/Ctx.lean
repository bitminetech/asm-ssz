import SszProofs.X86_64.ssz_serialize_size.Final
import SszProofs.X86_64.ssz_hash_tree_root.Mem
import SszProofs.Reference.HashTreeRootWalk

/-! SETUP_CTX, TOP_SLOT, the cursor word and the arguments of the measuring call: from the
head state at 0x35 to the `call` at 0xba (`AtCall`), 33 instructions. `CtxWords` (the
`Ctx` at `scratch + 96` with its `write` word `wr`, the `sha` header at `scratch + 8`),
`SlotWords` (the top slot at `SP`), `curN` (the cursor at `SP + 32`). -/
namespace Ssz.X86_64.SerTop
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI)
open Ssz.X86_64.ssz_hash_tree_root (rd_over u64_of_read read_same slotB slotM slotM0 formV slot_facts slot_access
  slot_rsp slot_straight)

theorem nv_nv (x y : Nat) : nv x + nv y = nv (x + y) := (BitVec.ofNat_add x y).symm

/-- The form TOP_SLOT stores for the root type. -/
def topForm (m : Bytes) (a : Args) : Nat :=
  if (rootNode m a.type).sszSize ≠ 0 then formPlace else formTop

/-- The cursor address `R - 72` (`SP + 32`). -/
def curN (e : Env) : Nat := (e.cpu.regs.get .rsp).toNat - 72

/-- The words of the `Ctx` (with `write` word `wr`) and of the `sha` header. -/
structure CtxWords (e : Env) (m : Bytes) (a : Args) (wr : Nat) (M : Mem) : Prop where
  nodes : M.readSize .q (nv (a.scratch + 96)) = nv (a.type + (descriptorAt m a.type).nodesOffset)
  fields : M.readSize .q (nv (a.scratch + 104)) = nv (a.type + (descriptorAt m a.type).fieldsOffset)
  write : M.readSize .q (nv (a.scratch + 112)) = nv wr
  sha : M.readSize .q (nv (a.scratch + 128)) = nv (a.scratch + 8)
  zero : M.readSize .q (nv (a.scratch + 136)) = nv (e.link.base.toNat + zeroHashesOffset)
  s0 : M.readSize .q (nv (a.scratch + 8)) = nv 88
  s8 : M.readSize .q (nv (a.scratch + 16)) = nv 24
  s16 : M.readSize .q (nv (a.scratch + 24)) = nv 64

/-- The words of the top slot. -/
structure SlotWords (e : Env) (m : Bytes) (a : Args) (M : Mem) : Prop where
  p : M.readSize .q (SP e) = nv a.value
  b : M.readSize .q (SP e + 8) = nv a.value
  form : M.readSize .q (SP e + 0x10) = nv (topForm m a)

/-- The bytes of the `sha` header and of the `Ctx` words SETUP_CTX writes. -/
def CtxBytes (a : Args) (p : Address) : Prop := Within (a.scratch + 8) 24 p ∨ Within (a.scratch + 96) 48 p

theorem CtxWords.transfer {e : Env} {m : Bytes} {a : Args} {wr : Nat} {M M' : Mem} (h : CtxWords e m a wr M)
    (fit : a.scratch + 144 ≤ 2 ^ 64) (s : ∀ p, CtxBytes a p → M'.read p = M.read p) : CtxWords e m a wr M' := by
  have w (x : Nat) (lo : a.scratch + 8 ≤ x ∧ x + 8 ≤ a.scratch + 32 ∨ a.scratch + 96 ≤ x ∧ x + 8 ≤ a.scratch + 144) :
      M'.readSize .q (nv x) = M.readSize .q (nv x) :=
    read_same x (by omega) (fun j hj => s _ (by
      unfold CtxBytes Within; rw [toNat_ofNat_lt (by omega)]; omega))
  exact ⟨(w _ (by omega)).trans h.nodes, (w _ (by omega)).trans h.fields, (w _ (by omega)).trans h.write,
    (w _ (by omega)).trans h.sha, (w _ (by omega)).trans h.zero, (w _ (by omega)).trans h.s0,
    (w _ (by omega)).trans h.s8, (w _ (by omega)).trans h.s16⟩

/-- The memory after SETUP_CTX, over the memory `M` before it. -/
def ctxMem (e : Env) (m : Bytes) (a : Args) (M : Mem) : Mem :=
  ((((((((M.writeSize .q (nv (a.scratch + 96)) (nv (a.type + (descriptorAt m a.type).nodesOffset))).writeSize .q
    (nv (a.scratch + 104)) (nv (a.type + (descriptorAt m a.type).fieldsOffset))).writeSize .q (nv (a.scratch + 112)) 0).writeSize .q
    (nv (a.scratch + 120)) 0).writeSize .q (nv (a.scratch + 128)) (nv (a.scratch + 8))).writeSize .q
    (nv (a.scratch + 8)) 0x58).writeSize .q (nv (a.scratch + 16)) 0x18).writeSize .q
    (nv (a.scratch + 24)) 0x40).writeSize .q (nv (a.scratch + 136)) (nv (e.link.base.toNat + zeroHashesOffset))

theorem ctx_words {e : Env} {m : Bytes} {a : Args} (M : Mem) (fit : a.scratch + 144 ≤ 2 ^ 64) :
    CtxWords e m a 0 (ctxMem e m a M) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp (disch := omega) only [ctxMem, rd_over, load_store] <;> rfl

theorem ctx_keep {e : Env} {m : Bytes} {a : Args} (M : Mem) (fit : a.scratch + 144 ≤ 2 ^ 64) (p : Val)
    (hp : ¬CtxBytes a p) : (ctxMem e m a M).read p = M.read p := by
  unfold CtxBytes Within at hp
  simp (disch := omega) only [ctxMem, store_nat_outside]

/-- The state after SETUP_CTX (offset 0x88). -/
structure AtC (r : Routine) (e : Env) (m : Bytes) (a : Args) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rip : u.rip = pcOf r e.link 0x88
  rsp : u.regs.get .rsp = SP e
  rbx : u.regs.get .rbx = nv (a.scratch + 96)
  r12 : u.regs.get .r12 = nv (rootAddr m a)
  r14 : u.regs.get .r14 = nv a.value
  r15 : u.regs.get .r15 = nv a.out
  rbp : u.regs.get .rbp = nv a.scratch
  mem : u.mem = ctxMem e m a (M1 e)

/-- The state at a call of `ssz_encode_value` at offset `j`, with `ctx.write = wr` and
`cursor.out = o`; off the stack only bytes of `X` (inside the write footprint) changed. -/
structure AtCall (r : Routine) (e : Env) (m : Bytes) (a : Args) (X : Address → Prop) (j wr o : Nat) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rip : u.rip = pcOf r e.link j
  rsp : u.regs.get .rsp = SP e
  rbx : u.regs.get .rbx = nv (a.scratch + 96)
  r12 : u.regs.get .r12 = nv (rootAddr m a)
  r15 : u.regs.get .r15 = nv a.out
  rbp : u.regs.get .rbp = nv a.scratch
  rdi : u.regs.get .rdi = nv (a.scratch + 96)
  rsi : u.regs.get .rsi = nv (rootAddr m a)
  rdx : u.regs.get .rdx = SP e
  rcx : u.regs.get .rcx = nv (curN e)
  xw : ∀ p, X p → W m a p
  keep : ∀ p, ¬stack e p → ¬X p → u.mem.read p = m p
  saved : Saved e u.mem
  ctx : CtxWords e m a wr u.mem
  slot : SlotWords e m a u.mem
  cur : u.mem.readSize .q (nv (curN e)) = nv o

namespace Setup
variable {r : Routine} {e : Env} {m : Bytes} {a : Args} {R : Address → Prop} (h : Setup r e m a R)
include h

theorem scr_big (hb : Big m a) :
    256 ≤ scratchSize m a.scratch ∧ a.scratch + scratchSize m a.scratch ≤ 2 ^ 64 ∧ a.scratch % 8 = 0 := by
  have := Ssz.Proofs.Reference.HashTreeRootWalk.scratchNeed_eq m a.type h.desc_valid
  unfold scratchNeed scrWork at this
  exact ⟨by omega, h.scratch_fits, h.scr.1⟩

theorem scr_w (x : Nat) (lo : a.scratch ≤ x) (hi : x < a.scratch + scratchSize m a.scratch) : W m a (nv x) := by
  have := h.scratch_fits
  right; show Within a.scratch (scratchSize m a.scratch) _
  unfold Within; rw [toNat_ofNat_lt (by omega)]; omega

theorem ctx_w (hb : Big m a) (p : Val) (cb : CtxBytes a p) : W m a p := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  right; show Within a.scratch (scratchSize m a.scratch) p
  rcases cb with cb | cb <;> (unfold Within at cb ⊢; omega)

/-- Every stack byte lies outside the scratch and the descriptor. -/
theorem stack_out (p : Val) (hp : stack e p) :
    ¬(a.scratch ≤ p.toNat ∧ p.toNat < a.scratch + scratchSize m a.scratch) ∧
    ¬(a.type ≤ p.toNat ∧ p.toNat < a.type + (descriptorAt m a.type).size) := by
  refine ⟨fun c => h.writable_not_stack (Or.inr c) hp, fun c => h.readable_not_stack (h.hR _ (Or.inl c)) hp⟩

theorem zero_nv (C : TopCode r) : pcOf r e.link 0x35 + BitVec.ofNat 64 0x48 + BitVec.ofNat 64 7 + C.dz =
    nv (e.link.base.toNat + zeroHashesOffset) := by
  rw [pcOf_next, zero_addr]
  have t := h.adm.valid.text
  have : zeroHashesOffset < textSize := by decide
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_ofNat_lt (by decide), toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem ctxM_eq (C : TopCode r) {u : Cpu} (hu : Mid r e m a 0x35 u) (hb : Big m a) :
    ctxM C.dz u = ctxMem e m a (M1 e) := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  have apS := h.apSI.1
  unfold Apart at apS
  have k1 := h.keep0_M1
  have wN : (M1 e).readSize .q (nv (a.type + 8)) = nv (descriptorAt m a.type).nodesOffset :=
    h.desc_u64 k1 8 (by omega)
  have wF : (M1 e).readSize .q (nv (a.type + 24)) = nv (descriptorAt m a.type).fieldsOffset :=
    h.desc_u64 k1 24 (by omega)
  have zz := h.zero_nv C
  simp only [ctxM, ctxM1, ctxF, ctxN, ctxMem, hu.rbp, hu.rdi, hu.mem, hu.rip, zz]
  simp only [ofNat_add_lit]
  rw [wN, rd_over _ _ _ _ (by omega) (by omega) (by omega), wF, nv_nv, nv_nv, Nat.add_comm (descriptorAt m a.type).nodesOffset,
    Nat.add_comm (descriptorAt m a.type).fieldsOffset]

theorem ctx_part (C : TopCode r) {u : Cpu} (hu : Mid r e m a 0x35 u) (hb : Big m a) :
    ∃ tr v, SPiece e m a R u v tr 16 ∧ AtC r e m a v := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  have rm := h.room
  have dsp := h.dsp
  have text : TextLoaded e.link u.mem := by rw [hu.mem]; exact h.keep0_text h.keep0_M1
  have tw (k : Nat) (hk : k ∈ [8, 16, 24, 96, 104, 112, 120, 128, 136]) :
      TextApart e.link (u.regs.get .rbp + BitVec.ofNat 64 k) := by
    have k8 : 8 ≤ k ∧ k ≤ 136 := by simp at hk; omega
    rw [hu.rbp, nv_nv]
    exact h.textApart_writable _ (by omega) (fun j hj => h.scr_w _ (by omega) (by omega))
  obtain ⟨tr, p⟩ := block_piece (N := 1840) (Al := Allowed e m a R) (C := CallOk) r C.member 0x35 (ctxB C.dz) C.l_ctx u
    hu.rip (ctx_straight u hu.live C.dz e.link text tw) (ctx_plain C.dz) (by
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
    (fun x hx => by rw [ctx_rsp u hu.live C.dz x hx, hu.rsp]; exact dsp)
  obtain ⟨l, rip, mem, df, rbx, rsp, rbp, r12, r14, r15⟩ := ctx_facts u hu.live C.dz
  refine ⟨tr, _, p, ⟨l, by rw [df, hu.df], by rw [rip, hu.rip, pcOf_next], by rw [rsp, hu.rsp],
    by rw [rbx, hu.rbp, ofNat_add_lit], by rw [r12, hu.r12], by rw [r14, hu.r14], by rw [r15, hu.r15],
    by rw [rbp, hu.rbp], by rw [mem, h.ctxM_eq C hu hb]⟩⟩

theorem form_eq {v : Cpu} (hv : AtC r e m a v) (hb : Big m a) : formV v = nv (topForm m a) := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  have rm := h.room
  have sp := h.sp_toNat
  have apS := h.apSI.1
  unfold Apart at apS
  have rd : (slotM0 v).readSize .q (v.regs.get .r12 + 0x18) = nv (rootNode m a.type).sszSize := by
    rw [hv.r12, ofNat_add_lit]
    unfold slotM0
    rw [hv.rsp, hv.mem, show SP e = nv ((e.cpu.regs.get .rsp).toNat - 104) from rfl, ofNat_add_lit, ofNat_add_lit]
    have nst : ∀ j < 8, ¬stack e (nv (rootAddr m a + 24 + j)) := fun j hj st =>
      (h.stack_out _ st).2 (by rw [toNat_ofNat_lt (by omega)]; omega)
    have hR : (e.cpu.regs.get .rsp).toNat - 104 + 0 + 8 ≤ rootAddr m a + 24 ∨ rootAddr m a + 24 + 8 ≤ (e.cpu.regs.get .rsp).toNat - 104 + 0 := by
      by_contra c
      exact nst 0 (by omega) (h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega))
    have hR8 : (e.cpu.regs.get .rsp).toNat - 104 + 8 + 8 ≤ rootAddr m a + 24 ∨ rootAddr m a + 24 + 8 ≤ (e.cpu.regs.get .rsp).toNat - 104 + 8 := by
      by_contra c
      exact nst 0 (by omega) (h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega))
    rw [rd_over _ (rootAddr m a + 24) ((e.cpu.regs.get .rsp).toNat - 104 + 8) _ (by omega) (by omega) (by omega),
      rd_over _ (rootAddr m a + 24) ((e.cpu.regs.get .rsp).toNat - 104 + 0) _ (by omega) (by omega) (by omega)]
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

theorem stack_sp (k j : Nat) (hk : k + j < 112) :
    stack e (nv ((e.cpu.regs.get .rsp).toNat - 104 + k) + BitVec.ofNat 64 j) := by
  have := h.room
  rw [nv_add, toNat_ofNat_lt (show j < 2 ^ 64 by omega)]
  exact h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega)

/-- TOP_SLOT, the cursor word 0 and the arguments: from 0x88 to the call at 0xba. -/
theorem to_call (C : TopCode r) {v : Cpu} (hv : AtC r e m a v) (hb : Big m a) :
    ∃ tr w, SPiece e m a R v w tr 12 ∧ AtCall r e m a (CtxBytes a) 0xba 0 0 w := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  have rm := h.room
  have sp := h.sp_toNat
  have spv : SP e = nv ((e.cpu.regs.get .rsp).toNat - 104) := rfl
  have dsp := h.dsp
  have text : TextLoaded e.link v.mem := by
    rw [hv.mem]
    exact h.adm.loaded.text.frame (fun p hp => by
      have cd : code e.link p := Or.inl hp
      have nc : ¬CtxBytes a p := fun c => h.adm.dataApart p (h.ctx_w hb p c) cd
      rw [ctx_keep _ (by omega) p nc]
      exact h.keep0_M1 p (h.code_not_stack cd))
  -- TOP_SLOT
  obtain ⟨tr1, p1⟩ := block_piece (N := 1840) (Al := Allowed e m a R) (C := CallOk) r C.member 0x88 slotB C.l_slot v hv.rip
    (slot_straight v hv.live e.link text (fun k hk => by
      have : k ≤ 16 := by simp at hk; omega
      rw [hv.rsp, spv, nv_nv]; exact h.textApart_stack _ (by omega) (by omega)))
    ssz_hash_tree_root.slot_plain (by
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
  have sp1 : w1.regs.get .rsp = SP e := by rw [g1 .rsp (by decide), hv.rsp]
  have text1 : TextLoaded e.link w1.mem := by
    rw [mem1]; unfold slotM slotM0
    rw [hv.rsp, spv]
    simp only [ofNat_add_lit]
    rw [textLoaded_store (h.textApart_stack ((e.cpu.regs.get .rsp).toNat - 104 + 16) (by omega) (by omega)),
      textLoaded_store (h.textApart_stack ((e.cpu.regs.get .rsp).toNat - 104 + 8) (by omega) (by omega)),
      textLoaded_store (h.textApart_stack ((e.cpu.regs.get .rsp).toNat - 104 + 0) (by omega) (by omega))]
    exact text
  -- the cursor word
  have pc1 : w1.rip = pcOf r e.link 0xa3 := by rw [rip1, hv.rip, pcOf_next]
  have p2 := one_piece (N := 1840) (Al := Allowed e m a R) (C := CallOk) r C.member 0xa3 curI C.l_cur w1 pc1 l1 text1
    rfl rfl (by
      simp only [curI, stI, accessOf_stImm]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left
      simp only at hj ⊢
      rw [sp1, spv, ofNat_add_lit]
      exact h.stack_sp 32 j (by omega))
    (by rw [sp1]; exact dsp)
  have st2 : X86.step curI w1 = {w1 with mem := w1.mem.writeSize .q (w1.regs.get .rsp + 0x20) 0, rip := w1.rip + BitVec.ofNat 64 9} :=
    stImm_step w1 l1 .rsp 0x20 0 9
  rw [st2] at p2
  generalize hw2 : ({w1 with mem := w1.mem.writeSize .q (w1.regs.get .rsp + 0x20) 0, rip := w1.rip + BitVec.ofNat 64 9} : Cpu) = w2 at p2
  have l2 : w2.ms = none := by rw [← hw2]; exact l1
  have pc2 : w2.rip = pcOf r e.link 0xac := by rw [← hw2]; show w1.rip + _ = _; rw [pc1, pcOf_next]
  have g2 : ∀ q, w2.regs.get q = w1.regs.get q := by intro q; rw [← hw2]
  have mem2 : w2.mem = w1.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 104 + 32)) 0 := by
    rw [← hw2]; show w1.mem.writeSize .q (w1.regs.get .rsp + 0x20) 0 = _; rw [sp1, spv, ofNat_add_lit]
  have text2 : TextLoaded e.link w2.mem := by
    rw [mem2, textLoaded_store (h.textApart_stack _ (by omega) (by omega))]; exact text1
  -- the arguments
  obtain ⟨tr3, p3⟩ := block_piece (N := 1840) (Al := Allowed e m a R) (C := CallOk) r C.member 0xac argB C.l_arg w2
    pc2 (arg_straight w2 l2 e.link text2) arg_plain
    (by rw [arg_access]; exact safeAcc_nil _ _)
    (fun x hx => by rw [arg_rsp w2 l2 x hx, g2 .rsp, sp1]; exact dsp)
  obtain ⟨l3, rip3, mem3, fl3, rdi, rsi, rdx, rcx, g3⟩ := arg_facts w2 l2
  have gg (q : GPR) (n2 : q ≠ .rdi) (n3 : q ≠ .rsi) (n4 : q ≠ .rdx) (n5 : q ≠ .rcx) (n6 : q ≠ .rax) :
      (runBlock argB w2).regs.get q = v.regs.get q := by rw [g3 q n2 n3 n4 n5, g2 q, g1 q n6]
  have df2 : w2.flags.df = w1.flags.df := by rw [← hw2]
  -- memory facts
  have M_eq : (runBlock argB w2).mem = ((((ctxMem e m a (M1 e)).writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 104 + 0))
      (nv a.value)).writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 104 + 8)) (nv a.value)).writeSize .q
      (nv ((e.cpu.regs.get .rsp).toNat - 104 + 16)) (nv (topForm m a))).writeSize .q
      (nv ((e.cpu.regs.get .rsp).toNat - 104 + 32)) 0 := by
    rw [mem3, mem2, mem1, ← h.form_eq hv hb]
    unfold slotM slotM0
    rw [hv.rsp, hv.r14, hv.mem, spv]
    simp only [ofNat_add_lit]
  have stk_out (p : Val) (hp : ¬stack e p) : p.toNat < (e.cpu.regs.get .rsp).toNat + 8 - 1840 ∨
      (e.cpu.regs.get .rsp).toNat + 8 ≤ p.toNat := by
    rw [h.stack_iff] at hp; omega
  have cN : curN e = (e.cpu.regs.get .rsp).toNat - 104 + 32 := by unfold curN; omega
  refine ⟨tr1 ++ [(w1.rip, curI)] ++ tr3, _, (p1.append p2).append p3, ⟨l3, by rw [fl3, df2, df1, hv.df],
    by rw [rip3, pc2, pcOf_next],
    by rw [gg .rsp (by decide) (by decide) (by decide) (by decide) (by decide), hv.rsp],
    by rw [gg .rbx (by decide) (by decide) (by decide) (by decide) (by decide), hv.rbx],
    by rw [gg .r12 (by decide) (by decide) (by decide) (by decide) (by decide), hv.r12],
    by rw [gg .r15 (by decide) (by decide) (by decide) (by decide) (by decide), hv.r15],
    by rw [gg .rbp (by decide) (by decide) (by decide) (by decide) (by decide), hv.rbp],
    by rw [rdi, g2, g1 .rbx (by decide), hv.rbx], by rw [rsi, g2, g1 .r12 (by decide), hv.r12],
    by rw [rdx, g2, sp1], by rw [rcx, g2, sp1, spv, ofNat_add_lit, cN], h.ctx_w hb, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro p ns nc
    have o := stk_out p ns
    rw [M_eq, store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega),
      store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega),
      ctx_keep _ (by omega) p nc, h.keep0_M1 p ns, h.adm.memory]
  · intro p lo hi
    have st := h.stack_frame p (by omega) hi
    have nc : ¬CtxBytes a p := fun c => (h.stack_out p st).1 (by rcases c with c | c <;> (unfold Within at c; omega))
    rw [M_eq, store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega),
      store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega),
      ctx_keep _ (by omega) p nc]
  · apply (ctx_words (e := e) (m := m) (a := a) (M1 e) (by omega)).transfer (by omega)
    intro p hp
    have ns : ¬stack e p := fun st => (h.stack_out p st).1 (by rcases hp with c | c <;> (unfold Within at c; omega))
    have o := stk_out p ns
    rw [M_eq, store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega),
      store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega)]
  · rw [M_eq]
    refine ⟨?_, ?_, ?_⟩ <;> rw [spv] <;> (try simp only [ofNat_add_lit]) <;> simp only [Nat.add_zero] <;>
      simp (disch := omega) only [rd_over, load_store]
  · rw [M_eq, cN, load_store]; rfl

end Setup

end Ssz.X86_64.SerTop
