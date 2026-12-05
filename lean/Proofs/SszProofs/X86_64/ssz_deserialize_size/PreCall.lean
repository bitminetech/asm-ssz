import SszProofs.X86_64.ssz_deserialize_size.PreBlocks

/-! From the size branch to the `call` of DE_TOP: the state `AtCall` (offset `j` of the
call) after the form word, `next` (fixed size) and the four argument moves. -/
namespace Ssz.X86_64.DeSer
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 Ssz.Contract.DeserializeSize MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI)
open Ssz.X86_64.ssz_hash_tree_root (rd_over u64_of_read read_same)

/-- The blocks before the two calls of a DE_TOP at offset shift `o`. -/
structure PreSite (r : Routine) (o : Nat) where
  member : r ∈ routines
  l_fixB : listed r (0xe9 + o) fixB = true
  l_varB : listed r (0x123 + o) varB = true

def preSite : PreSite dsz 0 where
  member := by simp [routines]
  l_fixB := l_fixB_s
  l_varB := l_varB_s

/-- The state at a call of DE_TOP's callee at offset `j`: the arguments are set, the form
word and (fixed size) `next` are stored. -/
structure AtCall (r : Routine) (e : Env) (m : Bytes) (a : Args) (wr : Nat) (X : Address → Prop) (v j form : Nat)
    (w : Cpu) : Prop where
  live : w.ms = none
  df : w.flags.df = false
  rip : w.rip = pcOf r e.link j
  rsp : w.regs.get .rsp = SP e
  rbx : w.regs.get .rbx = nv (a.scratch + 96)
  r12 : w.regs.get .r12 = nv (rootAddr m a)
  r13 : w.regs.get .r13 = nv a.serialized
  r14 : w.regs.get .r14 = nv a.size
  r15 : w.regs.get .r15 = nv v
  rbp : w.regs.get .rbp = nv a.scratch
  rdi : w.regs.get .rdi = nv (a.scratch + 96)
  rsi : w.regs.get .rsi = nv (rootAddr m a)
  rdx : w.regs.get .rdx = SP e
  rcx : w.regs.get .rcx = nv ((e.cpu.regs.get .rsp).toNat - 88)
  mm : Mm e m a wr X w.mem
  words : TWords e m a v w.mem
  formW : w.mem.readSize .q (SP e + 0x10) = nv form
  nextW : (rootNode m a.type).sszSize ≠ 0 → w.mem.readSize .q (SP e + 0x28) = nv (v + (rootNode m a.type).memSize)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h
variable {r : Routine} {o wr v : Nat} {X : Address → Prop}

/-- A word stored in the frame at `SP + k` (`k` 0x10 or 0x28, the form and `next` slots) keeps the walk's facts. -/
theorem stack_store (hb : Big m a) {M : Mem} (hm : Mm e m a wr X M) (hw : TWords e m a v M) (k : Nat)
    (hk : k = 0x10 ∨ k = 0x28) (x : Val) :
    Mm e m a wr X (M.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 120 + k)) x) ∧
      TWords e m a v (M.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 120 + k)) x) := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have rm := h.room
  have so := h.scr_off (a.scratch + 120) (by omega) (by omega)
  have spv : SP e = nv ((e.cpu.regs.get .rsp).toNat - 120) := rfl
  have w1 := hw.p; have w2 := hw.b; have w3 := hw.scope; have w4 := hw.pos; have w5 := hw.fin
  rw [spv] at w1 w2 w3 w4
  simp only [ofNat_add_lit] at w2 w3 w4
  refine ⟨⟨hm.xw, hm.hX, fun p ns nx => ?_, fun p lo hi => ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · have o := (h.stack_iff p).not.mp ns
    rw [store_nat_outside _ _ (by omega) _ _ (by omega)]
    exact hm.keep p ns nx
  · rw [store_nat_outside _ _ (by omega) _ _ (by omega)]
    exact hm.saved p lo hi
  · apply hm.ctx.transfer (by omega)
    intro p cb
    have ns : ¬stack e p := fun st => h.writable_not_stack (h.ctx_w hb p cb) st
    have o := (h.stack_iff p).not.mp ns
    rw [store_nat_outside _ _ (by omega) _ _ (by omega)]
  · simp only [spv]
    simp (disch := omega) only [rd_over]
    exact w1
  · simp only [spv, ofNat_add_lit]
    simp (disch := omega) only [rd_over]
    exact w2
  · simp only [spv, ofNat_add_lit]
    simp (disch := omega) only [rd_over]
    exact w3
  · simp only [spv, ofNat_add_lit]
    simp (disch := omega) only [rd_over]
    exact w4
  · simp (disch := omega) only [rd_over]
    exact w5

theorem fixM_facts {w : Cpu} {j : Nat} (hb : Big m a) (hu : TOut r e m a wr X v j w) :
    Mm e m a wr X (fixM w) ∧ TWords e m a v (fixM w) ∧ (fixM w).readSize .q (SP e + 0x10) = nv 0 ∧
      (fixM w).readSize .q (SP e + 0x28) = nv (v + (rootNode m a.type).memSize) := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  have rm := h.room
  have spv : SP e = nv ((e.cpu.regs.get .rsp).toNat - 120) := rfl
  have do1 := h.desc_off (rootAddr m a + 32) (by omega) (by omega)
  have mem1 : (fixM1 w).readSize .q (w.regs.get .r12 + 0x20) = nv (rootNode m a.type).memSize := by
    unfold fixM1
    rw [hu.r12, hu.rsp, spv, ofNat_add_lit, ofNat_add_lit]
    simp (disch := omega) only [rd_over]
    rw [h.root_word hu.mm 32 (by omega), h.rootNode_eq]; rfl
  have eq : fixM w = (w.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 120 + 0x10)) (nv 0)).writeSize .q
      (nv ((e.cpu.regs.get .rsp).toNat - 120 + 0x28)) (nv (v + (rootNode m a.type).memSize)) := by
    unfold fixM
    rw [mem1, hu.rsp, hu.r15, spv, nv_nv, Nat.add_comm]
    unfold fixM1
    rw [hu.rsp, spv]
    simp only [ofNat_add_lit]
    rfl
  obtain ⟨m1, t1⟩ := h.stack_store hb hu.mm hu.words 0x10 (Or.inl rfl) (nv 0)
  obtain ⟨m2, t2⟩ := h.stack_store hb m1 t1 0x28 (Or.inr rfl) (nv (v + (rootNode m a.type).memSize))
  rw [eq]
  refine ⟨m2, t2, ?_, ?_⟩
  · rw [spv]; simp only [ofNat_add_lit]
    simp (disch := omega) only [rd_over, load_store]
  · rw [spv]; simp only [ofNat_add_lit]
    simp (disch := omega) only [rd_over, load_store]

end Setup

end Ssz.X86_64.DeSer
