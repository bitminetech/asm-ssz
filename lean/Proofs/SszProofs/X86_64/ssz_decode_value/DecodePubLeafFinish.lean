import SszProofs.X86_64.ssz_decode_value.DecodePubLeaf
import SszProofs.X86_64.ssz_decode_value.PathA7

/-! An accepted fixed-size leaf updates the cursor then skips the value copy in measurement
mode. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Crypto.ARM64.Imported (DataAccess)
open Ssz.X86_64.ssz_level_root (nv)

/-- The paired continuation once a fixed leaf has passed its type and size checks. -/
def LeafFinishPair (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) : Prop :=
  ∀ {u₁ u₂ : Cpu}, Core e₁ m₁ a u₁ → Core e₂ m₂ a u₂ →
    u₁.rip = pcOf dv e₁.link 223 → u₂.rip = pcOf dv e₂.link 223 →
    CurAt e₁ m₁ a u₁ (st0 m₁ a) → CurAt e₂ m₂ a u₂ (st0 m₂ a) →
    LRegs m₁ a u₁ → LRegs m₂ a u₂ → PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

private def leafFinishCode : List Instr := [i223, i227, i232, i245]

private def leafFinishAccess (a : Args) : List DataAccess :=
  [⟨true, nv a.cursor + 0, 8⟩, ⟨false, nv a.ctx + 16, 8⟩]

set_option maxRecDepth 4000 in
private theorem leaf_finish_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu}
    (C : Core e m a u) (pc : u.rip = pcOf dv e.link 223) (cur : CurAt e m a u (st0 m a))
    (n : pos m a + (nd m a).sszSize < 2 ^ 64) (rdi : u.regs.get .rdi = nv (pos m a + (nd m a).sszSize))
    (mode : ctxWrite m a.ctx = 0) :
    ∃ t v, DPiece e m a u v t 4 ∧ Core e m a v ∧ v.rip = pcOf dv e.link 1994 ∧
      CurAt e m a v {st0 m a with pos := pos m a + (nd m a).sszSize} ∧
      t.map Prod.snd = leafFinishCode ∧ accessList (observe u (t.map Prod.snd)) = leafFinishAccess a := by
  obtain ⟨t₁, s₁, p₁, c₁, pc₁, _, m₁⟩ := h.pa_store_cur (d := 0) C (Or.inl rfl) i223_l pc
  have i₁ : t₁.map Prod.snd = [i223] := by
    obtain rfl := DeSer.piece_trace_eq p₁ (one_run dv member e.link 223 i223 i223_l u pc C.fr.live C.fr.text) rfl
    rfl
  have cu₁ := h.pa_cur_pos cur n (v := s₁) (by rw [m₁, rdi])
  let s₂ := X86.step i227 s₁
  have step₂ : s₂ = _ := ssz_get_generalized_index.cmpMI_step s₁ c₁.fr.live .rbx 0x10 0 5
  have p₂ := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 227 i227 i227_l s₁ pc₁
    c₁.fr.live c₁.fr.text rfl rfl (by
      rw [show accessOf i227 s₁ = _ from accessOf_cmpMI .rbx 0x10 0 5 s₁]
      intro acc ha j hj
      simp only [List.mem_singleton] at ha
      subst acc
      right; right
      rw [c₁.rbx]
      change Allowed m a false (BitVec.ofNat 64 a.ctx + BitVec.ofNat 64 16 + BitVec.ofNat 64 j)
      rw [← BitVec.ofNat_add]
      exact h.pa_ctx_allowed 16 (by decide) j hj)
    (by rw [c₁.fr.rsp]; exact h.dsp)
  have live₂ : s₂.ms = none := by rw [step₂]; exact c₁.fr.live
  have pc₂ : s₂.rip = pcOf dv e.link 232 := by
    rw [step₂]
    show s₁.rip + BitVec.ofNat 64 5 = _
    rw [pc₁, pcOf_next]
  have text₂ : TextLoaded e.link s₂.mem := by rw [step₂]; exact c₁.fr.text
  have rsp₂ : s₂.regs.get .rsp = SP e := by rw [step₂]; exact c₁.fr.rsp
  have flag : Cc.e.eval s₂.flags = true := by
    rw [step₂]
    show Cc.e.eval (Flags.sub .q (s₁.mem.readSize .q (s₁.regs.get .rbx + 0x10)) 0 s₁.flags) = _
    rw [c₁.rbx, h.ctx_write_word cu₁, mode, ssz_get_generalized_index.e_sub]
    rfl
  have p₃ := jcc_taken_piece (m := m) (a := a) 232 .e 0xb#64 2 i232_l 245 (by decide)
    (by rw [offset_eq]; rfl) s₂ pc₂ live₂ text₂ flag (by rw [rsp₂]; exact h.dsp) h.adm.valid
  let s₃ : Cpu := {s₂ with rip := pcOf dv e.link 245}
  have p₄ := jmp_piece (m := m) (a := a) 245 0x6d0#64 5 i245_l 1994 (by decide)
    (by rw [offset_eq]; rfl) s₃ rfl live₂ text₂ (by show (e.cpu.regs.get .rsp + 8 - s₂.regs.get .rsp).toNat ≤ e.bound; rw [rsp₂]; exact h.dsp)
    h.adm.valid
  let v : Cpu := {s₃ with rip := pcOf dv e.link 1994}
  have mem : v.mem = s₁.mem := by change s₂.mem = _; rw [step₂]
  have regs : v.regs = s₁.regs := by change s₂.regs = _; rw [step₂]
  have p := ((p₁.append p₂).append p₃).append p₄
  have df : v.flags.df = false := by rw [p.run.df]; exact C.fr.df
  have fv : Core e m a v := Core.same c₁ mem live₂ df (by rw [regs]) (by rw [regs]) (by rw [regs]) (by rw [regs])
  refine ⟨_, v, p, fv, rfl, CurAt.same cu₁ mem, ?_, ?_⟩
  · simp [leafFinishCode, i₁]
  · have a₁ : accessList (observe u (t₁.map Prod.snd)) = [⟨true, nv a.cursor + 0, 8⟩] := by
      rw [i₁]
      simp [observe, accessList, accessOf_store, C.fr.r13]
    have A : accessList (observe s₁ [i227, i232, i245]) = [⟨false, nv a.ctx + 16, 8⟩] := by
      simp [observe, accessList, accessOf_cmpMI, accessOf_jcc, accessOf_jmp, c₁.rbx]
    simp only [List.map_append, List.map_cons, List.map_nil, List.append_assoc]
    change accessList (observe u (t₁.map Prod.snd ++ [i227, i232, i245])) = _
    rw [observe_append, Run.final p₁.run, accessList_append, a₁, A]
    rfl

theorem leaf_finish_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (C₁ : Core e₁ m₁ a u₁) (C₂ : Core e₂ m₂ a u₂)
    (pc₁ : u₁.rip = pcOf dv e₁.link 223) (pc₂ : u₂.rip = pcOf dv e₂.link 223)
    (cur₁ : CurAt e₁ m₁ a u₁ (st0 m₁ a)) (cur₂ : CurAt e₂ m₂ a u₂ (st0 m₂ a))
    (fit : pos m₁ a + (nd m₁ a).sszSize < 2 ^ 64)
    (d₁ : u₁.regs.get .rdi = nv (pos m₁ a + (nd m₁ a).sszSize))
    (d₂ : u₂.regs.get .rdi = nv (pos m₂ a + (nd m₂ a).sszSize))
    (mode₁ : ctxWrite m₁ a.ctx = 0) (mode₂ : ctxWrite m₂ a.ctx = 0) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  have q : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have fit₂ : pos m₂ a + (nd m₂ a).sszSize < 2 ^ 64 := by rwa [A.cursorPos, q]
  obtain ⟨t₁, v₁, p₁, c₁, x₁, cu₁, i₁, a₁⟩ := leaf_finish_run h₁ C₁ pc₁ cur₁ fit d₁ mode₁
  obtain ⟨t₂, v₂, p₂, c₂, x₂, cu₂, i₂, a₂⟩ := leaf_finish_run h₂ C₂ pc₂ cur₂ fit₂ d₂ mode₂
  refine ⟨_, _, _, _, _, p₁, p₂, BodyEnd.success c₁ c₂ x₁ x₂ cu₁ cu₂,
    ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E i₁ i₂ ?_ ?_⟩
  · intro i hi
    simp only [leafFinishCode, List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl <;> rfl
  · rw [i₁] at a₁
    rw [i₂] at a₂
    rw [a₁, a₂]

end Ssz.X86_64.ssz_decode_value.DecodePub
