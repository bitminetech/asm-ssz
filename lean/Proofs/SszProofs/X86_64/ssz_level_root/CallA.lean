import SszProofs.X86_64.ssz_level_root.CallH
import SszProofs.Reference.CallSiteProgressiveCalls
import SszProofs.Reference.MerklePacked

/-! The call of `ssz_active_fields_word` at offset 0x9c (mixin 2). `AtA` is the state at the `call`
after the argument block at 0x8f (`rdi` the `Ctx`, `rsi` the node `level.a`, `rdx` the word buffer
`x = R - 88`). `AfterA` is the state after the return (offset 0xa1) with the word of `mixWordOf` in
`x`: the same data `hash_piece` takes. -/
namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelRoot Ssz.Contract.L0 MerkleRec
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.LevelRootCall Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- The state at the `call` of `ssz_active_fields_word`; `f` is the state at the join (offset 0x8f). -/
structure AtA (e : Env) (m : Bytes) (a : Args) (f : Cpu) (v : Cpu) : Prop where
  after : AfterD e m a f 0x8f
  live : v.ms = none
  df : v.flags.df = false
  rip : v.rip = pcAt e.link 0x9c
  rsp : v.regs.get .rsp = SP e
  rbx : v.regs.get .rbx = nv a.ctx
  r12 : v.regs.get .r12 = nv a.level
  r13 : v.regs.get .r13 = nv a.work
  r14 : v.regs.get .r14 = nv a.out
  rdi : v.regs.get .rdi = nv a.ctx
  rsi : v.regs.get .rsi = nv (L m a).a
  rdx : v.regs.get .rdx = nv (xH e)
  mem : v.mem = f.mem

/-- The state after `ssz_active_fields_word` returns (offset 0xa1): the data `hash_piece` takes. -/
structure AfterA (e : Env) (m : Bytes) (a : Args) (f : Cpu) (g : Cpu) : Prop where
  after : AfterD e m a f 0x8f
  live : g.ms = none
  text : TextLoaded e.link g.mem
  df : g.flags.df = false
  rip : g.rip = pcAt e.link 0xa1
  rsp : g.regs.get .rsp = SP e
  rbx : g.regs.get .rbx = nv a.ctx
  r12 : g.regs.get .r12 = nv a.level
  r13 : g.regs.get .r13 = nv a.work
  r14 : g.regs.get .r14 = nv a.out
  fr : ∀ p : Val, (p.toNat < (e.cpu.regs.get .rsp).toNat - 112 ∨
      ((e.cpu.regs.get .rsp).toNat - 104 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 88) ∨
      (e.cpu.regs.get .rsp).toNat - 56 ≤ p.toNat) → g.mem.read p = f.mem.read p
  xroot : rootAt g.mem.read (xH e) = mixWordOf (D m a) (L m a)

/-- Equal 8-byte words have equal bytes. -/
theorem byte_of_u64eq {M M' : Bytes} {A : Nat} (h : u64At M A = u64At M' A) (i : Nat) (hi : i < 8) :
    M (addr (A + i)) = M' (addr (A + i)) := by
  have e1 := Ssz.Proofs.Reference.MerklePacked.readLE_byte M 8 A i hi
  have e2 := Ssz.Proofs.Reference.MerklePacked.readLE_byte M' 8 A i hi
  unfold u64At at h
  rw [h, e2] at e1
  exact BitVec.eq_of_toNat_eq e1.symm

theorem calleeName_af (link : Link) (valid : link.Valid) :
    calleeName link (link.base + BitVec.ofNat 64 active_fields_word.offset) = "ssz_active_fields_word" := by
  unfold calleeName
  have ne : link.base + BitVec.ofNat 64 active_fields_word.offset ≠ link.sha := by
    intro c
    have t := valid.text
    have ap := valid.apart
    have := congrArg BitVec.toNat c
    rw [BitVec.toNat_add, show (BitVec.ofNat 64 active_fields_word.offset).toNat = 0x870 from rfl] at this
    have ts : textSize = 0x2e40 := rfl
    have is : Crypto.X86_64.image.size = 1200 := ssz_hash_pair.Witness.image_size
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega
  rw [if_neg ne]
  have hf : (fun r : Routine => link.base + BitVec.ofNat 64 r.offset == link.base + BitVec.ofNat 64 active_fields_word.offset) =
      (fun r : Routine => BitVec.ofNat 64 r.offset == BitVec.ofNat 64 active_fields_word.offset) := by
    funext r
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨fun h => by have := congrArg (· - link.base) h; simpa using this, fun h => by rw [h]⟩
  rw [hf]
  decide +kernel

def cenvA (e : Env) (v : Cpu) : Env := ⟨e.link, X86.step callA v, e.authority, 8⟩
abbrev mcA (v : Cpu) : Bytes := fun p => (X86.step callA v).mem.read p

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

/-- The argument block at 0x8f: three steps, from the join to the `call`. -/
theorem af_piece {f : Cpu} (hf : AfterD e m a f 0x8f) :
    ∃ tr v, RPiece e m a N f v tr 3 ∧ AtA e m a f v := by
  have r := h.room; have := h.big
  have lf := h.levelFits
  have hxH : xH e = (e.cpu.regs.get .rsp).toNat - 88 := rfl
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ N := by rw [h.depth_sp]; omega
  have safe : SafeAcc e (Allowed m a) (accessList (observe f afB)) := by
    rw [af_access f hf.live]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    subst hacc
    simp only at hj
    right; right
    simp only [Allowed, Bool.false_eq_true, if_false]
    left
    rw [hf.r12, show (0x10 : Val) = nv 16 from rfl, nv_add, nv_add, toNat_ofNat_lt (by omega),
      toNat_ofNat_lt (by omega)]
    have w := h.within_level (16 + j) (by omega)
    rw [← Nat.add_assoc] at w; exact w
  obtain ⟨tr, p1⟩ := block_piece (N := N) (Al := Allowed m a) (C := CallOk) lr member 0x8f afB l_af f hf.rip
    (af_straight f hf.live e.link hf.text) af_plain safe
    (fun x hx => by rw [af_rsp f hf.live x hx, hf.rsp]; exact dsp)
  obtain ⟨l2, rip2, regs2, mem2, fl2⟩ := af_facts f hf.live
  have G (q : GPR) (n1 : q ≠ .rdi) (n2 : q ≠ .rsi) (n3 : q ≠ .rdx) :
      (runBlock afB f).regs.get q = f.regs.get q := by
    rw [regs2]; unfold afR
    simp only [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
      Regs.get_set_ne _ _ _ _ (Ne.symm n3)]
  refine ⟨tr, runBlock afB f, p1, ⟨hf, l2, by rw [fl2]; exact hf.df, by rw [rip2, hf.rip, pcOf_next], ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [G _ (by decide) (by decide) (by decide), hf.rsp]
  · rw [G _ (by decide) (by decide) (by decide), hf.rbx]
  · rw [G _ (by decide) (by decide) (by decide), hf.r12]
  · rw [G _ (by decide) (by decide) (by decide), hf.r13]
  · rw [G _ (by decide) (by decide) (by decide), hf.r14]
  · rw [regs2]; unfold afR; simp (config := {decide := true}) [Regs.get_set_ne, hf.rbx]
  · have e1 : f.mem.readSize .q (nv a.level + nv 16) = nv (L m a).a := h.level_low_u64 hf 16 (by decide)
    rw [regs2]; unfold afR; simp (config := {decide := true}) [afA, hf.r12]
    exact e1
  · rw [regs2]; unfold afR; simp (config := {decide := true}) [Regs.get_set_ne, hf.rsp]
    rw [h.sp_add _ (by decide)]; exact congrArg nv (by show _ + 16 = _; omega)
  · rw [mem2]

theorem callA_step_eq {f v : Cpu} (c : AtA e m a f v) :
    X86.step callA v = {v with regs := v.regs.set .rsp (nv ((e.cpu.regs.get .rsp).toNat - 112)), mem := v.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 112)) (pcAt e.link 0xa1), rip := e.link.base + BitVec.ofNat 64 active_fields_word.offset} := by
  have r := h.room; have := h.big
  have tgt := callA_target e.link
  have st := call_step v c.live 0x35f 5 (by
    rw [c.rip, tgt]; exact h.adm.valid.canonicalText _ (by decide +kernel))
  have r8 : v.regs.get .rsp - 8 = nv ((e.cpu.regs.get .rsp).toNat - 112) := by
    rw [c.rsp]; unfold SP; rw [← h.rsp_sub 104 (by omega), ← h.rsp_sub 112 (by omega)]; bv_omega
  rw [callA, st, r8, c.rip, tgt, pcOf_next]

/-- Off the callee's return slot the call memory is the memory at the join. -/
theorem mcA_eq {f v : Cpu} (c : AtA e m a f v) (p : Val)
    (hp : p.toNat < (e.cpu.regs.get .rsp).toNat - 112 ∨ (e.cpu.regs.get .rsp).toNat - 104 ≤ p.toNat) :
    mcA v p = f.mem.read p := by
  have r := h.room; have := h.big
  show (X86.step callA v).mem.read p = _
  rw [h.callA_step_eq c]
  show (v.mem.writeSize .q _ _).read p = _
  rw [store_nat_outside _ _ (by omega) _ _ (by omega), c.mem]

theorem mcA_off {f v : Cpu} (c : AtA e m a f v) (p : Val) (ns : ¬stack e p) : mcA v p = f.mem.read p := by
  have r := h.room; have := h.big
  have := (h.stack_iff p).not.mp ns
  exact h.mcA_eq c p (by omega)

theorem active_setup {f v : Cpu} (c : AtA e m a f v) :
    ActiveSetup m (mcA v) a (xH e) := by
  have r := h.room; have := h.big
  have al := h.aligned
  have wf := h.workFits
  have wb := h.work_big
  have cxF := h.ctxFits
  have dF : a.desc + (descriptorAt m a.desc).size ≤ 2 ^ 64 := h.entry.1.1.2.1
  refine ⟨?_, ?_, ⟨by unfold xH; omega, by unfold Fits xH; omega⟩, ?_, ?_⟩
  · intro p ⟨rd, nw⟩
    have ns := h.readable_not_stack rd
    rw [h.mcA_off c p ns]
    exact c.after.keep p ns nw
  · intro i hi
    have w : Within a.work (workSize m a.work) (addr (a.work + i)) := by
      unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
    have ns := h.work_not_stack _ w
    rw [h.mcA_off c _ ns]
    exact byte_of_u64eq c.after.work i hi
  · apply apart_comm
    exact h.apart_frame (by decide) (by decide) cxF
      (fun p hp => h.readable_not_stack (Or.inl (Or.inr (Or.inl hp)))) (by unfold xH; omega)
      (by unfold xH; omega)
  · apply apart_comm
    have dpos : 0 < (descriptorAt m a.desc).size := by
      have hv : DescriptorValid m a.desc := h.entry.1.1
      unfold DescriptorValid at hv
      obtain ⟨_, _, d1, _, d2, _, d3, _⟩ := hv
      have : descFixed = 48 := rfl
      omega
    exact h.apart_frame dpos (by decide) dF
        (fun p hp => h.readable_not_stack (Or.inl (Or.inl hp))) (by unfold xH; omega) (by unfold xH; omega)

end Setup

end Ssz.X86_64.ssz_level_root
