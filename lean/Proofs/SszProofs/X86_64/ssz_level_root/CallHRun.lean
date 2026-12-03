import SszProofs.X86_64.ssz_level_root.CallH
import SszProofs.Reference.CallSiteLevelRoot2
import SszProofs.Reference.FrameContractLevel

/-! The `call` of `ssz_hash_pair` at offset 0x7b (the length mix-in) through
`LocalCall.call` with `ssz_hash_pair.equal`. Two hypotheses no proved statement gives:
`ctxApart` (the `Ctx` is apart from the `sha` ByteList, now a conjunct of the entry; the
setup lemma takes it as an argument) and `DfClear` of `ssz_hash_pair` (`Machine.Returned` has no direction-flag clause). -/
namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelRoot Ssz.Contract.L0 MerkleRec
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.LevelRootCall Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

def cenvH (e : Env) (v : Cpu) : Env := ⟨e.link, X86.step callH v, e.authority, 576⟩
abbrev mcH (v : Cpu) : Bytes := fun p => (X86.step callH v).mem.read p
abbrev xH (e : Env) : Nat := (e.cpu.regs.get .rsp).toNat - 88

/-- The state after `ssz_hash_pair` returns. -/
structure AfterH (e : Env) (m : Bytes) (a : Args) (f : Cpu) : Prop where
  live : f.ms = none
  text : TextLoaded e.link f.mem
  df : f.flags.df = false
  rip : f.rip = pcAt e.link 0x80
  rsp : f.regs.get .rsp = SP e
  saved : Saved e f.mem
  keep : ∀ p, ¬stack e p → ¬writable m a p → f.mem.read p = m p
  res : result m a Status.OK f.mem.read

theorem calleeName_hp (link : Link) (valid : link.Valid) :
    calleeName link (link.base + BitVec.ofNat 64 hash_pair.offset) = "ssz_hash_pair" := by
  unfold calleeName
  have ne : link.base + BitVec.ofNat 64 hash_pair.offset ≠ link.sha := by
    intro c
    have t := valid.text
    have ap := valid.apart
    have := congrArg BitVec.toNat c
    rw [BitVec.toNat_add, show (BitVec.ofNat 64 hash_pair.offset).toNat = 0x1260 from rfl] at this
    have ts : textSize = 0x2918 := rfl
    have is : Crypto.X86_64.image.size = 1200 := ssz_hash_pair.Witness.image_size
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega
  rw [if_neg ne]
  have hf : (fun r : Routine => link.base + BitVec.ofNat 64 r.offset == link.base + BitVec.ofNat 64 hash_pair.offset) =
      (fun r : Routine => BitVec.ofNat 64 r.offset == BitVec.ofNat 64 hash_pair.offset) := by
    funext r
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨fun h => by have := congrArg (· - link.base) h; simpa using this, fun h => by rw [h]⟩
  rw [hf]
  decide +kernel

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem callH_step_eq {f v : Cpu} (c : AtH e m a f v) :
    X86.step callH v = {v with regs := v.regs.set .rsp (nv ((e.cpu.regs.get .rsp).toNat - 112)), mem := v.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 112)) (pcAt e.link 0x80), rip := e.link.base + BitVec.ofNat 64 hash_pair.offset} := by
  have r := h.room; have := h.big
  have tgt := callH_target e.link
  have st := call_step v c.live 0xfffffffffffffbc0 5 (by
    rw [c.rip, tgt]; exact h.adm.valid.canonicalText _ (by decide +kernel))
  have r8 : v.regs.get .rsp - 8 = nv ((e.cpu.regs.get .rsp).toNat - 112) := by
    rw [c.rsp]; unfold SP; rw [← h.rsp_sub 104 (by omega), ← h.rsp_sub 112 (by omega)]; bv_omega
  rw [callH, st, r8, c.rip, tgt, pcOf_next]

/-- Off the frame's call slot and mix-in bytes the hash call memory is the memory `ssz_subtree_root` left. -/
theorem mcH_eq {f v : Cpu} (c : AtH e m a f v) (p : Val)
    (hp : p.toNat < (e.cpu.regs.get .rsp).toNat - 112 ∨
      ((e.cpu.regs.get .rsp).toNat - 104 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 88) ∨
      (e.cpu.regs.get .rsp).toNat - 56 ≤ p.toNat) :
    mcH v p = f.mem.read p := by
  have r := h.room; have := h.big
  show (X86.step callH v).mem.read p = _
  rw [h.callH_step_eq c]
  show (v.mem.writeSize .q _ _).read p = _
  rw [store_nat_outside _ _ (by omega) _ _ (by omega), c.mem]
  unfold mixMem
  rw [store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega),
    store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega)]

theorem mcH_off {f v : Cpu} (c : AtH e m a f v) (p : Val) (ns : ¬stack e p) : mcH v p = f.mem.read p := by
  have r := h.room; have := h.big
  have := (h.stack_iff p).not.mp ns
  exact h.mcH_eq c p (by omega)

theorem mix_setup {f v : Cpu} (c : AtH e m a f v) (ctxApart : Apart a.ctx 64 (ctxSha m a.ctx) 88) :
    MixSetup m (mcH v) a (xH e) := by
  have r := h.room; have := h.big
  have al := h.aligned
  obtain ⟨⟨_, ⟨c8, cF, _, _, hshl, _, _⟩⟩, _, _, _, _, _, _, _, _, ⟨_, wc, ws, _⟩, ⟨_, oc, os, _⟩,
    ⟨_, lc, lsh, _⟩, _, _, _⟩ := id h.entry
  have shF : ctxSha m a.ctx + 88 ≤ 2 ^ 64 := hshl.2.1
  have cxF := h.ctxFits
  have nw : ∀ p : Val, (Within a.ctx 64 p ∨ Within (ctxSha m a.ctx) 24 p) → ¬writable m a p := by
    intro p hp w
    rcases w with w | w | w | w
    · unfold Within at w; rcases hp with q | q <;> unfold Within at q <;> unfold Apart at oc os <;> omega
    · unfold Within at w; rcases hp with q | q <;> unfold Within at q <;> unfold Apart at wc ws <;> omega
    · unfold walkBytes Within at w; rcases hp with q | q <;> unfold Within at q <;> unfold Apart levelSize at lc lsh <;>
        omega
    · unfold shaInput Within at w; rcases hp with q | q <;> unfold Within at q <;> unfold Apart at ctxApart <;> omega
  have same (p : Val) (rd : readable m a p) (hp : Within a.ctx 64 p ∨ Within (ctxSha m a.ctx) 24 p) :
      mcH v p = m p := by
    have ns := h.readable_not_stack rd
    rw [h.mcH_off c p ns, c.after.keep p ns (nw p hp)]
  refine ⟨?_, ?_, ⟨by unfold xH; omega, by unfold Fits xH; omega⟩, ?_, ?_, ?_⟩
  · intro i hi
    have w : Within a.ctx 64 (addr (a.ctx + i)) := by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
    exact same _ (Or.inl (Or.inr (Or.inl w))) (Or.inl w)
  · intro i hi
    have w : Within (ctxSha m a.ctx) 24 (addr (ctxSha m a.ctx + i)) := by
      unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
    have w88 : Within (ctxSha m a.ctx) 88 (addr (ctxSha m a.ctx + i)) := by
      unfold Within at w ⊢; omega
    exact same _ (Or.inl (Or.inr (Or.inr (Or.inl w88)))) (Or.inr w)
  · apply apart_comm
    exact h.apart_frame (by decide) (by decide) shF
      (fun p hp => h.readable_not_stack (Or.inl (Or.inr (Or.inr (Or.inl hp))))) (by unfold xH; omega)
      (by unfold xH; omega)
  · have e1 : rootAt (mcH v) (xH e) = rootAt (fun p => (mixMem f.mem (xH e) (L m a).length).read p) (xH e) := by
      apply Frame.rootAt_same
      intro i hi
      show (X86.step callH v).mem.read _ = _
      rw [h.callH_step_eq c]
      show (v.mem.writeSize .q _ _).read _ = _
      rw [store_nat_outside _ _ (by omega) _ _ (by unfold xH; rw [toNat_ofNat_lt (by omega)]; omega), c.mem]
    rw [e1]
    exact mixMem_root _ _ _ (by unfold xH; omega) (ssz_child_level.u64_lt _ _)
  · have e1 : rootAt (mcH v) a.out = rootAt f.mem.read a.out := by
      apply Frame.rootAt_same
      intro i hi
      have of := h.outFits
      exact h.mcH_off c _ (h.out_not_stack _ (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega))
    rw [e1]; exact c.after.out

end Setup

end Ssz.X86_64.ssz_level_root
