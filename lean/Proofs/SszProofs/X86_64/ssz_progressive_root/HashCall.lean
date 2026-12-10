import SszProofs.X86_64.ssz_progressive_root.SubCall4
import SszProofs.X86_64.ssz_hash_pair.Equal

/-! The `call` of `ssz_hash_pair` at 0x9e of the second loop (`out := hash(t, out)`): the argument block
(0x90), the call through `MerkleRec.call_piece` with `ssz_hash_pair.equal`, and the state after it
(`LS` at 0xa3 with the accumulator `hashPair tr acc`). -/
namespace Ssz.X86_64.ssz_progressive_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ProgressiveRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.ProgressiveCall
open Ssz.X86_64.ssz_level_root (u64_of_read calleeName_st calleeName_hp ld stR stI movR leaI cmpMI zeroD retI)
open Crypto.ARM64.Imported (DataAccess)

/-- The state at the `call` of `ssz_hash_pair` (0x9e): the subtree root `tr` is in the frame. -/
structure AtH (e : Env) (m : Bytes) (a : Args) (v : Cpu) (lo d : Nat) (acc tr : ByteArray) : Prop where
  ls : LS e m a v 0x9e lo d acc
  t : rootAt v.mem.read (tF e) = tr
  rdi : v.regs.get .rdi = nv a.ctx
  rsi : v.regs.get .rsi = nv (tF e)
  rdx : v.regs.get .rdx = nv a.out
  rcx : v.regs.get .rcx = nv a.out

/-- The callee's contract memory at the `call` of `ssz_hash_pair`. -/
abbrev mcH (v : Cpu) : Bytes := fun p => (X86.step callHash v).mem.read p

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem hash_args {g : Cpu} {lo d : Nat} {acc : ByteArray} (c : AfterS e m a g lo d acc) :
    ∃ tr v, AP e m a N g v tr 4 [] ∧ AtH e m a v lo d acc (subtreeWith (leafF m a) (cnt m a) lo d) ∧ v.mem = g.mem := by
  have t0 := h.text_core c.ls.core
  have lv := c.ls.core.live
  obtain ⟨tr, p⟩ := block_ap (e := e) (m := m) (a := a) (N := N) 0x90 hashArgB l_hashArg g c.ls.rip
    (hashArg_straight g lv e.link t0) hashArg_plain (by rw [hashArg_access g lv]; exact safeAcc_nil _ _)
    (fun x hx => by rw [hashArg_rsp g lv x hx, c.ls.core.rsp]; exact h.dsp)
  have p := p.congr (hashArg_access g lv)
  obtain ⟨l1, rip1, mem1, fl1, rdi1, rsi1, rdx1, rcx1, oth⟩ := hashArg_facts g lv
  have mm : (runBlock hashArgB g).mem = g.mem := mem1
  refine ⟨tr, runBlock hashArgB g, p, ⟨⟨c.ls.core.congr' l1 (by rw [fl1]; exact c.ls.core.df)
    (fun q hq => oth q (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide) (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide))
    mm, by rw [rip1, c.ls.rip, pcOf_next], by rw [mm]; exact c.ls.lo, by rw [mm]; exact c.ls.d,
    by rw [mm]; exact c.ls.out⟩, by rw [mm]; exact c.t, by rw [rdi1]; exact c.ls.core.rbx, ?_,
    by rw [rdx1]; exact c.ls.core.r14, by rw [rcx1]; exact c.ls.core.r14⟩, mm⟩
  · rw [rsi1, c.ls.core.rsp, sp_add (e := e)]; rfl

theorem callH_step {v : Cpu} {lo d : Nat} {acc tr : ByteArray} (c : AtH e m a v lo d acc tr) :
    X86.step callHash v = {v with regs := v.regs.set .rsp (nv ((e.cpu.regs.get .rsp).toNat - 128)), mem := v.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 128)) (pcAt e.link (0x9e + 5)), rip := e.link.base + BitVec.ofNat 64 hash_pair.offset} :=
  h.call_eq 0x9e _ _ (target_of e.link 0x9e _ _ t_callH) (h.adm.valid.canonicalText _ (by decide +kernel)) v
    c.ls.core.live c.ls.rip c.ls.core.rsp

theorem callH_rsp {v : Cpu} {lo d : Nat} {acc tr : ByteArray} (c : AtH e m a v lo d acc tr) :
    (X86.step callHash v).regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 128) := by
  rw [h.callH_step c]; simp

theorem mcH_eq {v : Cpu} {lo d : Nat} {acc tr : ByteArray} (c : AtH e m a v lo d acc tr) (p : Val)
    (hp : p.toNat < (e.cpu.regs.get .rsp).toNat - 128 ∨ (e.cpu.regs.get .rsp).toNat - 120 ≤ p.toNat) :
    mcH v p = v.mem.read p := by
  have r := h.room; have := h.big
  show (X86.step callHash v).mem.read p = _
  rw [h.callH_step c]
  exact store_nat_outside _ _ (by omega) _ _ (by omega)

theorem mcH_off {v : Cpu} {lo d : Nat} {acc tr : ByteArray} (c : AtH e m a v lo d acc tr) (p : Val) (ns : ¬stack e p) :
    mcH v p = v.mem.read p := by
  have r := h.room; have := h.big
  have hp := (h.stack_iff p).not.mp ns
  exact h.mcH_eq c p (by omega)

theorem hash_setup {v : Cpu} {lo d : Nat} {acc tr : ByteArray} (c : AtH e m a v lo d acc tr) :
    HashSetup m (mcH v) a (tF e) := by
  have r := h.room; have := h.big
  have al := h.aligned
  obtain ⟨_, _, _, _, _, _, _, _, _, _, h11, h12, h13, _, _, h16, h17, h18, _, _, _, h22, _, _, _, _, _, _⟩ := id h.entry
  have shF := h.shaFits
  have cxF := h.ctxFits
  have wf := h.workFits
  have of := h.outFits
  have lf := h.levelFits
  obtain ⟨_, h16c, h16s, _⟩ := h16
  obtain ⟨_, h17c, h17s, _⟩ := h17
  obtain ⟨_, h18c, h18s, _⟩ := h18
  have nw : ∀ p : Val, (Within a.ctx 64 p ∨ Within (ctxSha m a.ctx) 24 p) → ¬writable m a p := by
    intro p hp w
    unfold Apart at h11 h13 h22 h16c h16s h17c h17s h18c h18s
    unfold levelSize at h13 h18c h18s
    rcases w with w | w | w | w
    · unfold Within at w; rcases hp with q | q <;> unfold Within at q <;> omega
    · unfold Within at w; rcases hp with q | q <;> unfold Within at q <;> omega
    · unfold walkBytes Within at w; rcases hp with q | q <;> unfold Within at q <;> omega
    · unfold shaInput Within at w; rcases hp with q | q <;> unfold Within at q <;> omega
  have same (p : Val) (rd : readable m a p) (hp : Within a.ctx 64 p ∨ Within (ctxSha m a.ctx) 24 p) :
      mcH v p = m p := by
    have ns := h.readable_not_stack rd
    rw [h.mcH_off c p ns, c.ls.core.keep p ns (nw p hp)]
  refine ⟨?_, ?_, ⟨by unfold tF; omega, by unfold Fits tF; omega⟩, ?_⟩
  · intro i hi
    have w : Within a.ctx 64 (addr (a.ctx + i)) := by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
    exact same _ (Or.inl (Or.inr (Or.inl w))) (Or.inl w)
  · intro i hi
    have w : Within (ctxSha m a.ctx) 24 (addr (ctxSha m a.ctx + i)) := by
      unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
    have w88 : Within (ctxSha m a.ctx) 88 (addr (ctxSha m a.ctx + i)) := by
      unfold Within at w ⊢; omega
    exact same _ (Or.inl (Or.inr (Or.inr (Or.inl w88)))) (Or.inr w)
  · exact h.apart_fr 0x20 32 (by omega) (by omega) (by omega) shF h.ns_sha

end Setup

end Ssz.X86_64.ssz_progressive_root
