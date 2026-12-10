import SszProofs.X86_64.ssz_progressive_root.Call

/-! The end of the first loop as `Core`, and the states of the second loop. `LS` is a state of the
second loop at offset `pc` with the range `(lo, d)` in the frame slots 0 and 8 and the accumulator
`acc` in `out`. -/
namespace Ssz.X86_64.ssz_progressive_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ProgressiveRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite
open Crypto.ARM64.Imported (DataAccess)

/-- A state of the second loop. -/
structure LS (e : Env) (m : Bytes) (a : Args) (u : Cpu) (pc lo d : Nat) (acc : ByteArray) : Prop where
  core : Core e m a u
  rip : u.rip = pcAt e.link pc
  lo : u.mem.readSize .q (fs e 0) = nv lo
  d : u.mem.readSize .q (fs e 8) = nv d
  out : rootAt u.mem.read a.out = acc

theorem Core.congr' {e : Env} {m : Bytes} {a : Args} {u v : Cpu} (c : Core e m a u) (live : v.ms = none)
    (df : v.flags.df = false)
    (regs : ∀ g, g = .rsp ∨ g = .rbx ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 → v.regs.get g = u.regs.get g)
    (mem : v.mem = u.mem) : Core e m a v :=
  ⟨live, df, by rw [regs _ (by simp)]; exact c.rsp, by rw [regs _ (by simp)]; exact c.rbx,
    by rw [regs _ (by simp)]; exact c.r12, by rw [regs _ (by simp)]; exact c.r13,
    by rw [regs _ (by simp)]; exact c.r14, by rw [mem]; exact c.sD, by rw [mem]; exact c.keep,
    by rw [mem]; exact c.walk, by rw [mem]; exact c.wsz, by rw [mem]; exact c.saved⟩

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem core_of_base {u : Cpu} (b : Base e m a u) : Core e m a u := by
  have lf := h.levelFits
  have wf := h.workFits
  have ol : Apart a.out 32 a.level levelSize := h.entry.2.2.2.2.2.2.2.2.2.2.2.2.1
  have ow : Apart a.work (workSize m a.work) a.out 32 := h.entry.2.2.2.2.2.2.2.2.2.2.1
  have hl : levelAt u.mem.read a.level = levelAt m a.level := by
    apply levelAt_same
    intro i hi
    have w : Within a.level levelSize (addr (a.level + i)) := by
      unfold Within levelSize at *; rw [toNat_ofNat_lt (by omega)]; omega
    refine b.mem.off _ (h.readable_not_stack (Or.inr (Or.inl w))) (fun q => ?_)
    unfold Within at q; rw [toNat_ofNat_lt (by omega)] at q
    unfold Apart levelSize at ol; omega
  refine ⟨b.live, b.df, b.rsp, b.rbx, b.r12, b.r13, b.r14, b.mem.sD,
    fun p ns nw => b.mem.off p ns (fun w => nw (Or.inl w)), ?_, ?_, b.mem.saved⟩
  · rw [hl]; exact h.entry.2.1.2
  · show u64At u.mem.read a.work = workSize m a.work
    apply u64At_same
    intro i hi
    have wb := h.work_big
    have w : Within a.work (workSize m a.work) (addr (a.work + i)) := by
      unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
    refine b.mem.off _ (h.writable_not_stack (Or.inr (Or.inl w))) (fun q => ?_)
    unfold Within at q w; rw [toNat_ofNat_lt (by omega)] at q
    unfold Apart at ow; omega

theorem text_core {u : Cpu} (c : Core e m a u) : TextLoaded e.link u.mem :=
  h.adm.loaded.text.frame (fun p hp => by
    have cd : code e.link p := Or.inl hp
    have ns : ¬stack e p := fun st => (h.adm.stackApart p st).1 cd
    rw [c.keep p ns (fun w => h.adm.dataApart p w cd), h.adm.memory])

theorem result_of_core {u : Cpu} (c : Core e m a u)
    (out : rootAt u.mem.read a.out = spineWith (leafF m a) (cnt m a) (lo0 m a) (d0 m a)) :
    result m a Status.OK u.mem.read := ⟨rfl, out, c.walk, c.wsz⟩

end Setup

end Ssz.X86_64.ssz_progressive_root
