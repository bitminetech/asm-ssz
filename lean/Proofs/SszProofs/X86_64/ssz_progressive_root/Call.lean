import SszProofs.X86_64.ssz_progressive_root.Search
import SszProofs.X86_64.ssz_level_root.CallHRun
import SszProofs.X86_64.ssz_level_root.CallSRun
import SszProofs.X86_64.ssz_hash_pair.Equal
import SszProofs.X86_64.MerkleRecCall
import SszProofs.Reference.CallSiteProgressiveCalls

/-! The facts every call of `ssz_progressive_root` needs: the state `Core` the second loop keeps, the
callee environment of a `call` from a state with RSP = SP, and the apartness of the frame buffers
(the range at `SP`, the subtree root at `SP + 0x20`) from everything the contract reads or writes. -/
namespace Ssz.X86_64.ssz_progressive_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ProgressiveRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.ProgressiveCall
open Crypto.ARM64.Imported (DataAccess)

/-- Equal little-endian numbers: equal bytes. -/
theorem readLE_bytes_eq' (M M' : Crypto.Baseline.Memory) : ∀ (w A : Nat), readLE M A w = readLE M' A w →
    ∀ i < w, M (addr (A + i)) = M' (addr (A + i))
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero _)
  | w + 1, A, h, i, hi => by
    simp only [readLE] at h
    have b1 : (byteAt M A).toNat < 256 := UInt8.toNat_lt _
    have b2 : (byteAt M' A).toNat < 256 := UInt8.toNat_lt _
    have hb : (byteAt M A).toNat = (byteAt M' A).toNat := by omega
    have hr : readLE M (A + 1) w = readLE M' (A + 1) w := by omega
    rcases i with _ | i
    · have := UInt8.toNat_inj.mp hb
      simp only [byteAt] at this
      simpa using this
    · have := readLE_bytes_eq' M M' w (A + 1) hr i (by omega)
      rwa [show A + 1 + i = A + (i + 1) by omega] at this

theorem sameBytes_of_u64 {m m' : Bytes} {A : Nat} (h : u64At m' A = u64At m A) : SameBytes m m' A 8 :=
  fun i hi => readLE_bytes_eq' m' m 8 A h i hi

theorem apart_symm {x n y k : Nat} (h : Apart x n y k) : Apart y k x n := by
  unfold Apart at *; exact Or.symm h

/-- The state the second loop keeps: the callee-saved registers, the first depth, the entry memory off
the stack and off the writable bytes, the level a level of its value, the work size, the saved registers. -/
structure Core (e : Env) (m : Bytes) (a : Args) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rsp : u.regs.get .rsp = SP e
  rbx : u.regs.get .rbx = nv a.ctx
  r12 : u.regs.get .r12 = nv a.level
  r13 : u.regs.get .r13 = nv a.work
  r14 : u.regs.get .r14 = nv a.out
  sD : u.mem.readSize .q (fs e 0x10) = nv (d0 m a)
  keep : ∀ p, ¬stack e p → ¬writable m a p → u.mem.read p = m p
  walk : WalkOf m (valueLevel (D m a) m a.node a.slot) (levelAt u.mem.read a.level)
  wsz : u64At u.mem.read a.work = workSize m a.work
  saved : Saved e u.mem

/-- The callee environment of a call at state `u` with instruction `ci`. -/
def cenvC (e : Env) (ci : Instr) (u : Cpu) (b : Nat) : Env := ⟨e.link, X86.step ci u, e.authority, b⟩

/-- The frame slot of the range (`SP`) and of the subtree root (`SP + 0x20`). -/
abbrev rF (e : Env) : Nat := (e.cpu.regs.get .rsp).toNat - 120
abbrev tF (e : Env) : Nat := (e.cpu.regs.get .rsp).toNat - 120 + 0x20

theorem t_callS : BitVec.ofNat 64 (pr.offset + 0x8b) + BitVec.ofNat 64 5 + 0xfffffffffffffd20 =
    BitVec.ofNat 64 subtree_root.offset := by decide

theorem t_callH : BitVec.ofNat 64 (pr.offset + 0x9e) + BitVec.ofNat 64 5 + 0xfffffffffffff7cd =
    BitVec.ofNat 64 hash_pair.offset := by decide

theorem target_of (link : Link) (j : Nat) (d : Val) (off : Nat)
    (h : BitVec.ofNat 64 (pr.offset + j) + BitVec.ofNat 64 5 + d = BitVec.ofNat 64 off) :
    pcAt link j + BitVec.ofNat 64 5 + d = link.base + BitVec.ofNat 64 off := by
  unfold pcAt pcOf; rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 _), h]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem shaFits : ctxSha m a.ctx + 88 ≤ 2 ^ 64 := h.entry.1.2.2.2.2.2.1.2.1
theorem zeroFits : ctxZero m a.ctx + 65 * 32 ≤ 2 ^ 64 := h.entry.1.2.2.2.2.2.2.1.1
theorem descFits : a.desc + (descriptorAt m a.desc).size ≤ 2 ^ 64 := h.entry.1.1.2.1
theorem descPos : 0 < (descriptorAt m a.desc).size := by
  obtain ⟨_, _, h1, _, h2, _, h3, _⟩ := h.entry.1.1
  have : Ssz.Layout.descFixed = 48 := rfl
  omega

theorem work_big : 72 ≤ workSize m a.work := by
  obtain ⟨⟨hv, _⟩, hL, _, _, _, _, _, _, ⟨_, hneed, _⟩, _⟩ := h.entry
  have := SubtreeContract.own_le_need m a.desc a.node hv hL.1.1
  unfold Ssz.Reference.subtreeOwnBytes at this
  have hn : workNeed (D m a) a.node ≤ workSize m a.work := hneed
  unfold D at hn
  omega

theorem work_not_stack (p : Val) (hp : Within a.work (workSize m a.work) p) : ¬stack e p :=
  h.writable_not_stack (Or.inr (Or.inl hp))
theorem out_not_stack (p : Val) (hp : Within a.out 32 p) : ¬stack e p :=
  h.writable_not_stack (Or.inl hp)
theorem level_not_stack (p : Val) (hp : Within a.level levelSize p) : ¬stack e p :=
  h.readable_not_stack (Or.inr (Or.inl hp))
theorem ns_desc (p : Val) (hp : Within a.desc (descriptorAt m a.desc).size p) : ¬stack e p :=
  h.readable_not_stack (Or.inl (Or.inl hp))
theorem ns_ctx (p : Val) (hp : Within a.ctx 64 p) : ¬stack e p := h.readable_not_stack (Or.inl (Or.inr (Or.inl hp)))
theorem ns_sha (p : Val) (hp : Within (ctxSha m a.ctx) 88 p) : ¬stack e p :=
  h.readable_not_stack (Or.inl (Or.inr (Or.inr (Or.inl hp))))
theorem ns_zero (p : Val) (hp : Within (ctxZero m a.ctx) (65 * 32) p) : ¬stack e p :=
  h.readable_not_stack (Or.inl (Or.inr (Or.inr (Or.inr hp))))

/-- A frame buffer `[R - 120 + c, + k)` is apart from a buffer without stack bytes. -/
theorem apart_fr (c k : Nat) (hc : c + k ≤ 128) (n0 : 0 < k) {x n : Nat} (n1 : 0 < n) (fx : x + n ≤ 2 ^ 64)
    (hx : ∀ p : Val, Within x n p → ¬stack e p) : Apart (rF e + c) k x n := by
  have r := h.room; have := h.big
  unfold rF
  exact apart_symm (h.apart_frame n1 n0 fx hx (by omega) (by omega))

theorem fr_in (c k : Nat) (hc : c + k ≤ 128) (p : Val) (hp : Within (rF e + c) k p) : stack e p := by
  have := h.room; have := h.big
  unfold Within rF at hp
  exact h.stack_frame p (by omega) (by omega)

/-- A `call` from a state with RSP = SP. -/
theorem call_eq (j : Nat) (d : Val) (dest : Val) (tgt : pcAt e.link j + BitVec.ofNat 64 5 + d = dest)
    (cn : canonical dest = true) (u : Cpu) (live : u.ms = none) (pc : u.rip = pcAt e.link j)
    (sp : u.regs.get .rsp = SP e) :
    X86.step ⟨.call (.rel d), 5⟩ u = {u with regs := u.regs.set .rsp (nv ((e.cpu.regs.get .rsp).toNat - 128)), mem := u.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 128)) (pcAt e.link (j + 5)), rip := dest} := by
  have r := h.room; have := h.big
  have stp := call_step u live d 5 (by rw [pc, tgt]; exact cn)
  have r8 : u.regs.get .rsp - 8 = nv ((e.cpu.regs.get .rsp).toNat - 128) := by
    rw [sp]; unfold SP; rw [← h.rsp_sub 120 (by omega), ← h.rsp_sub 128 (by omega)]; bv_omega
  rw [stp, r8, pc, tgt, pcOf_next]

theorem cenvC_rsp (ci : Instr) (u : Cpu) (b : Nat)
    (hst : (X86.step ci u).regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 128)) :
    (cenvC e ci u b).cpu.regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 128) := hst

theorem cstackC_iff (ci : Instr) (u : Cpu) (b : Nat) (hb : b + 128 ≤ N)
    (hst : (X86.step ci u).regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 128)) (p : Address) :
    stack (cenvC e ci u b) p ↔ (e.cpu.regs.get .rsp).toNat - 120 - b ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 120 := by
  have r := h.room; have := h.big
  have hr : ((cenvC e ci u b).cpu.regs.get .rsp).toNat = (e.cpu.regs.get .rsp).toNat - 128 := by
    rw [h.cenvC_rsp ci u b hst, toNat_ofNat_lt (by omega)]
  rw [stack_iff_gen (cenvC e ci u b) (by rw [hr]; show b ≤ _; omega) (by rw [hr]; omega), hr,
    show (cenvC e ci u b).bound = b from rfl]
  constructor <;> intro q <;> omega

theorem cstackC_sub (ci : Instr) (u : Cpu) (b : Nat) (hb : b + 128 ≤ N)
    (hst : (X86.step ci u).regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 128)) (p : Address)
    (hp : stack (cenvC e ci u b) p) : stack e p := by
  have := h.room
  rw [h.cstackC_iff ci u b hb hst] at hp; rw [h.stack_iff]; omega

end Setup

end Ssz.X86_64.ssz_progressive_root
