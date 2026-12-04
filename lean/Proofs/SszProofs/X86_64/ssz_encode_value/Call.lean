import SszProofs.X86_64.ssz_encode_value.CopyOut
import SszProofs.X86_64.LocalCall
import SszProofs.X86_64.ssz_child_level.CallEntry
import SszProofs.Reference.CallSiteEncodeChildCall
import SszProofs.Reference.CallSiteEncodeChildSlot

/-! The recursive `call` of `ssz_encode_value` at the four `SER_CALL` sites (offsets 488,
617, 732, 853): the callee's entry and admissible environment, and the call through
`LocalCall.call` with the induction hypothesis. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- The four call sites. -/
def CallSite (J : Nat) : Prop := J = 488 ∨ J = 617 ∨ J = 732 ∨ J = 853

/-- The displacement of the `call` at a site. -/
def callD (J : Nat) : Val := BitVec.ofNat 64 (2 ^ 64 - (J + 5))

def callI (J : Nat) : Instr := ⟨.call (.rel (callD J)), 5⟩

theorem call_facts {J : Nat} (hJ : CallSite J) : listed ev J [callI J] = true ∧
    BitVec.ofNat 64 (ev.offset + J) + BitVec.ofNat 64 5 + callD J = BitVec.ofNat 64 (ev.offset + 0) ∧
    J + 5 < 895 ∧ ∃ i, listed ev (J + 5) [i] = true ∧ Crypto.X86_64.isReturn i = false := by
  rcases hJ with rfl | rfl | rfl | rfl
  · exact ⟨by decide +kernel, by rw [ev_offset]; decide, by decide, i493, by decide +kernel, rfl⟩
  · exact ⟨by decide +kernel, by rw [ev_offset]; decide, by decide, i622, by decide +kernel, rfl⟩
  · exact ⟨by decide +kernel, by rw [ev_offset]; decide, by decide, i737, by decide +kernel, rfl⟩
  · exact ⟨by decide +kernel, by rw [ev_offset]; decide, by decide, i858, by decide +kernel, rfl⟩

/-- The arguments of the child call. -/
abbrev cargs (e : Env) (m : Bytes) (a : Args) (j : Nat) : Args :=
  Ssz.Proofs.Reference.CallSite.EncodeCall.childArgs m a j (R e - 136)

/-- The bytes `o` so far, except at the positions `H` (offset entries not yet written). -/
def OutH (m : Bytes) (a : Args) (M : Mem) (o : ByteArray) (H : Nat → Prop) : Prop :=
  u64At M.read a.cursor = out m a + o.size ∧
    (writes m a = true → ∀ i : Fin o.size, ¬H i.val → byteAt M.read (out m a + i.val) = o[i])

theorem outH_of_out {m : Bytes} {a : Args} {M : Mem} {o : ByteArray} (ho : Out m a M o) :
    OutH m a M o (fun _ => False) :=
  ⟨ho.1, fun hw i _ => ho.2 hw i⟩

theorem out_of_outH {m : Bytes} {a : Args} {M : Mem} {o : ByteArray} (ho : OutH m a M o (fun _ => False)) :
    Out m a M o :=
  ⟨ho.1, fun hw i => ho.2 hw i (fun c => c)⟩

/-- The state at a `call`: the child slot at `SP`, the arguments in their registers. -/
structure AtCall (e : Env) (m : Bytes) (a : Args) (u : Cpu) (J j : Nat) (t : SlotRef) (pre : ByteArray)
    (H : Nat → Prop) : Prop where
  base : Base e m a u
  rip : u.rip = pcAt e.link J
  rsi : u.regs.get .rsi = nv ((D m a).nodeAddr j)
  rdi : u.regs.get .rdi = nv a.ctx
  rdx : u.regs.get .rdx = SP e
  rcx : u.regs.get .rcx = nv a.cursor
  s0 : u64At u.mem.read (R e - 136) = t.p
  s8 : u64At u.mem.read (R e - 136 + 8) = t.b
  s16 : u64At u.mem.read (R e - 136 + 16) = t.form
  out : OutH m a u.mem pre H

/-- The callee environment after the `call` at state `u`. -/
def cenv (e : Env) (u : Cpu) (J : Nat) (bound : Nat) : Env := ⟨e.link, X86.step (callI J) u, e.authority, bound⟩

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem aligned : R e % 16 = 8 := h.adm.aligned

theorem call_step_eq {J : Nat} (hJ : CallSite J) (u : Cpu) (live : u.ms = none) (pc : u.rip = pcAt e.link J)
    (sp : u.regs.get .rsp = SP e) (b2 : 288 ≤ e.bound) :
    X86.step (callI J) u = {u with regs := u.regs.set .rsp (nv (R e - 144)), mem := u.mem.writeSize .q (nv (R e - 144)) (pcAt e.link (J + 5)), rip := pcAt e.link 0} := by
  have r := h.rR
  have r2 := h.room
  have r3 : R e ≥ 280 := by unfold R; omega
  obtain ⟨_, tgt, hJ5, _⟩ := call_facts hJ
  have tg := pc_jump e.link J 5 0 (callD J) tgt
  have st := call_step u live (callD J) 5 (by rw [pc, tg]; exact pc_canonical e.link h.adm.valid 0 (by decide))
  have r8 : u.regs.get .rsp - 8 = nv (R e - 144) := by
    rw [sp, SP]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, nv_toNat (by omega), nv_toNat (by omega)]
    rw [show (8 : Val).toNat = 8 from rfl]; omega
  rw [callI, st, r8, pc, tg, pc_next]

theorem shared_frozen {p : Address} (hp : sharedReads m a.ctx a.desc p) : ¬writable m a p := by
  obtain ⟨_, _, _, _, _, _, _, cS, _⟩ := h.entry
  refine h.frozen (Or.inl hp) (fun w => ?_)
  have w16 : Within a.cursor 16 p := ⟨w.1, by have := w.2; omega⟩
  rcases hp with r | r | r | r
  · exact apart_within cS.1 r w16
  · exact apart_within cS.2.1 r w16
  · exact apart_within cS.2.2.1 r w16
  · exact apart_within cS.2.2.2 r w16

set_option maxHeartbeats 2000000 in
theorem span_frozen {p : Address} (hp : slotSpan (Ssz.Contract.EncodeValue.D m a) m (nodeIndex m a) (slotRef m a) p) :
    ¬writable m a p := by
  have cV : ApartFromValue (Ssz.Contract.EncodeValue.D m a) m (nodeIndex m a) (slotRef m a) a.cursor 16 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, cV, _⟩ := h.entry; exact cV
  have hr : readable m a p := by right; right; right; exact hp
  apply h.frozen hr
  intro w
  apply cV p hp
  exact ⟨w.1, Nat.lt_of_lt_of_le w.2 (Nat.add_le_add_left (by decide) _)⟩

/-- A stack byte below the frame, when the region holds two frames. -/
theorem low_stack (b2 : 288 ≤ e.bound) (x : Nat) (lo : R e + 8 - e.bound ≤ x) (hi : x < R e + 8) :
    stack e (nv x) := by
  have r := h.rR
  rw [h.stack_iff, ← show R e = (e.cpu.regs.get .rsp).toNat from rfl, nv_toNat (by omega)]; omega

/-- A range of bytes off the stack lies apart from a window of the frame. -/
theorem range_apart (T n : Nat) (hT : T + n ≤ 2 ^ 64) (ns : ∀ k < n, ¬stack e (nv (T + k)))
    (B w : Nat) (hB : R e - 136 ≤ B) (hB' : B + w ≤ R e + 8) (hw : 1 ≤ w) : n = 0 ∨ B + w ≤ T ∨ T + n ≤ B := by
  have r := h.rR
  by_contra c0
  obtain ⟨M, hM1, hM2, hM3⟩ : ∃ M, B ≤ M ∧ T ≤ M ∧ (M = B ∨ M = T) := by
    by_cases hc : B ≤ T
    · exact ⟨T, hc, le_refl _, Or.inr rfl⟩
    · exact ⟨B, le_refl _, by omega, Or.inl rfl⟩
  have k : M - T < n := by omega
  have w' := ns _ k
  rw [show T + (M - T) = R e - 136 + (M - (R e - 136)) by omega] at w'
  exact w' (h.frame_stack _ (by omega))

end Setup

end Ssz.X86_64.ssz_encode_value
