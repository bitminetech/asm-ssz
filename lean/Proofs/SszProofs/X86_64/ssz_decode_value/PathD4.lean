import SszProofs.X86_64.ssz_decode_value.PathD3

/-! Group (d) on x86-64: the walk of label 30 for a container in place, and the status test
after the call.

- `step_cont_ok`, `step_cont_err`, `walk_cont_ok`, `walk_cont_err`: the caller's step for
  the `contPart` child `(i, (c, c, nested), scope)` from the entry state (`c` = `next`).
- `top_cont`, `childIn_cont`: the call is a `TopCall`, and its stores are the caller's.
- `Setup.d_test`: 441 `test %rax, %rax`. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (finish_ok)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)
open Ssz.X86_64.ssz_get_generalized_index (ne_logic)
open Crypto.ARM64.Imported (DataAccess)

section
variable {m : Bytes} {a : Args}

/-- The `contPart` child. -/
abbrev tC (m : Bytes) (a : Args) : SlotRef := ⟨next m a, next m a, formNested⟩

/-- The `PartRef` store after the `contPart` child. -/
abbrev wC (m : Bytes) (a : Args) : Nat × ByteArray := partRefWrite (slotRef m a).p (next m a) (slotRef m a).b 1

theorem step_cont_ok (hpl : (slotRef m a).form = formPlace) (hs : (nd m a).sszSize = 0)
    (hk : (nd m a).kind = kindContainer) {r : DState}
    (hkid : kid m a (nodeIndex m a) (tC m a) (scope m a) (st0 m a) = .ok r) :
    decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok (r.store (wC m a))) := by
  rw [Ssz.Proofs.Reference.CallSite.DecodeRel.step_part (Or.inr ⟨hpl, hs, rfl, rfl, rfl⟩)]
  have hk' : kid m a (nodeIndex m a) ⟨(st0 m a).next, (st0 m a).next, formNested⟩ (scope m a) (st0 m a) = .ok r :=
    hkid
  unfold decPart
  rw [if_pos hk]
  simp only [hk']
  rfl

theorem step_cont_err (hpl : (slotRef m a).form = formPlace) (hs : (nd m a).sszSize = 0)
    (hk : (nd m a).kind = kindContainer) {c : Nat}
    (hkid : kid m a (nodeIndex m a) (tC m a) (scope m a) (st0 m a) = .error c) :
    decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) = .error c := by
  rw [Ssz.Proofs.Reference.CallSite.DecodeRel.step_part (Or.inr ⟨hpl, hs, rfl, rfl, rfl⟩)]
  have hk' : kid m a (nodeIndex m a) ⟨(st0 m a).next, (st0 m a).next, formNested⟩ (scope m a) (st0 m a) = .error c :=
    hkid
  unfold decPart
  rw [if_pos hk]
  simp only [hk']
  rfl

theorem nested_ne (hpl : (slotRef m a).form = formPlace) : ¬(slotRef m a).form = formNested := by
  rw [hpl]; decide

theorem walk_cont_ok (hpl : (slotRef m a).form = formPlace) (hs : (nd m a).sszSize = 0)
    (hk : (nd m a).kind = kindContainer) {r : DState}
    (hkid : kid m a (nodeIndex m a) (tC m a) (scope m a) (st0 m a) = .ok r) :
    walk m a = .ok (r.store (wC m a)) := by
  rw [walk_step, step_cont_ok hpl hs hk hkid, finish_ok, if_neg (nested_ne hpl)]

theorem walk_cont_err (hpl : (slotRef m a).form = formPlace) (hs : (nd m a).sszSize = 0)
    (hk : (nd m a).kind = kindContainer) {c : Nat}
    (hkid : kid m a (nodeIndex m a) (tC m a) (scope m a) (st0 m a) = .error c) : walk m a = .error c := by
  rw [walk_step, step_cont_err hpl hs hk hkid]

theorem top_cont (hpl : (slotRef m a).form = formPlace) (hs : (nd m a).sszSize = 0)
    (hk : (nd m a).kind = kindContainer) : TopCall m a (nodeIndex m a) (tC m a) (scope m a) (st0 m a) :=
  Ssz.Proofs.Reference.CallSite.DecodeRel.DecCall.contPart hpl hs hk

theorem childIn_cont (hpl : (slotRef m a).form = formPlace) (hs : (nd m a).sszSize = 0)
    (hk : (nd m a).kind = kindContainer) : ChildIn m a (nodeIndex m a) (tC m a) (scope m a) (st0 m a) := by
  intro hw r hkid p hp
  right
  refine ⟨hw, _, walk_cont_ok hpl hs hk hkid, ?_⟩
  obtain ⟨w, hwm, h1, h2⟩ := hp
  exact ⟨w, List.mem_append_left _ hwm, h1, h2⟩

end

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- 441: `test %rax, %rax`. -/
theorem d_test {w : Cpu} (live : w.ms = none) (text : TextLoaded e.link w.mem) (rsp : w.regs.get .rsp = SP e)
    (pc : w.rip = pcOf dv e.link 447) :
    ∃ tr s, DPiece e m a w s tr 1 ∧ s.ms = none ∧ s.rip = pcOf dv e.link 450 ∧ s.mem = w.mem ∧
      (∀ g, s.regs.get g = w.regs.get g) ∧ Cc.ne.eval s.flags = !decide (w.regs.get .rax = 0) := by
  have st1 := testRR_step w live .rax 3
  have p1 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 447 i447 i447_l w pc
    live text rfl rfl (by
      rw [show accessOf i447 w = _ from accessOf_binRegReg w 3 .test .q .rax .rax]; exact safeAcc_nil _ _)
    (by rw [rsp]; exact h.dsp)
  generalize hs1 : X86.step i447 w = s1 at p1 st1
  refine ⟨_, s1, p1, by rw [st1]; exact live, by rw [st1]; show w.rip + _ = _; rw [pc, pcOf_next],
    by rw [st1], fun g => by rw [st1], ?_⟩
  rw [st1]
  exact ne_logic _ _ _

end Setup

end Ssz.X86_64.ssz_decode_value
