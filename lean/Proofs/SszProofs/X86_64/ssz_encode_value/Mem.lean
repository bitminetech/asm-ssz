import SszProofs.X86_64.ssz_encode_value.Entry
import SszProofs.X86_64.ssz_child_level.Ref

/-! Memory of a run of `ssz_encode_value`.

- `R e`: the entry RSP as a number; the frame is `[R - 136, R + 8)`, `SP e = R - 136`.
- `M1 e`: the memory after the six pushes of ENTER.
- `MemOK`: memory equal to the entry memory off the stack and the footprint, with the
  saved registers as ENTER left them.
- loads of bytes the call only reads (`frozen`), stores to the frame, and the safety of
  single accesses. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0
open Crypto.ARM64.Imported (DataAccess)

def R (e : Env) : Nat := (e.cpu.regs.get .rsp).toNat
def SP (e : Env) : Val := nv (R e - 136)
def M1 (e : Env) : Mem := pushMem e.cpu.mem (e.cpu.regs.get .rsp) e.cpu

/-- The memory relation of the whole run. -/
structure MemOK (e : Env) (m : Bytes) (a : Args) (M : Mem) : Prop where
  keep : ∀ p, ¬stack e p → ¬writable m a p → M.read p = m p
  saved : ∀ p : Val, R e - 48 ≤ p.toNat → p.toNat < R e + 8 → M.read p = (M1 e).read p

theorem nv_add (x : Nat) (d : Val) : nv x + d = nv (x + d.toNat) := ssz_value_level.ofNat_add_val x d

theorem nv_toNat {x : Nat} (h : x < 2 ^ 64) : (nv x).toNat = x := toNat_ofNat_lt h

theorem apart_within {w n b k : Nat} {p : Address} (ap : Apart w n b k) (hp : Within b k p) : ¬Within w n p := by
  unfold Apart at ap; unfold Within at hp ⊢; omega

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem rR : 136 ≤ R e ∧ R e + 8 ≤ 2 ^ 64 := by
  have := h.room; have := h.bound144; unfold R; omega

theorem rspR : e.cpu.regs.get .rsp = nv (R e) := by unfold R; simp

/-- Bytes the call only reads: readable and outside the cursor's `out` field. -/
theorem frozen {p : Address} (hr : readable m a p) (hc : ¬Within a.cursor 8 p) : ¬writable m a p := by
  obtain ⟨hx, _, _, _, _, _, _, cS, cSl, cV, _, _, hw, _⟩ := h.entry
  rintro (w | ⟨wt, w⟩)
  · exact hc w
  · obtain ⟨w1, w2, w3, w4⟩ := hw wt
    rcases hr with ((r | r | r | r) | r | r | r)
    · exact apart_within w1.1 r w
    · exact apart_within w1.2.1 r w
    · exact apart_within w1.2.2.1 r w
    · exact apart_within w1.2.2.2 r w
    · exact apart_within w2 r w
    · exact apart_within w3 r w
    · exact w4 p r w

theorem frame_stack (k : Nat) (hk : k < 144) : stack e (nv (R e - 136 + k)) := by
  have r := h.rR; have b := h.bound144
  rw [h.stack_iff, ← show R e = (e.cpu.regs.get .rsp).toNat from rfl, nv_toNat (by omega)]; omega

theorem readable_not_frame {p : Address} (hp : readable m a p) : p.toNat < R e - 136 ∨ R e + 8 ≤ p.toNat := by
  have r := h.rR
  by_contra c
  apply h.readable_not_stack hp
  have : p = nv (R e - 136 + (p.toNat - (R e - 136))) := by
    apply BitVec.eq_of_toNat_eq; rw [nv_toNat (by omega)]; omega
  rw [this]; exact h.frame_stack _ (by omega)

theorem writable_not_frame {p : Address} (hp : writable m a p) : p.toNat < R e - 136 ∨ R e + 8 ≤ p.toNat := by
  have r := h.rR
  by_contra c
  apply h.writable_not_stack hp
  have : p = nv (R e - 136 + (p.toNat - (R e - 136))) := by
    apply BitVec.eq_of_toNat_eq; rw [nv_toNat (by omega)]; omega
  rw [this]; exact h.frame_stack _ (by omega)

theorem memOK_M1 : MemOK e m a (M1 e) := by
  have r := h.rR
  refine ⟨fun p ns _ => ?_, fun _ _ _ => rfl⟩
  rw [M1, pushMem_outside _ _ _ (by unfold R at r; omega) _ ?_, h.adm.memory]
  by_contra c
  apply ns
  have : p = nv (R e - 136 + (p.toNat - (R e - 136))) := by
    apply BitVec.eq_of_toNat_eq; rw [nv_toNat (by omega)]; unfold R at *; omega
  rw [this]; exact h.frame_stack _ (by unfold R at *; omega)

/-- An 8-byte store in the frame below the saved registers. -/
theorem memOK_store {M : Mem} (ok : MemOK e m a M) (d : Nat) (hd : d + 8 ≤ 88) (v : Val) :
    MemOK e m a (M.writeSize .q (nv (R e - 136 + d)) v) := by
  have r := h.rR
  refine ⟨fun p ns nw => ?_, fun p lo hi => ?_⟩
  · rw [store_nat_outside _ _ (by omega) _ _ ?_]
    · exact ok.keep p ns nw
    · by_contra c
      apply ns
      have : p = nv (R e - 136 + (p.toNat - (R e - 136))) := by
        apply BitVec.eq_of_toNat_eq; rw [nv_toNat (by omega)]; omega
      rw [this]; exact h.frame_stack _ (by omega)
  · rw [store_nat_outside _ _ (by omega) _ _ (by omega)]; exact ok.saved p lo hi

theorem text_of {M : Mem} (ok : MemOK e m a M) : TextLoaded e.link M :=
  h.adm.loaded.text.frame (fun p hp => by
    have c : code e.link p := Or.inl hp
    rw [ok.keep p (fun st => (h.adm.stackApart p st).1 c) (fun w => h.writable_not_code w c), h.adm.memory])

/-- A load of 8 bytes the call only reads. -/
theorem load_frozen {M : Mem} (ok : MemOK e m a M) (x : Nat)
    (r : ∀ j < 8, readable m a (nv (x + j)) ∧ ¬Within a.cursor 8 (nv (x + j))) :
    M.readSize .q (nv x) = nv (u64At m x) :=
  u64_read_local m M _ (fun j hj => ok.keep _ (h.readable_not_stack (r j hj).1) (h.frozen (r j hj).1 (r j hj).2))

/-- A u64 in the frame after a store elsewhere in the frame. -/
theorem local_other (M : Mem) (d d' : Nat) (hd : d + 8 ≤ 144) (hd' : d' + 8 ≤ 144) (ap : d + 8 ≤ d' ∨ d' + 8 ≤ d)
    (v : Val) : u64At (M.writeSize .q (nv (R e - 136 + d)) v).read (R e - 136 + d') = u64At M.read (R e - 136 + d') := by
  have r := h.rR
  exact ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _

theorem local_same (M : Mem) (d : Nat) (hd : d + 8 ≤ 144) (v : Val) :
    u64At (M.writeSize .q (nv (R e - 136 + d)) v).read (R e - 136 + d) = v.toNat := by
  have r := h.rR
  exact ssz_child_level.u64_store_same _ _ (by omega) _

theorem local_read (M : Mem) (d : Nat) (hd : d + 8 ≤ 144) :
    M.readSize .q (nv (R e - 136 + d)) = nv (u64At M.read (R e - 136 + d)) :=
  u64_read M.read M (fun _ => rfl) _

/-! ## Safety of single accesses -/

theorem safe_frame (w : Bool) (d n : Nat) (hd : d + n ≤ 144) :
    SafeAcc e m a [⟨w, nv (R e - 136 + d), n⟩] := by
  have r := h.rR
  refine safeAcc_cons (fun j hj => Or.inl ?_) safeAcc_nil
  simp only at hj
  rw [nv_add, nv_toNat (by omega), show R e - 136 + d + j = R e - 136 + (d + j) by omega]
  exact h.frame_stack _ (by omega)

theorem safe_read (x n : Nat) (fit : x + n ≤ 2 ^ 64) (r : ∀ j < n, readable m a (nv (x + j))) :
    SafeAcc e m a [⟨false, nv x, n⟩] := by
  refine safeAcc_cons (fun j hj => Or.inr (Or.inr ?_)) safeAcc_nil
  simp only [Allowed, Bool.false_eq_true, if_false]
  left
  rw [nv_add, nv_toNat (by simp at hj; omega)]
  exact r j hj

theorem safe_write (x n : Nat) (fit : x + n ≤ 2 ^ 64) (r : ∀ j < n, writable m a (nv (x + j))) :
    SafeAcc e m a [⟨true, nv x, n⟩] := by
  refine safeAcc_cons (fun j hj => Or.inr (Or.inr ?_)) safeAcc_nil
  simp only [Allowed, if_true]
  rw [nv_add, nv_toNat (by simp at hj; omega)]
  exact r j hj

theorem safe_rw (x n : Nat) (fit : x + n ≤ 2 ^ 64) (r : ∀ j < n, writable m a (nv (x + j))) :
    SafeAcc e m a [⟨false, nv x, n⟩] := by
  refine safeAcc_cons (fun j hj => Or.inr (Or.inr ?_)) safeAcc_nil
  simp only [Allowed, Bool.false_eq_true, if_false]
  right
  rw [nv_add, nv_toNat (by simp at hj; omega)]
  exact r j hj

end Setup

theorem safeAcc_append {e : Env} {m : Bytes} {a : Args} {A B : List DataAccess} (hA : SafeAcc e m a A)
    (hB : SafeAcc e m a B) : SafeAcc e m a (A ++ B) := by
  intro acc hacc
  rcases List.mem_append.mp hacc with h | h
  · exact hA acc h
  · exact hB acc h

end Ssz.X86_64.ssz_encode_value
