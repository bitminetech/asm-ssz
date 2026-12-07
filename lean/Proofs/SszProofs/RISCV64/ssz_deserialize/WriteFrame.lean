import SszProofs.RISCV64.ssz_deserialize.WriteCall
import SszProofs.RISCV64.ssz_deserialize.WriteReady

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64 Ssz.Contract.Deserialize Ssz.Layout
open Ssz.RISCV64 (Event)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.FrameMacros (slot savedReg)
open Ssz.RISCV64.ssz_child_level (toNat_of)

local notation "ofN" => BitVec.ofNat 64
set_option maxRecDepth 100000

section
variable {base : Addr} {e : Env} {m mc : Bytes} {a : Args} {P : Pub} {size : Nat}
variable (g : Good base e m a P) (C : CallFacts e m a P)
include g C

theorem callStack_subset {ec : Env} (sp : ec.cpu.reg 2 = spc P) {p : Addr}
    (h : Machine.stack cBound ec p) : Machine.stack bound e p := by
  unfold Machine.stack cBound at h
  rw [sp] at h
  rw [stk_iff g C]
  unfold spc at h
  have := spBig C
  generalize P.sp = sp at *
  bv_omega

/-- All accesses of the actual second call meet the outer deserializer's footprint. -/
theorem writeAccess {ec : Env} {out : CPU} {tr : List Event}
    (eb : ec.base = base) (sp : ec.cpu.reg 2 = spc P)
    (G : Ssz.Contract.DecodeValue.spec.Guarantees .riscv64 ssz_decode_value.stepBound (Machine.stack cBound ec)
      mc (writeCallee m a P size) (Machine.project cBound ec out tr))
    (rd : ∀ p, Ssz.Contract.DecodeValue.readable mc (writeCallee m a P size) p →
      readable m a p ∨ writable m a p ∨ Machine.image e p ∨ Within (slN P) 48 p)
    (wr : ∀ p, Ssz.Contract.DecodeValue.writable mc (writeCallee m a P size) p →
      writable m a p ∨ Within (slN P + 32) 16 p) :
    ∀ y ∈ Machine.accesses tr, Q e m a y := by
  have img : ∀ p, Machine.image ec p ↔ Machine.image e p := by
    intro p; unfold Machine.image; rw [eb, g.base]
  intro y hy p hp hs hi
  have hs' : ¬Machine.stack cBound ec p := fun h => hs (callStack_subset g C sp h)
  have hi' : ¬Machine.image ec p := fun h => hi ((img p).mp h)
  have mem : ∀ pick : Access → Bool, pick y = true → p ∈ Machine.dataBytes cBound ec pick tr := by
    intro pick hpk
    unfold Machine.dataBytes
    simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨y, ⟨hy, hpk⟩, hp⟩, hs', hi'⟩
  have w (hw : Ssz.Contract.DecodeValue.writable mc (writeCallee m a P size) p) : writable m a p := by
    rcases wr p hw with h | h
    · exact h
    · exact absurd (loc_stack g C (within_sub (by omega) (by omega) h)) hs
  refine ⟨fun hw => w (G.writes p (mem _ hw)), fun hr => ?_⟩
  rcases G.reads p (mem _ hr) with h | h
  · rcases rd p h with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hi
    · exact absurd (loc_stack g C h) hs
  · exact Or.inr (w h)

theorem writeUnchanged {ec : Env} {out : CPU} {tr : List Event}
    (sp : ec.cpu.reg 2 = spc P)
    (G : Ssz.Contract.DecodeValue.spec.Guarantees .riscv64 ssz_decode_value.stepBound (Machine.stack cBound ec)
      mc (writeCallee m a P size) (Machine.project cBound ec out tr))
    (wr : ∀ p, Ssz.Contract.DecodeValue.writable mc (writeCallee m a P size) p →
      writable m a p ∨ Within (slN P + 32) 16 p)
    (old : ∀ p, ¬writable m a p → ¬Machine.stack bound e p → mc p = m p) :
    ∀ p, ¬writable m a p → ¬Machine.stack bound e p → out.mem.read8 p = m p := by
  intro p hW hS
  have hstack : ¬Machine.stack cBound ec p := fun h => hS (callStack_subset g C sp h)
  have hw : ¬Ssz.Contract.DecodeValue.writable mc (writeCallee m a P size) p := fun h =>
    (wr p h).elim hW (fun h' => hS (loc_stack g C (within_sub (by omega) (by omega) h')))
  exact (G.unchanged p hw hstack).trans (old p hW hS)

/-- The write pass's stack slice, frame locals, and value region miss the saved registers. -/
theorem writeSaved {xn : List (Addr × Addr)} {J : Nat} {measure out : CPU}
    {e0 ec : Env} {tr0 tr : List Event} {init : Memory} {W : List (Addr × Addr)}
    (O : Out base e m a P xn J measure tr0 e0) (sp : ec.cpu.reg 2 = spc P)
    (hsize : writtenExtent m a = size)
    (hW : WritePlaces a P W) (hzero : ZeroPrefix measure.mem (zeroStart a P) (a.value + size) init)
    (G : Ssz.Contract.DecodeValue.spec.Guarantees .riscv64 ssz_decode_value.stepBound (Machine.stack cBound ec)
      (writeMemory init W) (writeCallee m a P size) (Machine.project cBound ec out tr))
    (wr : ∀ p, Ssz.Contract.DecodeValue.writable (writeMemory init W) (writeCallee m a P size) p →
      writable m a p ∨ Within (slN P + 32) 16 p) :
    ∀ k, k < 11 → out.mem.read64 (slot P.sp k) = e.cpu.reg (savedReg k) := by
  intro k hk
  rw [← O.slots k hk]
  apply Ssz.RISCV64.Bytes.read64_eq
  intro i hi
  let p := slot P.sp k + ofN i
  have big := spBig C
  have sl := slN_eq g C
  have hS : Machine.stack bound e p := by
    rw [stk_iff g C]
    unfold p slot
    generalize P.sp = s at *
    constructor <;> bv_omega
  have hcS : ¬Machine.stack cBound ec p := by
    unfold Machine.stack cBound
    rw [sp]
    unfold p slot spc
    generalize P.sp = s at *
    intro h
    have h1 := h.1
    have h2 := h.2
    bv_omega
  have hlocal : ¬Within (slN P) 48 p := by
    unfold Within p slot
    rw [sl]
    generalize P.sp = s at *
    intro h
    have h1 := h.1
    have h2 := h.2
    bv_omega
  have hW' : ¬writable m a p := (g.adm.stackApart p hS).2.2
  have hctx : ¬Within (a.scratch + 112) 16 p := by
    have hb : 256 ≤ scratchSize m a.scratch := C.big
    intro h
    exact hW' (scr_w g C (within_sub (by omega) (by omega) h))
  have hval : ¬(zeroStart a P ≤ p.toNat ∧ p.toNat < a.value + size) := by
    intro h
    apply hW'
    left
    unfold Within
    rw [hsize]
    unfold zeroStart at h
    split at h <;> omega
  have hno : ¬Ssz.Contract.DecodeValue.writable (writeMemory init W) (writeCallee m a P size) p := by
    intro hw
    rcases wr p hw with hw | hz
    · exact hW' hw
    · exact hlocal (within_sub (by omega) (by omega) hz)
  have hkeep := G.unchanged p hno hcS
  show out.mem.read8 p = measure.mem.read8 p
  change out.mem.read8 p = (writes init W).read8 p at hkeep
  rw [hkeep, writePlaces_keep g C hW init hlocal hctx, hzero p, ite_eq_right hval]


end

end Ssz.RISCV64.ssz_deserialize
