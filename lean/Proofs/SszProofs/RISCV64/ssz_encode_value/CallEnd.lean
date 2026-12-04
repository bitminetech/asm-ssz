import SszProofs.RISCV64.ssz_encode_value.CallAdm

/-! After a recursive call: the invariant with the child's encoding appended, and the
footprint of the callee's accesses in the caller's terms. -/

namespace Ssz.RISCV64.ssz_encode_value

open Crypto.RISCV64
open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (Event)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.FrameMacros (slot savedReg)
open Ssz.Proofs.Reference.CallSite.EncodeChild (CallFacts)
open Ssz.Proofs.Reference.CallSite.EncodeCall (childArgs)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 2000000

section
variable {C : Call} {e : Env} {m' : Bytes} (g : Good C e m')
include g

/-- The child's `cursor.out` is the parent's plus the walk state, and it writes when the parent does. -/
theorem Good.calleeLen {W : ByteArray} {H : Nat → Prop} {mc0 : Memory} (I : Inv C e m' W H mc0)
    {j : Nat} {cb : ByteArray} {ok : Bool} (CF : CallFacts m' (fun p => mc0.read8 p) C.a j C.sl W cb ok) :
    out (fun p => mc0.read8 p) (childArgs m' C.a j C.sl) = out m' C.a + W.size ∧
      writes (fun p => mc0.read8 p) (childArgs m' C.a j C.sl) = writes m' C.a := by
  have ho : out (fun p => mc0.read8 p) (childArgs m' C.a j C.sl) = out m' C.a + W.size := by
    show u64At _ C.a.cursor = _; rw [I.cur, g.outEq]
  refine ⟨ho, ?_⟩
  obtain ⟨hent, -⟩ := CF
  obtain ⟨⟨-, hctx⟩, -⟩ := id hent
  obtain ⟨⟨-, hctx'⟩, -⟩ := id g.ent
  unfold writes ctxWrite
  show decide (u64At (fun p => mc0.read8 p) (C.a.ctx + 16) = 1) = decide (u64At m' (C.a.ctx + 16) = 1)
  have hsame : u64At (fun p => mc0.read8 p) (C.a.ctx + 16) = u64At m' (C.a.ctx + 16) := by
    obtain ⟨-, hf, -⟩ := hctx'
    apply Ssz.Proofs.Reference.Frame.u64At_same
    intro i hi
    obtain ⟨-, -, -, -, -, -, -, ⟨-, hap, -⟩, -⟩ := id g.ent
    refine g.keep I (Or.inl (Or.inr (Or.inl ?_))) ?_ fun hw hin => ?_
    · unfold Within addr; rw [toNat_of (by unfold Fits at hf; omega)]; omega
    · unfold Within addr; rw [toNat_of (by unfold Fits at hf; omega)]; unfold Apart at hap; omega
    · obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hW, -⟩ := id g.ent
      have := ((hW hw).1).2.1
      unfold Within addr at hin; rw [toNat_of (by unfold Fits at hf; omega)] at hin; unfold Apart at this; omega
  rw [hsame]

/-- The callee's writable bytes: `cursor.out` and, in write mode, the child's bytes. -/
theorem Good.calleeW {W : ByteArray} {H : Nat → Prop} {mc0 : Memory} (I : Inv C e m' W H mc0)
    {j : Nat} {cb : ByteArray} {ok : Bool} (CF : CallFacts m' (fun p => mc0.read8 p) C.a j C.sl W cb ok)
    (hlen : encodedLength (fun p => mc0.read8 p) (childArgs m' C.a j C.sl) = cb.size)
    {p : Crypto.Baseline.Address} (hw : writable (fun p => mc0.read8 p) (childArgs m' C.a j C.sl) p) :
    Within C.a.cursor 8 p ∨ (writes m' C.a = true ∧ Within (out m' C.a + W.size) cb.size p) := by
  obtain ⟨ho, hwr⟩ := g.calleeLen I CF
  rcases hw with h | ⟨h1, h2⟩
  · exact Or.inl h
  · right; rw [hlen, ho] at h2; rw [hwr] at h1; exact ⟨h1, h2⟩

/-- The invariant after the call: with the child's encoding appended when it accepts, as it was
when it refuses. -/
theorem Good.afterCall {W : ByteArray} {H : Nat → Prop} {mc0 out' : Memory} (I : Inv C e m' W H mc0)
    {j : Nat} {cb : ByteArray} {ok : Bool} (CF : CallFacts m' (fun p => mc0.read8 p) C.a j C.sl W cb ok)
    (hlen : encodedLength (fun p => mc0.read8 p) (childArgs m' C.a j C.sl) = cb.size)
    (hroom : W.size + cb.size ≤ encodedLength C.m C.a) (hwok : writes C.m C.a = true → ok = true)
    {st : Nat} {e' : Env} (he2 : e'.cpu.reg 2 = C.spc)
    (hres : result (fun p => mc0.read8 p) (childArgs m' C.a j C.sl) st (fun p => out'.read8 p))
    (hun : ∀ p, ¬writable (fun p => mc0.read8 p) (childArgs m' C.a j C.sl) p →
      ¬Machine.stack (C.B - 144) e' p → out'.read8 p = mc0.read8 p)
    (hrb : st ≠ 0 → ∀ p, state (fun p => mc0.read8 p) (childArgs m' C.a j C.sl) p → out'.read8 p = mc0.read8 p) :
    (ok = true → Inv C e m' (W ++ cb) H out') ∧ (ok = false → Inv C e m' W H out') := by
  have cstk : ∀ p, Machine.stack (C.B - 144) e' p → Machine.stack C.B e p := fun p hp => by
    unfold Machine.stack at hp; rw [he2] at hp; exact (g.calleeStack hp).1
  have keep : ∀ p, ¬Machine.stack C.B e p → ¬Within C.a.cursor 8 p →
      ¬(writes m' C.a = true ∧ Within (out m' C.a + W.size) cb.size p) → out'.read8 p = mc0.read8 p := by
    intro p h1 h2 h3
    refine hun p (fun hw => ?_) (fun hs => h1 (cstk p hs))
    rcases g.calleeW I CF hlen hw with h | h
    · exact h2 h
    · exact h3 h
  have big := g.big
  have frs : ∀ k < 11, out'.read64 (slot C.sp k) = mc0.read64 (slot C.sp k) := by
    intro k hk
    apply Ssz.RISCV64.Bytes.read64_eq
    intro i hi
    have hs := g.stackSlot hk hi
    refine hun _ (fun hw => (g.adm.stackApart _ hs).2.2 (CF.2.2.2 _ hw)) fun hc => ?_
    unfold Machine.stack at hc; rw [he2] at hc
    have ram := g.adm.stackRAM; rw [g.sp] at ram
    unfold slot Call.spc at hc; generalize C.sp = sp at *; bv_omega
  have locs : out'.read64 (C.spc + ofN 40) = mc0.read64 (C.spc + ofN 40) := by
    apply Ssz.RISCV64.Bytes.read64_eq
    intro i hi
    have hs := g.stackLoc hi
    refine hun _ (fun hw => (g.adm.stackApart _ hs).2.2 (CF.2.2.2 _ hw)) fun hc => ?_
    unfold Machine.stack at hc; rw [he2] at hc
    have ram := g.adm.stackRAM; rw [g.sp] at ram
    unfold Call.spc at hc; generalize C.sp = sp at *; bv_omega
  constructor
  · intro hok
    obtain ⟨-, hcur, hbytes⟩ := (CF.2.1 st _ hres).1 hok
    have hsz : (W ++ cb).size = W.size + cb.size := ByteArray.size_append
    refine ⟨⟨fun k hk => ?_, by rw [hsz]; exact hroom, ?_, ?_, fun p h1 h2 h3 => ?_⟩, ?_⟩
    · rw [← I.fr k hk, frs k hk]
    · rw [hcur.2, hsz, g.outEq]; omega
    · intro hw i hi hh
      by_cases hlt : i < W.size
      · rw [ByteArray.getElem_append_left hlt, ← I.ob hw i hlt hh]
        show (⟨out'.read8 _⟩ : UInt8) = ⟨mc0.read8 _⟩
        have ob := g.outByte hlt I.le
        rw [keep _ (g.notStack (Or.inr (g.outW hw ob))) (g.outCur hw ob) fun ⟨_, h⟩ => by
          have hle := I.le; have hfit := g.outLen
          have e1 : (addr (out C.m C.a + i)).toNat = out C.m C.a + i := toNat_of (by omega)
          unfold Within at h; rw [e1, g.outEq] at h; omega]
      · rw [ByteArray.getElem_append_right (by omega)]
        have hw' : writes m' C.a = true := by rw [g.wrEq]; exact hw
        have := hbytes hw' ⟨i - W.size, by rw [hsz] at hi; omega⟩
        rw [g.outEq] at this
        rw [show out C.m C.a + i = out C.m C.a + W.size + (i - W.size) by omega]; exact this
    · rw [keep p h1 h2 fun ⟨hw, hin⟩ => h3 ⟨by rw [← g.wrEq]; exact hw, by
        have := I.le; unfold Within at *; rw [g.outEq] at hin; omega⟩]
      exact I.rest p h1 h2 h3
    · rw [locs]; exact I.loc
  · intro hok
    have hst : st = Status.RANGE := (CF.2.1 st _ hres).2 hok
    have hnw : writes C.m C.a = false := by
      by_contra hc
      have := hwok (by simpa using hc)
      rw [hok] at this; cases this
    have hnw' : writes m' C.a = false := by rw [g.wrEq]; exact hnw
    have hrb' := hrb (by rw [hst]; decide)
    refine ⟨⟨fun k hk => ?_, I.le, ?_, fun hw => by rw [hnw] at hw; cases hw, fun p h1 h2 h3 => ?_⟩, ?_⟩
    · rw [← I.fr k hk, frs k hk]
    · rw [← I.cur]
      unfold u64At
      apply Ssz.Proofs.Reference.Frame.readLE_same
      intro i hi
      exact hrb' _ (by
        show Within C.a.cursor 16 _
        have := g.curByte (i := i) hi
        have h16 := g.curFit
        unfold Within at this ⊢; omega)
    · rw [keep p h1 h2 fun ⟨hw, _⟩ => by rw [hnw'] at hw; cases hw]
      exact I.rest p h1 h2 h3
    · rw [locs]; exact I.loc

/-- The footprint of one callee access, in the caller's terms. -/
theorem Good.calleeQ {W : ByteArray} {H : Nat → Prop} {mc0 : Memory} (I : Inv C e m' W H mc0)
    {j : Nat} {cb : ByteArray} {ok : Bool} (CF : CallFacts m' (fun p => mc0.read8 p) C.a j C.sl W cb ok)
    {e' : Env} (he2 : e'.cpu.reg 2 = C.spc) (heb : e'.base = e.base) {trace : List Event}
    (hW : ∀ p ∈ Machine.dataBytes (C.B - 144) e' Machine.Access.isWrite trace,
      writable (fun p => mc0.read8 p) (childArgs m' C.a j C.sl) p)
    (hR : ∀ p ∈ Machine.dataBytes (C.B - 144) e' Machine.Access.isRead trace,
      readable (fun p => mc0.read8 p) (childArgs m' C.a j C.sl) p ∨
        writable (fun p => mc0.read8 p) (childArgs m' C.a j C.sl) p) :
    ∀ x ∈ Machine.accesses trace, Q C e m' x := by
  have _ := I
  obtain ⟨sl8, slF, slE, slS⟩ := g.slFacts
  intro x hx p hp hs hi
  have hs' : ¬Machine.stack (C.B - 144) e' p := fun h => by
    unfold Machine.stack at h; rw [he2] at h; exact hs (g.calleeStack h).1
  have hi' : ¬Machine.image e' p := fun h => hi (by unfold Machine.image at *; rw [← heb]; exact h)
  have mem : ∀ pick : Access → Bool, pick x = true → p ∈ Machine.dataBytes (C.B - 144) e' pick trace := by
    intro pick hpk
    unfold Machine.dataBytes
    simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨x, ⟨hx, hpk⟩, hp⟩, hs', hi'⟩
  refine ⟨fun hw => CF.2.2.2 p (hW p (mem _ hw)), fun hr => ?_⟩
  rcases hR p (mem _ hr) with h | h
  · rcases CF.2.2.1 p h with h' | h'
    · exact Or.inl h'
    · exact absurd (slS p h') hs
  · exact Or.inr (CF.2.2.2 p h)

end

end Ssz.RISCV64.ssz_encode_value
