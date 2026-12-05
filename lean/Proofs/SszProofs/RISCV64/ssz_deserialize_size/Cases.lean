import SszProofs.RISCV64.ssz_deserialize_size.Tail

/-! The result of a run of `ssz_deserialize_size` as the proof of `equal` needs it, and the
runs that do not call the callee: the scratch check fails (`BUFFER_TOO_SMALL`) and the fixed
size root with an encoding of the wrong length. -/

namespace Ssz.RISCV64.ssz_deserialize_size

open Crypto.RISCV64
open Ssz.Contract.DeserializeSize
open Ssz.Layout
open Ssz.RISCV64 (Op localAt Event runCall routineBase)
open Ssz.RISCV64.VL
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites leaveAcc)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt regsOf regsOf_weaken)
open Ssz.RISCV64.ssz_deserialize_size.Listed

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- One finished run: the final state returns, every access meets the footprint, at most `L`
instructions, only the callee is called, status `c`, and the size store `sz` (if any). -/
def RunOut (base : Addr) (e : Env) (m : Bytes) (a : Args) (L : Nat) (c : Nat) (sz : Option Nat) : Prop :=
  ∃ t evs, runCall base e.cpu 0 evs.length = some (t, evs) ∧ (∀ x ∈ Machine.accesses evs, Q e m a x) ∧
    evs.length ≤ L ∧ (∀ k ∈ Machine.calls base evs, k = "ssz_decode_value") ∧ Ends e t ∧ (t.reg 10).toNat = c ∧
    (∀ n, sz = some n → HoldsU64 (fun p => t.mem.read8 p) a.size n) ∧
    (∀ p, ¬writable m a p → ¬Machine.stack bound e p → t.mem.read8 p = m p)

theorem runOut_mk {base : Addr} {e : Env} {m : Bytes} {a : Args} {L c : Nat} {sz : Option Nat} {t : CPU}
    {AF : List Access} {nF : Nat} {cs : List String} (D : Done base e.cpu t AF nF cs) (hn : nF ≤ L)
    (hq : ∀ x ∈ AF, Q e m a x) (hcs : ∀ k ∈ cs, k = "ssz_decode_value") (E : Ends e t) (hc : (t.reg 10).toNat = c)
    (hsz : ∀ n, sz = some n → HoldsU64 (fun p => t.mem.read8 p) a.size n)
    (hun : ∀ p, ¬writable m a p → ¬Machine.stack bound e p → t.mem.read8 p = m p) : RunOut base e m a L c sz := by
  obtain ⟨evs, hrun, hacc, hlen, hcalls⟩ := D
  refine ⟨t, evs, by rw [hlen]; exact hrun, ?_, by omega, ?_, E, hc, hsz, hun⟩
  · intro x hx
    rw [show Machine.accesses evs = List.flatMap (fun x => x.1) evs from rfl, hacc] at hx
    exact hq x hx
  · intro k hk; rw [hcalls] at hk; exact hcs k hk

/-- From the entry: a run to LEAVE with the frame stores only, LEAVE, and the return. -/
theorem finishPre {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) {c' k : Nat}
    {W : Env → Bytes → List (Addr × Addr)}
    (hs : ∀ k, k < 11 → (writes e.cpu.mem (W e m)).read64 (slot P.sp k) = e.cpu.reg (savedReg k))
    (pre : RunG base a P 0x1930 (fun _ _ => []) (fun e _ => view0 a e.cpu) 0x1a5c W (fun _ _ => viewF P c') k) :
    ∃ t AF nF, nF ≤ k + 13 ∧ Done base e.cpu t AF nF [] ∧ (∀ x ∈ AF, Q e m a x) ∧ Ends e t ∧
      t.reg 10 = ofN c' ∧ t.mem = writes e.cpu.mem (W e m) := by
  obtain ⟨A, n, hn, H⟩ := pre
  obtain ⟨R, QA⟩ := H e m g
  have F := facts g.ent g.adm
  have V := pubv g
  have placed : Placed base e.cpu.mem := g.base ▸ g.adm.placed
  obtain ⟨s, seg, st⟩ := R placed e.cpu (st0 g)
  have big : 160 ≤ P.sp.toNat := by rw [V.1]; have := F.sp; unfold bound at this; omega
  have spA : P.sp.toNat % 16 = 0 := by rw [V.1]; exact F.spA
  have canR : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canRead (P.sp - BitVec.ofNat 64 j) 1 = true := by
    intro j h0 hj
    refine (g.adm.stackPerm _ ?_).1
    unfold Machine.stack bound; rw [← V.1]
    generalize P.sp = sp at big
    bv_omega
  have s2 : s.reg 2 = spc P := st.known 2 _ rfl
  obtain ⟨t, dT, tpc, t2, tk, tx, tm⟩ := leaveRun placed seg.auth st.pc P.sp (by rw [s2]; rfl) big spA canR
  have hM : ∀ k, k < 11 → s.mem.read64 (slot P.sp k) = e.cpu.reg (savedReg k) := by
    intro k hk
    rw [show s.mem = writes e.cpu.mem (W e m) from st.mem]
    exact hs k hk
  refine ⟨t, A ++ leaveAcc base 0x1a5c P.sp, n + 13, by omega, seg.done dT, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with hx | hx
    · exact QA x hx
    · simp only [leaveAcc, List.mem_append, List.mem_flatMap, List.mem_range'_1, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with ⟨k, hk, rfl | rfl⟩ | rfl | rfl
      · exact Footprint.ok_fetch _ _
      · apply Footprint.ok_read
        intro i hi hs
        have hi' : i < 8 := hi
        exact absurd (by unfold Machine.stack bound slot; rw [← V.1]; generalize P.sp = sp at big; bv_omega) hs
      · exact Footprint.ok_fetch _ _
      · exact Footprint.ok_fetch _ _
  · rw [tpc, hM 0 (by omega)]; exact aligned_ret _ g.adm.raEven
  · rw [t2, V.1]
  · refine saved_regs (by have := F.sp; unfold bound at this; omega) (fun k hk => by rw [tk k hk, V.1])
      (fun k hk => by rw [← V.1]; exact hM k hk) ?_ ?_
    · rw [tx 8 (by decide) (by decide), st.frame 8 (by decide)]
    · rw [tx 27 (by decide) (by decide), st.frame 27 (by decide)]
  · rw [tx 10 (by decide) (by decide)]; exact st.known 10 _ rfl
  · exact tm.trans st.mem

/-- The unchanged bytes of a run whose memory is the entry memory after ENTER. -/
theorem unchanged_enter {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) {t : CPU}
    (tm : t.mem = writes e.cpu.mem (enterWrites e.cpu)) :
    ∀ p, ¬writable m a p → ¬Machine.stack bound e p → t.mem.read8 p = m p := by
  intro p _ hs
  have F := facts g.ent g.adm
  rw [tm, Ssz.RISCV64.FrameMacros.enter_read8 _ _ (by have := F.sp; unfold bound at this; omega) p ?_, g.adm.memory]
  intro h; apply hs
  unfold Ssz.RISCV64.FrameMacros.InTop at h; unfold Machine.stack bound; omega

/-- The size check fails: `li a0, 1` and LEAVE. -/
theorem smallRun2 (base : Addr) (a : Args) (P : Pub) (hp : P.scr < P.nScr) :
    RunG base a P 0x1930 (fun _ _ => []) (fun e _ => view0 a e.cpu) 0x1a5c W0 (fun _ _ => viewF P 1) 25 := by
  have B : RunG base a P 0x1a5a W0 (fun _ _ => viewC a P) 0x1a5c W0 (fun _ _ => viewF P 1) 1 :=
    RunG.ofQ (fun e m g => RQ.weaken (q1 (liR (W := W0 e m) (R := viewC a P) (c0 := e.cpu) at_12a (by imgS) (by decide) rfl (by decide)))
      (by unfold viewF viewC coreL spc; wk)) (le_refl _)
  exact (smallRun base a P hp).trans B

/-- Label 89 with a refusal code: to LEAVE. -/
theorem refTail (base : Addr) (a : Args) (P : Pub) (c : Nat) (hc : c ≠ 0) (hc64 : c < 2 ^ 64) :
    RunG base a P 0x1a50 (Wt base a P) (fun _ _ => viewE a P c) 0x1a5c (Wt base a P) (fun _ _ => viewF P c) 1 :=
  RunG.ofQ (fun e m g => RQ.weaken (q1 (brT (W := Wt base a P e m) (R := viewE a P c) (c0 := e.cpu) at_120 (by imgS) (by decide) rfl rfl
    (by rw [show (0 : Addr) = ofN 0 from rfl, tkN hc64 (by decide)]; simp [hc]) (T := 0x1a5c) (by decide)))
    (by unfold viewF viewE spc; wk)) (le_refl _)

theorem Wt_eq (base : Addr) (a : Args) (P : Pub) (e : Env) (m : Bytes) : Wt base a P e m = WN base e a P [] := by
  have := Wx_eq base e m a P [] [] rfl
  unfold Wx at this; rwa [List.append_nil] at this

/-- The frame slots after the stores before the call hold the saved registers (path without a call). -/
theorem slots_Wt {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    (hp : P.nScr ≤ P.scr) :
    ∀ k, k < 11 → (writes e.cpu.mem (Wt base a P e m)).read64 (slot P.sp k) = e.cpu.reg (savedReg k) := by
  intro k hk
  rw [Wt_eq]
  exact mc_slot (callFacts g hp) (xn := []) (fun w hw => by simp at hw) hk

/-- Bytes outside the footprint and the stack keep their value after the stores before the call. -/
theorem unchanged_Wt {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    (hp : P.nScr ≤ P.scr) {t : CPU} (tm : t.mem = writes e.cpu.mem (Wt base a P e m)) :
    ∀ p, ¬writable m a p → ¬Machine.stack bound e p → t.mem.read8 p = m p := by
  intro p hw hs
  have C := callFacts g hp
  rw [tm, Wt_eq]
  refine mc_eq g C (x := []) (fun w hw => by simp at hw) p hs fun hc => hw (scr_w g C ?_)
  have sF := C.sF; have sbig := C.big; unfold scr at sF sbig
  unfold Within scratchSize; omega

theorem smallOut {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    (hp : P.scr < P.nScr) : RunOut base e m a 38 1 none := by
  have F := facts g.ent g.adm
  have V := pubv g
  obtain ⟨t, AF, nF, hn, D, hq, E, h10, tm⟩ := finishPre g (fun k hk => by
    show (writes e.cpu.mem (enterWrites e.cpu)).read64 _ = _
    rw [V.1]; exact Ssz.RISCV64.FrameMacros.enter_read64 _ _ (by have := F.sp; unfold bound at this; omega) hk)
    (smallRun2 base a P hp)
  exact runOut_mk D (by omega) hq (fun k hk => by simp at hk) E (by rw [h10]; rfl) (fun n h => by cases h)
    (unchanged_enter g tm)

theorem refOut {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    (hp : P.nScr ≤ P.scr) (h0 : P.nSsz ≠ 0) (hg : ¬FixGo P) : RunOut base e m a 88 (refCode P) none := by
  have hc : refCode P ≠ 0 := by unfold refCode; split <;> decide
  have hc64 : refCode P < 2 ^ 64 := by unfold refCode; split <;> decide
  obtain ⟨t, AF, nF, hn, D, hq, E, h10, tm⟩ :=
    finishPre g (slots_Wt g hp) ((refRun base a P hp h0 hg).trans (refTail base a P (refCode P) hc hc64))
  refine runOut_mk D (by omega) hq (fun k hk => by simp at hk) E ?_ (fun n h => by cases h) (unchanged_Wt g hp tm)
  rw [h10]; unfold refCode; split <;> rfl

end Ssz.RISCV64.ssz_deserialize_size
