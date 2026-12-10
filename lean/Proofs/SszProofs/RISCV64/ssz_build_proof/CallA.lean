import SszProofs.RISCV64.ssz_build_proof.CallS2
import SszProofs.Reference.CallSiteBuildProof5
import SszProofs.RISCV64.MerkleRecMain
import SszProofs.RISCV64.ssz_active_fields_word.Main
import SszProofs.RISCV64.ssz_build_proof.MixB2

/-! `ssz_build_proof`: the call of `ssz_active_fields_word` at the mixin word of a level of mixin 2 in pass 1, as one segment (`callA`; copy of `callP`). -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt routineBase Routine)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeName calleeSaved)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (Setup ctxOf LevelState afArgs activeFieldsWord_call)
open Ssz.Proofs.Reference.CallSite.ProgressiveBounds (progStepsP progBody_mono)
open Ssz.Reference (walkMixinWord)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)

open Ssz.Reference (subtreeRoot valueLevel)

local notation "ofN" => BitVec.ofNat 64

/-- The step bound of the call of `ssz_active_fields_word`. -/
abbrev afBb : Nat := 13 * 2 ^ 64 + 20

theorem argRegs3 {t : CPU} {x0 x1 x2 : Nat} (h0 : t.reg 10 = ofN x0) (h1 : t.reg 11 = ofN x1)
    (h2 : t.reg 12 = ofN x2) :
    ∀ i (h : i < [x0, x1, x2].length), t.reg (BitVec.ofNat 5 (10 + i)) = ofN [x0, x1, x2][i] := by
  intro i h
  simp only [List.length_cons, List.length_nil] at h
  match i, h with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2

/-- The state at the call of `ssz_active_fields_word` of turn `k` in pass 1 (mixin 2). -/
structure AtA (b : Nat) (e : Env) (m : Bytes) (a : Args) (lv w i : Nat) (s : SlotRef) (k : Nat)
    (acc : List ByteArray) (N : Nat) (v : CPU) : Prop where
  cr : Cr b e m a 1 lv w i s (k + 1) acc v
  pc : v.pc = e.base + ofN N
  a0 : v.reg 10 = ofN (a.scratch + 96)
  a1 : v.reg 11 = ofN (u64At (fun p => v.mem.read8 p) (lv + 16))
  a2 : v.reg 12 = ofN (nodeAt m a k)
  hm2 : (refL m a i s).mixin = 2
  alen : acc.length = k

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {lv w i : Nat} {s : SlotRef} {k : Nat}
  {acc : List ByteArray} {N : Nat} {v : CPU}

set_option maxHeartbeats 4000000 in
/-- The call of `ssz_active_fields_word`, as one segment. -/
theorem callA (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hbig : ¬scr m a < nScr m a)
    (h : AtA b e m a lv w i s k acc N v) {rel : Addr}
    (listed : localAt N = some (.base (.jal 1 rel))) (hN : N + 4 ≤ imageSpan) (even : N % 2 = 0)
    (target : ofN N + rel = ofN Image.ssz_active_fields_word.offset) :
    ∃ out A n cs, Seg e.base e.cpu.mem v 0 out 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧ n ≤ 1 + afBb ∧
      (∀ c ∈ cs, c ∈ spec.callees) ∧ out.pc = v.pc + 4#64 ∧
      Cr b e m a 1 lv w i s (k + 1) (acc ++ [walkMixinWord (descriptorAt m a.type) (refL m a i s)]) out ∧
      (∀ j, j + 8 ≤ 208 → out.mem.read64 (sp1 e + ofN j) = v.mem.read64 (sp1 e + ofN j)) := by
  have F := facts ent adm
  have hv := ent.1.1
  have hs := big_scr hv hbig
  have big : b ≤ (e.cpu.reg 2).toNat := by have := F.sp; omega
  have h1 := sp1_toNat (e := e) (by omega)
  have spA := F.spA
  have sF := F.sF
  have bF := F.bF
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := scr_facts ent adm hbig
  have C := h.cr
  have hSet := C.inv.setup ent adm hbig
  obtain ⟨f1, f2, f3⟩ := st_fits ent C.st
  have hk : k < dD m a := by have := C.usedLe; omega
  obtain ⟨-, -, hbr⟩ := C.head rfl
  obtain ⟨o1, o2, o8⟩ := node_fits ent hk hbr
  have hm2' : (Ssz.Layout.levelAt (fun p => v.mem.read8 p) lv).mixin = 2 := by
    show u64At _ (lv + 48) = 2
    rw [(lvF C.st).2.2.2.1]; exact h.hm2
  obtain ⟨hE, hres, hRd, hWr⟩ := activeFieldsWord_call ent hSet (big_root hv hbig) C.st o8 o1 o2 hm2'
  have eqA : EqualAt Ssz.Contract.ActiveFieldsWord.spec .riscv64 ssz_active_fields_word.stepBound
      (MachineL.machine Image.ssz_active_fields_word ssz_active_fields_word.args ssz_active_fields_word.bound
        Ssz.Contract.ActiveFieldsWord.spec.readable Ssz.Contract.ActiveFieldsWord.spec.writable)
      (fun p => v.mem.read8 p) (afArgs a (fun p => v.mem.read8 p) lv (nodeAt m a k)) :=
    (MachineL.equal_iff _ _ _ _).mp ssz_active_fields_word.equal _ _ hE
  have lA : u64At (fun p => v.mem.read8 p) (lv + 16) < 2 ^ 64 := u64_lt _ _
  have nF : nodeAt m a k < 2 ^ 64 := by unfold nodeAt at o2 ⊢; omega
  obtain ⟨out, A, n, cs, seg, ok, hn, hc, P, inv', hch⟩ := callB eqA ent adm hb (by omega)
    C.auth h.pc listed hN even target (fun _ => rfl) C.chg C.r2
    (show ssz_active_fields_word.bound + 208 ≤ b by show 0 + 208 ≤ b; omega)
    (argRegs3 h.a0 h.a1 h.a2)
    (by
      intro y hy
      simp only [ssz_active_fields_word.args, afArgs, ctxOf, scrCtx, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with h' | h' | h' <;> rw [h']
      · omega
      · exact lA
      · exact nF)
    (by simp only [ssz_active_fields_word.args, List.length_cons, List.length_nil]; omega)
    (fun p hp => by
      rcases hRd p hp with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h'))
    (fun p hp => callW_br ent (by omega) o1 o2 hp)
    C.inv
  obtain ⟨-, rRoot⟩ := hres _ _ P.res
  have keepW : ∀ p, writable m a p → ¬Within (nodeAt m a k) 32 p → out.mem.read8 p = v.mem.read8 p := by
    intro p hw hp
    refine keep_of hch (fun hw' => hp hw') (fun hc' => ?_)
    exfalso; unfold CStack at hc'; simp only [ssz_active_fields_word.bound] at hc'; omega
  obtain ⟨-, -, ⟨-, s8, -⟩, ⟨-, b24, -⟩, hBS, -⟩ := id ent
  have keepB : ∀ p, Within a.branch (branchSize m a.branch) p → ¬Within (nodeAt m a k) 32 p →
      out.mem.read8 p = v.mem.read8 p := fun p hp h1' => keepW p (Or.inl hp) h1'
  have keepS : ∀ p, Within a.scratch (scratchSize m a.scratch) p → ¬Within (nodeAt m a k) 32 p →
      out.mem.read8 p = v.mem.read8 p := fun p hp h1' => keepW p (Or.inr hp) h1'
  have hdr : ∀ j, j + 8 ≤ 24 → u64At (fun p => out.mem.read8 p) (a.branch + j) =
      u64At (fun p => v.mem.read8 p) (a.branch + j) := fun j hj =>
    Ssz.Proofs.Reference.Frame.u64At_same fun t ht => keepB _
      (by unfold Within addr; rw [toNat_of (by omega)]; omega)
      (by unfold Within addr; rw [toNat_of (by omega)]; unfold nodeAt; omega)
  have chgO := P.chg
  have authO := P.auth
  have hK : n ≤ 1 + afBb := by
    have h2 := u64_lt (fun p => v.mem.read8 p) (u64At (fun p => v.mem.read8 p) (lv + 16) + 8)
    have := hn
    simp only [ssz_active_fields_word.stepBound, afArgs, Ssz.Layout.levelAt] at this
    unfold afBb; omega
  refine ⟨out, A, n, cs, seg, ok, hK, ?_, P.pc, ?_, ?_⟩
  · intro c hcs
    rcases hc c hcs with h' | h'
    · rw [h', name_af]; exact (by decide : "ssz_active_fields_word" ∈ spec.callees)
    · exact (by decide : ∀ c ∈ Ssz.Contract.ActiveFieldsWord.spec.callees, c ∈ spec.callees) c h'
  · have K : ∀ x, x ∈ calleeSaved → out.reg x = v.reg x := P.saved
    refine ⟨P.sp.trans C.r2, (K 9 (by decide)).trans C.r9, (K 18 (by decide)).trans C.r18,
      (K 19 (by decide)).trans C.r19, (K 20 (by decide)).trans C.r20, (K 21 (by decide)).trans C.r21,
      (K 22 (by decide)).trans C.r22, (K 23 (by decide)).trans C.r23, (K 24 (by decide)).trans C.r24,
      (K 25 (by decide)).trans C.r25, (K 26 (by decide)).trans C.r26, (K 8 (by decide)).trans C.r8,
      (K 27 (by decide)).trans C.r27, inv', ?_, C.p01, fun hP => ?_, authO, P.placed, chgO, ?_, C.usedLe,
      fun _ => by rw [List.length_append, List.length_singleton, h.alen]; omega, fun _ => ?_⟩
    · rw [show sp1 e + 0x38 = sp1 e + ofN 56 from rfl, frame_word (by omega) P (fun _ => rfl) (by omega)]
      exact C.pass
    · obtain ⟨e1, e2, e3⟩ := C.head hP
      exact ⟨(hdr 8 (by omega)).trans e1, (hdr 16 (by omega)).trans e2, e3⟩
    · exact st_sameS ent C.st fun p hp => keepS p hp fun hn => by
        unfold Within at hp hn; unfold Apart at hBS; omega
    · intro j hj
      rw [List.length_append, List.length_singleton] at hj
      have hl := h.alen
      by_cases hjk : j < acc.length
      · rw [List.getElem_append_left hjk, ← C.nodes rfl j hjk]
        apply Ssz.Proofs.Reference.Frame.rootAt_same
        intro t ht
        have nk := node_fits ent (k := j) (by omega) hbr
        refine keepB _ ?_ ?_
        · unfold Within addr; rw [toNat_of (by omega)]
          have : 32 * (dD m a - 1 - j) + 32 ≤ 32 * dD m a := by omega
          unfold nodeAt; omega
        · unfold Within addr; rw [toNat_of (by omega)]
          have : 32 * (dD m a - 1 - j) = 32 * (dD m a - 1 - k) + 32 * (k - j) := by omega
          unfold nodeAt; omega
      · have hjk' : j = acc.length := by omega
        subst hjk'
        rw [List.getElem_append_right (Nat.le_refl _)]
        simp only [Nat.sub_self, List.getElem_singleton]
        rw [hl]; exact rRoot
  · intro j hj
    exact frame_word (by omega) P (fun _ => rfl) hj

end

end Ssz.RISCV64.ssz_build_proof
