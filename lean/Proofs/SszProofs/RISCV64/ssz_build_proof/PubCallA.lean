import SszProofs.RISCV64.ssz_build_proof.PubCallS2
import SszProofs.RISCV64.ssz_build_proof.CallA
import SszProofs.RISCV64.ssz_build_proof.PubCall

/-! `ssz_build_proof` public trace: the call of `ssz_active_fields_word` with the callee's trace (`callAT`, from
`callA` with `callBT`) and the pair of two such calls. -/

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
open Ssz.Proofs.Reference.CallSite.BuildProofCall (Setup ctxOf LevelState stArgs RangeOut subtreeRoot_call)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)

open Ssz.Reference (subtreeRoot valueLevel walkMixinWord)

open Ssz.Proofs.Reference.CallSite.BuildProofCall (Setup ctxOf LevelState afArgs activeFieldsWord_call)
open Ssz.Proofs.Reference.CallSite.ProgressiveBounds (progStepsP progBody_mono)
open Ssz.Reference (proofSpineRoot)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)
open Ssz.Reference (subtreeRoot valueLevel)

open Ssz.RISCV64 (runCall Event)
open Ssz.RISCV64.MachineL (Admissible)
open Ssz.Proofs.Reference.Frame (AgreeOn SlotAgree)

open Ssz.Proofs.Reference.CallSite.BuildProofCall (Setup ctxOf LevelState afArgs activeFieldsWord_call)
open Ssz.RISCV64 (runCall Event)
open Ssz.RISCV64.MachineL (Admissible)
open Ssz.Proofs.Reference.Frame (AgreeOn SlotAgree)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {lv w i : Nat} {s : SlotRef} {k : Nat}
  {acc : List ByteArray} {N : Nat} {v : CPU}

set_option maxHeartbeats 4000000 in
/-- The call of `ssz_active_fields_word` with the callee's trace (`callAT`). -/
theorem callAT (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hbig : ¬scr m a < nScr m a)
    (h : AtA b e m a lv w i s k acc N v) {rel : Addr}
    (listed : localAt N = some (.base (.jal 1 rel))) (hN : N + 4 ≤ imageSpan) (even : N % 2 = 0)
    (target : ofN N + rel = ofN Image.ssz_active_fields_word.offset) :
    ∃ (out : CPU) (ec : Env) (trace : List Ssz.RISCV64.Event), ec.base = e.base ∧ ec.cpu.reg 2 = sp1 e ∧
      Ssz.RISCV64.MachineL.Admissible Image.ssz_active_fields_word (ssz_active_fields_word.args (afArgs a (fun p => v.mem.read8 p) lv (nodeAt m a k)))
        ssz_active_fields_word.bound (Ssz.Contract.ActiveFieldsWord.spec.readable (fun p => v.mem.read8 p) (afArgs a (fun p => v.mem.read8 p) lv (nodeAt m a k)))
        (Ssz.Contract.ActiveFieldsWord.spec.writable (fun p => v.mem.read8 p) (afArgs a (fun p => v.mem.read8 p) lv (nodeAt m a k)))
        ec (fun p => v.mem.read8 p) ∧
      Ssz.Contract.ActiveFieldsWord.entry (fun p => v.mem.read8 p) (afArgs a (fun p => v.mem.read8 p) lv (nodeAt m a k)) ∧
      Ssz.RISCV64.runCall e.base ec.cpu 0 trace.length = some (out, trace) ∧
      Seg e.base e.cpu.mem v 0 out 0 ([.fetch v.pc 4] ++ Machine.accesses trace) (1 + trace.length)
        (calleeName e.base (routineBase e.base Image.ssz_active_fields_word) :: Machine.calls e.base trace) ∧
      out.pc = v.pc + 4#64 ∧
      Cr b e m a 1 lv w i s (k + 1) (acc ++ [walkMixinWord (descriptorAt m a.type) (refL m a i s)]) out ∧
      (∀ j, j + 8 ≤ 208 → out.mem.read64 (sp1 e + ofN j) = v.mem.read64 (sp1 e + ofN j)) ∧
      (∀ p, writable m a p → ¬Within (nodeAt m a k) 32 p → out.mem.read8 p = v.mem.read8 p) := by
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
  obtain ⟨out, ec, trace, hecb, hecsp, admc, hrun, seg, P, inv', hch⟩ := callBT eqA ent adm hb (by omega)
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
  refine ⟨out, ec, trace, hecb, hecsp.trans C.r2, admc, hE, hrun, seg, P.pc, ?_, ?_, keepW⟩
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

/-- The `Level` bytes are kept when only the node of the branch is written. -/
theorem lvKeepN (ent : entry m a) (adm : Adm b e m a) {used : Nat} {acc : List ByteArray} {u : CPU}
    (h : Cr b e m a 1 lv w i s used acc u) {k : Nat} (hu : k < dD m a) {out : CPU}
    (kw : ∀ p, writable m a p → ¬Within (nodeAt m a k) 32 p → out.mem.read8 p = u.mem.read8 p) :
    ∀ j < 80, out.mem.read8 (addr (lv + j)) = u.mem.read8 (addr (lv + j)) := by
  obtain ⟨-, -, hbr⟩ := h.head rfl
  obtain ⟨o1, o2, o8⟩ := node_fits ent hu hbr
  have bF := (facts ent adm).bF
  obtain ⟨f1, f2, f3⟩ := st_fits ent h.st
  obtain ⟨-, -, ⟨-, s8, sF⟩, ⟨-, b24, -⟩, hBS, -⟩ := id ent
  unfold Fits at sF
  intro j hj
  apply kw _ (wr_range ent (x := lv) (n := 80) (Or.inl ⟨by omega, by omega⟩) j hj)
  intro hw
  unfold Within at hw
  rw [toNat_of (by omega)] at hw
  unfold Apart at hBS
  unfold nodeAt at hw o1 o2
  omega

end


/-- **Two runs of `ssz_active_fields_word`** from memories that agree on its readable bytes have the same
accesses, calls and length. -/
theorem afwSame {e₁ e₂ : Env} {m₁ m₂ : Bytes} {ac : Ssz.Contract.ActiveFieldsWord.Args}
    (ent₁ : Ssz.Contract.ActiveFieldsWord.entry m₁ ac) (ent₂ : Ssz.Contract.ActiveFieldsWord.entry m₂ ac)
    (adm₁ : ssz_active_fields_word.Adm e₁ m₁ ac) (adm₂ : ssz_active_fields_word.Adm e₂ m₂ ac)
    (hb : e₁.base = e₂.base) (agree : ∀ p, Ssz.Contract.ActiveFieldsWord.readable m₁ ac p → m₁ p = m₂ p)
    {n₁ n₂ : Nat} {o₁ o₂ : CPU} {t₁ t₂ : List Event}
    (r₁ : runCall e₁.base e₁.cpu 0 n₁ = some (o₁, t₁)) (r₂ : runCall e₂.base e₂.cpu 0 n₂ = some (o₂, t₂)) :
    MerkleRec.SameT e₁.base t₁ t₂ := by
  obtain ⟨u₁, ⟨evs₁, run₁, acc₁, len₁, calls₁⟩, -, -⟩ := ssz_active_fields_word.run ent₁ adm₁
  obtain ⟨u₂, ⟨evs₂, run₂, acc₂, len₂, calls₂⟩, -, -⟩ := ssz_active_fields_word.run ent₂ adm₂
  have d₂ : runCall e₁.base e₂.cpu 0 n₂ = some (o₂, t₂) := by rw [hb]; exact r₂
  have d₂' : runCall e₁.base e₂.cpu 0 (11 + (13 * ssz_active_fields_word.nrec e₂.cpu.mem ac.node + 1) + 1 + 1) = some (u₂, evs₂) := by
    rw [hb]; exact run₂
  have x₁ := Ssz.RISCV64.runWith_unique r₁ run₁
  have x₂ := Ssz.RISCV64.runWith_unique d₂ d₂'
  simp only [Prod.mk.injEq] at x₁ x₂
  obtain ⟨-, rfl⟩ := x₁
  obtain ⟨-, rfl⟩ := x₂
  obtain ⟨hn, hB, hp⟩ := ssz_active_fields_word.words_agree ent₁ ent₂ adm₁ adm₂ agree
  refine ⟨?_, ?_, ?_⟩
  · show t₁.flatMap (·.1) = t₂.flatMap (·.1)
    rw [acc₁, acc₂]
    unfold ssz_active_fields_word.accRun ssz_active_fields_word.accAll
    rw [hb, hB, hp]
  · have c2 : Machine.calls e₁.base t₂ = [] := by rw [hb]; exact calls₂
    show Machine.calls e₁.base t₁ = Machine.calls e₁.base t₂
    rw [calls₁, c2]
  · rw [len₁, len₂, hn]

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **Two calls of `ssz_active_fields_word`** (pass 1, mixin 2) from two states with the same `Level` bytes. -/
theorem Pr.callA2 (hbig : ¬scr m₁ a < nScr m₁ a) {lv w i : Nat} {s : SlotRef} {k N : Nat}
    {acc₁ acc₂ : List ByteArray} {v₁ v₂ : CPU} (hag : SlotAgree m₁ m₂ a.type i s)
    (h₁ : AtA bound e₁ m₁ a lv w i s k acc₁ N v₁) (h₂ : AtA bound e₂ m₂ a lv w i s k acc₂ N v₂)
    (lvb : LvB lv v₁ v₂) {rel : Addr} (listed : localAt N = some (.base (.jal 1 rel))) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (target : ofN N + rel = ofN Image.ssz_active_fields_word.offset) :
    ∃ o₁ o₂ A n cs, SegP e₁ e₂ v₁ o₁ v₂ o₂ A n cs ∧ o₁.pc = v₁.pc + 4#64 ∧ o₂.pc = v₂.pc + 4#64 ∧
      Cr bound e₁ m₁ a 1 lv w i s (k + 1) (acc₁ ++ [walkMixinWord (descriptorAt m₁ a.type) (refL m₁ a i s)]) o₁ ∧
      Cr bound e₂ m₂ a 1 lv w i s (k + 1) (acc₂ ++ [walkMixinWord (descriptorAt m₁ a.type) (refL m₁ a i s)]) o₂ ∧
      LvB lv o₁ o₂ ∧
      (∀ j, j + 8 ≤ 208 → o₁.mem.read64 (sp1 e₁ + ofN j) = v₁.mem.read64 (sp1 e₁ + ofN j)) ∧
      (∀ j, j + 8 ≤ 208 → o₂.mem.read64 (sp1 e₂ + ofN j) = v₂.mem.read64 (sp1 e₂ + ofN j)) := by
  have hb : 208 ≤ bound := by unfold bound; omega
  have hbig₂ : ¬scr m₂ a < nScr m₂ a := by rw [pr.scr_same, pr.nScr_same]; exact hbig
  obtain ⟨o₁, ec₁, tr₁, heb₁, hsp₁, admc₁, E₁, run₁, g₁, opc₁, cr₁, fk₁, kw₁⟩ :=
    callAT pr.ent₁ pr.adm₁ hb hbig h₁ listed hN even target
  obtain ⟨o₂, ec₂, tr₂, heb₂, hsp₂, admc₂, E₂, run₂, g₂, opc₂, cr₂, fk₂, kw₂⟩ :=
    callAT pr.ent₂ pr.adm₂ hb hbig₂ h₂ listed hN even target
  have hL : refL m₂ a i s = refL m₁ a i s := Ssz.Proofs.Reference.Frame.valueLevel_frame hag
  have hlA : levelAt (fun p => v₂.mem.read8 p) lv = levelAt (fun p => v₁.mem.read8 p) lv := lvb.levelAt.symm
  have eA : afArgs a (fun p => v₂.mem.read8 p) lv (nodeAt m₂ a k) =
      afArgs a (fun p => v₁.mem.read8 p) lv (nodeAt m₁ a k) := by
    unfold afArgs; rw [hlA, pr.nodeAt_same]
  rw [eA] at admc₂ E₂
  obtain ⟨D, X, Z, S, hDB, hZ, hSp⟩ := pr.callMem hbig h₁.cr h₂.cr hag
  have rag : ∀ p, Ssz.Contract.ActiveFieldsWord.readable (fun p => v₁.mem.read8 p)
      (afArgs a (fun p => v₁.mem.read8 p) lv (nodeAt m₁ a k)) p → v₁.mem.read8 p = v₂.mem.read8 p := by
    intro p hp
    rcases hp with hc | hd
    · apply X
      have hc' : Within ((ctxOf a) + 8) 8 p := hc
      unfold Within at hc' ⊢
      unfold ctxOf scrCtx at hc'
      omega
    · have hd' : descriptorBytes (fun p => v₁.mem.read8 p) a.type p := hd
      rw [hDB] at hd'; exact D p hd'
  have SS := afwSame (e₁ := ec₁) (e₂ := ec₂) (m₁ := fun p => v₁.mem.read8 p) (m₂ := fun p => v₂.mem.read8 p)
    (ac := afArgs a (fun p => v₁.mem.read8 p) lv (nodeAt m₁ a k)) E₁ E₂ admc₁ admc₂ (by rw [heb₁, heb₂, pr.base]) rag (by rw [heb₁]; exact run₁) (by rw [heb₂]; exact run₂)
  rw [heb₁] at SS
  have pcs : v₂.pc = v₁.pc := by rw [h₁.pc, h₂.pc, pr.base]
  have P1 := SegP.mk'' g₁ g₂ (by rw [pcs]; rw [SS.1]) (by rw [SS.2.2]) (by rw [pr.base]; exact congrArg _ SS.2.1.symm)
  rw [hL] at cr₂
  rw [Ssz.Proofs.Reference.Frame.walkMixinWord_frame hag] at cr₂
  refine ⟨o₁, o₂, _, _, _, P1, opc₁, opc₂, cr₁, cr₂, ?_, fk₁, fk₂⟩
  intro j hj
  rw [lvKeepN pr.ent₁ pr.adm₁ h₁.cr (k := k) (by have := h₁.cr.usedLe; omega) kw₁ j hj,
    lvKeepN pr.ent₂ pr.adm₂ h₂.cr (k := k) (by have := h₂.cr.usedLe; omega) kw₂ j hj]
  exact lvb j hj

end

end Ssz.RISCV64.ssz_build_proof
