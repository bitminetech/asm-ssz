import SszProofs.RISCV64.ssz_build_proof.PubCallS2
import SszProofs.RISCV64.ssz_build_proof.CallP
import SszProofs.RISCV64.ssz_build_proof.PubCall

/-! `ssz_build_proof` public trace: the call of `ssz_progressive_root` with the callee's trace (`callPT`, from
`callP` with `callBT`). -/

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

open Ssz.Reference (subtreeRoot valueLevel)

open Ssz.Proofs.Reference.CallSite.BuildProofCall (Setup ctxOf LevelState prArgs RangeOut progressiveRoot_call spineRange_dpLe spineRange_start)
open Ssz.Proofs.Reference.CallSite.ProgressiveBounds (progStepsP progBody_mono)
open Ssz.Reference (proofSpineRoot)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)
open Ssz.Reference (subtreeRoot valueLevel)

open Ssz.RISCV64 (runCall Event)
open Ssz.RISCV64.MachineL (Admissible)
open Ssz.Proofs.Reference.Frame (AgreeOn SlotAgree)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {lv w i : Nat} {s : SlotRef} {k : Nat}
  {acc : List ByteArray} {lo dp N : Nat} {v : CPU}

set_option maxHeartbeats 2000000 in
/-- The call of `ssz_progressive_root` with the callee's trace (`callPT`). -/
theorem callPT (ent : entry m a) (adm : Adm b e m a) (hb : 6688 ≤ b) (hbig : ¬scr m a < nScr m a)
    (h : AtP b e m a lv w i s k acc lo dp N v) {rel : Addr}
    (listed : localAt N = some (.base (.jal 1 rel))) (hN : N + 4 ≤ imageSpan) (even : N % 2 = 0)
    (target : ofN N + rel = ofN Image.ssz_progressive_root.offset) :
    ∃ (out : CPU) (ec : Env) (trace : List Ssz.RISCV64.Event), ec.base = e.base ∧ ec.cpu.reg 2 = sp1 e ∧
      Ssz.RISCV64.MachineL.Admissible Image.ssz_progressive_root (Prog.args (prArgs a lv w ((sp1 e).toNat + 32) (nodeAt m a k) i s))
        6480 (Ssz.Contract.ProgressiveRoot.spec.readable (fun p => v.mem.read8 p) (prArgs a lv w ((sp1 e).toNat + 32) (nodeAt m a k) i s))
        (Ssz.Contract.ProgressiveRoot.spec.writable (fun p => v.mem.read8 p) (prArgs a lv w ((sp1 e).toNat + 32) (nodeAt m a k) i s))
        ec (fun p => v.mem.read8 p) ∧
      Ssz.Contract.ProgressiveRoot.entry (fun p => v.mem.read8 p) (prArgs a lv w ((sp1 e).toNat + 32) (nodeAt m a k) i s) ∧
      lvP (fun p => v.mem.read8 p) (prArgs a lv w ((sp1 e).toNat + 32) (nodeAt m a k) i s) ≤ 12 ∧
      Ssz.RISCV64.runCall e.base ec.cpu 0 trace.length = some (out, trace) ∧
      Seg e.base e.cpu.mem v 0 out 0 ([.fetch v.pc 4] ++ Machine.accesses trace) (1 + trace.length)
        (calleeName e.base (routineBase e.base Image.ssz_progressive_root) :: Machine.calls e.base trace) ∧
      out.pc = v.pc + 4#64 ∧
      Cr b e m a 1 lv w i s (k + 1) (acc ++ [proofSpineRoot (descriptorAt m a.type) m (refL m a i s) lo dp]) out ∧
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
  have lo64 := h.lo64
  have C := h.cr
  have hSet := C.inv.setup ent adm hbig
  obtain ⟨f1, f2, f3⟩ := st_fits ent C.st
  have hwE := C.st.wEnd
  have hk : k < dD m a := by have := C.usedLe; omega
  obtain ⟨-, -, hbr⟩ := C.head rfl
  obtain ⟨o1, o2, o8⟩ := node_fits ent hk hbr
  have rStk : ∀ p, Within ((sp1 e).toNat + 32) 16 p → Machine.stack b e p := fun p hp =>
    frame_stack (by omega) (frame_in (by omega) (j := 32) (n := 16) (by omega) hp)
  obtain ⟨d1, d2, d3, -, -⟩ := lvF C.st
  have dpl : (refL m a i s).depth < 2 ^ 64 := (refL_lt C.st).1
  have dpP : dp < 2 ^ 64 := by obtain ⟨k', hk', hk2, _⟩ := h.hst; omega
  have hdU : (levelAt (fun p => v.mem.read8 p) lv).depth = depthSpine := by
    show u64At _ (lv + 40) = _; rw [d3]; exact h.hd
  have RO : RangeOut m (fun p => v.mem.read8 p) a lv ((sp1 e).toNat + 32) (nodeAt m a k) lo dp := by
    refine ⟨by rw [h1]; omega, by unfold Fits; rw [h1]; omega, ?_, ?_, ⟨h.lo64, ?_⟩, ⟨dpP, ?_⟩, ?_, spineRange_start hdU h.hst,
      o8, o1, o2⟩
    · apply apart_of_disj (by omega) (by omega) (by rw [h1]; omega) sF
      intro p h1' h2'
      exact (adm.stackApart p (rStk p h1')).2.2 (Or.inr h2')
    · apply apart_of_disj (by omega) (by have := F.b24; omega) (by rw [h1]; omega) bF
      intro p h1' h2'
      exact (adm.stackApart p (rStk p h1')).2.2 (Or.inl h2')
    · rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ v.mem (fun _ => rfl), sp20 (by omega) (by omega)]
      rw [show sp1 e + ofN 32 = sp1 e + 0x20 from rfl, h.loW, toNat_of h.lo64]
    · rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ v.mem (fun _ => rfl), Nat.add_assoc, sp20 (by omega) (by omega)]
      rw [show sp1 e + ofN (32 + 8) = sp1 e + 0x28 from rfl, h.dpW, toNat_of dpP]
    · exact spineRange_dpLe hdU h.hst
  have hz : ctxZero (fun p => v.mem.read8 p) (ctxOf a) = (ssz_hash_tree_root.zv e.base).toNat := by
    unfold ctxZero ctxOf scrCtx
    rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega, C.inv.ctx.zero, zvB_eq]
  obtain ⟨hE, hres, hRd, hWr⟩ := progressiveRoot_call ent hSet (big_root hv hbig) C.st RO
    (by rw [hz]; exact ssz_hash_tree_root.zv_al adm) hdU h.hst
  have dAg : Ssz.Proofs.Reference.Frame.AgreeOn (descriptorBytes m a.type) m (fun p => v.mem.read8 p) :=
    fun p hp => C.inv.keep p (Or.inl (Or.inl hp))
  have hlv : lvP (fun p => v.mem.read8 p) (prArgs a lv w ((sp1 e).toNat + 32) (nodeAt m a k) i s) ≤ 12 := by
    show levelsOf (descriptorAt (fun p => v.mem.read8 p) a.type) i ≤ 12
    rw [levelsOf_agree hv dAg]; exact C.st.lev
  have eqS : EqualAt Ssz.Contract.ProgressiveRoot.spec .riscv64 sbProg
      (MachineL.machine Image.ssz_progressive_root Prog.args 6480 Ssz.Contract.ProgressiveRoot.spec.readable
        Ssz.Contract.ProgressiveRoot.spec.writable) (fun p => v.mem.read8 p)
      (prArgs a lv w ((sp1 e).toNat + 32) (nodeAt m a k) i s) :=
    MerkleRecMain.prog_tight hE (by unfold MerkleRec.tP; omega) (by
      show 6480 ≤ Ssz.Contract.L0.recursiveStack .riscv64
      have : Ssz.Contract.L0.recursiveStack .riscv64 = 6720 := by decide
      omega)
  have nF : nodeAt m a k < 2 ^ 64 := by unfold nodeAt at o2 ⊢; omega
  obtain ⟨out, ec, trace, hecb, hecsp, admc, hrun, seg, P, inv', hch⟩ := callBT eqS ent adm (by omega) (by omega)
    C.auth h.pc listed hN even target (fun _ => rfl) C.chg C.r2 (by omega)
    (argRegs5 (by rw [h.a0]; rfl) h.a1
      (by rw [h.a2]; show sp1 e + 0x20 = ofN ((sp1 e).toNat + 32); rw [sp20 (by omega) (by omega)]; rfl) h.a3 h.a4)
    (by
      intro x hx
      simp only [Prog.args, prArgs, ctxOf, scrCtx, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h' | h' | h' | h' | h' <;> rw [h']
      · omega
      · omega
      · rw [h1]; omega
      · omega
      · exact nF)
    (by simp only [Prog.args, List.length_cons, List.length_nil]; omega)
    (fun p hp => by
      rcases hRd p hp with h' | h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl (frame_in (by omega) (j := 32) (n := 16) (by omega) h')))
      · exact Or.inr (Or.inr (Or.inr (zero_image adm C.inv h'))))
    (fun p hp => (sub_wr ent hbig hSet C.st (r := (sp1 e).toNat + 32) o1 o2 hp).1)
    C.inv
  obtain ⟨-, rRoot, rWalk, rWork⟩ := hres _ _ P.res
  -- bytes outside the callee's writes keep their values
  have keepW : ∀ p, writable m a p → ¬Within (nodeAt m a k) 32 p → ¬Within a.scratch (scratchSize m a.scratch) p →
      out.mem.read8 p = v.mem.read8 p := by
    intro p hw h1' h2'
    refine keep_of hch (fun hw' => ?_) (fun hc' => ?_)
    · rcases (sub_wr ent hbig hSet C.st (r := (sp1 e).toNat + 32) o1 o2 hw').2 with h3 | h3
      · exact h1' h3
      · exact h2' h3
    · unfold CStack at hc'
      exact (adm.stackApart p ⟨by omega, by omega⟩).2.2 hw
  obtain ⟨-, -, ⟨-, s8, -⟩, ⟨-, b24, -⟩, hBS, -⟩ := id ent
  have keepB : ∀ p, Within a.branch (branchSize m a.branch) p → ¬Within (nodeAt m a k) 32 p →
      out.mem.read8 p = v.mem.read8 p := fun p hp h1' =>
    keepW p (Or.inl hp) h1' (fun h2' => by unfold Within at hp h2'; unfold Apart at hBS; omega)
  have hdr : ∀ j, j + 8 ≤ 24 → u64At (fun p => out.mem.read8 p) (a.branch + j) =
      u64At (fun p => v.mem.read8 p) (a.branch + j) := fun j hj =>
    Ssz.Proofs.Reference.Frame.u64At_same fun t ht => keepB _
      (by unfold Within addr; rw [toNat_of (by omega)]; omega)
      (by unfold Within addr; rw [toNat_of (by omega)]; omega)
  have chgO := P.chg
  have authO := P.auth
  refine ⟨out, ec, trace, hecb, hecsp.trans C.r2, admc, hE, hlv, hrun, seg, P.pc, ?_, ?_⟩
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
    · exact ⟨C.st.lvLo, C.st.wEq, C.st.w8, by rw [rWork]; exact C.st.wEnd, by rw [rWork]; exact C.st.need,
        ⟨C.st.level.1, rWalk⟩, C.st.sub, C.st.lev⟩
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


/-- **The callee fact (progressive)**: `ssz_progressive_root` at the tight bound has the same trace and the
same final `Level` bytes in two runs whose entry memories agree on `RdP`. -/
def ProgFin : Prop :=
  ∀ (m₁ m₂ : Bytes) (ac : Ssz.Contract.ProgressiveRoot.Args) (e₁ e₂ : Env),
    Ssz.Contract.ProgressiveRoot.entry m₁ ac → Ssz.Contract.ProgressiveRoot.entry m₂ ac → lvP m₁ ac ≤ 12 →
    Admissible Image.ssz_progressive_root (Prog.args ac) 6480 (Ssz.Contract.ProgressiveRoot.spec.readable m₁ ac)
      (Ssz.Contract.ProgressiveRoot.spec.writable m₁ ac) e₁ m₁ →
    Admissible Image.ssz_progressive_root (Prog.args ac) 6480 (Ssz.Contract.ProgressiveRoot.spec.readable m₂ ac)
      (Ssz.Contract.ProgressiveRoot.spec.writable m₂ ac) e₂ m₂ →
    e₁.base = e₂.base → e₁.cpu.reg 2 = e₂.cpu.reg 2 → (∀ p, RdP m₁ ac p → m₁ p = m₂ p) →
    ∀ (n₁ n₂ : Nat) (o₁ o₂ : CPU) (t₁ t₂ : List Event),
      runCall e₁.base e₁.cpu 0 n₁ = some (o₁, t₁) → runCall e₂.base e₂.cpu 0 n₂ = some (o₂, t₂) →
      SameT e₁.base t₁ t₂ ∧ ∀ p, Within ac.level 80 p → o₁.mem.read8 p = o₂.mem.read8 p

theorem progFin : ProgFin := by
  intro m₁ m₂ ac e₁ e₂ ent₁ ent₂ hl adm₁ adm₂ hb hsp ag n₁ n₂ o₁ o₂ t₁ t₂ r₁ r₂
  have P : PubP 6480 m₁ ac :=
    (qp_all Ssz.RISCV64.ssz_level_root.rootStep Ssz.RISCV64.ssz_progressive_root.progStep
      Ssz.RISCV64.ssz_subtree_root.subStep Ssz.RISCV64.ssz_level_leaf.leafStep
      Ssz.RISCV64.ssz_level_root.pub MerkleRec.prog_pub MerkleRec.sub_pub MerkleRec.leaf_pub (muP m₁ ac + 1)).2.1
      m₁ ac 6480 ent₁ (Nat.lt_succ_self _) (by unfold MerkleRec.tP; omega) (by
        show 6480 ≤ Ssz.Contract.L0.recursiveStack .riscv64
        have : Ssz.Contract.L0.recursiveStack .riscv64 = 6720 := by decide
        omega)
  exact P m₂ e₁ e₂ ent₂ adm₁ adm₂ hb hsp ag n₁ n₂ o₁ o₂ t₁ t₂ r₁ r₂

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {lv w i : Nat} {s : SlotRef} {k : Nat}
  {acc : List ByteArray} {lo dp N : Nat} {v : CPU}

/-- The range words of a call state hold `lo` and `dp`. -/
theorem AtP.range (adm : Adm b e m a) (hb : 208 ≤ b) (h : AtP b e m a lv w i s k acc lo dp N v) :
    u64At (fun p => v.mem.read8 p) ((sp1 e).toNat + 32) = lo ∧
      u64At (fun p => v.mem.read8 p) ((sp1 e).toNat + 32 + 8) = dp := by
  have big : 208 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hdp : dp < 2 ^ 64 := by obtain ⟨k', hk', hk2, _⟩ := h.hst; omega
  constructor
  · rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ v.mem (fun _ => rfl), sp20 big (by omega)]
    rw [show sp1 e + ofN 32 = sp1 e + 0x20 from rfl, h.loW, toNat_of h.lo64]
  · rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ v.mem (fun _ => rfl), Nat.add_assoc, sp20 big (by omega)]
    rw [show sp1 e + ofN (32 + 8) = sp1 e + 0x28 from rfl, h.dpW, toNat_of hdp]

end

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **Two calls of `ssz_progressive_root`** (pass 1) from two states with the same `Level` bytes: one access
list, and the same `Level` bytes after. -/
theorem Pr.callP2 (hbig : ¬scr m₁ a < nScr m₁ a) {lv w i : Nat} {s : SlotRef} {k lo dp N : Nat}
    {acc₁ acc₂ : List ByteArray} {v₁ v₂ : CPU} (hag : SlotAgree m₁ m₂ a.type i s)
    (h₁ : AtP bound e₁ m₁ a lv w i s k acc₁ lo dp N v₁) (h₂ : AtP bound e₂ m₂ a lv w i s k acc₂ lo dp N v₂)
    (lvb : LvB lv v₁ v₂) {rel : Addr} (listed : localAt N = some (.base (.jal 1 rel))) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (target : ofN N + rel = ofN Image.ssz_progressive_root.offset) :
    ∃ o₁ o₂ A n cs, SegP e₁ e₂ v₁ o₁ v₂ o₂ A n cs ∧ o₁.pc = v₁.pc + 4#64 ∧ o₂.pc = v₂.pc + 4#64 ∧
      Cr bound e₁ m₁ a 1 lv w i s (k + 1) (acc₁ ++ [proofSpineRoot (descriptorAt m₁ a.type) m₁ (refL m₁ a i s) lo dp]) o₁ ∧
      Cr bound e₂ m₂ a 1 lv w i s (k + 1) (acc₂ ++ [proofSpineRoot (descriptorAt m₁ a.type) m₁ (refL m₁ a i s) lo dp]) o₂ ∧ LvB lv o₁ o₂ ∧
      (∀ j, j + 8 ≤ 208 → o₁.mem.read64 (sp1 e₁ + ofN j) = v₁.mem.read64 (sp1 e₁ + ofN j)) ∧
      (∀ j, j + 8 ≤ 208 → o₂.mem.read64 (sp1 e₂ + ofN j) = v₂.mem.read64 (sp1 e₂ + ofN j)) := by
  have hb : 6688 ≤ bound := by unfold bound; omega
  have hb' : 208 ≤ bound := by omega
  have hbig₂ : ¬scr m₂ a < nScr m₂ a := by rw [pr.scr_same, pr.nScr_same]; exact hbig
  obtain ⟨o₁, ec₁, tr₁, heb₁, hsp₁, admc₁, E₁, hl₁, run₁, g₁, opc₁, cr₁, fk₁⟩ :=
    callPT pr.ent₁ pr.adm₁ hb hbig h₁ listed hN even target
  obtain ⟨o₂, ec₂, tr₂, heb₂, hsp₂, admc₂, E₂, hl₂, run₂, g₂, opc₂, cr₂, fk₂⟩ :=
    callPT pr.ent₂ pr.adm₂ hb hbig₂ h₂ listed hN even target
  have eA : prArgs a lv w ((sp1 e₂).toNat + 32) (nodeAt m₂ a k) i s =
      prArgs a lv w ((sp1 e₁).toNat + 32) (nodeAt m₁ a k) i s := by rw [pr.sp1_same, pr.nodeAt_same]
  rw [eA] at admc₂ E₂
  obtain ⟨D, X, Z, S, hDB, hZ, hSp⟩ := pr.callMem hbig h₁.cr h₂.cr hag
  obtain ⟨r1, r2⟩ := h₁.range pr.adm₁ hb'
  obtain ⟨q1, q2⟩ := h₂.range pr.adm₂ hb'
  rw [pr.sp1_same] at q1 q2
  have rag : ∀ p, RdP (fun p => v₁.mem.read8 p) (prArgs a lv w ((sp1 e₁).toNat + 32) (nodeAt m₁ a k) i s) p →
      v₁.mem.read8 p = v₂.mem.read8 p := by
    intro p hp
    rcases hp with (hd | hc | hz) | hl | hr | hs
    · have hd' : descriptorBytes (fun p => v₁.mem.read8 p) a.type p := hd
      rw [hDB] at hd'; exact D p hd'
    · exact X p hc.1
    · have hz' : Within (ssz_hash_tree_root.zv e₁.base).toNat (65 * 32) p := by rw [← hZ]; exact hz
      exact Z p hz'
    · obtain ⟨j, hj, rfl⟩ := ssz_subtree_root.within_eq' (show Within lv 80 p from hl)
      exact lvb j hj
    · obtain ⟨j, hj, rfl⟩ := ssz_subtree_root.within_eq' (show Within ((sp1 e₁).toNat + 32) 16 p from hr)
      by_cases hj8 : j < 8
      · exact byte_of_u64eq (A := (sp1 e₁).toNat + 32) (r1.trans q1.symm) j hj8
      · have := byte_of_u64eq (A := (sp1 e₁).toNat + 32 + 8) (r2.trans q2.symm) (j - 8) (by omega)
        rwa [show (sp1 e₁).toNat + 32 + 8 + (j - 8) = (sp1 e₁).toNat + 32 + j by omega] at this
    · have hs' : Ssz.Contract.L0.slotSpan (descriptorAt (fun p => v₁.mem.read8 p) a.type) (fun p => v₁.mem.read8 p) i s p :=
        hs
      rw [hSp] at hs'; exact S p hs'
  obtain ⟨SA, LF⟩ := progFin _ _ _ ec₁ ec₂ E₁ E₂ hl₁ admc₁ admc₂ (by rw [heb₁, heb₂, pr.base])
    (by rw [hsp₁, hsp₂, pr.sp1_same]) rag _ _ _ _ _ _ (by rw [heb₁]; exact run₁) (by rw [heb₂]; exact run₂)
  rw [heb₁] at SA
  obtain ⟨A1, C1, L1⟩ := SA
  have pcs : v₂.pc = v₁.pc := by rw [h₁.pc, h₂.pc, pr.base]
  have P1 := SegP.mk'' g₁ g₂ (by rw [pcs, A1]) (by rw [L1]) (by rw [pr.base, C1])
  have hL : refL m₂ a i s = refL m₁ a i s := Ssz.Proofs.Reference.Frame.valueLevel_frame hag
  have hLO : Ssz.Contract.L0.LevelOf (descriptorAt m₁ a.type) m₁ i s
      (Ssz.Reference.valueLevel (descriptorAt m₁ a.type) m₁ i s) := ⟨hag.slot, Or.inl rfl⟩
  rw [hL, Ssz.Proofs.Reference.Frame.proofSpineRoot_frame hag hLO] at cr₂
  exact ⟨o₁, o₂, _, _, _, P1, opc₁, opc₂, cr₁, cr₂, fun j hj => LF _ (by
    obtain ⟨f1, f2, f3⟩ := st_fits pr.ent₁ h₁.cr.st
    have sF := (facts pr.ent₁ pr.adm₁).sF
    unfold Fits at sF
    unfold scr at sF
    unfold scratchSize at f3
    show Within lv 80 (addr (lv + j))
    unfold Within addr; rw [toNat_of (by omega)]; omega), fk₁, fk₂⟩


end

end Ssz.RISCV64.ssz_build_proof
