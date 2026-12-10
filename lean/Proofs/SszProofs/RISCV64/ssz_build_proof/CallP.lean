import SszProofs.RISCV64.ssz_build_proof.CallS2
import SszProofs.Reference.CallSiteBuildProof5
import SszProofs.RISCV64.MerkleRecMain

/-! `ssz_build_proof`: the call of `ssz_subtree_root` in pass 1 `ssz_progressive_root`, as one segment (`callP`; copy of `callS`). -/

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
open Ssz.Proofs.Reference.CallSite.BuildProofCall (Setup ctxOf LevelState prArgs RangeOut progressiveRoot_call spineRange_dpLe spineRange_start)
open Ssz.Proofs.Reference.CallSite.ProgressiveBounds (progStepsP progBody_mono)
open Ssz.Reference (proofSpineRoot)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)

open Ssz.Reference (subtreeRoot valueLevel)

local notation "ofN" => BitVec.ofNat 64

theorem name_prog (base : Addr) :
    calleeName base (routineBase base Image.ssz_progressive_root) = "ssz_progressive_root" :=
  calleeName_of base _ (by decide) (by decide) (by decide) (by decide) (by decide)

theorem sbProg_le {mc : Bytes} {ac : Ssz.Contract.ProgressiveRoot.Args} (h : lvP mc ac ≤ 12) : sbProg mc ac ≤ sub12 := by
  have := progBody_mono cst KK (leafStepsP_le cst KK (12 - lvP mc ac) (lvP mc ac) (by omega))
  unfold sbProg sub12
  have e : progStepsP cst KK (lvP mc ac) ≤ progStepsP cst KK 12 := this
  omega

/-- The state at a call of `ssz_progressive_root` of turn `k` in pass 1, range `(lo, dp)` of a spine. -/
structure AtP (b : Nat) (e : Env) (m : Bytes) (a : Args) (lv w i : Nat) (s : SlotRef) (k : Nat)
    (acc : List ByteArray) (lo dp N : Nat) (v : CPU) : Prop where
  cr : Cr b e m a 1 lv w i s (k + 1) acc v
  pc : v.pc = e.base + ofN N
  a0 : v.reg 10 = ofN (a.scratch + 96)
  a1 : v.reg 11 = ofN lv
  a2 : v.reg 12 = sp1 e + 0x20
  a3 : v.reg 13 = ofN w
  a4 : v.reg 14 = ofN (nodeAt m a k)
  loW : v.mem.read64 (sp1 e + 0x20) = ofN lo
  dpW : v.mem.read64 (sp1 e + 0x28) = ofN dp
  lo64 : lo < 2 ^ 64
  hd : (refL m a i s).depth = depthSpine
  hst : Ssz.Contract.L0.SpineStart lo dp
  alen : acc.length = k

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {lv w i : Nat} {s : SlotRef} {k : Nat}
  {acc : List ByteArray} {lo dp N : Nat} {v : CPU}

set_option maxHeartbeats 2000000 in
/-- The call of `ssz_progressive_root`, as one segment. -/
theorem callP (ent : entry m a) (adm : Adm b e m a) (hb : 6688 ≤ b) (hbig : ¬scr m a < nScr m a)
    (h : AtP b e m a lv w i s k acc lo dp N v) {rel : Addr}
    (listed : localAt N = some (.base (.jal 1 rel))) (hN : N + 4 ≤ imageSpan) (even : N % 2 = 0)
    (target : ofN N + rel = ofN Image.ssz_progressive_root.offset) :
    ∃ out A n cs, Seg e.base e.cpu.mem v 0 out 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧ n ≤ 1 + sub12 ∧
      (∀ c ∈ cs, c ∈ spec.callees) ∧ out.pc = v.pc + 4#64 ∧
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
  obtain ⟨out, A, n, cs, seg, ok, hn, hc, P, inv', hch⟩ := callB eqS ent adm (by omega) (by omega)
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
  refine ⟨out, A, n, cs, seg, ok, hn.trans (Nat.add_le_add_left (sbProg_le hlv) 1), ?_, P.pc, ?_, ?_⟩
  · intro c hcs
    rcases hc c hcs with h' | h'
    · rw [h', name_prog]; exact (by decide : "ssz_progressive_root" ∈ spec.callees)
    · exact (by decide : ∀ c ∈ Ssz.Contract.ProgressiveRoot.spec.callees, c ∈ spec.callees) c h'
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

end Ssz.RISCV64.ssz_build_proof
