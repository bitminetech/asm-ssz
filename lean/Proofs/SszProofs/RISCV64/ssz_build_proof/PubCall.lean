import SszProofs.RISCV64.ssz_build_proof.Pass30
import SszProofs.RISCV64.ssz_hash_tree_root.CallT

/-! `ssz_build_proof` public trace: the call step with the callee's trace (`callBT`, from `callTraceI`) and
the call of `ssz_value_level` with its trace (`call1T`). -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt routineBase Routine Event runCall)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeName)
open Ssz.RISCV64.MachineL (EqualAt Admissible)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (Setup ctxOf vlArgs valueLevel_call)

open Ssz.Reference (topSlotRef valueLevel)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- **The call step with its trace** from a state with `Inv`. -/
theorem callBT {Args' : Type} {spec : Ssz.Contract.Spec Args'} {sb : Bytes → Args' → Nat} {r : Routine}
    {argsOf : Args' → List Nat} {bc : Nat} {mc : Bytes} {ac : Args'}
    (eq : EqualAt spec .riscv64 sb (MachineL.machine r argsOf bc spec.readable spec.writable) mc ac)
    (ent : entry m a) (adm : Adm b e m a) (hb : 192 ≤ b) (hs : 144 ≤ scr m a)
    {s : CPU} {N : Nat} {rel : Addr}
    (auth : Auth e.cpu.mem s.mem) (pc : s.pc = e.base + ofN N)
    (listed : localAt N = some (.base (.jal 1 rel))) (hN : N + 4 ≤ imageSpan) (even : N % 2 = 0)
    (target : ofN N + rel = ofN r.offset)
    (mem : ∀ p, s.mem.read8 p = mc p) (chg : Chg b e (writable m a) m s.mem)
    (sp : s.reg 2 = sp1 e) (hbc : bc + 192 ≤ b)
    (args : ∀ i (h : i < (argsOf ac).length), s.reg (BitVec.ofNat 5 (10 + i)) = ofN (argsOf ac)[i])
    (fit : ∀ x ∈ argsOf ac, x < 2 ^ 64) (hlen : (argsOf ac).length ≤ 8)
    (rd : ∀ p, spec.readable mc ac p → readable m a p ∨ writable m a p ∨ Frame e 192 p ∨ Machine.image e p)
    (wr : ∀ p, spec.writable mc ac p → CallW m a p)
    (inv : Inv b e m a s.mem) :
    ∃ (out : CPU) (ec : Env) (trace : List Event), ec.base = e.base ∧ ec.cpu.reg 2 = s.reg 2 ∧
      Admissible r (argsOf ac) bc (spec.readable mc ac) (spec.writable mc ac) ec mc ∧
      runCall e.base ec.cpu 0 trace.length = some (out, trace) ∧
      Seg e.base e.cpu.mem s 0 out 0 ([.fetch s.pc 4] ++ Machine.accesses trace) (1 + trace.length)
        (calleeName e.base (routineBase e.base r) :: Machine.calls e.base trace) ∧
      Post spec b e (writable m a) m 192 bc mc ac s out ∧ Inv b e m a out.mem ∧
      (∀ p, out.mem.read8 p ≠ s.mem.read8 p → spec.writable mc ac p ∨ CStack e 192 bc p) := by
  obtain ⟨out, ec, trace, hec, hecb, admc, hrun, seg, P⟩ := callTraceI eq adm auth pc listed hN even target mem chg
    (by rw [sp, sp1_eq]) hbc (by decide) args fit hlen rd (fun p hp => (wr p hp).1)
  have hch : ∀ p, out.mem.read8 p ≠ s.mem.read8 p → spec.writable mc ac p ∨ CStack e 192 bc p := by
    intro p hp
    by_contra hc
    push_neg at hc
    exact hp ((P.keep p hc.1 hc.2).trans (mem p).symm)
  refine ⟨out, ec, trace, hecb, by rw [hec]; exact jal_reg' _ _ (by decide) (by decide), admc, hrun, seg, P,
    inv.mono ent adm hb hs fun p hp => ?_, hch⟩
  rcases hch p hp with h | h
  · exact Or.inr (wr p h)
  · left; unfold CStack at h; omega

/-- The call of `ssz_value_level` with its trace. -/
theorem call1T (ent : entry m a) (adm : Adm b e m a) (hb : 192 ≤ b) (hbig : ¬scr m a < nScr m a) {P : Nat}
    {u s : CPU} (h : At30 b e m a P u) (st : St Tr e.base u 0x936 (slotWB e m a) (viewV m a e) s) :
    ∃ (out : CPU) (ec : Env) (trace : List Event), ec.base = e.base ∧
      Admissible Image.ssz_value_level (ssz_value_level.args (vlArgs m a (sp1 e).toNat)) ssz_value_level.bound
        (Ssz.Contract.ValueLevel.spec.readable (fun p => s.mem.read8 p) (vlArgs m a (sp1 e).toNat))
        (Ssz.Contract.ValueLevel.spec.writable (fun p => s.mem.read8 p) (vlArgs m a (sp1 e).toNat)) ec
        (fun p => s.mem.read8 p) ∧
      runCall e.base ec.cpu 0 trace.length = some (out, trace) ∧
      Seg e.base e.cpu.mem s 0 out 0 ([.fetch s.pc 4] ++ Machine.accesses trace) (1 + trace.length)
        (calleeName e.base (routineBase e.base Image.ssz_value_level) :: Machine.calls e.base trace) ∧
      Ssz.Contract.ValueLevel.entry (fun p => s.mem.read8 p) (vlArgs m a (sp1 e).toNat) ∧
      Inv b e m a s.mem ∧
      slotAt (fun p => s.mem.read8 p) (sp1 e).toNat = topSlotRef m a.type a.value ∧
      Post Ssz.Contract.ValueLevel.spec b e (writable m a) m 192 0 (fun p => s.mem.read8 p)
        (vlArgs m a (sp1 e).toNat) s out ∧ Inv b e m a out.mem ∧
      (∀ p, out.mem.read8 p ≠ s.mem.read8 p → Within (a.scratch + 160) 96 p) ∧
      HoldsLevel (fun p => out.mem.read8 p) (a.scratch + scrLevel)
        (valueLevel (descriptorAt m a.type) m (descriptorAt m a.type).root
          (Ssz.Proofs.Reference.MerkleLinks.topSlot m a.type a.value)) := by
  have F := facts ent adm
  have hv := ent.1.1
  have hs := big_scr hv hbig
  have sF := F.sF
  have big : b ≤ (e.cpu.reg 2).toNat := by have := F.sp; omega
  have h1 := sp1_toNat (e := e) (by omega)
  have hsm : s.mem = writes u.mem (slotWB e m a) := st.mem
  have inv : Inv b e m a s.mem := by
    rw [hsm]
    refine h.inv.frame ent adm hb (by omega) fun w hw => ?_
    simp only [slotWB, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨8, by omega, rfl⟩
    · exact ⟨16, by omega, rfl⟩
  have chg : Chg b e (writable m a) m s.mem := by
    rw [hsm]; exact Chg.writesW h.chg fun w hw i hi => Or.inl (slotWB_stack adm hb w hw i hi)
  have auth : Auth e.cpu.mem s.mem := LocalCallL.Auth.trans h.auth st.auth
  have hSet := inv.setup ent adm hbig
  have hslot : slotAt (fun p => s.mem.read8 p) (sp1 e).toNat = topSlotRef m a.type a.value := by
    rw [hsm]; exact slotTop ent adm hb u.mem
  have spA := F.spA
  have spR := F.sp
  have slotStk : ∀ p, Within (sp1 e).toNat 32 p → Machine.stack b e p := fun p hp =>
    frame_stack (by omega) (frame_in (by omega) (j := 0) (n := 32) (by omega) (by rw [Nat.add_zero]; exact hp))
  have sA := F.sA
  obtain ⟨hE, hres, hRd, hWr⟩ := valueLevel_call (slot := (sp1 e).toNat) ent hSet (big_root hv hbig) (by rw [h1]; omega)
    (by unfold Fits; rw [h1]; omega)
    (by
      apply apart_of_disj (by omega) (by omega) (by rw [h1]; omega) sF
      intro p h1' h2'
      exact (adm.stackApart p (slotStk p h1')).2.2 (Or.inr h2'))
    hslot
  have eqV : EqualAt Ssz.Contract.ValueLevel.spec .riscv64 ssz_value_level.stepBound
      (MachineL.machine Image.ssz_value_level ssz_value_level.args ssz_value_level.bound
        Ssz.Contract.ValueLevel.spec.readable Ssz.Contract.ValueLevel.spec.writable) (fun p => s.mem.read8 p)
      (vlArgs m a (sp1 e).toNat) :=
    (MachineL.equal_iff _ _ _ _).mp ssz_value_level.equal _ _ hE
  have ndF := nd_lt hv
  have hsp : sp1 e = ofN (sp1 e).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨out, ec, trace, hecb, -, admc, hrun, seg, P, inv', hch⟩ := callBT eqV ent adm hb (by omega) auth st.pc Listed.at_c6
    (by imgB) (by decide) (by decide) (fun _ => rfl) chg (st.known 2 _ rfl)
    (by unfold ssz_value_level.bound; omega)
    (ssz_hash_tree_root.argRegs4 (by rw [st.known 10 _ rfl]; rfl)
      (by rw [st.known 11 _ rfl]; show ofN (nd m a) = ofN ((descriptorAt m a.type).nodeAddr (descriptorAt m a.type).root)
          rw [nodeAddr_eq])
      (by rw [st.known 12 _ rfl]; exact hsp) (by rw [st.known 13 _ rfl]; rfl))
    (by
      intro x hx
      simp only [ssz_value_level.args, vlArgs, ctxOf, scrCtx, scrLevel, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with h | h | h | h <;> rw [h]
      · omega
      · rw [nodeAddr_eq]; exact ndF
      · exact (sp1 e).isLt
      · omega)
    (by simp only [ssz_value_level.args, List.length_cons, List.length_nil]; omega)
    (fun p hp => by
      rcases hRd p hp with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (frame_in (by omega) (j := 0) (n := 32) (by omega)
          (by rw [Nat.add_zero]; exact h))))
      · exact Or.inr (Or.inr (Or.inr (zero_image adm inv h))))
    (fun p hp => callW_scr ent (x := a.scratch + scrLevel) (n := levelSize) (by unfold scrLevel; omega)
      (by unfold scrLevel levelSize; unfold scr at hs; unfold scratchSize; omega) hp)
    inv
  refine ⟨out, ec, trace, hecb, admc, hrun, seg, hE, inv, hslot, P, inv', ?_, (hres _ _ P.res).2⟩
  intro p hp
  rcases hch p hp with h | h
  · exact h
  · exfalso; unfold CStack at h; have : ssz_value_level.bound = 0 := rfl; omega

end

end Ssz.RISCV64.ssz_build_proof
