import SszProofs.RISCV64.ssz_build_proof.PubCallS2
import SszProofs.RISCV64.ssz_build_proof.NextC2
import SszProofs.RISCV64.ssz_build_proof.PubCall
import SszProofs.RISCV64.ssz_child_level.PubNarrow

/-! `ssz_build_proof` public trace: the call of `ssz_child_level` with the callee's trace (`callCT`, from
`callC` with `callBT`), the pair of two such calls (`Pr.callC2`, from `pubNNw`), and the child `Level`
(`child_post`, the block after the call, from `child_step`). -/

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
open Ssz.Proofs.Reference.CallSite.BuildProofCall (Setup ctxOf LevelState clArgs childLevel_call)
open Ssz.Reference (valueLevel childLevel)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {q : Nat} {v : CPU}

set_option maxHeartbeats 4000000 in
/-- The call of `ssz_child_level` with the callee's trace (`callCT`). -/
theorem callCT (ent : entry m a) (adm : Adm b e m a) (hb : 336 ≤ b) (hbig : ¬scr m a < nScr m a)
    (h : AtC b e m a P lv w i s used acc q v) :
    ∃ (out : CPU) (ec : Env) (trace : List Ssz.RISCV64.Event), ec.base = e.base ∧ ec.cpu.reg 2 = sp1 e ∧
      Ssz.RISCV64.MachineL.Admissible Image.ssz_child_level (ssz_child_level.args (clArgs a lv w ((sp1 e).toNat + 48) i s))
        ssz_child_level.bound (Ssz.Contract.ChildLevel.spec.readable (fun p => v.mem.read8 p) (clArgs a lv w ((sp1 e).toNat + 48) i s))
        (Ssz.Contract.ChildLevel.spec.writable (fun p => v.mem.read8 p) (clArgs a lv w ((sp1 e).toNat + 48) i s))
        ec (fun p => v.mem.read8 p) ∧
      Ssz.Contract.ChildLevel.entry (fun p => v.mem.read8 p) (clArgs a lv w ((sp1 e).toNat + 48) i s) ∧
      Ssz.RISCV64.runCall e.base ec.cpu 0 trace.length = some (out, trace) ∧
      Seg e.base e.cpu.mem v 0 out 0 ([.fetch v.pc 4] ++ Machine.accesses trace) (1 + trace.length)
        (calleeName e.base (routineBase e.base Image.ssz_child_level) :: Machine.calls e.base trace) ∧
      out.pc = v.pc + 4#64 ∧ (∀ x ∈ calleeSaved, out.reg x = v.reg x) ∧
      out.reg 2 = v.reg 2 ∧ Inv b e m a out.mem ∧ Auth e.cpu.mem out.mem ∧ Placed e.base out.mem ∧
      Chg b e (writable m a) m out.mem ∧
      (∀ p, out.mem.read8 p ≠ v.mem.read8 p → writable m a p → Within (w + 8) 96 p ∨ Within (lv + 64) 16 p) ∧
      (∀ k, k + 8 ≤ 208 → out.mem.read64 (sp1 e + ofN k) = v.mem.read64 (sp1 e + ofN k)) ∧
      (Reference.childGap (descriptorAt m a.type) (levelAt (fun p => v.mem.read8 p) lv) q = true →
        out.reg 10 = ofN 0x1b) ∧
      (Reference.childGap (descriptorAt m a.type) (levelAt (fun p => v.mem.read8 p) lv) q = false →
        out.reg 10 = 0 ∧ HoldsLevel (fun p => out.mem.read8 p) (w + 8)
          (childLevel (descriptorAt m a.type) m (levelAt (fun p => v.mem.read8 p) lv) q).1) := by
  have F := facts ent adm
  have hv := ent.1.1
  have hs := big_scr hv hbig
  have big : b ≤ (e.cpu.reg 2).toNat := by have := F.sp; omega
  have h1 := sp1_toNat (e := e) (by omega)
  have spA := F.spA
  have sF := F.sF
  obtain ⟨k1, k2, k3, k4, k5, k6⟩ := scr_facts ent adm hbig
  have C := h.cr
  have hSet := C.inv.setup ent adm hbig
  obtain ⟨f1, f2, f3⟩ := st_fits ent C.st
  obtain ⟨d1, d2, -, -, -⟩ := lvF C.st
  have hmode : (levelAt (fun p => v.mem.read8 p) lv).mode ≠ modePacked := by
    show u64At _ lv ≠ 0; rw [d1]; exact h.hm
  have hq : q < (levelAt (fun p => v.mem.read8 p) lv).count := by
    show q < u64At _ (lv + 8); rw [d2]; exact h.hq
  have hwc := work_room ent C.st hmode hq
  have hwE := C.st.wEnd
  have xStk : ∀ p, Within ((sp1 e).toNat + 48) 8 p → Machine.stack b e p := fun p hp =>
    frame_stack (by omega) (frame_in (by omega) (j := 48) (n := 8) (by omega) hp)
  obtain ⟨hE, hres, hRd, hWr⟩ := childLevel_call (x := (sp1 e).toNat + 48) (q := q) ent hSet (big_root hv hbig) C.st
    (by rw [h1]; omega) (by unfold Fits; rw [h1]; omega)
    (by
      apply apart_of_disj (by omega) (by omega) (by rw [h1]; omega) sF
      intro p h1' h2'
      exact (adm.stackApart p (xStk p h1')).2.2 (Or.inr h2'))
    ⟨h.q64, by rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ v.mem (fun _ => rfl), sp20 (by omega) (by omega)]
               show (v.mem.read64 (sp1 e + 0x30)).toNat = q
               rw [h.qW, toNat_of h.q64]⟩
    hmode hq hwc
  have eqC : EqualAt Ssz.Contract.ChildLevel.spec .riscv64 ssz_child_level.stepBound
      (MachineL.machine Image.ssz_child_level ssz_child_level.args ssz_child_level.bound
        Ssz.Contract.ChildLevel.spec.readable Ssz.Contract.ChildLevel.spec.writable) (fun p => v.mem.read8 p)
      (clArgs a lv w ((sp1 e).toNat + 48) i s) :=
    (MachineL.equal_iff _ _ _ _).mp ssz_child_level.equal _ _ hE
  have wr : ∀ p, Ssz.Contract.ChildLevel.writable (fun p => v.mem.read8 p) (clArgs a lv w ((sp1 e).toNat + 48) i s) p →
      CallW m a p ∧ (Within (w + 8) 96 p ∨ Within (lv + 64) 16 p) := by
    intro p hp
    rcases hp with hp | hp
    · have hp' : Within (w + 8) levelSize p := hp
      exact ⟨callW_scr ent (by omega) (by unfold levelSize; omega) hp', Or.inl hp'⟩
    · have hp' : Within (lv + 64) 16 p := hp
      exact ⟨callW_scr ent (by omega) (by omega) hp', Or.inr hp'⟩
  obtain ⟨out, ec, trace, hecb, hecsp, admc, hrun, seg, P1, inv', hch⟩ := callBT eqC ent adm (by omega) (by omega)
    C.auth h.pc Listed.at_244 (by imgB) (by decide) (by decide) (fun _ => rfl) C.chg C.r2
    (by unfold ssz_child_level.bound; omega)
    (ssz_hash_tree_root.argRegs4 (by rw [h.a0]; rfl) h.a1
      (by rw [h.a2]; show sp1 e + 0x30 = ofN ((sp1 e).toNat + 48); rw [sp20 (by omega) (by omega)]; rfl) h.a3)
    (by
      intro x hx
      simp only [ssz_child_level.args, clArgs, ctxOf, scrCtx, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h' | h' | h' | h' <;> rw [h']
      · omega
      · omega
      · rw [h1]; omega
      · omega)
    (by simp only [ssz_child_level.args, List.length_cons, List.length_nil]; omega)
    (fun p hp => by
      rcases hRd p hp with h' | h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl (frame_in (by omega) (j := 48) (n := 8) (by omega) h')))
      · exact Or.inr (Or.inr (Or.inr (zero_image adm C.inv h'))))
    (fun p hp => (wr p hp).1)
    C.inv
  have hr := hres _ _ P1.res
  have hq64 : u64At (fun p => v.mem.read8 p) ((sp1 e).toNat + 48) = q := by
    rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ v.mem (fun _ => rfl), sp20 (by omega) (by omega)]
    show (v.mem.read64 (sp1 e + 0x30)).toNat = q
    rw [h.qW, toNat_of h.q64]
  refine ⟨out, ec, trace, hecb, hecsp.trans C.r2, admc, hE, hrun, seg, P1.pc, P1.saved, P1.sp, inv', P1.auth, P1.placed, P1.chg, ?_,
    fun k hk => frame_word (by omega) P1 (fun _ => rfl) hk,
    fun hg => by
      have := (hr.1 hg).1
      apply BitVec.eq_of_toNat_eq
      rw [this]; rfl,
    fun hg => by
      obtain ⟨h0, hold, -, -⟩ := hr.2 hg
      exact ⟨by apply BitVec.eq_of_toNat_eq; rw [h0]; rfl, hold⟩⟩
  · intro p hp hw
    rcases hch p hp with h' | h'
    · exact (wr p h').2
    · exfalso; unfold CStack at h'
      exact (adm.stackApart p ⟨by omega, by unfold ssz_child_level.bound at h'; omega⟩).2.2 hw

end

end Ssz.RISCV64.ssz_build_proof
