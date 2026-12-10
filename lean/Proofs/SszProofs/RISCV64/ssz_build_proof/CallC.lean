import SszProofs.RISCV64.ssz_build_proof.Lab38b
import SszProofs.RISCV64.ssz_child_level.Main
import SszProofs.Reference.CallSiteBuildProof4

/-! `ssz_build_proof`: the call of `ssz_child_level` at 0xd54 (both passes) as one segment
(`callC`): the child `Level` of leaf `q` at `work + 8`. -/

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

/-- The state at the call of `ssz_child_level` with leaf `q`. -/
structure AtC (b : Nat) (e : Env) (m : Bytes) (a : Args) (P lv w i : Nat) (s : SlotRef) (used : Nat)
    (acc : List ByteArray) (q : Nat) (v : CPU) : Prop where
  cr : Cr b e m a P lv w i s used acc v
  pc : v.pc = e.base + ofN 0xd54
  a0 : v.reg 10 = ofN (a.scratch + 96)
  a1 : v.reg 11 = ofN lv
  a2 : v.reg 12 = sp1 e + 0x30
  a3 : v.reg 13 = ofN (w + 8)
  qW : v.mem.read64 (sp1 e + 0x30) = ofN q
  q64 : q < 2 ^ 64
  hm : (refL m a i s).mode ≠ 0
  hq : q < (refL m a i s).count

theorem name_child (base : Addr) :
    calleeName base (routineBase base Image.ssz_child_level) = "ssz_child_level" :=
  calleeName_of base _ (by decide) (by decide) (by decide) (by decide) (by decide)

/-- A level that is not packed has room for the child `Level` (header and level) in its work area. -/
theorem work_room {m : Bytes} {a : Args} {lv w i q : Nat} {s : SlotRef} {M : Bytes}
    (ent : entry m a) (st : LevelState m M a lv w i s) (hmode : (levelAt M lv).mode ≠ modePacked)
    (hq : q < (levelAt M lv).count) : 104 ≤ workSize M w := by
  have h1 := Ssz.Proofs.Reference.ChildShape.leaf_room m a.type i s (levelAt M lv) q ent.1.1 st.level hmode hq
  have h2 := st.need
  unfold Ssz.Contract.L0.leafWorkNeed at h1
  unfold Ssz.Layout.levelSize at h1
  omega

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
  {acc : List ByteArray} {q : Nat} {v : CPU}

set_option maxHeartbeats 4000000 in
/-- The call of `ssz_child_level`, as one segment. -/
theorem callC (ent : entry m a) (adm : Adm b e m a) (hb : 336 ≤ b) (hbig : ¬scr m a < nScr m a)
    (h : AtC b e m a P lv w i s used acc q v) :
    ∃ out A n cs, Seg e.base e.cpu.mem v 0 out 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧ n ≤ 1 + cst.cl ∧
      (∀ c ∈ cs, c ∈ spec.callees) ∧ out.pc = v.pc + 4#64 ∧ (∀ x ∈ calleeSaved, out.reg x = v.reg x) ∧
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
  obtain ⟨out, A, n, cs, seg, ok, hn, hc, P1, inv', hch⟩ := callB eqC ent adm (by omega) (by omega)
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
  refine ⟨out, A, n, cs, seg, ok, ?_, ?_, P1.pc, P1.saved, P1.sp, inv', P1.auth, P1.placed, P1.chg, ?_,
    fun k hk => frame_word (by omega) P1 (fun _ => rfl) hk,
    fun hg => by
      have := (hr.1 hg).1
      apply BitVec.eq_of_toNat_eq
      rw [this]; rfl,
    fun hg => by
      obtain ⟨h0, hold, -, -⟩ := hr.2 hg
      exact ⟨by apply BitVec.eq_of_toNat_eq; rw [h0]; rfl, hold⟩⟩
  · have e1 : ssz_child_level.stepBound (fun p => v.mem.read8 p) (clArgs a lv w ((sp1 e).toNat + 48) i s) =
        400 + 5 * q + 6 * u64At (fun p => v.mem.read8 p) (u64At (fun p => v.mem.read8 p) (lv + 16) + 8) := by
      show 400 + 5 * u64At _ ((sp1 e).toNat + 48) + 6 * u64At _ (u64At _ (lv + 16) + 8) = _
      rw [hq64]
    rw [e1] at hn
    have h6 := u64_lt (fun p => v.mem.read8 p) (u64At (fun p => v.mem.read8 p) (lv + 16) + 8)
    have hq' := h.q64
    have hc : cst.cl = 400 + 11 * 2 ^ 64 := rfl
    omega
  · intro c hcs
    rcases hc c hcs with h' | h'
    · rw [h', name_child]; exact (by decide : "ssz_child_level" ∈ spec.callees)
    · have hc' : c = "ssz_value_level" := by simpa [Ssz.Contract.ChildLevel.spec] using h'
      rw [hc']; exact (by decide : "ssz_value_level" ∈ spec.callees)
  · intro p hp hw
    rcases hch p hp with h' | h'
    · exact (wr p h').2
    · exfalso; unfold CStack at h'
      exact (adm.stackApart p ⟨by omega, by unfold ssz_child_level.bound at h'; omega⟩).2.2 hw

end

end Ssz.RISCV64.ssz_build_proof
