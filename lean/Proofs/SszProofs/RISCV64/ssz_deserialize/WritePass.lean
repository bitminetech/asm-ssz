import SszProofs.RISCV64.ssz_deserialize.WriteFrame
import SszProofs.RISCV64.ssz_deserialize.WriteCompose
import SszProofs.RISCV64.ssz_deserialize.WritePost

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64 Ssz.Contract.Deserialize Ssz.Layout Ssz.Reference
open Ssz.RISCV64 (Event localAt runCall)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (St)
open Ssz.RISCV64.FrameMacros (slot savedReg)
open Ssz.RISCV64.ssz_deserialize.Listed
open Ssz.Proofs.Reference.CallSite.DecodeTop
open Ssz.Proofs.Reference.DecodePadding (resultKeep)
open Ssz.Proofs.Reference.Frame (descSame_of_agree)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev writeRel (P : Pub) : Addr := if P.nSsz = 0 then 0xfffffffffffff532 else 0xfffffffffffff54a

private theorem listed_writeJump (P : Pub) : localAt (writeJump P) = some (jalOp (writeRel P)) := by
  unfold writeJump writeRel
  split
  · exact at_1ce
  · exact at_1b6

private theorem writeJump_target (P : Pub) :
    writeJump P + 4 ≤ imageSpan ∧ writeJump P % 2 = 0 ∧ ofN (writeJump P) + writeRel P = ofN 0x1540 := by
  unfold writeJump writeRel
  by_cases h : P.nSsz = 0
  · rw [ite_eq_left h, ite_eq_left h]
    exact ⟨by imgS, by decide, by decide⟩
  · rw [ite_eq_right h, ite_eq_right h]
    exact ⟨by imgS, by decide, by decide⟩

structure WriteReturned (base : Addr) (e : Env) (m : Bytes) (a : Args) (P : Pub)
    (size : Nat) (before : Bytes) (out : CPU) : Prop where
  placed : Placed base out.mem
  auth : Ssz.RISCV64.Bytes.Auth e.cpu.mem out.mem
  pc : out.pc = base + ofN (writeJump P + 4)
  regs : ∀ r w, writeReturnView a P r = some w → out.reg r = w
  r8 : out.reg 8 = e.cpu.reg 8
  r27 : out.reg 27 = e.cpu.reg 27
  result : resultKeep before (writeCallee m a P size) 0 (fun p => out.mem.read8 p)
  slots : ∀ k, k < 11 → out.mem.read64 (slot P.sp k) = e.cpu.reg (savedReg k)
  shared : ∀ p, ¬Within a.value size p → ¬Machine.stack bound e p → out.mem.read8 p = before p
  keep : ∀ p, ¬writable m a p → ¬Machine.stack bound e p → out.mem.read8 p = m p

private theorem decodeRank_le {r : Nat} (h : ssz_decode_value.frameBytes * r ≤ cBound) : r ≤ 22 := by
  unfold ssz_decode_value.frameBytes cBound at h
  omega

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} {size J : Nat}
variable {xn : List (Addr × Addr)} {measure : CPU} {tr : List Event} {ec : Env}
variable (g : Good base e m a P) (C : CallFacts e m a P)
variable (hx : XN P xn) (O : Out base e m a P xn J measure tr ec)
include g C hx O

theorem writePassExact {u : CPU} {init : Memory}
    (z : St base measure.mem 0x1f9a
      (zeroView (valueView (keepRegs e) a P size) (a.value + size) (a.value + size))
      (ZeroPrefix measure.mem (zeroStart a P) (a.value + size)) u) (him : u.mem = init)
    {oldNext : Nat} (old : TopSetup m (mcOf base e a P xn) a.type (a.scratch + 96) (slN P) (slN P + 32)
      (startOf m a) (countOf m a) 0 oldNext)
    (hsize : writtenExtent m a = size) (hfit : a.value + size < 2 ^ 64)
    (hGo : P.nSsz ≠ 0 → FixGo P) (hfixed : P.nSsz ≠ 0 → size = P.nMem)
    {st : DState}
    (htop : deTopWalk (descriptorAt m a.type) m a.value (startOf m a) (countOf m a) = .ok (st, size)) :
    let before := writeMemory init (writeStores a P)
    ∃ out callee trace,
      let A := writeReadyTrace base a P ++ ([.fetch (base + ofN (writeJump P)) 4] ++ Machine.accesses trace)
      let n := (14 + writeDispatchSteps P) + (1 + trace.length)
      let cs := "ssz_decode_value" :: Machine.calls base trace
      n ≤ 32 + ssz_decode_value.stepsFor 22 ∧ (∀ x ∈ A, Q e m a x) ∧
      (∀ c ∈ cs, c = "ssz_decode_value") ∧ Seg base e.cpu.mem u 0 out 0 A n cs ∧
      callee.base = base ∧ callee.cpu.reg 2 = spc P ∧
      ssz_decode_value.AdmB cBound callee before (writeCallee m a P size) ∧
      runCall callee.base callee.cpu 0 trace.length = some (out, trace) ∧
      WriteReturned base e m a P size before out ∧
      TopSetup m before a.type (a.scratch + 96) (slN P) (slN P + 32) (startOf m a) (countOf m a)
        a.value (u64At before (slN P + 40)) ∧
      Ssz.Contract.DecodeValue.entry before (writeCallee m a P size) ∧
      Ssz.Contract.DecodeValue.writes before (writeCallee m a P size) = true ∧
      HoldsU64 (fun p => out.mem.read8 p) (slN P + 32) st.pos ∧
      HoldsU64 (fun p => out.mem.read8 p) (slN P + 40) st.next := by
  let before := writeMemory init (writeStores a P)
  have hzero : ZeroPrefix measure.mem (zeroStart a P) (a.value + size) init := him ▸ z.mem
  have hw : WritePlaces a P (writeStores a P) := by
    unfold writeStores
    split
    · exact variableWritePlaces a P
    · exact fixedWritePlaces a P
  have hl : WriteLocal e m a (writeStores a P) := by
    unfold writeStores
    split
    · exact varWritesLocal g C
    · exact fixedWritesLocal g C
  have words : WriteWords before a P size := by
    unfold before writeStores
    split
    · exact writeVariableWords g C init (by assumption)
    · exact writeFixedWords g C init (by assumption) (hfixed (by assumption)) hfit
  obtain ⟨setup, mode, sha, zero⟩ := setupWriteCall g C hx O old words hw hzero hsize hfixed
  have hS := descSame_of_agree setup.valid setup.desc
  have aligned := g.ent.2.2.2.1
  obtain ⟨entry, verdict, read, write⟩ := top_write setup mode st size htop hfit aligned
    (fun p lo hi => valueApart g C hS sha zero (by unfold Within; rw [hsize]; exact ⟨lo, hi⟩))
  have rank := writeTop_rank setup entry
  have rmap p h := writeReadMap g C hS sha zero (read p h)
  have wmap : ∀ p, Ssz.Contract.DecodeValue.writable before (writeCallee m a P size) p →
      writable m a p ∨ Within (slN P + 32) 16 p := by
    intro p hp
    rcases write p hp with h | h
    · exact Or.inr h
    · exact Or.inl (Or.inl (by unfold Within; rwa [hsize]))
  obtain ⟨s, qa, pre, st⟩ := writeReadyExact g C hx O z him hsize hGo
  have argAuth := pre.auth
  have ms : s.mem = writes init (writeStores a P) := st.mem
  have meq : (fun p => s.mem.read8 p : Bytes) = before := by unfold before writeMemory; rw [ms]
  have oldFrame := writeInput_unchanged g C hx O hw hzero hsize hl
  have chg : Ssz.RISCV64.MerkleRec.Chg bound e (writable m a) m s.mem := by
    intro p hp
    by_contra h
    push_neg at h
    exact hp (by rw [ms]; exact oldFrame p h.2 h.1)
  obtain ⟨hj, even, target⟩ := writeJump_target P
  have admissible := writeCallee_admissible (size := size) g C hj even target st.pc argAuth chg
    (st.known 2 _ rfl) (st.known 10 _ rfl) (st.known 11 _ rfl) (st.known 12 _ rfl) (st.known 13 _ rfl)
    (by rw [meq]; exact rmap) (by
      rw [meq]
      intro p h
      exact (wmap p h).imp_right (within_sub (by omega) (by omega)))
  have hEntry : Ssz.Contract.DecodeValue.entry (fun p => s.mem.read8 p) (writeCallee m a P size) :=
    meq.symm ▸ entry
  have hRank : ssz_decode_value.frameBytes * ssz_decode_value.rank (fun p => s.mem.read8 p)
      (writeCallee m a P size) ≤ cBound :=
    meq.symm ▸ rank
  obtain ⟨ec', out, trace, cpu, eb, ad, run, seg, G, H, pc, sp, save, placed⟩ :=
    writeCallStepExact g C st argAuth (listed_writeJump P) hj even hEntry hRank admissible
  rw [meq] at G H ad
  have eSp : ec'.cpu.reg 2 = spc P := by rw [cpu, jal_reg' _ _ (by decide) (by decide), st.known 2 _ rfl]
  have hrun := topWalk_ok htop
  have stat := verdict _ _ H.1
  unfold Verdict at stat
  rw [hrun] at stat
  have hstat : out.reg 10 = 0 := BitVec.eq_of_toNat_eq stat.1
  have H' : resultKeep before (writeCallee m a P size) 0 (fun p => out.mem.read8 p) := by rwa [hstat] at H
  have hsteps : trace.length ≤ ssz_decode_value.stepsFor 22 := by
    have hs := G.steps
    change trace.length ≤ ssz_decode_value.stepsFor (ssz_decode_value.rank before (writeCallee m a P size)) at hs
    exact hs.trans (ssz_decode_value.stepsFor_mono (decodeRank_le rank))
  have hcallee : Machine.calleeName base ((jalOp (writeRel P)).step s).pc = "ssz_decode_value" := by
    rw [show ((jalOp (writeRel P)).step s).pc = s.pc + writeRel P from jal_pc1 _ _,
      st.pc, BitVec.add_assoc, target, callee_name]
  have fetch : (jalOp (writeRel P)).accesses s = [.fetch (base + ofN (writeJump P)) 4] := by
    show [Access.fetch s.pc 4] = _
    rw [st.pc]
  have finish := (pre.trans seg).cast (by rw [fetch]) rfl (by rw [hcallee])
  have prefixBound : writeDispatchSteps P ≤ 16 := by
    unfold writeDispatchSteps dispatchWriteFixedSteps
    split <;> (try split) <;> (try split) <;> omega
  have writesMode : Ssz.Contract.DecodeValue.writes before (writeCallee m a P size) = true := by
    show decide (ctxWrite before (a.scratch + 96) = 1) = true
    rw [mode]; rfl
  refine ⟨out, ec', trace, by omega, ?_, ?_, finish, eb, eSp, ad, run, ?_, setup, entry, writesMode,
    stat.2.1, stat.2.2.1⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact qa x h
    · rcases List.mem_append.mp h with h | h
      · change x ∈ [.fetch (base + ofN (writeJump P)) 4] at h
        rw [List.mem_singleton.mp h]; exact Footprint.ok_fetch _ _
      · exact writeAccess g C eb eSp G rmap wmap x h
  · intro c hc
    simp only [List.nil_append, List.mem_cons] at hc
    rcases hc with rfl | hc
    · rfl
    · exact List.mem_singleton.mp (G.calls c (by show c ∈ Machine.calls ec'.base trace; rw [eb]; exact hc))
  · refine ⟨placed, seg.auth, ?_, ?_, ?_, ?_, H', writeSaved g C O eSp hsize hw hzero G wmap, ?_,
      writeUnchanged g C eSp G wmap oldFrame⟩
    · have h1 : ((jalOp (writeRel P)).step s).reg 1 = s.pc + 4#64 := by
        simpa [jalOp] using jal_reg1 (writeRel P) s 1
      rw [pc, h1, st.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
    · intro r w h
      unfold writeReturnView at h
      by_cases h22 : r = 22
      · subst r
        simp only [Function.update_self, Option.some.injEq] at h
        rw [← h, save 22 (by decide), jal_reg' _ _ (by decide) (by decide)]
        exact st.known 22 _ rfl
      rw [Function.update_of_ne h22] at h
      let R := Function.update (fun r => some (out.reg r)) 22 (some 0)
      have known : ∀ x v, viewA a P 0 x = some v → R x = some v := by
        unfold viewA
        apply Ssz.RISCV64.ssz_child_level.regsOf_weaken
        simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
        refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩,
          ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, rfl⟩⟩
        · exact congrArg some hstat
        · change some (out.reg 0) = some 0
          simp [CPU.reg]
        · exact congrArg some (sp.trans ((congrArg (fun u : CPU => u.reg 2) cpu).symm.trans eSp))
        · change some (out.reg 9) = _
          rw [save 9 (by decide), jal_reg' _ _ (by decide) (by decide), st.known 9 _ rfl]
        · change some (out.reg 18) = _
          rw [save 18 (by decide), jal_reg' _ _ (by decide) (by decide), st.known 18 _ rfl]
        · change some (out.reg 20) = _
          rw [save 20 (by decide), jal_reg' _ _ (by decide) (by decide), st.known 20 _ rfl]
      have z := known r w h
      unfold R at z
      rw [Function.update_of_ne h22] at z
      exact Option.some.inj z
    · rw [save 8 (by decide), jal_reg' _ _ (by decide) (by decide)]; exact st.known 8 _ rfl
    · rw [save 27 (by decide), jal_reg' _ _ (by decide) (by decide)]; exact st.known 27 _ rfl
    · intro p hv hs
      apply G.unchanged p ?_ (fun h => hs (callStack_subset g C eSp h))
      intro h
      rcases write p h with hc | hval
      · exact hs (loc_stack g C (within_sub (by omega) (by omega) hc))
      · exact hv hval

theorem writePass {u : CPU} {init : Memory}
    (z : St base measure.mem 0x1f9a
      (zeroView (valueView (keepRegs e) a P size) (a.value + size) (a.value + size))
      (ZeroPrefix measure.mem (zeroStart a P) (a.value + size)) u) (him : u.mem = init)
    {oldNext : Nat} (old : TopSetup m (mcOf base e a P xn) a.type (a.scratch + 96) (slN P) (slN P + 32)
      (startOf m a) (countOf m a) 0 oldNext)
    (hsize : writtenExtent m a = size) (hfit : a.value + size < 2 ^ 64)
    (hGo : P.nSsz ≠ 0 → FixGo P) (hfixed : P.nSsz ≠ 0 → size = P.nMem)
    {st : DState}
    (htop : deTopWalk (descriptorAt m a.type) m a.value (startOf m a) (countOf m a) = .ok (st, size)) :
    let before := writeMemory init (writeStores a P)
    ∃ out A n cs, n ≤ 32 + ssz_decode_value.stepsFor 22 ∧ (∀ x ∈ A, Q e m a x) ∧
      (∀ c ∈ cs, c = "ssz_decode_value") ∧ Seg base e.cpu.mem u 0 out 0 A n cs ∧
      WriteReturned base e m a P size before out ∧
      TopSetup m before a.type (a.scratch + 96) (slN P) (slN P + 32) (startOf m a) (countOf m a)
        a.value (u64At before (slN P + 40)) ∧
      Ssz.Contract.DecodeValue.entry before (writeCallee m a P size) ∧
      Ssz.Contract.DecodeValue.writes before (writeCallee m a P size) = true ∧
      HoldsU64 (fun p => out.mem.read8 p) (slN P + 32) st.pos ∧
      HoldsU64 (fun p => out.mem.read8 p) (slN P + 40) st.next := by
  obtain ⟨out, callee, trace, n, qa, qc, seg, _, _, _, _, ret⟩ :=
    writePassExact g C hx O z him old hsize hfit hGo hfixed htop
  exact ⟨out, _, _, _, n, qa, qc, seg, ret⟩

end

end Ssz.RISCV64.ssz_deserialize
