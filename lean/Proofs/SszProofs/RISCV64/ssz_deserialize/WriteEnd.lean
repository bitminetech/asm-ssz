import SszProofs.RISCV64.ssz_deserialize.PostData
import SszProofs.RISCV64.ssz_deserialize.WriteHeader
import SszProofs.RISCV64.ssz_deserialize.WriteFinish

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64 Ssz.Contract.Deserialize Ssz.Layout Ssz.Reference
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Seg (Done)
open Ssz.RISCV64.VL (St Regs)
open Ssz.RISCV64.FrameMacros (leaveAcc)
open Ssz.RISCV64.ssz_child_level (toNat_of)
open Ssz.Proofs.Reference.CallSite.DecodeTop (TopSetup)

local notation "ofN" => BitVec.ofNat 64
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def writePostTrace (base : Addr) (a : Args) (P : Pub) : List Access :=
  if P.nSsz = 0 then
    variableWriteReturnTrace base a P ++
      if P.nKind = 4 ∨ P.nKind = 6 then writeNoTrailingTrace base else writeTrailingTrace base a P
  else fixedWriteReturnTrace base a P ++ writeTrailingTrace base a P

def writePostSteps (P : Pub) : Nat :=
  if P.nSsz = 0 then if P.nKind = 4 then 8 else if P.nKind = 6 then 10 else 14 else 9

section
variable {base : Addr} {e : Env} {m before : Bytes} {a : Args} {P : Pub} {size nx : Nat}
variable {out : CPU} (g : Good base e m a P) (C : CallFacts e m a P)
variable (O : WriteReturned base e m a P size before out)
include g C O

theorem writeEndExact
    (setup : TopSetup m before a.type (a.scratch + 96) (slN P) (slN P + 32) (startOf m a) (countOf m a)
      a.value nx) (hsize : writtenExtent m a = size) {st : DState}
    (wt : deTopWalk (descriptorAt m a.type) m a.value (startOf m a) (countOf m a) = .ok (st, size))
    (pos : HoldsU64 (fun p => out.mem.read8 p) (slN P + 32) st.pos)
    (next : HoldsU64 (fun p => out.mem.read8 p) (slN P + 40) st.next) :
    ∃ t, Done base out t (writePostTrace base a P ++ leaveAcc base 0x203c P.sp) (writePostSteps P + 13) [] ∧
      (∀ x ∈ writePostTrace base a P ++ leaveAcc base 0x203c P.sp, Q e m a x) ∧ Ends e t ∧
      t.reg 10 = 0 ∧ t.mem = out.mem := by
  have hf : ∀ ad k, Q e m a (.fetch ad k) := fun _ _ => Footprint.ok_fetch _ _
  have trailing {R : Regs} (r0 : R 0 = some 0) (r2 : R 2 = some (spc P))
      (r9 : R 9 = some (ofN (a.scratch + 96))) (hp : st.pos = startOf m a + countOf m a) :
      RF base out (Q e m a) 0x202a [] R 0x203c [] (viewF P 0) (writeTrailingTrace base a P) 6 := by
    obtain ⟨ap, cp, vp, qp⟩ := returnedCursor g C O (Or.inl rfl) pos
    obtain ⟨ae, ce, ve, qe⟩ := returnedCtxEnd g C O setup hsize
    rw [hp] at vp
    exact writeTrailingExact (base := base) hf r0 r2 r9 _ ap cp vp qp ae ce ve qe
  have post : RF base out (Q e m a) (writeJump P + 4) [] (writeReturnView a P)
      0x203c [] (viewF P 0) (writePostTrace base a P) (writePostSteps P) := by
    by_cases hz : P.nSsz = 0
    · simp only [writePostTrace, writePostSteps, writeJump, ite_eq_left hz]
      obtain ⟨an, cn, vn, qn⟩ := returnedCursor g C O (Or.inr rfl) next
      obtain ⟨ak, ck, vk, qk⟩ := returnedNodeWord g C O setup hsize (k := 0) (by decide) (by decide)
      have kEq : u64At m (nd m a + 0) = P.nKind := (pubv2 g).1
      rw [kEq] at vk
      let V : Regs := Function.update (Function.update (Function.update
        (Function.update (writeReturnView a P) 23 (some (ofN st.next)))
        23 (some (ofN st.next - ofN a.value))) 28 (some (ofN P.nKind))) 30 (some 4)
      let V6 : Regs := Function.update V 30 (some 6)
      obtain ⟨p4, p6, other⟩ := variableWriteReturnExact (a := a) (P := P) (base := base) hf
        an cn vn qn ak ck vk qk (pub_lt g).1
      have s4 : V 2 = some (spc P) := rfl
      have s6 : V6 2 = some (spc P) := rfl
      by_cases h4 : P.nKind = 4
      · simp only [h4, if_true, true_or]
        have a := p4 h4
        have b := writeNoTrailingExact (base := base) (u := out) hf (P := P) (R := V) s4
        exact a.trans b
      · by_cases h6 : P.nKind = 6
        · simp only [h4, h6, if_false, if_true, or_true]
          have a := p6 h6
          have b := writeNoTrailingExact (base := base) (u := out) hf (P := P) (R := V6) s6
          exact a.trans b
        · simp only [h4, h6, if_false, or_self]
          have block := other h4 h6
          have hp : st.pos = startOf m a + countOf m a :=
            topPosition wt (Or.inr (by rw [nrK g]; exact ⟨h4, h6⟩))
          have b := trailing (R := V6) rfl s6 rfl hp
          exact block.trans b
    · simp only [writePostTrace, writePostSteps, writeJump, ite_eq_right hz]
      obtain ⟨al, can, rd, q⟩ := returnedNodeWord g C O setup hsize (k := 32) (by decide) (by decide)
      have memEq : u64At m (nd m a + 32) = P.nMem := (pubv2 g).2.1
      rw [memEq] at rd
      have block := fixedWriteReturnExact (base := base) hf al can rd q
      have hp : st.pos = startOf m a + countOf m a := topPosition wt (Or.inl (by rwa [nrZ g]))
      let F : Regs := Function.update (writeReturnView a P) 23 (some (ofN P.nMem))
      have b := trailing (R := F) rfl rfl rfl hp
      exact block.trans b
  obtain ⟨hblock, QA⟩ := post
  have enter : St Tr2 base out (writeJump P + 4) [] (writeReturnView a P) out :=
    ⟨O.pc, rfl, Ssz.RISCV64.Bytes.Auth.refl _, fun _ _ => rfl, O.regs⟩
  obtain ⟨u, seg, H⟩ := hblock O.placed out enter
  have auth := ssz_deserialize.Auth.trans' O.auth H.auth
  have r8 := (H.frame 8 (by decide)).trans O.r8
  have r27 := (H.frame 27 (by decide)).trans O.r27
  have huMem : u.mem = out.mem := H.mem
  obtain ⟨t, tail, QT, ht, t10, tm⟩ := finishRestored g C auth H.pc (H.known 2 _ rfl) r8 r27
    (by rw [huMem]; exact O.slots)
  refine ⟨t, seg.done tail, ?_, ht, t10.trans (H.known 10 _ rfl), tm.trans huMem⟩
  intro x h
  exact (List.mem_append.mp h).elim (QA x) (QT x)

theorem writeEnd
    (setup : TopSetup m before a.type (a.scratch + 96) (slN P) (slN P + 32) (startOf m a) (countOf m a)
      a.value nx) (hsize : writtenExtent m a = size) {st : DState}
    (wt : deTopWalk (descriptorAt m a.type) m a.value (startOf m a) (countOf m a) = .ok (st, size))
    (pos : HoldsU64 (fun p => out.mem.read8 p) (slN P + 32) st.pos)
    (next : HoldsU64 (fun p => out.mem.read8 p) (slN P + 40) st.next) :
    ∃ t A n, n ≤ 28 ∧ Done base out t A n [] ∧ (∀ x ∈ A, Q e m a x) ∧ Ends e t ∧
      t.reg 10 = 0 ∧ t.mem = out.mem := by
  obtain ⟨t, tail, q, endFacts, status, mem⟩ := writeEndExact g C O setup hsize wt pos next
  have bound : writePostSteps P ≤ 15 := by unfold writePostSteps; split <;> (try split) <;> (try split) <;> omega
  exact ⟨t, _, _, by omega, tail, q, endFacts, status, mem⟩

end

end Ssz.RISCV64.ssz_deserialize
