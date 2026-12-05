import SszProofs.ARM64.MerkleRecCall
import SszProofs.ARM64.ssz_deserialize_size.QCopy

/-!
A local call inside a stretch of `Ctx`: the BL at a word of the three Merkle
functions and the whole callee, from the callee's `EqualAt` and `Admissible`.

The callee's guarantees say nothing of permissions or of the images; `PermInv`
(every walk keeps it, `DWalk.permInv`) gives the permissions, and the callee's
`unchanged` guarantee with `Admissible` (the images are neither its writable
bytes nor its stack) gives the image bytes, so the images stay linked.
-/

namespace Ssz.ARM64.MerkleRec

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.ARM64.ssz_verify_merkle_proof (Keep pc_next pc_jump)

set_option maxRecDepth 100000

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

/-- A BL to a local function at a plain word and the whole callee, as one segment. -/
theorem qstep_lcall_walk {Args : Type} {spec : Ssz.Contract.Spec Args} {stB : Bytes → Args → Nat} {d : Nat}
    {args : Args → List Nat} {t : State} {o : Nat} {off : BitVec 64} {bytes : Nat} {mc : Bytes} {ac : Args}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.bl off))
    (hF : ∀ j : BitVec 5, F j.toNat = true → Kept j)
    (adm : (machine spec d args).admissible (calleeEnv base sha (.bl off) t bytes) mc ac)
    (callee : EqualAt spec stB (machine spec d args) (calleeEnv base sha (.bl off) t bytes) mc ac)
    (hW : ∀ p, spec.writable mc ac p ∨ stack (calleeEnv base sha (.bl off) t bytes) p → W p) :
    ∃ f evs, Seg base sha ret t f (mkEvent sha (.bl off) t :: evs) ∧ Ctx base sha s F W f ∧
      f.pc = base + BitVec.ofNat 64 (o + 4) ∧ f.sp = t.sp ∧
      (∀ j : BitVec 5, Kept j → f.readReg64 (.gpr j) = t.readReg64 (.gpr j)) ∧
      spec.Guarantees .arm64 stB (stack (calleeEnv base sha (.bl off) t bytes)) mc ac
        (project (calleeEnv base sha (.bl off) t bytes) f evs) ∧
      (∀ p, ¬spec.writable mc ac p → ¬stack (calleeEnv base sha (.bl off) t bytes) p → f.mem.read8 p = t.mem.read8 p) ∧
      DWalk base sha 0 (calleeEnv base sha (.bl off) t bytes).state f evs := by
  have A : Admissible d (args ac) (spec.stackBound .arm64 mc ac) (spec.readable mc ac) (spec.writable mc ac)
      (calleeEnv base sha (.bl off) t bytes) mc := adm
  obtain ⟨f, evs, sg, walk, g, r⟩ := local_call_walk (ret := ret) c.running (qfetch_at c pc ho code) rfl callee
  have pinv : PermInv t.mem f.mem := by
    have h := Contract.DWalk.permInv walk
    rwa [callee_mem] at h
  have unch : ∀ p, ¬spec.writable mc ac p → ¬stack (calleeEnv base sha (.bl off) t bytes) p →
      f.mem.read8 p = t.mem.read8 p := by
    intro p hw hs
    have h := g.unchanged p hw hs
    simp only [project_after] at h
    rw [h, ← A.memory p, callee_mem]
  have regs : ∀ j : BitVec 5, Kept j → f.readReg64 (.gpr j) = t.readReg64 (.gpr j) := by
    intro j hj
    have hne : j ≠ 30#5 := by intro h; subst h; simp [Kept] at hj
    rw [← callee_reg base sha off t bytes j hne]
    rcases hj with h18 | ⟨h1, h2⟩
    · have e : j = BitVec.ofNat 5 18 := by apply BitVec.eq_of_toNat_eq; simp [h18]
      rw [e]; exact r.2.2.2
    · have e : j = BitVec.ofNat 5 j.toNat := by apply BitVec.eq_of_toNat_eq; simp
      rw [e]; exact r.2.2.1 j.toNat h1 h2
  have fsp : f.sp = t.sp := by rw [r.2.1, callee_sp]
  have fpc : f.pc = base + BitVec.ofNat 64 (o + 4) := by
    rw [r.1, local_call_ret, pc, pc_next]
  refine ⟨f, evs, sg, ?_, fpc, fsp, regs, g, unch, walk⟩
  refine ⟨?_, walk.alive, by rw [fsp]; exact c.sp, fun j hj => by rw [regs j (hF j hj)]; exact c.regs j hj,
    c.keep.trans (keep_of_permInv pinv), fun p hp => ?_⟩
  · apply linked_keep c.linked pinv A.placed.1 A.placed.2.1
    intro p hp
    apply unch p
    · intro hw; exact A.dataApart p hw hp
    · intro hs; exact (A.stackApart p hs).1 hp
  · rw [unch p (fun hw => hp (hW p (Or.inl hw))) (fun hs => hp (hW p (Or.inr hs)))]
    exact c.same p hp


/-- The flat call segment and the callee's guarantees. -/
theorem qstep_lcall {Args : Type} {spec : Ssz.Contract.Spec Args} {stB : Bytes → Args → Nat} {d : Nat}
    {args : Args → List Nat} {t : State} {o : Nat} {off : BitVec 64} {bytes : Nat} {mc : Bytes} {ac : Args}
    (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : QPlain o)
    (code : instrAt o = some (.bl off))
    (hF : ∀ j : BitVec 5, F j.toNat = true → Kept j)
    (adm : (machine spec d args).admissible (calleeEnv base sha (.bl off) t bytes) mc ac)
    (callee : EqualAt spec stB (machine spec d args) (calleeEnv base sha (.bl off) t bytes) mc ac)
    (hW : ∀ p, spec.writable mc ac p ∨ stack (calleeEnv base sha (.bl off) t bytes) p → W p) :
    ∃ f evs, Seg base sha ret t f (mkEvent sha (.bl off) t :: evs) ∧ Ctx base sha s F W f ∧
      f.pc = base + BitVec.ofNat 64 (o + 4) ∧ f.sp = t.sp ∧
      (∀ j : BitVec 5, Kept j → f.readReg64 (.gpr j) = t.readReg64 (.gpr j)) ∧
      spec.Guarantees .arm64 stB (stack (calleeEnv base sha (.bl off) t bytes)) mc ac
        (project (calleeEnv base sha (.bl off) t bytes) f evs) ∧
      (∀ p, ¬spec.writable mc ac p → ¬stack (calleeEnv base sha (.bl off) t bytes) p → f.mem.read8 p = t.mem.read8 p) := by
  obtain ⟨f, evs, seg, ctx, finalPC, finalSP, regs, guarantees, unchanged, _⟩ :=
    qstep_lcall_walk c pc ho code hF adm callee hW
  exact ⟨f, evs, seg, ctx, finalPC, finalSP, regs, guarantees, unchanged⟩

end Ssz.ARM64.MerkleRec

namespace Ssz.ARM64.MerkleRec

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.ARM64.ssz_verify_merkle_proof (Keep)

end Ssz.ARM64.MerkleRec

namespace Ssz.ARM64.MerkleRec

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract

end Ssz.ARM64.MerkleRec

namespace Ssz.ARM64.MerkleRec

end Ssz.ARM64.MerkleRec
