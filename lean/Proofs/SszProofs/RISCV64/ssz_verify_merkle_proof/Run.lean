import SszProofs.RISCV64.ssz_verify_merkle_proof.Loop
import SszProofs.RISCV64.ssz_verify_merkle_proof.Compare

/-! The whole call of `ssz_verify_merkle_proof`, by its four outcomes: the three
refusals and the loop with the final compare. The accesses, step count and calls
are explicit functions of the base, the entry `sp`, the arguments, the index, the
`Branch` count and offset. -/

namespace Ssz.RISCV64.ssz_verify_merkle_proof

open Crypto.RISCV64
open Ssz.Contract.VerifyMerkleProof
open Ssz.Layout (Within SameBytes u64At rootAt gindexAt branchCount branchOffset)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Seg (Seg Done)

/-- Every access of one call. -/
noncomputable def runAcc (base sp : Addr) (a : Args) (g cnt off : Nat) : List Access :=
  if g = 0 then acc81 base sp a.gindex
  else if Nat.log2 g = 0 then acc82 base sp a.gindex g
  else if cnt ≠ Nat.log2 g then acc83 base sp a.gindex g a.branch
  else acc3 base sp a g ++ loopAcc base sp.toNat a.branch off g cnt ++
    (cmpAcc base sp.toNat a.root a.valid ++ exitAcc base sp 0x1c38 true)

/-- The modeled instruction count of one call. -/
def runSteps (g cnt : Nat) : Nat :=
  if g = 0 then 29
  else if Nat.log2 g = 0 then steps1 g + 1 + 15
  else if cnt ≠ Nat.log2 g then steps1 g + 2 + 1 + 14
  else steps3 g + loopSteps g cnt + (1 + 17 + 15)

/-- The calls of one call: one `crypto_sha256` per level. -/
def runCalls (g cnt : Nat) : List String :=
  if g = 0 then [] else if Nat.log2 g = 0 then [] else if cnt ≠ Nat.log2 g then []
  else List.replicate cnt "crypto_sha256"

theorem sameBytes_of {e : Env} {m : Bytes} {a : Args} (F : Facts e m a) {f : CPU} (out : Out e m f) :
    SameBytes m (fun p => f.mem.read8 p) a.valid 8 := by
  intro i hi
  have big : 704 ≤ (e.cpu.reg 2).toNat := by have := F.spLo; omega
  exact out _ (notStack_of_out e F.stV F.vF hi big)

/-- The whole call. -/
theorem run {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) :
    ∃ f, Done e.base e.cpu f
        (runAcc e.base (e.cpu.reg 2) a (gindexAt m a.gindex) (branchCount m a.branch) (branchOffset m a.branch))
        (runSteps (gindexAt m a.gindex) (branchCount m a.branch))
        (runCalls (gindexAt m a.gindex) (branchCount m a.branch)) ∧ Fin e f f ∧
      result m a (f.reg 10).toNat (fun p => f.mem.read8 p) ∧
      (∀ p, ¬writable m a p → ¬Machine.stack bound e p → f.mem.read8 p = m p) := by
  have F := facts ent adm
  by_cases h0 : gindexAt m a.gindex = 0
  · obtain ⟨f, gf, fin, f10, out⟩ := run81 ent adm h0
    refine ⟨f, gf.cast (by simp [runAcc, h0]) (by simp [runSteps, h0]) (by simp [runCalls, h0]), fin, ?_,
      fun p _ hs => out p hs⟩
    unfold result; rw [ref_zero h0]
    exact ⟨by rw [f10]; rfl, sameBytes_of F out⟩
  by_cases h1 : Nat.log2 (gindexAt m a.gindex) = 0
  · have g1 : gindexAt m a.gindex = 1 := by
      have := (Nat.log2_lt h0 (k := 1)).mp (by omega); omega
    obtain ⟨f, gf, fin, f10, out⟩ := run82 ent adm g1
    refine ⟨f, gf.cast (by simp [runAcc, h0, h1]) (by simp [runSteps, h0, h1]) (by simp [runCalls, h0, h1]), fin,
      ?_, fun p _ hs => out p hs⟩
    unfold result; rw [ref_one g1]
    exact ⟨by rw [f10]; rfl, sameBytes_of F out⟩
  have g2 : 2 ≤ gindexAt m a.gindex := by
    have := (Nat.le_log2 h0 (k := 1)).mp (by omega); simpa using this
  by_cases hn : branchCount m a.branch ≠ Nat.log2 (gindexAt m a.gindex)
  · obtain ⟨f, gf, fin, f10, out⟩ := run83 ent adm g2 hn
    refine ⟨f, gf.cast (by simp [runAcc, h0, h1, hn]) (by simp [runSteps, h0, h1, hn])
      (by simp [runCalls, h0, h1, hn]), fin, ?_, fun p _ hs => out p hs⟩
    unfold result; rw [ref_len g2 hn]
    exact ⟨by rw [f10]; rfl, sameBytes_of F out⟩
  have hn' : branchCount m a.branch = Nat.log2 (gindexAt m a.gindex) := by omega
  obtain ⟨c, gc, hc⟩ := loop ent adm g2 hn' (branchCount m a.branch) le_rfl
  obtain ⟨f, gf, fin, f10, val, out⟩ := compare ent adm hc gc.auth
  refine ⟨f, (gc.done gf).cast (by simp [runAcc, h0, h1, hn]) (by simp [runSteps, h0, h1, hn])
    (by simp [runCalls, h0, h1, hn]), fin, ?_, fun p hw hs => out p hs hw⟩
  unfold result; rw [ref_ok g2 hn']
  exact ⟨by rw [f10]; rfl, val⟩

end Ssz.RISCV64.ssz_verify_merkle_proof
