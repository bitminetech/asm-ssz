import SszProofs.RISCV64.ssz_verify_merkle_proof.Foot

/-! `Ssz.RISCV64.ssz_verify_merkle_proof.equal`: the RISC-V `ssz_verify_merkle_proof`
meets its contract (`Ssz.Contract.VerifyMerkleProof.spec`) under the RISC-V
contract machine, and `public_trace`: its trace depends only on public data. -/

namespace Ssz.RISCV64.ssz_verify_merkle_proof

open Crypto.RISCV64
open Ssz.Contract.VerifyMerkleProof
open Ssz.Layout (Within u64At gindexAt branchCount branchOffset)
open Ssz.RISCV64.Machine (Env)

/-- The instruction bound: at most 400 instructions outside the loop, and per
`Branch` node at most 30 instructions and one `crypto_sha256` call of 64 bytes. -/
def stepBound : Bytes → Args → Nat := fun m a => 400 + branchCount m a.branch * (30 + callSteps 64)

/-- The RISC-V contract machine of `ssz_verify_merkle_proof`: the general machine
(`MachineL`), whose entry return address may be anywhere. -/
def machine : Ssz.Contract.Machine Args :=
  MachineL.machine Image.ssz_verify_merkle_proof args bound readable writable

theorem loopSteps_le (g : Nat) : ∀ n, loopSteps g n ≤ n * (30 + callSteps 64)
  | 0 => by simp [loopSteps]
  | n + 1 => by
    have := loopSteps_le g n
    have hb : bodySteps (bitOf g n) ≤ 30 + callSteps 64 := by
      unfold bodySteps preBodySteps; split <;> omega
    simp only [loopSteps]
    rw [Nat.succ_mul]
    omega

theorem runSteps_le {g cnt : Nat} (hg : g < 2 ^ 64) : runSteps g cnt ≤ 400 + cnt * (30 + callSteps 64) := by
  have l := log2_lt64 hg
  unfold runSteps steps3 steps1
  split
  · omega
  split
  · omega
  split
  · omega
  · have := loopSteps_le g cnt; omega

theorem runCalls_mem {g cnt : Nat} {c : String} (h : c ∈ runCalls g cnt) : c = "crypto_sha256" := by
  unfold runCalls at h
  split at h
  · simp at h
  split at h
  · simp at h
  split at h
  · simp at h
  exact List.eq_of_mem_replicate h

/-- Section 8, all groups: from every admissible entry that meets the contract's entry
conditions, the modeled call terminates, and every run returns the reference status
(`NOT_A_GINDEX`, `ROOT_HAS_NO_BRANCH`, `BRANCH_LENGTH` with `valid` unchanged, or
`SSZ_OK` with `valid` = 1 exactly when the rebuilt root equals `root`), writes only
`valid`, reads only `leaf`, `gindex`, `root` and the `Branch` header and nodes,
changes nothing else outside its stack region, calls only `crypto_sha256`, stays
in 704 stack bytes and `stepBound` instructions, and returns under the LP64D ABI. -/
theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a ent adm
  obtain ⟨f, ⟨evs, hrun, hacc, hlen, hcalls⟩, fin, res, unch⟩ := run ent adm
  refine ⟨?_, ?_⟩
  · obtain ⟨fn, ex, -⟩ := MachineL.exec_of_runCall adm hrun
    exact ⟨fn, _, ex⟩
  · intro fn r ex
    obtain ⟨hf, hr⟩ := Machine.exec_unique ex hrun
    subst hr
    have fp := footprint ent adm
    rw [← hacc] at fp
    refine ⟨⟨res, Footprint.writes_of fp, Footprint.reads_of fp, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · intro p hw hs
      exact unch p hw hs
    · intro _ p hp; exact hp.elim
    · intro cn hc
      have hc' : cn ∈ Machine.calls e.base evs := hc
      rw [hcalls] at hc'
      rw [runCalls_mem hc']
      exact List.mem_singleton.mpr rfl
    · exact Machine.stackUse_le _ _ _
    · show evs.length ≤ stepBound m a
      rw [hlen]
      exact runSteps_le (u64At_lt m _)
    · show fn.cpu.pc = _ ∧ _
      rw [hf]
      exact ⟨fin.pc, fin.sp, fin.saved⟩

theorem u64At_agree {m₁ m₂ : Bytes} {x : Nat}
    (h : ∀ i, i < 8 → m₁ (BitVec.ofNat 64 (x + i)) = m₂ (BitVec.ofNat 64 (x + i))) : u64At m₁ x = u64At m₂ x := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega); have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [u64At, Ssz.Layout.readLE, Ssz.Layout.byteAt, Ssz.Layout.addr, Nat.add_assoc] at *
  simp [h0, h1, h2, h3, h4, h5, h6, h7]

/-- Section 8, confidentiality: two runs from entries with the same public state and the
same readable bytes have the same reads, writes, calls and step count. -/
theorem public_trace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ same agree ex₁ ex₂
  obtain ⟨g₁, ⟨evs₁, run₁, acc₁, len₁, calls₁⟩, -⟩ := run ent₁ adm₁
  obtain ⟨g₂, ⟨evs₂, run₂, acc₂, len₂, calls₂⟩, -⟩ := run ent₂ adm₂
  obtain ⟨-, rfl⟩ := Machine.exec_unique ex₁ run₁
  obtain ⟨-, rfl⟩ := Machine.exec_unique ex₂ run₂
  obtain ⟨hb, -, hregs⟩ := same
  have hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2 := hregs 2 (by decide)
  have F := facts ent₁ adm₁
  have gF := F.gF
  have bF := F.bF
  have offLo := F.offLo
  have sizeHi := F.sizeHi
  have rd : ∀ x, (∀ i, i < 8 → readable m₁ a (BitVec.ofNat 64 (x + i))) → u64At m₁ x = u64At m₂ x :=
    fun x h => u64At_agree fun i hi => agree _ (h i hi) (fun h => h)
  have hg : gindexAt m₁ a.gindex = gindexAt m₂ a.gindex := by
    apply rd; intro i hi; right; left; unfold Within; rw [toNat_ofNat_of (by omega)]; omega
  have hc : branchCount m₁ a.branch = branchCount m₂ a.branch := by
    apply rd; intro i hi; right; right; right; left; unfold Within; rw [toNat_ofNat_of (by omega)]; omega
  have ho : branchOffset m₁ a.branch = branchOffset m₂ a.branch := by
    apply rd; intro i hi; right; right; right; left; unfold Within; rw [toNat_ofNat_of (by omega)]; omega
  have hacc : Machine.accesses evs₁ = Machine.accesses evs₂ := by
    show evs₁.flatMap (·.1) = evs₂.flatMap (·.1)
    rw [acc₁, acc₂, hb, hsp, hg, hc, ho]
  refine ⟨?_, ?_, ?_, ?_⟩
  · show Machine.dataBytes bound e₁ _ evs₁ = Machine.dataBytes bound e₂ _ evs₂
    exact Footprint.dataBytes_congr hacc hsp hb
  · show Machine.dataBytes bound e₁ _ evs₁ = Machine.dataBytes bound e₂ _ evs₂
    exact Footprint.dataBytes_congr hacc hsp hb
  · show Machine.calls e₁.base evs₁ = Machine.calls e₂.base evs₂
    rw [calls₁, calls₂, hg, hc]
  · show evs₁.length = evs₂.length
    rw [len₁, len₂, hg, hc]

/-- `equal` against the old machine (`Machine.Admissible`, return address outside the
image), from the general one. -/
theorem equal_machine0 :
    spec.Equal .riscv64 stepBound
      (MachineL.machine0 Image.ssz_verify_merkle_proof args bound readable writable) :=
  MachineL.equal_restrict equal

theorem public_trace_machine0 :
    spec.PublicTrace (MachineL.machine0 Image.ssz_verify_merkle_proof args bound readable writable) :=
  MachineL.publicTrace_restrict public_trace

end Ssz.RISCV64.ssz_verify_merkle_proof
