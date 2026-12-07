import SszProofs.ARM64.ssz_verify_merkle_proof.Result

/-!
`Ssz.ARM64.ssz_verify_merkle_proof.equal`: the ARM64 `ssz_verify_merkle_proof`
meets its contract `Ssz.Contract.VerifyMerkleProof.spec` under the ARM64
`Machine` (`machine`), with the instruction bound
`stepBound m a = 58 + 6286 * count`, where `count` is the branch length.
-/

namespace Ssz.ARM64.ssz_verify_merkle_proof

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.VerifyMerkleProof
open Ssz.Layout (rootAt gindexAt branchNodes branchCount branchOffset branchSize u64At bytesAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The ARM64 instruction bound: 58 asm-ssz instructions outside the loop, and per
level at most 22 asm-ssz instructions and 6264 of `crypto_sha256`. -/
def stepBound (m : Crypto.Baseline.Memory) (a : Args) : Nat := 58 + branchCount m a.branch * 6286

theorem mem_addr_within {acc : DataAccess} {p : BitVec 64} (h : p ∈ DataAccess.addresses acc) :
    Within acc.address acc.bytes p := by
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at h
  obtain ⟨i, hi, rfl⟩ := h
  unfold Within
  rw [address_delta, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

section

variable {e : Env} {m : Crypto.Baseline.Memory} {a : Args}

theorem wr_writable (he : entry m a) (adm : Adm e m a) {p : BitVec 64} (h : Wr e.state p) : writable m a p := by
  obtain ⟨-, -, -, -, -, vF, -⟩ := he
  unfold Ssz.Layout.Fits at vF
  unfold Wr at h
  rw [argV, reg4 adm, BitVec.add_zero, within_nat_iff vF] at h
  exact h

theorem rd_readable (he : entry m a) (adm : Adm e m a) {p : BitVec 64} (h : Rd e.state p) : readable m a p := by
  obtain ⟨⟨_, leafF⟩, ⟨_, rootF⟩, ⟨_, gF⟩, ⟨_, offLo, _, offFit, bF⟩, -⟩ := he
  unfold Ssz.Layout.Fits at leafF rootF gF bF
  simp only [Ssz.Layout.branchOffset, Ssz.Layout.branchCount, Ssz.Layout.branchSize] at offLo offFit bF
  have cntN := cnt_toNat adm
  simp only [Ssz.Layout.branchCount] at cntN
  rcases h with h | h | h | h | ⟨k, hk, h⟩
  · rw [argL, reg0 adm, within_nat_iff leafF] at h; exact Or.inl h
  · rw [argG, reg2 adm, BitVec.add_zero, within_nat_iff gF] at h; exact Or.inr (Or.inl h)
  · rw [argR, reg3 adm, within_nat_iff rootF] at h; exact Or.inr (Or.inr (Or.inl h))
  · rw [argB, reg1 adm, within_nat_iff (by omega)] at h; exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · rw [cntN] at hk
    have fits : a.branch + branchOffset m a.branch + 32 * k + 32 ≤ 2 ^ 64 := by
      simp only [Ssz.Layout.branchOffset]
      have : 32 * k + 32 ≤ 32 * u64At m (a.branch + 16) := by omega
      omega
    rw [node_eq adm, within_nat_iff fits] at h
    right; right; right; right
    unfold Ssz.Layout.Within at h ⊢
    simp only [Ssz.Layout.branchOffset, Ssz.Layout.branchCount] at h ⊢
    have : 32 * k + 32 ≤ 32 * u64At m (a.branch + 16) := by omega
    omega

end

theorem done_of {s f : State} (out : Outcome s f) :
    ∃ code W, Done s f code W ∧ ∀ p, W p → Wr s p := by
  unfold Outcome at out
  split at out
  · exact ⟨_, _, out, fun _ h => h.elim⟩
  split at out
  · exact ⟨_, _, out, fun _ h => h.elim⟩
  split at out
  · exact ⟨_, _, out, fun _ h => h.elim⟩
  · exact ⟨_, _, out.1, fun _ h => h⟩

theorem equal : spec.Equal .arm64 stepBound machine := by
  intro e m a he adm'
  have adm := adm_of adm'
  have E := entry_of he adm
  obtain ⟨f, evs, walk, filt, len, out⟩ := run_all E
  have ho : own e = ownS e.sha := rfl
  refine ⟨⟨f, _, evs, walk.1, rfl⟩, ?_⟩
  intro f' run hexec
  obtain ⟨rfl, rfl⟩ := exec_unique hexec walk
  obtain ⟨code, W, done, hW⟩ := done_of out
  have memOwn : ∀ ev ∈ evs, own e ev = true → ev ∈ ownTrace e.base e.sha e.state := by
    intro ev h1 h2
    have h : ev ∈ evs.filter (own e) := List.mem_filter.mpr ⟨h1, h2⟩
    rw [ho, filt] at h
    exact (List.mem_filter.mp h).1
  have good := ev_own (sha := e.sha) (s := e.state) (room adm) e.base
  have access : ∀ ev ∈ evs, own e ev = true → ∀ acc ∈ ev.accesses, ∀ p ∈ DataAccess.addresses acc,
      ¬stack e p → ¬image e p → (acc.write = true → Wr e.state p) ∧ (acc.write = false → Rd e.state p) := by
    intro ev hev hown acc hacc p hp ns ni
    rcases (good ev (memOwn ev hev hown)).acc acc hacc p (mem_addr_within hp) with h | h | h
    · exact absurd ((stack_iff adm p).mpr h) ns
    · exact absurd (Or.inr ((within_iff_nat adm.placed.2.1).mp h)) ni
    · exact h
  refine ⟨⟨?_, ?_, ?_, ?_, fun _ _ hp => hp.elim, ?_, ?_, ?_⟩, ?_⟩
  · erw [project_status, project_after]
    exact result_of he adm out
  · intro p hp
    erw [project_writes] at hp
    obtain ⟨ev, hev, hown, acc, hacc, hw, hpa, ns, ni⟩ := data_of hp
    exact wr_writable he adm ((access ev hev hown acc hacc p hpa ns ni).1 hw)
  · intro p hp
    erw [project_reads] at hp
    obtain ⟨ev, hev, hown, acc, hacc, hw, hpa, ns, ni⟩ := data_of hp
    exact Or.inl (rd_readable he adm ((access ev hev hown acc hacc p hpa ns ni).2 hw))
  · intro p h1 h2
    erw [project_after]
    beta_reduce
    rw [done.same p (fun h => h2 ((stack_iff adm p).mpr h)) (fun h => h1 (wr_writable he adm (hW p h))),
      adm.memory]
  · intro c hc
    erw [project_calls] at hc
    simp only [calls, List.mem_filterMap, List.mem_filter] at hc
    obtain ⟨ev, ⟨hev, hown⟩, hname⟩ := hc
    rcases (good ev (memOwn ev hev hown)).target with h | h
    · rw [h] at hname; cases hname
    · rw [h] at hname
      simp only [Option.map_some, Option.some.injEq] at hname
      rw [← hname]
      simp [calleeName, spec]
  · erw [project_stack]
    have hb : spec.stackBound .arm64 m a = 640 := rfl
    rw [hb]
    apply foldl_max_le _ _ _ (Nat.zero_le _)
    intro v hv
    simp only [List.mem_map, List.mem_filter] at hv
    obtain ⟨ev, ⟨hev, hown⟩, rfl⟩ := hv
    exact (good ev (memOwn ev hev hown)).low
  · erw [project_steps, len]
    unfold stepBound
    have := own_len e.base e.sha e.state
    rw [cnt_toNat adm] at this
    exact this
  · exact ⟨walk.back, done.sp, fun k h1 h2 => done.regs k h1 (by omega), done.x18⟩

end Ssz.ARM64.ssz_verify_merkle_proof
