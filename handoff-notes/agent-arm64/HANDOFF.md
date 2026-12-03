# ARM64 asm-ssz proofs handoff

## Proved (run 2, all build, audit clean: tests/runner/lean/CheckARM64.lean via `lake lean tests/runner/lean/CheckARM64.lean -- --tstack=400000`)
- Ssz.ARM64.ssz_hash_pair.equal : spec.Equal .arm64 stepBound machine (stepBound = 6293).
- Ssz.ARM64.ssz_hash_pair.public_trace : spec.PublicTrace machine.
- Ssz.ARM64.ssz_hash_pair.Example.nonvacuous : ∃ e m a, spec.entry m a ∧ machine.admissible e m a.

## Files (lean/Proofs/SszProofs/ARM64/)
- Trace.lean: Event, mkEvent, Walk, Seg, seg_plain.  Contract.lean: Env, Admissible, project, Exec, Returned, SamePublic, machine.
- Projection.lean: project_* rw lemmas, filter_sha, dataBytes_call, data_of, *_congr (generic for every function).
- ShaTrace.lean: sha_seg, shaSteps_64 = 6264.  TraceMacros.lean: enter_seg, copy32_seg, leave_walk.
- Bridge.lean: u64At_read64, read64_u64At, within_nat_iff, apart_of.
- ssz_hash_pair/: Trace (body_seg, hash_pair_walk), Entry (machine, entry_of, away_of), Result (result_bridge),
  Footprint (ownTrace_ok), Call (call, ownTrace_*), Equal, Public, Example.

## Next: ssz_get_generalized_index (offset 6704, 484 bytes, frame function? check disciplined_*), then verify_merkle_proof.
- Pattern: Seg replay of each instruction (seg_plain + exec lemma + closed-form event), Walk, entry_of, footprint via bv_omega, Equal as in hash_pair.
- Loops need a Seg invariant lemma per iteration (induction on remaining count).

## Traps
- `lake env lean` needs `--tstack=400000`; files importing SszReference must use `lake build <module>`.
- NEVER `show`/`change` a goal about `project ...` fields: defeq check took 200+ s. Use rw [project_reads] etc.
- `congr 1` on u64At terms was 20 s; rewrite with u64At_congr instead.
- Name clash: Ssz.ARM64.within_iff (Copy32) vs Bridge.within_nat_iff.
- In copied proofs `generalize ... at h` also rewrote the goal.
- In Example, `sha m args` must be stated with the unfolded Args literal to rewrite after simp unfolds `args`; `spec.readable` needs `spec` in the simp set.
