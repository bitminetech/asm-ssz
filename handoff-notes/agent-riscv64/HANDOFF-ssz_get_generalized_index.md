# ssz_get_generalized_index handoff (RISC-V)

Build helper: scratchpad/agent-gindex/b.sh <Module> [lines] (one build at a time; output in out.txt).

## Done
- ssz_get_generalized_index/Board.lean: concrete entry env helper (Ssz.RISCV64.Example): env r args data,
  admissible (Admissible for any routine whose readable/writable bytes sit in [dataLo, dataHi-0x1000)),
  wordData (u64 words), env_u64. Builds.
- ssz_hash_pair/Example.lean: Ssz.RISCV64.ssz_hash_pair.Example.nonvacuous builds.

## Coordinator instruction
- Reference walk will be published: lean/Reference/SszReference/Reference/GindexWalk.lean
  (Ssz.Reference.gindexStep / gindexWalk) and Proofs/SszProofs/Reference/GindexWalk.lean.
  Prove loop invariant against gindexStep. Report mismatches, do not adapt.

## Plan (machine side)
- Hoare-style Run with ghost-determined access list (public trace by construction):
  St s N R G: pc, R : Reg → Option Addr known regs, G fixed values of untracked regs, mem fixed.
  Run N R N' R' A n := ∀ m0 M0 G s, Placed → Ctx m0 M0 → St .. s → ∃ t, Seg s t A n [] ∧ St .. t.

## Progress (machine side)
- Run.lean (St, Run, pure/control/load), Ops2.lean (addiR..bgeF), Spec.lean (Pub, Ctx, Good, NodeOk, views vw/headR,
  RunB, regsOf_weaken + `wk` tactic, stepA = gindexStep but sll by depth%64; stepA_sim proves SimOut vs gindexStep).
  Reported difference: at depth 64 sll shifts by 0 (index kept) while gindexStep gives (i<<<64)%2^64 = 0; overflow flag is
  set then (index nonzero when not over), so the final status is the same. Not a contract problem.
- Body.lean: head_seg, packed_exit, pre_kind, basic_exit, kind_seg. Len.lean: len_pre, len_list, len_nomix,
  len_notlast, len_last (all build, Len ~60 s; set maxHeartbeats 2000000).
- Pattern: chain op lemmas with .trans; register hyps by `rfl`; give vx/vy explicitly when a value needs rewriting;
  give `(c := n)` to RunB.of when its bound is not fixed by the expected type.

## Files written (state at this note; NOT yet all built — image rebuild after subtree_root change blocked builds)
Order: Board, Run, Ops2, Spec, Body, Len, Depth, Pos, Leaf, Tail, Iter, Loop, Pro, Whole, GoodOf, WalkSim, Entry, Equal.
- Run now has a footprint param Rd: Run base Ctx Rd ... = ReadsIn Rd A ∧ ...; AccOk: fetch / read .double at Rd / no write.
- Spec: RdOk P a := ∃ q, ReadQ P q ∧ a = ofNat q; ctx_load returns RdOk ∧ ctx facts. NodeOk has kind ≤ 9 field.
- Built OK before the Rd change: Board, Run, Ops2, Spec, Body, Len, Depth. Pos built? (was running).
- Whole.whole: ∃ A n (bound), footprint AccG, index<2^64, ∀ e, Link → runCall result, RetOk, status, memory.
- Equal.equal written; Main (public_trace with masked memory) and Example not yet written.
- public_trace plan: V := mask m a (readable bytes only); show Good (pubOf mask) and link_of with V=mask; same A for both runs.

## DONE (all build, no sorry; axioms [propext, Classical.choice, Quot.sound])
- Ssz.RISCV64.ssz_get_generalized_index.equal (Equal.lean), public_trace (Main.lean),
  Ssz.RISCV64.ssz_get_generalized_index.Example.nonvacuous (Example.lean), Ssz.RISCV64.ssz_hash_pair.Example.nonvacuous.
- stepBound m a = GG.bound (pathCount m a.path) = 60 + (count + 1) * (4*64 + 80).
- Slow modules (loaded machine): Leaf ~2 min, Iter ~4-5 min, Len ~1 min.
