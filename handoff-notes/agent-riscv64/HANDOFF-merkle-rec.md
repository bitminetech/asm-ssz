# RISC-V Merkle trio (level_leaf, subtree_root, level_root) handoff

Build: scratchpad/agent-riscv64/mr.sh <Module after SszProofs.RISCV64.> (log mr.log). One build at a time.

## Findings (contract gaps; report to coordinator)
1. `calls` guarantee is FALSE for all three as written: `Machine.calls` lists every call of the
   run, nested ones included (LocalCallL.call: calleeName :: callee calls). level_root with
   count >= 1 calls ssz_level_leaf inside subtree_root; subtree_root calls crypto_sha256 inside
   hash_pair; non-packed level_leaf calls ssz_value_level inside child_level. Callee lists are
   direct only. x86 agent found the same (X86_64/MerkleRecBound.lean `closure`, `withBC`).
   Plan: prove against `{spec with callees := closure}`.
2. Coordinator (msg): ctxApart, zero8, zeroSha, levels <= 12 being appended as LAST entry conjuncts.
3. NOT covered by that fix (found here): after a hash_pair call writes the 64 `sha` input bytes,
   the next leaf call needs `L0Agree` (descriptor bytes unchanged) and the value bytes (`span`)
   unchanged. No entry says the descriptor or the slot's value is apart from the `sha` ByteList.
   If the descriptor or the value overlaps the sha input bytes, the second leaf reads changed
   bytes. Needs two more entry conjuncts (descriptor apart from sha 88; slotSpan apart from sha 88),
   or check that CallSite lemmas derive it (not seen).
4. Stack: RISC-V `MachineL.machine` takes one Nat bound; plan: joint statement over all
   b with need <= b <= recursiveStack; callee gets b - frame. Need levelsOf node >= 1 (prove from
   Builder.finish: levels = 1 + ...).

## Files
- MerkleRecCall.lean: Seg.lift, Frame, CStack, Chg, Post, callStep (generic local call:
  callee admissible from caller's, Ok of every callee access, steps, calls, post state).

## Status 2026-12-04 (after coordinator updates)
- Contracts now: callees transitive (Reference/Callees.lean); entries end with MerkleExtra
  (ctxApart, zero8, zeroSha, levels <= 12); Bounds.root_stack/sub_stack/leaf_stack give 1 <= l and
  cumulative bound <= contract bound. dataApart now `writable p -> ¬image` (done in MerkleRecCall).
  `withC` in MerkleRecBase is obsolete: use the specs directly.
- Finding 3 above (descriptor / value bytes vs sha input) is still open: check at the subtree's
  second leaf call (LeafSetup.agree/span after a hash).
- BUILT: MerkleRecCall (callStep), MerkleRecRun (RQ, regsOf, wkr, enterRun, apart_of_disj, Chg.writes,
  writes_keep_stack), MerkleRecBytes (rootAt_mixin_writes), ssz_level_root/Pre (ENTER..jal 0x13c2,
  existential access list, 24 steps), ssz_level_root/Call1 (toCall, keep_readable, rangeSetup).
- TRAPS: kernel "deep recursion" from `simpa`/`(by simp)` on goals with `sp1 e` or concrete list
  proofs: use explicit rewrites and generic lemmas (rd_last, rd_prev). `bv_omega` with a variable
  `ofN F` in a big context ran > 20 min: use small Nat lemmas (cstack_of). `rw ... at this ⊢` can
  leave the goal unchanged silently.
- MerkleRecT.lean is a scratch bisect module: delete before finishing.
- Bisect helper: /tmp/claude-501/bis.py keeps chosen bullets of rangeSetup.

## Milestone: ssz_level_root step DONE (no sorry)
- ssz_level_root/{Pre,Call1,Sub,Mid,Fin,Tail,After,Zero,MixPre,Mix,Main}.lean build.
- `ssz_level_root.step`: from EqualAt of subtree (any range r, any call memory keeping the
  descriptor bytes, Sub.machine (b-144)) gives EqualAt spec sbR (Root.machine b) m a, when
  144+576 ≤ b ≤ spec.stackBound and 51 + sbS mc (stArgs a r) + ssz_hash_pair.steps ≤ sbR m a.
- Generic: MerkleRecCall.equalAt_of_done (Done + Ok + Chg + Ends -> EqualAt piece),
  callStep (Post has fkeep for frame bytes), MerkleRecBase.name_* (callee names).
- More TRAPS: `rfl` on BitVec literal sums (sp1 e + 0x10 + ofN 8 = sp1 e + 0x18) -> kernel deep
  recursion: use `bv_omega` standalone lemmas (add_lit). List reshaping with concrete BitVec
  elements by rfl too: do it in a generic lemma (rootAt_mixin_nested). omega treats `subArgs e a`
  and `stArgs a r` as different atoms: state `rfl` equations first.
- Next: ssz_level_leaf (packed copy loop needs lbu/sb op lemmas: none exist yet), then subtree.

## level_leaf progress
- BUILT: ssz_level_leaf/{Pre (ENTER0..mode test 0x12f6), Fin, Tail (AtFin/finish), ChildA (toChild,
  callChild via ssz_child_level.equal), ChildB (AfterC, stC, keepC, work_ge: 176 ≤ size), ChildC (toRoot:
  block 0x134e..0x1366, store of child work size at cwA), ChildD (rootSetup)}.
- NEXT: ChildE (callStep for ssz_level_root with IH, AtFin), Packed (byte copy loop; needs lbu/sb
  lemmas), Main (step).
- TRAPS: an RQ chain must START from a typed RQ (else `rfl : ?R x = some v` makes whnf blow up);
  give AgreeOn arguments a typed `have` before passing to call-site lemmas; macro names clash
  across imports (img): use imgR / imgL; `0#64` vs `0`: use addZ after `show (ofN 0 : Addr) = 0`.

## level_leaf progress 2
- BUILT: ChildE (pathChild: mode test -> AtFin through child_level.equal and the level_root IH;
  steps ≤ 16 + child stepBound + K), OpsB (lbu, sb), Copy (cpy, cpyAcc, cpy_read_keep, cpy_read_at,
  copyLoop: full induction over the byte loop 0x132a..0x133c, exits at 0x136a), PackedA (packedFacts),
  PackedB (Wz zero stores, wz_cases, away_wz, sub_run, toLoop: mode test -> 0x132a, n ≤ 17, view
  viewL with 29 = ofN cnt, 6 = srcOf, 31 = out), PackedC (chg_cpy, src_add).
- NEXT (PackedD): apply copyLoop from toLoop's state (M = writes e.cpu.mem (Wz ..)); AtFin:
  slots via cpy_read_keep + zero stores apart + enter_read64; placed via MerkleRecRun.placed_of_chg;
  chg via Chg.writesW (wz_cases) + chg_cpy; result via LevelWalk.LevelLeaf.result_iff_walk ent .mpr
  with leafWalk packed = packedLeafWalk (bytes: t < cnt -> cpy_read_at + src_add, else zero store byte).
- Then ssz_level_leaf/Main.lean `step` like ssz_level_root.Main (pre + case split mode).

## Milestone: ssz_level_leaf step DONE (no sorry)
- ssz_level_leaf/Main.lean `step`: EqualAt spec sbL (Leaf.machine b) m a from
  eqR : mode ≠ packed → ∀ mc, LevelRoot.entry mc (rootArgs m a) → AgreeOn desc → EqualAt LevelRoot (Root.machine (b-96)),
  hK : sbR mc (rootArgs) ≤ K, hsb : 274 ≤ sbL ∧ 48 + (400 + 5*2^64) + K ≤ sbL, 128+96 ≤ b ≤ stackBound.
- mr.sh now greps 'declaration uses' (sorry warnings).
- REMAINING: ssz_subtree_root (nothing written yet except folder Listed/Static), MerkleRec.lean joint
  induction, public_trace (none), registrations (Axioms/CheckRISCV64/scope.json), delete MerkleRecT.lean.

## Milestone: MerkleRec.lean joint induction DONE given SubStep (no sorry; built 2026-12-04)
- `Joint n`, `joint_succ (hS : SubStep)`, `joint_all`, `equal_root/equal_sub/equal_leaf (hS : SubStep)`:
  Spec.Equal of each contract (callees as in the contracts, which are transitive now) at machine bound
  recursiveStack, step bounds sbRoot/sbSub/sbLeaf = Bounds.rootSteps/subSteps/leafSteps consts (2^64) ℓ.
- `SubStep` (def in MerkleRec.lean) = the ssz_subtree_root step: from leaf EqualAt at Leaf.machine (b-128)
  on the same node at descriptor-preserving call memories, EqualAt subtree at Sub.machine b with sbSub,
  for subStack ℓ ≤ b ≤ stackBound. Budget constants for subtree: consts.sub = 400, loop = 64*(hp+64)+400,
  hash = 64 (subSteps = sub + K*(leafSteps+loop) + (K+64)*(hp+hash), K = 2^64).
- Axioms NOT yet printed: at the end of this run the reference files (FrameContractRoot.lean) were mid-edit by
  the reference agent landing gap C/D (sha apart, work end < 2^64, LeafKeep); the build of the import chain
  failed in their file. Rebuild ssz_level_root.Main, ssz_level_leaf.Main, MerkleRec after they land and fix
  positional projections if any break (my obtain patterns end with `_` so appended conjuncts are absorbed).
- NOT DONE: ssz_subtree_root (prove SubStep: frontier loop invariant via leafTurn/mergeRun/closeRun tail-recursion
  invariants, callStep for leaf and hash calls, LeafSetup/HashSetup from the reference; carry ShaSafe/wend/LeafKeep
  as hypotheses until the contract rows land), public_trace for all three, registration lines
  (Axioms.lean, CheckRISCV64.lean, scope.json).

## ssz_subtree_root (agent run 3, 2026-12-04)
- Contract rows LANDED: entries carry desc/value apart from sha, work end < 2^64; leaf result keeps lw size word.
  No ShaSafe/wend/LeafKeep hypotheses needed. MerkleRec chain builds.
- Plan B: track the reference exactly: Fm M i := if i ≤ dp then rootAt M (fr i) else empty; leaf loop invariant
  leafLoop leaf lo mm k (Fm M) (rootAt M hN) = leafLoop ... 0 F0 h0; merge invariant via mergeRun unfolding; close via closeRun.
- BUILT: ssz_subtree_root/Base (names dp cnt mm sz hN lw lws fr sp1, Facts, subR/aluR/andiR, tk_*, bit_and),
  Keep (loc_* frame words, keepR/agreeOf, notW (explicit 20 cases: omega with many ∨ hyps times out), l0agree,
  spanAgree, level64, MemOk, Regs9, cv view list, stOf, Regs9.ofSt), CallH (lay, lws_big, Hw, hashCall -> HPost).
- TRAP: `sz m a` vs `workSize m a.work` are different omega atoms: add `have eS : sz m a = workSize m a.work := rfl`.
- Repaired level_leaf ChildE (new leaf result conjunct: work size word kept) and PackedE; MerkleRec builds.
- BUILT subtree: CallL (leafCall via LeafEq, uses levelLeaf_call r5), Pre (ENTER..bltu 0x143c, 19 steps),
  Fin (AtFin at 0x15be, finish), Copy (copyStep generic COPY32), Zero (pathZero: 13 steps to AtFin).
- TRAP (again): an untyped `have B := q1 hf (brF ...)` makes `rfl : ?R x = some v` blow whnf: type every first RQ.
- NEXT: Setup (0x146c..0x14b0, cap cases, mode case, lw size store) -> AtL 0; Loop (AtL/AtM/AtC states), Close, End, Main.
- BUILT: States (leafF, Fm, Hm, AtL at 0x14b0, Fm_congr, Fm_set), Setup (capRun, rawH_eq, wk_head), Setup2 (layA, layP,
  layN, rawL_eq), Setup3 (memOk0, atL0, pathSetup: 0x143c -> AtL 0 in <= 21 steps).
- TRAP: a view entry replaced with wk_head must be FIRST in the regsOf list (else isDefEq timeout).
- TRAP: `simp`/`simpa` on decide goals over memory terms can be slow; use decide_eq_true/false.
- NEXT: Leaf turn (AtL k<mm -> leaf call -> AtM k 0 at 0x14ca), merge loop (AtM -> AtL k+1), leaf loop induction, close, end, Main.
- BUILT: Turn (AtM state at 0x14ca, memOk_loc), Turn2 (rootKeepS, Fm_keepS, Hm_keepS, toLeafCall), Turn3 (turnLeaf: AtL k<mm -> AtM k 0, <= 10 + leafSteps).
- TRAP: names q2 etc. from obtain shadow MerkleRec.q2; rename.
- BUILT: Merge (j_le/jle, mergeTest: 0x14ca..0x14d4 with raw bit value in viewT), Merge2 (mergeHash: bit 1 -> AtM j+1, <= 14 + hp).
- TRAP: refine with `?_` for the Seg proof leaves A/n/cs unsynthesizable: give the Seg term inline.
- NEXT: Merge3 mergeEnd (bit 0: copy h -> F[j], k+1 -> AtL), then loop inductions.
- BUILT: Merge3 (memOk_fr, toStore, frv), Merge4 (mergeEnd: bit 0 -> AtL k+1, 17 steps), Loop (mergeLoop, turn, leafLoopRun).
- Adding MemOk.wsize (work size word kept; needed for the subtree result's last conjunct).
- MemOk.wsize added everywhere (builds). BUILT: Close (AtC at 0x1520, pw, exitLoop, closeTest, zero_rd, zero_addr),
  Close2 (AtCq, closeTail, closeJump, closeCall).
- NEXT: Close3: four closing cases (bit1/pend0 at 0x1530.., bit1/pend1, bit0/pend1 call at 0x1568, bit0/pend0), closeStep,
  closing induction; End (0x1570: copy F[dp] or h to out -> AtFin); Main (SubStep).
- BUILT: Close3 (closeA, closeRun_step, Fm_at, frv'), Close4 (closeB, closeC, closeD). TRAP: pin (F1 := F1) (c0 := c0) in closeCall.
- NEXT: Close5 (closeStep, closeLoop induction), End (0x1520 at j=dp -> copy -> 0x15be), Main.
- DONE: Close5 (closeStep, closeLoop), End (AtE, pathEnd), Main (MerkleRec.subStep : SubStep; ssz_level_root.equal,
  ssz_subtree_root.equal, ssz_level_leaf.equal unconditional). All build. NEXT: axioms, public_trace, registration.
- Registration: appended import ssz_subtree_root.Main + 4 #print axioms lines to RISCV64/Axioms.lean and
  tests/runner/lean/CheckRISCV64.lean. scope.json update pending axioms result.
- NOT DONE: public_trace for the three (needs a two-run induction over the trio + hash_pair/child_level traces;
  block lemmas keep access lists existential).
- FINAL (run 3): lake build CheckRISCV64 passes; subStep and the three equal theorems depend on
  [propext, Classical.choice, Quot.sound]. scope.json: three entries status proved, not_proved = public_trace.
