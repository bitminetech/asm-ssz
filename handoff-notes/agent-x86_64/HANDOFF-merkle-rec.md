# Handoff: ssz_level_leaf / ssz_subtree_root / ssz_level_root (x86-64), joint induction

Build: scratch mr/b.sh <Module> (lake build, errors only, log mr/last.log). One build at a time.
Disassembly of current ssz.o: scratch now.dis (level_leaf 0x1570, level_root 0x1620, subtree_root 0x16c0).

## RUN 2 (2026-12-03 late): task B and readable-in-text DONE, `lake build CheckX86_64` passes (exit 0, no sorryAx)
Build helper: scratch mr/bb.sh <Module> (errors only; log mr/last.log).

### ssz_level_leaf/ (started run 2; all build)
- Code.lean: blocks preB 0x0e, packB 0x24 (to 0x6a), movsbI 0x6a, jmpI 0x6c (to 0x9f), childB 0x6e, callC 0x7e
  (child_level), rootB 0x83, callR 0x9a (level_root), zeroD 0x9f, leaveCode 0x8 4 at 0xa1, retI 0xaf; size 0xb0;
  targets callC_target, callR_target, jne_target, jmp_target. All `listed` by decide.
- Entry.lean: Setup e m a N (big : 168 ≤ N), Allowed, CallOk, LPiece, SP = R - 56, arg regs, stack_iff,
  rsp_sub (k ≤ 160), stack_frame [R-160, R+8), keep0_M1, keep0_text, level_u64, index_u64, depth_le (k ≤ 64).
- Steps.lean: subRR_step, cmpRR_step, cmovb_step. Copy.lean: generic rep movsb (movsb_step, movsb_acc,
  copyMem, copyAcc, copy_run r member link j) — copied from encode_value/Copy.lean, over any routine.
- Blocks.lean: pre_facts/access/rsp/straight; pack_facts (packZ, packA, packB', packI, packC = min 32 (B - I<<<5)),
  pack_access/rsp/straight; child_facts/access/rsp/straight; root_facts (rootW = [r14] - 0x68 stored at
  rbp+0x60)/access/rsp/straight.
- Head.lean: AtJ e m a j u (live, df, rip, rsp = SP, rbx..r15 = args, rbp kept, mem = M1 e); Setup.enter_piece,
  Setup.pre (12 steps to AtJ 0x1d), Setup.dispatch (2 steps to AtJ (if mode = packed then 0x24 else 0x6e)).
- Final.lean: Exit e g (at 0x9f: live, text, df, rsp = SP, Saved), leave_df, Setup.post (8 steps to the ret at
  0xaf; rsp, callee-saved, rax 0, mem kept), Setup.return_read.
- In CheckX86_64: call_piece, Setup.dispatch, Setup.post, copy_run (all clean axioms).

### Generic call piece (MerkleRecCall.lean, builds) — use it for every call site
- `MerkleRec.call_piece`: from EqualAt of the callee at mc, the fetched call, callee admissible env ce, notRet,
  callAcc (accessOf call = push), pushStack, depS, cstack (callee stack ⊆ caller stack), hsb (spec bound ≤
  ce.bound), depC, rd/wr (callee readable/writable outside caller stack are Allowed), hname, hcallees ⇒
  Piece e N Al C s f ((s.rip,i)::trace) (1+len) ∧ run = project ce f trace ∧ Exec ∧ Guarantees ∧ Returned ∧ live ∧ text.
- `MerkleRec.depC_of`: depC from R'.toNat + 8 + d = R.toNat + 8, b ≤ R'.toNat + 8, d + b ≤ N.
- Per call site still needed: the callee env (⟨link, step call s, authority, b⟩), its Admissible (template
  level_root/CallSAdm.lean, child_level/CallAdm.lean), and the After structure from Guarantees.unchanged/result.

### ssz_subtree_root/Code.lean (builds): every block listed (decide), size 0x244; see the docstring for the
  label map. Call displacements: level_leaf at 0xf1, hash_pair at 0x11f, 0x1af, 0x1d2. Targets lemmas not yet written.

- NEXT for level_leaf: Packed.lean (pack block 14 + copy_run n+1 + jmp 1 → 0x9f; out = packedLeafWalk via
  LevelWalk.packedLeafWalk_eq; no-wrap from MerkleWalkBounds2.packed_nowrap/packed_cover; source in slotSpan,
  readable; out apart from value: ApartFromValue), CallC (childB + callC through LocalCall.call with
  ssz_child_level.equal, CallSiteLeaf.childLevel_call), CallR (rootB + callR with the induction hypothesis at
  RootSetup, CallSiteLeaf.levelRoot_call), Final (zero, leave 0x8, ret; template level_root/Final.lean), Step.
- Machine.lean: `Returned` gains a 4th conjunct `f.flags.df = false` (shape: rip ∧ rsp ∧ (∀ saved) ∧ df).
  `Admissible.dataApart` is now `∀ p, writable p → ¬code e.link p` (readable bytes may lie in the text: the
  zero hash table; reads of code bytes already drop out of dataBytes). stackApart unchanged.
- New X86_64/Df.lean: keepsDf (ops that keep DF), operation_good/decodeAt_keeps (decoder never returns
  cld/std, structural proof, 5 s), Df.step_df, fetchLinked_df (sha part via asm-crypto scalar_platform_frame),
  Run.df. Exec.lean: Exec.df (ex.df adm.direction : f.flags.df = false).
- Repairs: Returned constructions add `run.df.trans h.adm.direction` (value_level, child_level, gindex,
  verify, hash_pair via ex.df); dataApart call sites drop the Or.inr; child_level Var2.text_level now uses
  walkBytes (64 ≤ d, d+8 ≤ 80); callee dataApart proofs one line. level_root: DfClear/HashDf hypotheses gone
  (dff := R.2.2.2), step returns only EqualAt.
- Contracts now list callees = closure (CHANGES.md row). withBC still used; switch to withBound at the end.

## Findings (design facts, verified)
- Frames (bytes from R+8 down, R = entry RSP): level_leaf 64 (6 push + sub 8 + ret slot), level_root 112
  (sub 0x38), subtree_root 128 (sub 0x48). Sum 304 = L0.cycleFrame .x86_64. Callee regions: a callee entered at
  caller RSP R - frame + 8 ... needs caller bound >= frame + callee bound.
- `Machine.machine` admissible asks `e.bound = boundOf m a`. With the constant contract bound (recursiveStack 4224)
  a callee's region pokes below the caller's, so the induction runs at a cumulative bound and lifts at the end.
- CONTRACT GAP (reference agent documented it in CallSiteLevelRoot.lean, CallSiteSubtree2.lean): ssz_hash_pair's
  entry needs `Apart ctx 64 sha 88` (and for subtree_root also zero table %8 and apart from sha); no L0 entry gives
  it. The level_root/subtree_root steps must take these as hypotheses (MixSetup.ctxApart, HashSetup.*). The final
  `equal` theorems for the contracts as written cannot be closed until the L0 entries (Context) give them.
- Measure LANDED (22:56): Reference/CallSiteMeasure.lean `Measure.measure D i f = 3 * workNeed D i + rank f`
  (leaf 0, subtree 1, root 2), measure_root_sub, measure_sub_leaf, measure_leaf_root. Bounds: CallSiteBounds.lean
  rootStack isa l = l*304+576 (x86), subStack = -112, leafStack = -128, stack_* inequalities, *_le_contract for
  l <= 12, levelsOf_root_le (ONLY the root node: second contract gap, L0 entries do not bound levelsOf of an
  arbitrary node), step bounds rootSteps/subSteps/leafSteps over StepConsts c and a leaf-count bound K.
- BLOCKER A (shared Machine.lean, not ours): `Machine.calls` lists every call of a run, nested ones included,
  but contracts list DIRECT callees (`ssz_level_root.callees = [subtree_root, hash_pair]`). Any level_root run
  with mixin = 1 calls hash_pair, whose run calls crypto_sha256 (ssz_hash_pair.equal: G.calls, and its code does
  call it), so level_root's run.calls contains "crypto_sha256": Guarantees.calls is FALSE for level_root,
  subtree_root (every merge) and level_leaf (child_level -> value_level; level_root -> ...). Fix: count only
  depth-0 calls in Machine.calls (or make callees transitive). Workaround here: MerkleRec.closure and withBC
  (contract with stackBound := b, callees := closure); pieces use CallOk c := c ∈ closure.
- BLOCKER B (shared Machine.lean): `Machine.Returned` has no direction-flag clause (System V: DF clear on
  return). After a callee returns the caller cannot meet the next callee's Admissible.direction. Needed at:
  level_root hash call after subtree_root; subtree_root leaf/hash calls after earlier calls; level_leaf root call
  after child_level. Workaround: MerkleRec.DfClear r args R W m (every finished run from an admissible entry ends
  with df = false) as a hypothesis per callee; the joint induction carries it for the three functions, and needs
  it as an outside lemma for ssz_hash_pair and ssz_child_level (not proved anywhere; sha part needs asm-crypto
  CallResult df or a df lemma for its ScalarForm ops). x86lean changes df only in `.flagop .cld/.std`
  (X86/Semantics.lean:2372).
- workSize >= 72 on a level_root entry: SubtreeContract.own_le_need (subtreeOwnBytes d = 8 + 32 (d+2)).

## DONE
- MerkleRecBound.lean (builds): stack_iff_gen, shrink, stack_shrink, withBound (spec with stackBound := b),
  admissible_shrink, dataBytes_shrink, equalAt_mono (EqualAt at machine bound b and contract bound b  =>
  EqualAt at machine bound B >= b and the contract's own bound when b <= spec.stackBound).

- MerkleRecPiece.lean (builds): generic Piece e N Al C (routine-free), pcOf r link j, one_run, fetch_listed,
  block_piece, one_piece (take routine r and member), SafeAcc, safe_of_acc, Piece.weaken.
- MerkleRecMachines.lean: Leaf/Root/Sub .args and .machineAt b.
- ssz_level_root/ (builds): Code (blocks preB 0x0e, mixB 0x48, calls 0x3b/0x7b, je 0x46, zero 0x80, leave 0x82,
  ret 0x90, size 0x91, cmpMId_step), Blocks (pre/mix facts, access, rsp, straight), Entry (Setup e m a N with
  688 <= N, stack_iff, apart_frame, Keep0, Saved, level_u64), Head (AtS at 0x3b: head : 19 steps), CallS (call_step_eq, mcS, mc_eq, mc_off, range_setup : RangeSetup m
  (mcS u) a (rS e)), CallSAdm (cstackS_iff, call_admissible for callee bound b with b + 112 <= N), CallSRun
  (AfterS; call_run: from EqualAt (withBC SubtreeRoot.spec bS) sbS (Sub.machineAt bS) at (mcS u) (stArgs a (rS e)),
  bS + 112 <= N, sbS <= T, DfClear => piece of 1 + k <= 1 + T steps to AfterS), Mid (cmp/je: mid gives the
  state at 0x80 if mixin = 0 else 0x48, 2 steps; level_low_u64).
- ssz_level_root DONE as an induction step (all build, `lake build CheckX86_64` passes, axioms clean):
  MixBytes (mixMem, mixMem_root: u64 len + 3 zero words = mixinBytes len), CallH (AtH, mix_piece 9 steps),
  CallHRun (AfterH, mcH_eq/mcH_off, mix_setup : MixSetup), CallHRun2 (cstackH_iff, hash_admissible, hash_run via
  ssz_hash_pair.equal), Final (Exit at 0x80, post 8 steps, leave_df, return_read), Step:
  `Ssz.X86_64.ssz_level_root.step bR sbR m a ent (big : 688 <= bR m a) T bS sbS (hS : SubOk m a (bR m a) T bS sbS)
   (hpDf : HashDf) (hT : stepsWith T <= sbR m a) : EqualAt (withBC spec bR) .x86_64 sbR (Root.machineAt bR) m a ∧
   DfClear level_root (Root.args a) (readable m a) (writable m a) m (bR m a)`.
  stepsWith T = 41 + T + (38 + callSteps 64). SubOk = forall mc r, RangeSetup m mc a r -> callee EqualAt (withBC)
  ∧ DfClear ∧ bS + 112 <= bR m a ∧ sbS <= T. HashDf = DfClear of ssz_hash_pair everywhere (UNPROVED, blocker B).
  ctxApart now comes from the entry (Setup.ctxApart = 16th conjunct, landed 2026-12-03 late).
  Axioms.lean in the folder; CheckX86_64 prints equalAt_mono and ssz_level_root.step.
- Traps: omega can hit max recursion on goals with literals 576/680 after rw of a structure field: move the
  arithmetic into a separate Nat lemma (iffH). `congr 1` on rootAt/ByteArray equality times out: use
  List.map_congr_left. Multi-line `{s with ...}` in statements fails to parse: one line.
- NEXT: ssz_subtree_root folder (two loops; template = level_root files; HashSetup/LeafSetup from
  CallSiteSubtree*.lean; zero8/zeroSha now from entry), ssz_level_leaf (packed: rep movsb loop, one byte per step;
  child: child_level call via ssz_child_level.equal + level_root via RootSetup), then MerkleRec.lean: strong
  induction on Measure.measure (equal_of_induction pattern, but over the joint statement for the three specs at
  withBC/cumulative bounds rootStack/subStack/leafStack of levelsOf), then lift with equalAt_mono ONLY after
  blockers A and B are fixed in Machine.lean (calls depth-0, DF in Returned).

## Plan
- Step theorems, one per function, each parametric in callee bound functions and taking the callee EqualAt
  (withBound) as hypothesis quantified over the call-site Setup structures (RangeSetup, MixSetup, LeafSetup,
  HashSetup, RootSetup):
  root_step: (forall mc r, RangeSetup m mc a r -> EqualAt sub ...) -> EqualAt root (bound need) m a
  sub_step:  (forall mc x k, LeafSetup ... -> EqualAt leaf ...) -> EqualAt sub
  leaf_step: (forall mc, RootSetup ... -> EqualAt root ...) -> EqualAt leaf
- MerkleRec: induction on the level measure n: leaf(n) from root(n-1), then sub(n), then root(n).

## RUN 3 (2026-12-04): ssz_level_leaf step DONE (all build, no sorry)
- New files in ssz_level_leaf/: PackedMem (copyMem_nat, mixMem_outside/zero, copy_src), Packed (OffOut, copy_piece),
  Packed2 (`Setup.packed`: 0x24 -> Exit, n <= 48, OffOut, result), CallC (AtC, AfterC, child_block, adm_child,
  work_room: work >= 176), CallCRun (`call_child`: k <= 110 + 5 idx, via ssz_child_level.equal + call_piece),
  CallR (holdsU64_same, holdsLevel_same, AtR, root_block), CallRAdm (la, cenvR, mcR, root_setup : RootSetup,
  adm_root), CallRRun (RootOk, call_root), Step.
- `Ssz.X86_64.ssz_level_leaf.step bR sbR m a ent (big : 168 <= bR m a) T bS sbS
   (hS : mode != packed -> RootOk m a (bR m a) T bS sbS) (hT : stepsWith (idx m a) T <= sbR m a) :
   EqualAt (withBC spec bR) .x86_64 sbR (Leaf.machineAt bR) m a`; stepsWith k T = 147 + 5k + T.
  RootOk m a N T bR sbR = forall mc, RootSetup m mc a -> EqualAt (withBC LevelRoot.spec bR) sbR (Root.machineAt bR) mc (la m a)
   ∧ bR mc (la m a) + 64 <= N ∧ sbR mc (la m a) <= T.  (la m a = lrArgs a (childOf m a).1 (childOf m a).2)
- NEXT: ssz_subtree_root.
- Leaf step now returns `EqualAt ... ∧ LeafKeep bR m a` (LeafKeep: every finished run of a non-packed leaf keeps
  the 8 bytes at `work` — the leaf contract lets a leaf write its whole work, but ssz_subtree_root calls every
  leaf with the same work area and needs its size word kept (LeafSetup.lwSize); the joint induction carries it).
- CONTRACT GAP C (found run 3, blocks ssz_subtree_root.equal as written, hence level_root and level_leaf):
  the entries never require the value's bytes (slotSpan) or the descriptor bytes to be apart from the `sha`
  ByteList input [sha+24, sha+88), which every ssz_hash_pair call writes. Counterexample sketch: Vector[uint64,12]
  (3 packed chunks, depth 2) whose bytes start at sha-40: chunk 2 = [sha+24, sha+56). The merge after leaf 1
  copies chunk0||chunk1 into the sha input, so leaf 2 reads chunk0 bytes; the contract result uses chunk 2.
  ShaList header (88,24,64) sits in chunk 1's last 24 bytes, all other conjuncts hold. In the proof: LeafSetup.agree /
  span (L0Agree.desc, slotSpan agreement) cannot be shown for a leaf after a hash. Workaround in subtree files:
  `ShaSafeOf m ctx desc node slot` hypothesis in `Setup` (ssz_subtree_root/Entry.lean).
- ssz_subtree_root/: Entry (Setup with sha : ShaSafe, SP = R-120, fs e k slots, lo0/dp/cnt/mm/hN/lw/lws/leafF,
  work_split, depth_le64), Steps (testAl_step, testAl_e, cmova_step, incM_step', cmpRM_step'). All build.
- ssz_subtree_root/ (run 3, all build): Code2 (sub-block listings, jump targets t_*, generic jcc_piece/jmp_piece),
  Blocks1-4 (facts/access/rsp/straight of preB, zeroH, copy32 (generic, copy4), cntB, capB, workB, sizeB, leafB,
  m21B, mergeB, storeH, c41B, c1B facts only), Frame (rq_store_other, slot_other, slot_far, store_fs_off, saved_fs,
  saved_far), Head (`head`: 19 steps to AtB with lo<cnt ∧ rip 0x6f ∨ cnt<=lo ∧ rip 0x3a), Final (Exit at 0x233, post 8),
  ZeroPath (`zero_path`: 13 steps to Exit, keep, result), Core (Core state of the loops, FrOK, lws_ge, core_transfer,
  core_fs), Start (count_part: 0x6f -> AtW at 0x8c, <= 9 steps), Start2 (xor_piece, work_part: AtW -> Core at 0xc7,
  rbp = 0, <= 16 steps). TRAP: generalize `decide (... memory number ...) = b` in jcc pieces before cases (whnf).
  TRAP: literal `+ 8` in lea results shows as `↑8` (Nat cast): write ((8 : Nat) : Val) to match, or finish by
  `apply BitVec.eq_of_toNat_eq; simp`.
- NEXT subtree: leaf loop (label 20: cmp20/jae20, leafB, call leaf (EqualAt hyp + LeafKeep), j0, merge loop
  label 21 with hash calls at 0x11f, store F[j]), closing loop (label 41, hash calls 0x1af, 0x1d2), fin (0x1dc..),
  Step.
- (run 3, later) ssz_subtree_root/ CallH (l0agree), CallH2 (call_eq, cenvC, cstackC_iff/sub, node_not_stack,
  level_apart, lw_apart), CallH3 (`hash_call j d ...`: generic hash_pair call from a Core state, keeps Core, h =
  hashPair(rootAt left, rootAt right), keeps bytes off h/stack/sha input and all frame slots), CallL (LeafOk,
  calleeName_ll, xW = R-88 index word, slot_not_leafW), CallL2 (`leaf_call`: from Core at 0xf1, needs LeafOk; gives
  Core at 0xf6, h = leafF (lo+kk), FrOK kept, frame slots kept). All build; CheckX86_64 prints them.
- GAP D (model edge, hypothesis `wend` in subtree Setup): when the work area ends exactly at 2^64 and the leaf work is
  empty (packed level, size = workNeed, depth = depthFor chunks), lw = 2^64 is not a 64-bit argument, so the leaf call
  is not Admissible (argFit) and its EqualAt cannot be used. Setup.wend : work + size < 2^64.
- NEXT: label 20 loop (state: Core, rip 0xc7, rbp = k, FrOK F, rootAt hN = hv, leafLoop ... 0 F0 h0 = leafLoop ... k F hv),
  label 21 merge loop (slot 0x38 = j, mergeRun F k 0 (leafF (lo+k)) = mergeRun F k j hcur), store (copy32 h -> F[j],
  setSlot), close loop label 41 (slot 0x28 pending, closeRun), fin (0x1dc: copy h or F[dp] to out), Step
  (template ssz_level_root/Step.lean), then MerkleRec.lean joint induction (statements in CallSiteBounds comment;
  extra conjuncts: LeafKeep for leaf; side hypotheses ShaSafe and wend propagate: root->subtree same node/work,
  subtree->leaf same desc/node, leaf->root child span ⊆ parent span, child work end = parent work end).

## RUN 4 (2026-12-04): contract change landed; subtree loops
- Contract landed: entries have sha/wend conjuncts; leaf+subtree results have workSize kept. Repaired:
  level_leaf Packed2, CallRRun (wk); subtree ZeroPath (workSize), CallL (LeafOk without LeafKeep,
  slot_not_leafW for work <= p < hN), CallL2 (new LeafSetup.keep, res has hws, extra conclusion: work word kept),
  Entry (sha, wend are now THEOREMS from CallSite.Bounds.sub_shaWork; no Setup fields).
- New (all build): Loop1 (accessOf_cmpRM/cmpMI/incM/incR/xorD, WZ, LSt, one_frame, slot_bytes, node_bytes, fr_keep,
  rootAt_keep, wz_keep, core_mem, zero_root), LoopArith (all_bits, bit_lt, shr_bit, shr_bit_d),
  Loop2 (lst_transfer, lst_fs, test20, fs_acc, leaf_part), Loop3 (MSt, mergeTurn, k_lt, test21, merge_turn,
  merge_end, bits_bound, merge_loop), Loop4 (acc32, copy_safe, ta32, store_part), Loop5 (turnSteps, leaf_turn,
  leaf_loop: LSt at 0xc7 k=0 -> LSt at 0x15e with leafLoop), Blocks5 (c1 access, zjB, argP, c2B, outH).
- TRAP: `if_neg (by decide)` against a jcc state rip hits max recursion: `show (if (false = true) then A else B) = _`
  with explicit A B, then `rw [if_neg Bool.false_ne_true]`.
- NEXT: Loop6 closing loop (0x15e..0x1dc), Fin (0x1dc..0x233), Step.
- (run 4 later) SUBTREE STEP DONE: Loop6 (CSt, ctx_zero_core, zero_addr, close_start, test41, bit41, close_inc),
  Loop7 (closeStep, closeRun_step, closeTurn, close_hash, argcall), Loop8 (bit_set), Loop9 (bit_clear, close_turn,
  close_loop), Fin (out_copy, fin_part), Step (`Ssz.X86_64.ssz_subtree_root.step bS sbS m a ent (big: 704 <= bS m a)
  T bL sbL (hL : LeafOk m a (bS m a) T bL sbL) (hT : stepsWith (mm m a) T <= sbS m a)`; stepsWith k T =
  74 + k*turnSteps T + 64*(closeTurn+2)). Start2.work_part now also gives the work word kept. core_mem's lw
  disjunct is guarded by mode != packed. level_root.Step rebuilt OK against new contracts.
- NEXT: X86_64/MerkleRec.lean joint induction (plan: bounds rootStack/subStack/leafStack of levelsOf; step fns
  leafS (recursive), subS l = sub.stepsWith (2^64) (leafS l), rootS l = root.stepsWith (subS l); DescSame via
  Frame.descSame_of_agree, Frame.workNeed_same, Frame.info_same/fuel_same for levelsOf).
- (run 4) JOINT INDUCTION DONE: X86_64/MerkleRecSteps.lean (leafS/subS/rootS, monotonicity, stack numbers,
  levelsOf_same, measure_same), X86_64/MerkleRec.lean (lvL/lvS/lvR, bL/bS/bR, sbL/sbS/sbR, Q, leaf_case,
  sub_case, root_case, joint, equalAt_closure, and `Ssz.X86_64.ssz_level_leaf.equal`, `ssz_subtree_root.equal`,
  `ssz_level_root.equal` against the contracts at spec.stackBound). TRAP: never let defeq relate
  (la m a).node with childSlot ...: rw with simp-proved equalities, unfold childOf/LevelLeaf.D before exact.
- NEXT: publicTrace for the three, witness for level_root, CheckX86_64 + scope.json entries.
- (run 4) Axioms of the three `equal` and subtree `step`: [propext, Classical.choice, Quot.sound].
  CheckX86_64 got `import SszProofs.X86_64.MerkleRec` and prints joint, the three equal, subtree step/leaf_loop/close_loop.
  scope.json: the three entries now status proved (public_trace and non_vacuity "missing").
  ssz_level_root/Witness.lean written (copy of child_level witness + work 0x200800 size 512, out 0x200a00,
  bound 4224); not yet built when this line was written.
- NOT DONE: publicTrace of the three (needs a two-run relational joint induction; child_level's took ~800 lines).
- (run 4 end) ssz_level_root/Witness.lean builds: `Ssz.X86_64.ssz_level_root.Witness.nonvacuous` (clean axioms), in
  CheckX86_64 and scope.json. `lake build CheckX86_64` passes (exit 0, no sorryAx). Remaining: three publicTrace.
