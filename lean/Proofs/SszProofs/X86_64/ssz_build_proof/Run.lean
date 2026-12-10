import SszProofs.X86_64.ssz_build_proof.Result

/-! The run of `ssz_build_proof` from the entry to label 99 (offset 1291):
- `pass_run`: one pass from label 30 (`ssz_value_level`, the work block, the level induction);
- `refused`: a refusal label of the level induction to label 99;
- `ok_exit`: label 79 (`xor %eax, %eax; jmp 99f`);
- `main`: SETUP_CTX, pass 0, the branch size check, pass 1;
- `to99`: the head, its refusals, and `main`.
`Fin99`: a state at label 99 with the memory off the footprint and the stack as at entry and
the contract result in RAX and memory. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)

/-- A state at label 99 with the contract result. -/
structure Fin99 (e : Env) (m : Bytes) (a : Args) (u : Cpu) : Prop where
  frm : At e 1291 u
  keep : ∀ p, ¬stack e p → ¬writable m a p → u.mem.read p = m p
  res : result m a (u.regs.get .rax).toNat (fun p => u.mem.read p)

/-- The step bound: 264 instructions of its own, `ssz_value_level` and `ssz_child_level` aside,
and 12 levels of `lvS` in each pass. -/
def stepBound (m : Bytes) (a : Args) : Nat := 264 + 24 * lvS m a

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- Label 30 to label 31 of the top level: the `ssz_value_level` call and the work block. -/
theorem pass_top (hb : Big m a) {P : Nat} {u : Cpu} (hu : At30 e m a P u) :
    ∃ tr v n, BPiece e m a u v tr n ∧ n ≤ 85 ∧
      At31 e m a P (a.scratch + 160) (a.scratch + 256) (descriptorAt m a.type).root
        (MerkleLinks.topSlot m a.type a.value) 0 [] v := by
  obtain ⟨t1, v1, p1, a1⟩ := h.slot_part hu hb
  obtain ⟨t2, v2, k2, k2le, p2, a2, _⟩ := h.call_value hb v1 a1
  obtain ⟨t3, v3, p3, a3, -⟩ := h.work_part hb a2
  exact ⟨_, _, _, (p1.append p2).append p3, by omega, a3⟩

/-- The root node has at most 12 levels and they fit the fuel of the reference. -/
theorem root_levels :
    levelsOf (descriptorAt m a.type) (descriptorAt m a.type).root ≤ 12 ∧
      levelsOf (descriptorAt m a.type) (descriptorAt m a.type).root ≤ valueFuel (descriptorAt m a.type) := by
  have l12 := CallSite.Bounds.levelsOf_root_le m a.type h.entry.1.1
  have rl := (CallSite.BuildProofCall.top_valid h.entry).1
  unfold Builder.maxLevels at l12
  unfold valueFuel
  omega

/-- One pass from label 30 to its end. -/
theorem pass_run (hb : Big m a) {P : Nat} (hP : P ≤ 1) (hbig : P = 1 → 24 + 32 * dOf m a ≤ branchSize m a.branch)
    {u : Cpu} (hu : At30 e m a P u) :
    ∃ tr v n, BPiece e m a u v tr n ∧ n ≤ 85 + 12 * lvS m a ∧ Out e m a P [] v (topR m a) := by
  obtain ⟨t1, v1, n1, p1, n1le, a1⟩ := h.pass_top hb hu
  obtain ⟨l12, lf⟩ := h.root_levels
  obtain ⟨t4, v4, n4, p4, n4le, o4⟩ := h.levels hb hP hbig (valueFuel (descriptorAt m a.type)) lf a1
  have mm := Nat.mul_le_mul_right (lvS m a) l12
  refine ⟨_, _, _, p1.append p4, ?_, ?_⟩
  · omega
  · have hX : proofLevels (descriptorAt m a.type) m (valueFuel (descriptorAt m a.type))
        (refL m a (descriptorAt m a.type).root (MerkleLinks.topSlot m a.type a.value)) (index m a) (dOf m a - 0) =
        topR m a := by
      rw [Nat.sub_zero (dOf m a)]
    rw [hX] at o4
    exact o4

/-- A refusal label of a pass to label 99. -/
theorem refused {c : Nat} {v : Cpu} (i : Inv e m a v.mem) (hr : walkRef m a = .error c)
    (hc : (c = Status.PATH_INTO_MIXIN ∧ At e 1265 v) ∨ (c = Status.PATH_INTO_PACKED ∧ At e 1272 v) ∨
      (c = Status.PATH_INTO_GAP ∧ At e 1279 v) ∨
      (c = Status.PATH_INTO_GAP ∧ At e 1291 v ∧ (v.regs.get .rax).toNat = Status.PATH_INTO_GAP) ∨
      (c = Status.PATH_PAST_SPINE ∧ At e 1286 v)) :
    ∃ tr g n, BPiece e m a v g tr n ∧ n ≤ 2 ∧ Fin99 e m a g := by
  rcases hc with ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv⟩ | ⟨rfl, hv, hx⟩ | ⟨rfl, hv⟩
  · obtain ⟨t, g, p, ag, ra, gm⟩ := h.refuse l_b1265 l_j1270 (j1270_target e.link) hv
    refine ⟨_, _, _, p, le_refl _, ag, fun q ns nw => by rw [gm]; exact i.keep q ns nw, ?_⟩
    rw [ra]; exact res_error h.entry hr _
  · obtain ⟨t, g, p, ag, ra, gm⟩ := h.refuse l_b1272 l_j1277 (j1277_target e.link) hv
    refine ⟨_, _, _, p, le_refl _, ag, fun q ns nw => by rw [gm]; exact i.keep q ns nw, ?_⟩
    rw [ra]; exact res_error h.entry hr _
  · obtain ⟨t, g, p, ag, ra, gm⟩ := h.refuse l_b1279 l_j1284 (j1284_target e.link) hv
    refine ⟨_, _, _, p, le_refl _, ag, fun q ns nw => by rw [gm]; exact i.keep q ns nw, ?_⟩
    rw [ra]; exact res_error h.entry hr _
  · refine ⟨_, _, _, Piece.nil v, by omega, hv, fun q ns nw => i.keep q ns nw, ?_⟩
    rw [hx]; exact res_error h.entry hr _
  · obtain ⟨t, g, p, ag, ra, gm⟩ := h.movE_piece l_b1286 hv
    refine ⟨_, _, _, p, by omega, ag, fun q ns nw => by rw [gm]; exact i.keep q ns nw, ?_⟩
    rw [ra]; exact res_error h.entry hr _

/-- Label 79: `xor %eax, %eax; jmp 99f`. -/
theorem ok_exit {u : Cpu} (hu : At e 1240 u) :
    ∃ tr g, BPiece e m a u g tr 2 ∧ At e 1291 g ∧ g.regs.get .rax = 0 ∧ g.mem = u.mem := by
  have p1 := one_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 1240 b1240 l_b1240 u hu.rip hu.live
    hu.text rfl rfl (by simp [b1240, accessOf_binRegReg, safeAcc_nil]) (by rw [hu.rsp]; exact h.dsp)
  rw [show X86.step b1240 u = _ from zeroEax_step u hu.live 2] at p1
  generalize hz : ({u with regs := u.regs.set .rax 0, rip := u.rip + BitVec.ofNat 64 2, flags := Flags.logic .d 0 (u.oracle.bits u.oracle.cursor) u.flags, oracle := u.oracle.draw.2} : Cpu) = z at p1
  have zl : z.ms = none := by rw [← hz]; exact hu.live
  have zm : z.mem = u.mem := by rw [← hz]
  have za : At e 1242 z := by
    refine ⟨zl, by rw [zm]; exact hu.text, ?_, ?_, ?_, by rw [zm]; exact hu.saved⟩
    · rw [← hz]; show (Flags.logic .d 0 _ u.flags).df = false; rw [df_logic]; exact hu.df
    · rw [← hz]; show u.rip + _ = _; rw [hu.rip, pcOf_next]
    · rw [← hz]; show (u.regs.set .rax 0).get .rsp = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.rsp
  have zr : z.regs.get .rax = 0 := by rw [← hz]; show (u.regs.set .rax 0).get .rax = _; rw [Regs.get_set_same]
  obtain ⟨t2, g, p2, ag, rg, mg, _⟩ := h.jmp_piece l_j1242 (j1242_target e.link) (by decide) za
  exact ⟨_, _, p1.append p2, ag, by rw [rg]; exact zr, by rw [mg, zm]⟩

/-- The result of a finished pass 1. -/
theorem ok_res (hb : Big m a) (i2 : 2 ≤ index m a) {rest : List ByteArray} (hr : topR m a = .ok rest)
    (hbig : 24 + 32 * dOf m a ≤ branchSize m a.branch) {u : Cpu} (ok : Ok768 e m a rest u) :
    result m a 0 (fun p => u.mem.read p) := by
  have hw : walkRef m a = .ok rest.reverse := by
    rw [walk_ok h.entry i2 hb hr, if_neg (Nat.not_lt.mpr hbig)]
  have hl := levels_len h.entry i2 hr
  have dl := h.d_lt
  have b0 := holds_of (MerkleWalkBounds.u64At_lt _ _) (h.branch_size_word ok.inv)
  have b8 := holds_of (by decide) ok.head.1
  have b16 := holds_of (by omega) ok.head.2
  have bn := nodes_eq hl ok.nodes b8.2 b16.2
  have goal : Status.OK = Status.OK ∧ u64At (fun p => u.mem.read p) a.branch = branchSize m a.branch ∧
      HoldsU64 (fun p => u.mem.read p) (a.branch + 8) 24 ∧
      HoldsU64 (fun p => u.mem.read p) (a.branch + 16) rest.reverse.length ∧
      branchNodes (fun p => u.mem.read p) a.branch = rest.reverse := by
    refine ⟨rfl, b0.2, b8, ?_, bn⟩
    rw [List.length_reverse, hl]; exact b16
  have := BuildProofWalk.BuildProof.result_iff_walk m a 0 (fun p => u.mem.read p) h.entry
  dsimp only [walkRef] at hw
  rw [hw] at this
  exact this.mpr goal

/-- SETUP_CTX, pass 0, the branch size check and pass 1: from the head state at 88 to label 99. -/
theorem main {u : Cpu} (hu : Hd e m a 88 u) (hb : Big m a) (i2 : 2 ≤ index m a) :
    ∃ tr g n, BPiece e m a u g tr n ∧ n ≤ 230 + 24 * lvS m a ∧ Fin99 e m a g := by
  obtain ⟨t1, v1, p1, a1⟩ := h.ctx_part hu hb i2
  obtain ⟨t2, v2, n2, p2, n2le, o2⟩ := h.pass_run hb (Nat.zero_le 1) (fun c => absurd c (by decide)) a1
  cases hr : topR m a with
  | error c =>
    rw [hr] at o2
    obtain ⟨i2', hc⟩ := o2
    have hw : walkRef m a = .error c := walk_err h.entry i2 hb hr
    obtain ⟨t3, g, n3, p3, n3le, fg⟩ := h.refused i2' hw hc
    exact ⟨_, _, _, (p1.append p2).append p3, by omega, fg⟩
  | ok rest =>
    rw [hr] at o2
    have a2 : At70 e m a 0 ([] ++ rest) v2 := o2
    obtain ⟨t3, v3, n3, p3, n3le, hs⟩ := h.seg70_zero hb a2
    rcases hs with ⟨small, a3, i3⟩ | ⟨big, a3⟩
    · obtain ⟨t4, g, p4, ag, ra, gm⟩ := h.refuse l_b1244 l_j1249 (j1249_target e.link) a3
      have hw : walkRef m a = .error Status.BUFFER_TOO_SMALL := by
        rw [walk_ok h.entry i2 hb hr, if_pos (show branchSize m a.branch < 24 + 32 * Nat.log2 (index m a) from small)]
      refine ⟨_, _, _, ((p1.append p2).append p3).append p4, by omega, ag,
        fun q ns nw => by rw [gm]; exact i3.keep q ns nw, ?_⟩
      rw [ra]; exact res_error h.entry hw _
    · obtain ⟨t4, v4, n4, p4, n4le, o4⟩ := h.pass_run hb (le_refl 1) (fun _ => big) a3
      rw [hr] at o4
      have a4 : At70 e m a 1 ([] ++ rest) v4 := o4
      rw [List.nil_append] at a4
      obtain ⟨t5, v5, p5, ok5, m5⟩ := h.seg70_one a4
      obtain ⟨t6, g, p6, ag, ra, gm⟩ := h.ok_exit ok5.frm
      refine ⟨_, _, _, ((((p1.append p2).append p3).append p4).append p5).append p6, by omega, ag,
        fun q ns nw => by rw [gm]; exact ok5.inv.keep q ns nw, ?_⟩
      rw [ra, gm]; exact h.ok_res hb i2 hr big ok5

/-- The head, its refusals and `main`: from the entry to label 99. -/
theorem to99 : ∃ tr g n, BPiece e m a e.cpu g tr n ∧ n ≤ 253 + 24 * lvS m a ∧ Fin99 e m a g := by
  obtain ⟨t0, u, n0, p0, n0le, mu⟩ := h.head
  have hd : ∀ {j : Nat}, Hd e m a j u → At e j u :=
    fun hu => ⟨hu.live, h.keep0_text hu.keep, hu.df, hu.rip, hu.rsp, hu.saved⟩
  have kp : ∀ {j : Nat}, Hd e m a j u → ∀ (g : Cpu), g.mem = u.mem →
      ∀ p, ¬stack e p → ¬writable m a p → g.mem.read p = m p :=
    fun hu g gm p ns _ => by rw [gm, hu.keep p ns, h.adm.memory]
  by_cases i0 : index m a = 0
  · rw [if_pos i0] at mu
    obtain ⟨t1, g, p1, ag, ra, gm⟩ := h.refuse l_b1258 l_j1263 (j1263_target e.link) (hd mu)
    refine ⟨_, _, _, p0.append p1, by omega, ag, kp mu g gm, ?_⟩
    rw [ra]; exact res_error h.entry (walk_zero i0) _
  rw [if_neg i0] at mu
  by_cases i1 : index m a = 1
  · rw [if_pos i1] at mu
    obtain ⟨t1, g, p1, ag, ra, gm⟩ := h.refuse l_b1251 l_j1256 (j1256_target e.link) (hd mu)
    refine ⟨_, _, _, p0.append p1, by omega, ag, kp mu g gm, ?_⟩
    rw [ra]; exact res_error h.entry (walk_one i1) _
  rw [if_neg i1] at mu
  have i2 : 2 ≤ index m a := by omega
  by_cases hs : scratchSize m a.scratch < (rootNode m a.type).scratch
  · rw [if_pos hs] at mu
    obtain ⟨t1, g, p1, ag, ra, gm⟩ := h.refuse l_b1244 l_j1249 (j1249_target e.link) (hd mu)
    refine ⟨_, _, _, p0.append p1, by omega, ag, kp mu g gm, ?_⟩
    rw [ra]; exact res_error h.entry (walk_scr i2 hs) _
  rw [if_neg hs] at mu
  obtain ⟨t1, g, n1, p1, n1le, fg⟩ := h.main mu hs i2
  exact ⟨_, _, _, p0.append p1, by omega, fg⟩

end Setup

end Ssz.X86_64.ssz_build_proof
