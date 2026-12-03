import SszProofs.RISCV64.ssz_subtree_root.Turn2

/-! `ssz_subtree_root`: from the loop head with `k < m` through the leaf call to the merge state
(`turnLeaf`). -/

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.Reference (Frontier leafLoop leafTurn mergeRun)
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_subtree_root.Listed
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Mem (writes)
open Ssz.Proofs.Reference.CallSite.Bounds (leafSteps)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

theorem mm_lt (ent : entry m a) : mm m a < 2 ^ 64 :=
  Ssz.Proofs.Reference.MerkleWalkBounds.subtreeLeaves_lt _ _ _ (u64_lt m _)

theorem pc4 {s t : CPU} {base : Addr} {N : Nat} (h1 : t.pc = s.pc + 4#64) (h2 : s.pc = base + ofN N) :
    t.pc = base + ofN (N + 4) := by
  rw [h1, h2, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]

/-- **A leaf turn up to the merge loop.** -/
theorem turnLeaf (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 576 ≤ b) (hlt : lo m a < cnt m a)
    (eqL : LeafEq b m a) {r0 : Frontier × ByteArray} {k : Nat} {u : CPU} (h : AtL b e m a r0 k u)
    (hkm : k < mm m a) :
    ∃ v A n cs, Seg e.base e.cpu.mem u 0 v 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      n ≤ 10 + leafSteps consts KK (lvS m a) ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧ AtM b e m a r0 k 0 (Fm m a u.mem) v := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have spA := adm.spAligned
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  obtain ⟨A1, R1⟩ := toLeafCall adm (by omega) hkm h.mem (mm_lt ent)
  have st0 : St Tr e.base u 0x14b0 [] (regsOf (cv e m a ++ [(24, ofN k)])) u := stOf h.pc (cvk_holds h.regs h.k24)
  obtain ⟨s, g1, st⟩ := R1.1 (placed_of_chg adm h.mem.auth h.mem.chg) u st0
  have Ms : MemOk b e m a s.mem := by
    have au := LocalCallL.Auth.trans h.mem.auth st.auth
    rw [st.mem] at au ⊢
    exact memOk_loc ent hlt adm (by omega) h.mem 0x0 (by decide) (by decide) (by decide) _ au
  have st' : St Tr e.base u 0x14c4 [(sp1 e + 0x0, ofN (lo m a) + ofN k)]
      (regsOf (cv e m a ++ [(24, ofN k), (10, ofN a.ctx), (11, ofN a.level), (12, sp1 e), (13, ofN (lw m a)),
        (14, ofN (hN m a))])) s := st
  have R9s := Regs9.ofSt st' rfl rfl h.regs
  have idx : s.mem.read64 (sp1 e + 0x0) = ofN (lo m a + k) := by
    rw [st.mem, BitVec.ofNat_add]
    exact Ssz.RISCV64.Mem.writes_read64_at u.mem [] [] _ _ (fun w hw => absurd hw List.not_mem_nil)
  obtain ⟨out, A2, n2, cs2, g2, qa2, hn2, hc2, P, hroot⟩ := leafCall ent adm (by omega) eqL st.pc R9s Ms hkm
    (st'.known 10 _ rfl) (st'.known 11 _ rfl) (st'.known 12 _ rfl) (st'.known 13 _ rfl) (st'.known 14 _ rfl) idx
  have k24 : out.reg 24 = ofN k := (P.saved 24 (by decide)).trans (st'.known 24 _ rfl)
  have st1 : St Tr e.base out 0x14c8 [] (regsOf (cv e m a ++ [(24, ofN k)])) out :=
    stOf (pc4 P.pc st.pc) (cvk_holds P.regs k24)
  have B2 : RQ Tr e.base out (Q b e m a) 0x14c8 [] (regsOf (cv e m a ++ [(24, ofN k)])) 0x14ca
      [(sp1 e + 0x18, 0)] (regsOf (cv e m a ++ [(24, ofN k)])) _ 1 :=
    q2 hf (storeZ at_b8 (by imgS) (by decide) rfl (loc_al spA big 0x18 (by decide) (by decide))
      (loc_perm adm (by omega) P.mem.auth 0x18 (by decide)).2) (loc_q adm (by omega) 0x18 (by decide)).2
  obtain ⟨v, g3, stv⟩ := B2.1 (placed_of_chg adm P.mem.auth P.mem.chg) out st1
  have Mv : MemOk b e m a v.mem := by
    have au := LocalCallL.Auth.trans P.mem.auth stv.auth
    rw [stv.mem] at au ⊢
    exact memOk_loc ent hlt adm (by omega) P.mem 0x18 (by decide) (by decide) (by decide) _ au
  have hFv : Fm m a v.mem = Fm m a u.mem := by
    rw [stv.mem, Fm_keepS ent adm (locW adm (by omega) 0x18 0 (by decide)), Fm_congr P.front, st.mem,
      Fm_keepS ent adm (locW adm (by omega) 0x0 _ (by decide))]
  have hHv : Hm m a v.mem = leafF m a (lo m a + k) := by
    rw [stv.mem, Hm_keepS ent adm (locW adm (by omega) 0x18 0 (by decide))]
    exact hroot
  refine ⟨v, A1 ++ (A2 ++ [.fetch (e.base + ofN 0x14c8) 2, .write (sp1 e + 0x18) .double]), 8 + (n2 + 1), [] ++ (cs2 ++ []), ?_, ?_, by omega, ?_,
    ⟨stv.pc, Regs9.ofSt stv rfl rfl P.regs, stv.known 24 _ rfl, Mv, hkm, ?_, by rw [Nat.pow_zero, Nat.mod_one], hFv, by rw [hHv], ?_⟩⟩
  · exact (Seg.lift h.mem.auth g1).trans (g2.trans (Seg.lift P.mem.auth g3))
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with hx | hx | hx
    · exact R1.2 x hx
    · exact qa2 x hx
    · exact B2.2 x hx
  · intro c hc
    simp only [List.nil_append, List.append_nil] at hc
    exact hc2 c hc
  · rw [stv.mem]
    exact Ssz.RISCV64.Mem.writes_read64_at out.mem [] [] _ _ (fun w hw => absurd hw List.not_mem_nil)
  · have hi := h.inv
    rw [leafLoop, if_pos hkm] at hi
    exact hi

end

end Ssz.RISCV64.ssz_subtree_root
