import SszProofs.ARM64.ssz_build_proof.CSetup
import SszProofs.ARM64.ssz_build_proof.Refuse

/-!
`ssz_build_proof`: the label-30 state of a pass (`At30`) and its first instance: from
SETUP_CTX (2592) to label 30 of pass 0 (`start`). `At30 P` keeps the registers of the
loop, the pass word `P` at SP + 152 and the memory on `SetKeep` as at label 30 of pass 0,
under `Ctx` with the caller's writable bytes, the locals and the stack below the frame
writable (`Wall`).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The bytes the whole run may change, besides the frame record. -/
abbrev Wall (e : Env) (m : Bytes) (a : Args) : BitVec 64 → Prop := Wr e.state (writable m a) 4880

/-- `D`: floor(log2 index), the node count of the branch. -/
abbrev dN (m : Bytes) (a : Args) : Nat := Nat.log2 (index m a)

/-- In pass 1: the branch header words (`offset` 24, `count` `D`) and the size check passed. -/
def Head (m : Bytes) (a : Args) (M : Bytes) : Prop :=
  HoldsU64 M (a.branch + 8) 24 ∧ HoldsU64 M (a.branch + 16) (dN m a) ∧ 24 + 32 * dN m a ≤ branchSize m a.branch

/-- The state at label 30 (2684) of pass `P`. -/
structure At30 (e : Env) (m : Bytes) (a : Args) (P : Nat) (t : State) : Prop where
  ctx : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) t
  pc : t.pc = e.base + BitVec.ofNat 64 2684
  x19 : t.readReg64 (.gpr 19#5) = cA e.state
  x21 : t.readReg64 (.gpr 21#5) = rV e.state
  x22 : t.readReg64 (.gpr 22#5) = rB e.state
  x23 : t.readReg64 (.gpr 23#5) = rS e.state
  x24 : t.readReg64 (.gpr 24#5) = gW e.state
  x25 : t.readReg64 (.gpr 25#5) = nodeA e.state
  x26 : t.readReg64 (.gpr 26#5) = dW e.state
  keep : AgreeOn (SetKeep m a (e.base.toNat + 8400)) (mC e) (fun p => t.mem.read8 p)
  pass : t.mem.read64 (S0 e.state + BitVec.ofNat 64 152) = BitVec.ofNat 64 P
  p01 : P = 0 ∨ P = 1
  head : P = 1 → Head m a (fun p => t.mem.read8 p)

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The call setup at the memory of any `At30`. -/
theorem At30.setup (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {P : Nat} {t : State} (h : At30 e m a P t) :
    BuildProofCall.Setup m (fun p => t.mem.read8 p) a ∧
      ctxZero (fun p => t.mem.read8 p) (BuildProofCall.ctxOf a) = e.base.toNat + 8400 := by
  have hz : ctxZero (mC e) (BuildProofCall.ctxOf a) = e.base.toNat + 8400 := ctxZero_c he A big
  have k := h.keep
  rw [← hz] at k
  obtain ⟨s1, s2⟩ := setup_keep he (setup_c he A big) k
  exact ⟨s1, by rw [s2, hz]⟩

/-- Descriptor bytes are not writable. -/
theorem desc_nw (he : entry m a) {p : BitVec 64} (hp : Ssz.Layout.Within a.type (descriptorAt m a.type).size p) :
    ¬writable m a p := by
  obtain ⟨_, _, _, _, _, ⟨hR, _⟩, ⟨hS, _⟩, _⟩ := id he
  unfold Ssz.Layout.Apart at hR hS
  rintro (h | h)
  · unfold Ssz.Layout.Within at h hp; omega
  · unfold scratchBytes Ssz.Layout.Within at h; unfold Ssz.Layout.Within at hp; omega

/-- A descriptor word is readable after ENTER and outside `Wall`. -/
theorem rdT (he : entry m a) (A : Adm e m a) {k : Nat} (hk : k + 8 ≤ (descriptorAt m a.type).size) :
    RdOk (s0 e.state) (Wall e m a) (rT e.state + BitVec.ofNat 64 k) := by
  have hf := (dfacts he).2.1
  rw [rT_add A]
  have hd : ∀ p, Ssz.Layout.Within (a.type + k) 8 p → Ssz.Layout.Within a.type (descriptorAt m a.type).size p := by
    intro p hp; unfold Ssz.Layout.Within at *; omega
  refine rdok0 A (by omega) (fun p hp => Or.inl (hd p hp)) (fun p hp => ?_)
  exact notWr A (le_refl _) (desc_nw he (hd p hp)) (notStack A (Or.inl (Or.inl (hd p hp))))

/-- A scratch byte below 144 is writable. -/
theorem scr_wr (he : entry m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) {N : Nat}
    (h1 : a.scratch ≤ N) (h2 : N < a.scratch + 144) : writable m a (BitVec.ofNat 64 N) := by
  have hf := (scr_fit he).1
  have b := big_size he big
  right; unfold scratchBytes Ssz.Layout.Within
  rw [toNat_ofNat_lt (by omega)]; omega

theorem ok_scr (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {k : Nat} (hk : k + 8 ≤ 144) {base : BitVec 64} {o : Nat} :
    OK e m a (aev base o (S0 e.state) true (rS e.state + BitVec.ofNat 64 k)) := by
  have hf := (scr_fit he).1
  have b := big_size he big
  rw [rS_add A]
  refine ok_wr A (by omega) fun p hp => ?_
  right; unfold scratchBytes; unfold Ssz.Layout.Within at hp ⊢; omega

theorem good_set (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch) :
    GoodB e m a (setTr e.base e.state) := by
  have df := dfacts he
  have cA_k : ∀ k, cA e.state + BitVec.ofNat 64 k = rS e.state + BitVec.ofNat 64 (96 + k) :=
    Ssz.ARM64.ssz_hash_tree_root.cA_add _
  have hA_k : ∀ k, hA e.state + BitVec.ofNat 64 k = rS e.state + BitVec.ofNat 64 (8 + k) :=
    Ssz.ARM64.ssz_hash_tree_root.hA_add _
  apply good_of_own
  intro ev hev
  simp only [setTr, List.mem_cons, List.mem_nil_iff, or_false] at hev
  rcases hev with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ok_pev A
  · exact ok_desc he A (k := 8) (by omega)
  · exact ok_pev A
  · rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, cA_k]; exact ok_scr he A big (by omega)
  · exact ok_desc he A (k := 24) (by omega)
  · exact ok_pev A
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, cA_k]; exact ok_scr he A big (by omega)
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, cA_k]; exact ok_scr he A big (by omega)
  · rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, cA_k]; exact ok_scr he A big (by omega)
  · exact ok_pev A
  · rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, cA_k]; exact ok_scr he A big (by omega)
  · exact ok_pev A
  · rw [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl, hA_k]; exact ok_scr he A big (by omega)
  · exact ok_pev A
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, hA_k]; exact ok_scr he A big (by omega)
  · exact ok_pev A
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, hA_k]; exact ok_scr he A big (by omega)
  · exact ok_pev A
  · rw [show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, cA_k]; exact ok_scr he A big (by omega)
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_pev A
  · exact ok_frame A (c := 152) (by omega)

/-- From SETUP_CTX to label 30 of pass 0. -/
theorem start (he : entry m a) (A : Adm e m a) {u v : State} (S : AtSetup e m a u v) :
    ∃ t, Seg e.base e.sha (ret e) v t (setTr e.base e.state) ∧ At30 e m a 0 t := by
  have r := room A
  have df := dfacts he
  have hf := (scr_fit he).1
  have big := S.big
  have b := big_size he big
  have hin : SetIn e.base e.state v :=
    ⟨S.pc, S.mem, S.ctx.sp, by rw [S.regs _ (by decide) (by decide), S.head.x0],
      by rw [S.regs _ (by decide) (by decide), S.head.x20], by rw [S.regs _ (by decide) (by decide), S.head.x21],
      by rw [S.regs _ (by decide) (by decide), S.head.x22], by rw [S.regs _ (by decide) (by decide), S.head.x23],
      by rw [S.regs _ (by decide) (by decide), S.head.x24], by rw [S.regs _ (by decide) (by decide), S.head.x25]⟩
  have cw : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) v := S.ctx.widen (fun p h => by
    rcases h with h | h | h
    · exact h.elim
    · exact Or.inr (Or.inl ⟨by omega, h.2⟩)
    · exact Or.inr (Or.inr h))
  obtain ⟨t, sg, ct, so⟩ := setup_steps (ret := ret e) cw hin (al0 A)
    (fun k hk => by
      unfold m0; rw [m0_eq, enter_canWrite, rS_add A]
      exact (A.writePerm _ (scr_wr he big (by omega) (by omega))).2)
    (fun p hp => by
      left; right
      rw [reg3 A, within_nat_iff (by omega)] at hp
      unfold scratchBytes; unfold Ssz.Layout.Within at hp ⊢; omega)
    (fun k hk => by
      have e1 : S0 e.state + 96#64 + BitVec.ofNat 64 k =
          e.state.sp + (0 - BitVec.ofNat 64 192) + BitVec.ofNat 64 (96 + k) := by
        rw [S0_eq', BitVec.ofNat_add, ← BitVec.add_assoc]
      unfold m0; rw [m0_eq, enter_canWrite, e1]
      exact (A.stackPerm _ (frame_byte A (by omega))).2)
    (fun p hp => Or.inr (Or.inr hp))
    (rdT he A (k := 8) (by omega)) (rdT he A (k := 24) (by omega))
  refine ⟨t, sg, ⟨ct, so.pc, so.x19, so.x21, so.x22, so.x23, so.x24, so.x25, so.x26, ?_, ?_, Or.inl rfl,
    fun h => absurd h (by decide)⟩⟩
  · intro p _
    show (t.mem).read8 p = (memCf e.base e.state).read8 p
    rw [so.mem, memC_eq]
  · rw [so.mem, memC_eq, rdC152]

end

end Ssz.ARM64.ssz_build_proof
