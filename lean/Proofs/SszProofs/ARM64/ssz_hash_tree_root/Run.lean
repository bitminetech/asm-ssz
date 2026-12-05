import SszProofs.ARM64.ssz_hash_tree_root.CallR2
import SszProofs.ARM64.ssz_hash_tree_root.Own

/-!
`ssz_hash_tree_root` from its entry to the size check: ENTER 32 and the head
(`head_all`), under `Ctx` with only the slot and the stack below the frame writable.
-/

namespace Ssz.ARM64.ssz_hash_tree_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.HashTreeRoot Ssz.Layout Ssz.Contract.L2
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args} {ret : BitVec 64}

/-- The writes of the head: none outside the frame. -/
abbrev W0 (e : Env) : BitVec 64 → Prop := Wr e.state (fun _ => False) 0

theorem frame_byte (A : Adm e m a) {k : Nat} (hk : k < 128) :
    stack e (e.state.sp + (0 - BitVec.ofNat 64 128) + BitVec.ofNat 64 k) := by
  rw [← S0_eq']
  apply frame_within A (c := k) (k := 1) (by omega)
  unfold Within; simp

theorem notW0 (A : Adm e m a) {p : BitVec 64} (hp : readable m a p) : ¬W0 e p := by
  have r := room A
  have S := S0_toNat r.1
  rintro (h | ⟨h1, h2⟩ | h)
  · exact h
  · omega
  · exact notStack A (Or.inl hp) (frame_within A (c := 96) (k := 32) (by omega) h)

theorem rdokR (A : Adm e m a) {N : Nat} (hN : N + 8 ≤ 2 ^ 64) (h : ∀ p, Ssz.Layout.Within N 8 p → readable m a p) :
    RdOk (s0 e.state) (W0 e) (BitVec.ofNat 64 N) :=
  rdok0 A hN h fun p hp => notW0 A (h p hp)

theorem head_all (he : entry m a) (A : Adm e m a) :
    ∃ u, Seg e.base e.sha ret e.state u (enterTrace e.base 1712 e.state.sp 128 ++ headTr e.base e.state) ∧
      Ctx e.base e.sha (s0 e.state) F18 (W0 e) u ∧ HeadOut e.base e.state u := by
  have r := room A
  have df := dfacts he
  have nd := node_in he
  have sf := scr_fit he
  have ready : EnterReady e.base e.sha 1712 128 e.state :=
    ⟨A.linked, A.running, A.pc, A.spAligned, by decide, by decide, r.1,
      fun k hk => (A.stackPerm _ (frame_byte A (by omega))).2⟩
  obtain ⟨_, l7, st7⟩ := enter_run enter_code ready
  obtain ⟨_, pc7, _⟩ := enter_regs e.state 128
  have pc0 : (s0 e.state).pc = e.base + BitVec.ofNat 64 1740 := by
    rw [pc7, A.pc]; simp only [pc_next]
  have c0 : Ctx e.base e.sha (s0 e.state) F18 (W0 e) (s0 e.state) := Ctx.start l7 st7
  have ok8 : RdOk (s0 e.state) (W0 e) (rT e.state + 8#64) := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, rT_add A]
    exact rdokR A (desc_fit he (k := 8) (by omega)) (desc_rd he (by omega))
  have ok40 : RdOk (s0 e.state) (W0 e) (rT e.state + 40#64) := by
    rw [show (40#64 : BitVec 64) = BitVec.ofNat 64 40 from rfl, rT_add A]
    exact rdokR A (desc_fit he (k := 40) (by omega)) (desc_rd he (by omega))
  have okS : RdOk (s0 e.state) (W0 e) (rS e.state + 0#64) := by
    rw [BitVec.add_zero, reg2 A]
    exact rdokR A (by omega) fun p hp => Or.inr (Or.inr hp)
  have okN : RdOk (s0 e.state) (W0 e) (nodeA e.state + 64#64) := by
    rw [nodeA_val he A, show (64#64 : BitVec 64) = BitVec.ofNat 64 64 from rfl, ofNat_add64]
    exact rdokR A (by omega) fun p hp => Or.inl (by unfold descriptorBytes Ssz.Layout.Within at *; omega)
  obtain ⟨u, sg, cu, ho⟩ := head_steps (ret := ret) c0 pc0 ok8 ok40 okS okN
  exact ⟨u, (enter_seg enter_code ready).trans sg, cu, ho⟩

end

end Ssz.ARM64.ssz_hash_tree_root
