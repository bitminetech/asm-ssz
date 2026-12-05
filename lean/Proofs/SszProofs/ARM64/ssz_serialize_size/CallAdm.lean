import SszProofs.ARM64.ssz_hash_tree_root.HAdm

/-!
`callee_admL`: `MerkleRec.callee_admI` where a callee writable byte may also lie in the
caller's frame. An L2 entry passes `ssz_encode_value` a cursor on its own stack.
-/

namespace Ssz.ARM64.ssz_serialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.MerkleRec
open Ssz.ARM64.ssz_verify_merkle_proof (Keep)

set_option maxRecDepth 100000

/-- `callee_admI` where a callee writable byte may also be a byte of the caller's frame `L` (the
cursor of `ssz_encode_value` on the stack of its L2 caller). -/
theorem callee_admL {offC : Nat} {argsC : List Nat} {B : Nat} {R W : Address → Prop} {e : Env} {m : Bytes}
    {Args' : Type} {spec' : Ssz.Contract.Spec Args'} {d : Nat} {argsF : Args' → List Nat} {ac : Args'}
    {t : State} {off : BitVec 64} {k Bc : Nat} {L : Address → Prop}
    (A : Admissible offC argsC B R W e m) (keepT : Keep e.state.mem t.mem) (linked : Linked e.base e.sha t.mem)
    (run : t.status = .Running) (hk : k ≤ B) (hsp : t.sp = e.state.sp - BitVec.ofNat 64 k)
    (hBcEq : spec'.stackBound .arm64 (fun p => t.mem.read8 p) ac = Bc) (hBc : k + Bc ≤ B) (al : t.sp.toNat % 16 = 0)
    (pcT : t.pc + off = e.base + BitVec.ofNat 64 d)
    (args : ∀ i (h : i < (argsF ac).length), t.readReg64 (x i) = BitVec.ofNat 64 (argsF ac)[i])
    (hi30 : (argsF ac).length ≤ 30)
    (fit : ∀ v ∈ argsF ac, v < 2 ^ 64)
    (hL : ∀ p, L p → e.state.sp.toNat - k ≤ p.toNat ∧ p.toNat < e.state.sp.toNat)
    (hR : ∀ p, spec'.readable (fun p => t.mem.read8 p) ac p → R p ∨ W p ∨ L p ∨
      Ssz.Layout.Within e.base.toNat textBytes p)
    (hW : ∀ p, spec'.writable (fun p => t.mem.read8 p) ac p → W p ∨ L p) :
    (machine spec' d argsF).admissible (calleeEnv e.base e.sha (.bl off) t Bc) (fun p => t.mem.read8 p) ac := by
  have room := A.stackRoom
  have hB := A.stackBytes
  have kS : k ≤ e.state.sp.toNat := by omega
  have tS : t.sp.toNat = e.state.sp.toNat - k := by rw [hsp]; exact sp_sub_toNat kS
  have inStack : ∀ p, e.state.sp.toNat - B ≤ p.toNat → p.toNat < e.state.sp.toNat → stack e p := by
    intro p h1 h2; unfold stack; rw [hB]; exact ⟨h1, h2⟩
  have Lstack : ∀ p, L p → stack e p := fun p hp => inStack p (by have := hL p hp; omega) (hL p hp).2
  have perm : ∀ p, stack e p → t.mem.canRead p 1 = true ∧ t.mem.canWrite p 1 = true := fun p hp =>
    ⟨(keepT p).1 (A.stackPerm p hp).1, by rw [(keepT p).2]; exact (A.stackPerm p hp).2⟩
  have cstack : ∀ p, stack (calleeEnv e.base e.sha (.bl off) t Bc) p → stack e p ∧ p.toNat < e.state.sp.toNat - k := by
    intro p hp
    unfold stack at hp
    rw [callee_sp] at hp
    simp only [calleeEnv] at hp
    rw [tS] at hp
    exact ⟨inStack p (by omega) (by omega), by omega⟩
  show Admissible d (argsF ac) (spec'.stackBound .arm64 (fun p => t.mem.read8 p) ac)
    (spec'.readable (fun p => t.mem.read8 p) ac) (spec'.writable (fun p => t.mem.read8 p) ac) _ _
  rw [hBcEq]
  exact
    { linked := by simp only [calleeEnv]; rw [exec_bl, setPC_mem, mem_writeReg64]; exact linked
      placed := A.placed
      running := by simp only [calleeEnv]; rw [exec_bl, setPC_status, status_writeReg64]; exact run
      pc := by simp only [calleeEnv]; rw [exec_bl, setPC_pc]; exact pcT
      memory := fun p => by rw [callee_mem]
      argRegs := fun i h => by
        have hne : BitVec.ofNat 5 i ≠ 30#5 := by
          intro e30
          have := congrArg BitVec.toNat e30
          simp only [BitVec.toNat_ofNat] at this
          rw [Nat.mod_eq_of_lt (by omega)] at this
          omega
        rw [x, callee_reg _ _ _ _ _ _ hne]; exact args i h
      argFit := fit
      spAligned := by rw [callee_sp]; exact al
      stackBytes := rfl
      stackRoom := by rw [callee_sp, tS]; omega
      stackApart := fun p hp => by
        obtain ⟨hs, lt⟩ := cstack p hp
        obtain ⟨n1, n2, n3⟩ := A.stackApart p hs
        refine ⟨n1, fun r => ?_, fun w => ?_⟩
        rcases hR p r with h | h | h | h
        · exact n2 h
        · exact n3 h
        · have := hL p h; omega
        · exact n1 (text_image h)
        rcases hW p w with h | h
        · exact n3 h
        · have := hL p h; omega
      dataApart := fun p hp => by
        rcases hW p hp with h | h
        · exact A.dataApart p h
        · exact (A.stackApart p (Lstack p h)).1
      stackPerm := fun p hp => by
        rw [callee_mem]; exact perm p (cstack p hp).1
      readPerm := fun p hp => by
        rw [callee_mem]
        rcases hR p hp with h | h | h | h
        · exact (keepT p).1 (A.readPerm p h)
        · exact (keepT p).1 (A.writePerm p h).1
        · exact (perm p (Lstack p h)).1
        · exact text_canRead linked A.placed.1 h
      writePerm := fun p hp => by
        rw [callee_mem]
        rcases hW p hp with h | h
        · have w := A.writePerm p h
          exact ⟨(keepT p).1 w.1, by rw [(keepT p).2]; exact w.2⟩
        · exact perm p (Lstack p h) }

end Ssz.ARM64.ssz_serialize_size
