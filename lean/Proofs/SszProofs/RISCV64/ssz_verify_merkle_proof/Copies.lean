import SszProofs.RISCV64.ssz_verify_merkle_proof.CallEntry

/-! The two COPY32 pairs of the loop body of `ssz_verify_merkle_proof`: the node
and the branch node into the SHA-256 input, in the order bit `k` of the index
gives. -/

namespace Ssz.RISCV64.ssz_verify_merkle_proof

open Crypto.RISCV64
open Ssz.Contract.VerifyMerkleProof
open Ssz.Layout (Within rootAt branchCount branchOffset)
open Ssz.RISCV64 (localAt shaBase)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg)
open Ssz.RISCV64.Copy32 (regKeep regSet pcN copyAcc copyWrites)
open Ssz.RISCV64.Mem (writes)

/-- Frame facts kept through the loop body. -/
structure Mid (e : Env) (m : Bytes) (t : CPU) : Prop where
  auth : Auth e.cpu.mem t.mem
  slots : Slots e t
  hdr0 : t.mem.read64 (fr (e.cpu.reg 2).toNat 0) = BitVec.ofNat 64 88
  hdr1 : t.mem.read64 (fr (e.cpu.reg 2).toNat 8) = BitVec.ofNat 64 24
  hdr2 : t.mem.read64 (fr (e.cpu.reg 2).toNat 16) = BitVec.ofNat 64 64
  out : Out e m t

/-- One COPY32 between the frame and the branch, or inside the frame: the frame facts
survive, and the destination holds the source. -/
theorem copyFrame {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) {t : CPU}
    (x : Mid e m t) {N : Nat} {src dst : Reg} {S : Addr} {k : Nat}
    (pc : t.pc = e.base + BitVec.ofNat 64 N) (hN : N + 32 ≤ 0x1c46) (even : N % 2 = 0)
    (srcOk : src ≠ 16 ∧ src ≠ 17) (dstOk : dst ≠ 16 ∧ dst ≠ 17)
    (l0 : localAt N = some (.base (.scalar ⟨.load .double 16 src 0, 4⟩)))
    (l1 : localAt (N + 4) = some (.base (.scalar ⟨.load .double 17 src 8, 4⟩)))
    (l2 : localAt (N + 8) = some (.base (.scalar ⟨.store .double 16 dst 0, 4⟩)))
    (l3 : localAt (N + 12) = some (.base (.scalar ⟨.store .double 17 dst 8, 4⟩)))
    (l4 : localAt (N + 16) = some (.base (.scalar ⟨.load .double 16 src 16, 4⟩)))
    (l5 : localAt (N + 20) = some (.base (.scalar ⟨.load .double 17 src 24, 4⟩)))
    (l6 : localAt (N + 24) = some (.base (.scalar ⟨.store .double 16 dst 16, 4⟩)))
    (l7 : localAt (N + 28) = some (.base (.scalar ⟨.store .double 17 dst 24, 4⟩)))
    (rs : t.reg src = S) (rd : t.reg dst = fr (e.cpu.reg 2).toNat k) (hk : 24 ≤ k ∧ k + 32 ≤ 88 ∧ k % 8 = 0)
    (sF : S.toNat + 32 ≤ 2 ^ 64) (sA : S.toNat % 8 = 0)
    (sApart : S.toNat + 32 ≤ (e.cpu.reg 2).toNat - 224 + k ∨ (e.cpu.reg 2).toNat - 224 + k + 32 ≤ S.toNat)
    (sR : ∀ i < 32, e.cpu.mem.canRead (S + BitVec.ofNat 64 i) 1 = true) :
    ∃ u, Seg e.base e.cpu.mem t 0 u 0 (copyAcc e.base N S (fr (e.cpu.reg 2).toNat k)) 8 [] ∧
      u.pc = e.base + BitVec.ofNat 64 (N + 32) ∧ (∀ x, x ≠ 16 → x ≠ 17 → u.reg x = t.reg x) ∧ Mid e m u ∧
      u.mem = writes t.mem (copyWrites t.mem S (fr (e.cpu.reg 2).toNat k)) := by
  have F := facts ent adm
  have placed := adm.placed
  have sp := span
  have big : 704 ≤ (e.cpu.reg 2).toNat := by have := F.spLo; omega
  have b224 : 224 ≤ (e.cpu.reg 2).toNat := by omega
  have spN := (e.cpu.reg 2).isLt
  have fk : (fr (e.cpu.reg 2).toNat k).toNat = (e.cpu.reg 2).toNat - 224 + k := fr_toNat spN (by omega) b224
  obtain ⟨u, g, pu, ru, mu⟩ := Ssz.RISCV64.Copy32.copy32 (N := N) (src := src) (dst := dst) 0 placed
    x.auth pc (by omega) even srcOk dstOk l0 l1 l2 l3 l4 l5 l6 l7
    (by rw [rs, rd]; unfold Ssz.RISCV64.Copy32.Apart32; rw [fk]; omega)
    (by rw [rs]; exact sA) (by rw [rd]; exact frA big spN F.spA (by omega) (by omega))
    (by rw [rs]; exact sR)
    (by intro i hi; rw [rd]; exact (adm.stackPerm _ (stack_fr_add e big (by omega))).2)
  rw [rs, rd] at g mu
  refine ⟨u, g, pu, ru, ⟨g.auth, ?_, ?_, ?_, ?_, ?_⟩, mu⟩
  · intro j hj; rw [mu, copy_slot e _ _ (by omega) big hj]; exact x.slots j hj
  · rw [mu, copy_fr e _ _ (by omega) (by omega) (by omega) big]; exact x.hdr0
  · rw [mu, copy_fr e _ _ (by omega) (by omega) (by omega) big]; exact x.hdr1
  · rw [mu, copy_fr e _ _ (by omega) (by omega) (by omega) big]; exact x.hdr2
  · intro p hp; rw [mu, copy_out e _ _ (by omega) big hp]; exact x.out p hp

end Ssz.RISCV64.ssz_verify_merkle_proof
