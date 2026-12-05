import SszProofs.ARM64.ssz_verify_merkle_proof.LoopCopy

/-!
One level of the loop of `ssz_verify_merkle_proof`: from `LoopInv k` at 3396
with `k < count`, the loop head, the copies, the call of `crypto_sha256` and
the increments reach `LoopInv (k + 1)` at 3396. The node becomes
`stepNode g k node branch[k]`.
-/

namespace Ssz.ARM64.ssz_verify_merkle_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

variable {base sha : BitVec 64} {s : State}

theorem header_read64 {m m' : Arm64.Memory} {fp : BitVec 64}
    (same : ∀ p, Within (fp + BitVec.ofNat 64 96) 24 p → m'.read8 p = m.read8 p) (c : Nat) (hc : c + 8 ≤ 24) :
    m'.read64 (fp + BitVec.ofNat 64 96 + BitVec.ofNat 64 c) = m.read64 (fp + BitVec.ofNat 64 96 + BitVec.ofNat 64 c) := by
  apply read64_congr
  intro k hk
  rw [add_lit]
  exact same _ (within_offset _ (c + k) 24 (by omega) (by omega))

theorem header_read64_0 {m m' : Arm64.Memory} {fp : BitVec 64}
    (same : ∀ p, Within (fp + BitVec.ofNat 64 96) 24 p → m'.read8 p = m.read8 p) :
    m'.read64 (fp + BitVec.ofNat 64 96) = m.read64 (fp + BitVec.ofNat 64 96) := by
  have h := header_read64 same 0 (by omega)
  simpa using h

theorem branch_get {k : Nat} (hk : k < (cntOf s).toNat) :
    (branchOf s).getD k ByteArray.empty = memBytes s.mem (nodeAddr s k) 32 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [branchOf]; exact hk), Option.getD_some]
  simp [branchOf]

theorem nodeOf_succ (k : Nat) (hk : k < (cntOf s).toNat) :
    nodeOf s (k + 1) = stepNode (gOf s).toNat k (nodeOf s k) (memBytes s.mem (nodeAddr s k) 32) := by
  rw [nodeOf, climbN_succ, branch_get hk]; rfl

theorem iteration {k : Nat} {t : State} (E : MEntry base sha s) (inv : LoopInv base sha s k t)
    (hk : k < (cntOf s).toNat) (hn : (cntOf s).toNat < 64) :
    ∃ u shaEvs, Seg base sha (s.readReg64 (x 30)) t u
        (iterPre base s.sp (nodeAddr s k) ((gOf s).toNat.testBit k) ++ [callEv base sha s.sp] ++ shaEvs ++
          iterPost base s.sp) ∧
      shaEvs.length = 6264 ∧ (∀ ev ∈ shaEvs, (ev.pc - sha).toNat < 896) ∧ LoopInv base sha s (k + 1) u := by
  have room := E.frame.room
  obtain ⟨-, -, -, -, -, -, -, -, c8, c9, c10, c11, c12⟩ := loop_code
  obtain ⟨u1, s1, k1, a1⟩ := iter_head inv hk
  obtain ⟨u2, s2, k2, a2⟩ := iter_copies E inv hk hn k1 a1
  -- add x0, sp, #96 ; add x1, sp, #184
  obtain ⟨u3, s3, k3, r3⟩ := step_addi k2 a2.pc (by decide) c8 (by decide) (by decide)
  obtain ⟨u4, s4, k4, r4⟩ := step_addi k3 r3.pc (by decide) c9 (by decide) (by decide)
  have hdr4 : ∀ p, Within (fpOf s + BitVec.ofNat 64 96) 24 p → u4.mem.read8 p = t.mem.read8 p := by
    intro p hp; rw [r4.mem, r3.mem, a2.header p hp]
  obtain ⟨u5, evs, s5, len, inside, k5, pc5, regs5, dig5, out5⟩ := step_call E.frame k4 r4.pc
    (by rw [x, r4.other _ (by decide), r3.val, sp_imm k2 96 (by omega)])
    (by rw [x, r4.val, sp_imm k3 184 (by omega)])
    (by rw [header_read64_0 hdr4]; exact inv.h0)
    (by rw [header_read64 hdr4 8 (by omega)]; exact inv.h8)
    (by rw [header_read64 hdr4 16 (by omega)]; exact inv.h16)
  have back4 : ∀ j : BitVec 5, 19 ≤ j.toNat → j ≠ 30#5 → u5.readReg64 (.gpr j) = t.readReg64 (.gpr j) := by
    intro j hj h30
    rw [regs5 j (by omega) h30, r4.other j (ne_low (by decide) hj), r3.other j (ne_low (by decide) hj),
      a2.saved j hj]
  -- add x19, x19, #32 ; add x24, x24, #1 ; b 3396
  obtain ⟨u6, s6, k6, r6⟩ := step_addi k5 pc5 (by decide) c10 (by decide) (by decide)
  obtain ⟨u7, s7, k7, r7⟩ := step_addi k6 r6.pc (by decide) c11 (by decide) (by decide)
  obtain ⟨u8, s8, k8, j8⟩ := step_b (d := 3396) k7 r7.pc (by decide) c12 (by decide)
  have keep : ∀ j : BitVec 5, 19 ≤ j.toNat → j ≠ 30#5 → j ≠ 19#5 → j ≠ 24#5 →
      u8.readReg64 (.gpr j) = t.readReg64 (.gpr j) := by
    intro j hj h30 h19 h24
    rw [j8.regs, r7.other j h24, r6.other j h19, back4 j hj h30]
  have mem8 : u8.mem = u5.mem := by rw [j8.mem, r7.mem, r6.mem]
  have outHdr : ∀ p, Within (fpOf s + BitVec.ofNat 64 96) 24 p → u8.mem.read8 p = t.mem.read8 p := by
    intro p hp
    rw [mem8, out5 p ?_ ?_, hdr4 p hp]
    · intro w
      rw [window_iff room 96 24 (by omega)] at hp
      rw [within_iff_nat (by rw [below_toNat room]; have := s.sp.isLt; omega), below_toNat room] at w
      omega
    · intro w
      rw [window_iff room 96 24 (by omega)] at hp
      rw [window_iff room 184 32 (by omega)] at w
      omega
  refine ⟨u8, evs, ?_, len, inside, ⟨k8, j8.pc, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · have h := ((((((s1.trans s2).trans s3).trans s4).trans s5).trans s6).trans s7).trans s8
    simpa only [iterPre, iterPost, List.append_assoc, List.singleton_append, List.cons_append,
      List.nil_append] using h
  · rw [x, j8.regs, r7.other _ (by decide), r6.val, x, back4 _ (by decide) (by decide), ← x, inv.x19, nodeAddr,
      nodeAddr, imm_ext 32 (by omega), add_lit, show 32 * k + 32 = 32 * (k + 1) by omega]
  · rw [x, keep _ (by decide) (by decide) (by decide) (by decide)]; exact inv.x20
  · rw [x, keep _ (by decide) (by decide) (by decide) (by decide)]; exact inv.x21
  · rw [x, keep _ (by decide) (by decide) (by decide) (by decide)]; exact inv.x22
  · rw [x, keep _ (by decide) (by decide) (by decide) (by decide)]; exact inv.x23
  · have a24 : u6.readReg64 (x 24) = BitVec.ofNat 64 k := by
      rw [x, r6.other _ (by decide), back4 _ (by decide) (by decide)]; exact inv.x24
    rw [x, j8.regs, r7.val, a24, imm_ext 1 (by omega), BitVec.ofNat_add]
  · rw [header_read64_0 outHdr]; exact inv.h0
  · rw [header_read64 outHdr 8 (by omega)]; exact inv.h8
  · rw [header_read64 outHdr 16 (by omega)]; exact inv.h16
  · rw [mem8, dig5, r4.mem, r3.mem, a2.pair, nodeOf_succ k hk, inv.node, stepNode]
    cases (gOf s).toNat.testBit k <;> rfl

end Ssz.ARM64.ssz_verify_merkle_proof
