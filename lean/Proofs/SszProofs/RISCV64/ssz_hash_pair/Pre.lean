import SszProofs.RISCV64.ssz_hash_pair.Facts
import SszProofs.RISCV64.ssz_hash_pair.Listed

/-! `ssz_hash_pair` from its entry to the first instruction of `crypto_sha256`:
ENTER, `ld t0, SSZ_CTX_SHA(a0)`, the two COPY32 blocks into the `sha` ByteList,
`mv a0, t0`, `mv a1, a3` and the call. -/

namespace Ssz.RISCV64.ssz_hash_pair

open Crypto.RISCV64
open Ssz.Contract.HashPair
open Ssz.Layout (Within Apart Fits u64At)
open Ssz.RISCV64 (localAt shaBase routineBase)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites InTop)
open Ssz.RISCV64.Copy32 (copyAcc copyWrites regKeep regSet pcN)
open Ssz.RISCV64.Mem (writes)

def preAcc (base sp : Addr) (ctx left right sha : Nat) : List Access :=
  enterAcc base 0x1010 sp ++
  [.fetch (base + BitVec.ofNat 64 0x1028) 4, .read (BitVec.ofNat 64 ctx + 32) .double] ++
  [.fetch (base + BitVec.ofNat 64 0x102c) 4] ++
  copyAcc base 0x1030 (BitVec.ofNat 64 left) (BitVec.ofNat 64 sha + 24) ++
  [.fetch (base + BitVec.ofNat 64 0x1050) 4] ++
  copyAcc base 0x1054 (BitVec.ofNat 64 right) (BitVec.ofNat 64 sha + 24 + 32) ++
  [.fetch (base + BitVec.ofNat 64 0x1074) 2, .fetch (base + BitVec.ofNat 64 0x1076) 2,
   .fetch (base + BitVec.ofNat 64 0x1078) 4]

theorem span : 0x2480 ≤ imageSpan := by unfold imageSpan Image.shaOffset; omega

theorem toNat_ofNat_of {x : Nat} (h : x < 2 ^ 64) : (BitVec.ofNat 64 x).toNat = x := by
  rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt h

/-- A slot and an 8-byte access inside a buffer outside the stack region are apart. -/
theorem slot_apart_buf {sp D : Addr} {x n : Nat} (hS : 576 ≤ sp.toNat) (st : StackOut sp.toNat x n)
    (fit : x + n ≤ 2 ^ 64) (hD : x ≤ D.toNat ∧ D.toNat + 8 ≤ x + n) {k i : Nat} (hk : k < 12) (hi : i < 8) :
    8 ≤ (slot sp k + BitVec.ofNat 64 i - D).toNat ∧ 8 ≤ (D + BitVec.ofNat 64 i - slot sp k).toNat := by
  unfold slot StackOut at *; constructor <;> bv_omega

theorem not_top_buf {sp p : Addr} {x n : Nat} (hS : 576 ≤ sp.toNat) (st : StackOut sp.toNat x n)
    (hp : x ≤ p.toNat ∧ p.toNat < x + n) : ¬InTop sp p := by
  unfold InTop StackOut at *; bv_omega

theorem stack_sub (e : Env) {j : Nat} (h0 : 0 < j) (h1 : j ≤ 576) (big : 576 ≤ (e.cpu.reg 2).toNat) :
    Machine.stack bound e (e.cpu.reg 2 - BitVec.ofNat 64 j) := by
  unfold Machine.stack bound; bv_omega

theorem calls_sha (base : Addr) :
    Machine.calleeName base (base + BitVec.ofNat 64 0x1078 + 0x1408) = "crypto_sha256" := by
  unfold Machine.calleeName
  rw [if_pos]
  unfold shaBase Image.shaOffset
  rw [BitVec.add_assoc]
  rfl

theorem pc_sha (base : Addr) : base + BitVec.ofNat 64 0x1078 + 0x1408 = shaBase base := by
  unfold shaBase Image.shaOffset
  rw [BitVec.add_assoc]
  rfl

theorem buf1 {x : Nat} (fit : x + 88 ≤ 2 ^ 64) (c : Addr) (hc : c.toNat + 8 ≤ 32) :
    x ≤ (BitVec.ofNat 64 x + 24 + c).toNat ∧ (BitVec.ofNat 64 x + 24 + c).toNat + 8 ≤ x + 88 := by
  bv_omega

theorem buf2 {x : Nat} (fit : x + 88 ≤ 2 ^ 64) (c : Addr) (hc : c.toNat + 8 ≤ 32) :
    x ≤ (BitVec.ofNat 64 x + 24 + 32 + c).toNat ∧ (BitVec.ofNat 64 x + 24 + 32 + c).toNat + 8 ≤ x + 88 := by
  bv_omega

theorem d1N {x : Nat} (fit : x + 88 ≤ 2 ^ 64) : (BitVec.ofNat 64 x + 24).toNat = x + 24 := by bv_omega
theorem d2N {x : Nat} (fit : x + 88 ≤ 2 ^ 64) : (BitVec.ofNat 64 x + 24 + 32).toNat = x + 56 := by bv_omega

theorem addN {x i : Nat} (fit : x + i < 2 ^ 64) : (BitVec.ofNat 64 x + BitVec.ofNat 64 i).toNat = x + i := by
  bv_omega

theorem addN' {D : Addr} {i : Nat} (fit : D.toNat + i < 2 ^ 64) : (D + BitVec.ofNat 64 i).toNat = D.toNat + i := by
  bv_omega

theorem copy_pair_mem {M : Memory} {W1 W2 : List (Addr × Addr)} {x : Addr}
    (h1 : ∀ w ∈ W1, 8 ≤ (x - w.1).toNat) (h2 : ∀ w ∈ W2, 8 ≤ (x - w.1).toNat) :
    (writes (writes M W1) W2).read8 x = M.read8 x := by
  rw [Ssz.RISCV64.Mem.writes_read8_outside _ _ _ h2, Ssz.RISCV64.Mem.writes_read8_outside _ _ _ h1]

set_option maxHeartbeats 2000000 in
theorem pre {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) :
    ∃ c, Seg e.base e.cpu.mem e.cpu 0 c 1
        (preAcc e.base (e.cpu.reg 2) a.ctx a.left a.right (sha m a)) 34 ["crypto_sha256"] ∧
      c.pc = shaBase e.base ∧ c.reg 1 = e.base + BitVec.ofNat 64 0x107c ∧
      c.reg 2 = e.cpu.reg 2 + -(BitVec.ofNat 64 96) ∧
      c.reg 10 = BitVec.ofNat 64 (sha m a) ∧ c.reg 11 = BitVec.ofNat 64 a.out ∧
      (∀ x ∈ Machine.calleeSaved, c.reg x = e.cpu.reg x) ∧
      (∀ k, k < 11 → c.mem.read64 (slot (e.cpu.reg 2) k) = e.cpu.reg (savedReg k)) ∧
      (∀ p, ¬InTop (e.cpu.reg 2) p → ¬Within (sha m a + 24) 64 p → c.mem.read8 p = m p) ∧
      (∀ i, i < 32 → c.mem.read8 (BitVec.ofNat 64 (sha m a) + 24 + BitVec.ofNat 64 i) =
        m (BitVec.ofNat 64 (a.left + i))) ∧
      (∀ i, i < 32 → c.mem.read8 (BitVec.ofNat 64 (sha m a) + 24 + 32 + BitVec.ofNat 64 i) =
        m (BitVec.ofNat 64 (a.right + i))) := by
  have F := facts ent adm
  have placed := adm.placed
  have auth := Ssz.RISCV64.Bytes.Auth.refl e.cpu.mem
  have sp := span
  have hS : 576 ≤ (e.cpu.reg 2).toNat := by have := F.spLo; omega
  have pc0 : e.cpu.pc = e.base + BitVec.ofNat 64 0x1010 := adm.pc
  -- ENTER
  obtain ⟨t1, g1, p1, r2_1, rx_1, m_1⟩ := Ssz.RISCV64.FrameMacros.enter (F := 96) 0 placed auth pc0
    (by omega) (by decide) (by decide) (by decide) (by omega) F.spA
    (by rw [ssz_hash_pair.Listed.at_0]; rfl)
    (by
      intro k hk
      match k, hk with
      | 0, _ => exact ssz_hash_pair.Listed.at_2
      | 1, _ => exact ssz_hash_pair.Listed.at_4
      | 2, _ => exact ssz_hash_pair.Listed.at_6
      | 3, _ => exact ssz_hash_pair.Listed.at_8
      | 4, _ => exact ssz_hash_pair.Listed.at_a
      | 5, _ => exact ssz_hash_pair.Listed.at_c
      | 6, _ => exact ssz_hash_pair.Listed.at_e
      | 7, _ => exact ssz_hash_pair.Listed.at_10
      | 8, _ => exact ssz_hash_pair.Listed.at_12
      | 9, _ => exact ssz_hash_pair.Listed.at_14
      | 10, _ => exact ssz_hash_pair.Listed.at_16)
    (fun j h0 h1 => (adm.stackPerm _ (stack_sub e h0 (by omega) hS)).2)
  -- ld t0, 32(a0)
  have c10 : t1.reg 10 = BitVec.ofNat 64 a.ctx := (rx_1 10 (by decide)).trans F.a0
  have ctxN : (BitVec.ofNat 64 a.ctx + 32).toNat = a.ctx + 32 := by
    have := F.ctxF; rw [BitVec.toNat_add, toNat_ofNat_of (by omega)]; simp; omega
  obtain ⟨t2, g2, p2, r_2, m_2⟩ := Ssz.RISCV64.Ops.ld (N := 0x1028) (k := 4) 0 placed g1.auth p1 (by omega)
    (by decide) ssz_hash_pair.Listed.at_18 (by rw [c10, ctxN]; have := F.ctxA; omega)
    (by
      rw [c10]
      apply Ssz.RISCV64.Mem.canRead_from
      intro i hi
      apply adm.readPerm
      left; unfold Within; rw [BitVec.toNat_add, ctxN, toNat_ofNat_of (by omega)]
      have := F.ctxF; constructor <;> omega)
  have shaV : t2.reg 5 = BitVec.ofNat 64 (sha m a) := by
    rw [regSet (by decide) r_2, c10, m_1, Ssz.RISCV64.Mem.writes_read64_outside]
    · rw [show BitVec.ofNat 64 a.ctx + 32 = BitVec.ofNat 64 (a.ctx + 32) by
        rw [BitVec.ofNat_add]; rfl, read64_u64 adm.memory]
      rfl
    · intro w hw i hi
      simp only [enterWrites, List.mem_map, List.mem_range'_1] at hw
      obtain ⟨k, hk, rfl⟩ := hw
      exact (slot_apart_buf hS F.stCtx (by have := F.ctxF; omega) (by rw [ctxN]; omega) (by omega) hi).2
  -- addi t1, t0, 24
  obtain ⟨t3, g3, p3, r_3, m_3⟩ := Ssz.RISCV64.Ops.addi (N := 0x102c) (k := 4) 0 placed g2.auth
    (pcN p2 (by decide)) (by omega) (by decide) ssz_hash_pair.Listed.at_1c
  have v6 : t3.reg 6 = BitVec.ofNat 64 (sha m a) + 24 := by rw [regSet (by decide) r_3, shaV]
  have c11 : t3.reg 11 = BitVec.ofNat 64 a.left := by
    rw [regKeep r_3 11 (by decide), regKeep r_2 11 (by decide), rx_1 11 (by decide), F.a1]
  have shaF := F.shaF
  have lF := F.lF
  have rF := F.rF
  have e1 := d1N shaF
  have e2 := d2N shaF
  have lN : (BitVec.ofNat 64 a.left).toNat = a.left := toNat_ofNat_of (by omega)
  have rN : (BitVec.ofNat 64 a.right).toNat = a.right := toNat_ofNat_of (by omega)
  have apLS := F.apLS
  have apRS := F.apRS
  unfold Apart at apLS apRS
  -- COPY32 t1, a1
  obtain ⟨t4, g4, p4, rx_4, m_4⟩ := Ssz.RISCV64.Copy32.copy32 (N := 0x1030) (src := 11) (dst := 6) 0 placed
    g3.auth (pcN p3 (by decide)) (by omega) (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    ssz_hash_pair.Listed.at_20 ssz_hash_pair.Listed.at_24 ssz_hash_pair.Listed.at_28 ssz_hash_pair.Listed.at_2c
    ssz_hash_pair.Listed.at_30 ssz_hash_pair.Listed.at_34 ssz_hash_pair.Listed.at_38 ssz_hash_pair.Listed.at_3c
    (by rw [c11, v6]; unfold Ssz.RISCV64.Copy32.Apart32; rw [lN, e1]; omega)
    (by rw [c11, lN]; exact F.lA) (by rw [v6, e1]; have := F.shaA; omega)
    (by
      intro i hi; rw [c11]; apply adm.readPerm; right; right; left
      unfold Within; rw [addN (by omega)]; omega)
    (by
      intro i hi; rw [v6]; apply (adm.writePerm _ _).2; right
      unfold Within; rw [addN' (by omega), e1]; omega)
  rw [c11, v6] at g4 m_4
  -- addi t2, t1, 32
  obtain ⟨t5, g5, p5, r_5, m_5⟩ := Ssz.RISCV64.Ops.addi (N := 0x1050) (k := 4) 0 placed g4.auth
    (pcN p4 (by decide)) (by omega) (by decide) ssz_hash_pair.Listed.at_40
  have v7 : t5.reg 7 = BitVec.ofNat 64 (sha m a) + 24 + 32 := by
    rw [regSet (by decide) r_5, rx_4 6 (by decide) (by decide), v6]
  have c12 : t5.reg 12 = BitVec.ofNat 64 a.right := by
    rw [regKeep r_5 12 (by decide), rx_4 12 (by decide) (by decide), regKeep r_3 12 (by decide),
      regKeep r_2 12 (by decide), rx_1 12 (by decide), F.a2]
  -- COPY32 t2, a2
  obtain ⟨t6, g6, p6, rx_6, m_6⟩ := Ssz.RISCV64.Copy32.copy32 (N := 0x1054) (src := 12) (dst := 7) 0 placed
    g5.auth (pcN p5 (by decide)) (by omega) (by decide) ⟨by decide, by decide⟩ ⟨by decide, by decide⟩
    ssz_hash_pair.Listed.at_44 ssz_hash_pair.Listed.at_48 ssz_hash_pair.Listed.at_4c ssz_hash_pair.Listed.at_50
    ssz_hash_pair.Listed.at_54 ssz_hash_pair.Listed.at_58 ssz_hash_pair.Listed.at_5c ssz_hash_pair.Listed.at_60
    (by rw [c12, v7]; unfold Ssz.RISCV64.Copy32.Apart32; rw [rN, e2]; omega)
    (by rw [c12, rN]; exact F.rA) (by rw [v7, e2]; have := F.shaA; omega)
    (by
      intro i hi; rw [c12]; apply adm.readPerm; right; right; right
      unfold Within; rw [addN (by omega)]; omega)
    (by
      intro i hi; rw [v7]; apply (adm.writePerm _ _).2; right
      unfold Within; rw [addN' (by omega), e2]; omega)
  rw [c12, v7] at g6 m_6
  -- mv a0, t0 and mv a1, a3
  obtain ⟨t7, g7, p7, r_7, m_7⟩ := Ssz.RISCV64.Ops.add (N := 0x1074) (k := 2) 0 placed g6.auth
    (pcN p6 (by decide)) (by omega) (by decide) ssz_hash_pair.Listed.at_64
  obtain ⟨t8, g8, p8, r_8, m_8⟩ := Ssz.RISCV64.Ops.add (N := 0x1076) (k := 2) 0 placed g7.auth
    (pcN p7 (by decide)) (by omega) (by decide) ssz_hash_pair.Listed.at_66
  -- jal crypto_sha256
  obtain ⟨c, g9, p9, r_9, m_9⟩ := Ssz.RISCV64.Ops.jal (N := 0x1078) 0 placed g8.auth
    (pcN p8 (by decide)) (by omega) (by decide) ssz_hash_pair.Listed.at_68
  rw [calls_sha] at g9
  have zero : ∀ u : CPU, u.reg 0 = 0 := fun u => by simp [CPU.reg]
  have z0 : ∀ x : Addr, 0 + x = x := fun x => by simp
  have a0c : c.reg 10 = BitVec.ofNat 64 (sha m a) := by
    rw [regKeep r_9 10 (by decide), regKeep r_8 10 (by decide), regSet (by decide) r_7, zero,
      z0, rx_6 5 (by decide) (by decide), regKeep r_5 5 (by decide), rx_4 5 (by decide) (by decide),
      regKeep r_3 5 (by decide), shaV]
  have a1c : c.reg 11 = BitVec.ofNat 64 a.out := by
    rw [regKeep r_9 11 (by decide), regSet (by decide) r_8, zero, z0,
      regKeep r_7 13 (by decide), rx_6 13 (by decide) (by decide), regKeep r_5 13 (by decide),
      rx_4 13 (by decide) (by decide), regKeep r_3 13 (by decide), regKeep r_2 13 (by decide),
      rx_1 13 (by decide), F.a3]
  have keepAll : ∀ x : Reg, x ≠ 1 → x ≠ 5 → x ≠ 6 → x ≠ 7 → x ≠ 10 → x ≠ 11 → x ≠ 16 → x ≠ 17 →
      c.reg x = t1.reg x := by
    intro x h1 h5 h6 h7 h10 h11 h16 h17
    rw [regKeep r_9 x h1, regKeep r_8 x h11, regKeep r_7 x h10, rx_6 x h16 h17, regKeep r_5 x h7,
      rx_4 x h16 h17, regKeep r_3 x h6, regKeep r_2 x h5]
  have hc : c.mem = writes (writes (writes e.cpu.mem (enterWrites e.cpu))
      (copyWrites (writes e.cpu.mem (enterWrites e.cpu)) (BitVec.ofNat 64 a.left) (BitVec.ofNat 64 (sha m a) + 24)))
      (copyWrites (writes (writes e.cpu.mem (enterWrites e.cpu))
        (copyWrites (writes e.cpu.mem (enterWrites e.cpu)) (BitVec.ofNat 64 a.left) (BitVec.ofNat 64 (sha m a) + 24)))
        (BitVec.ofNat 64 a.right) (BitVec.ofNat 64 (sha m a) + 24 + 32)) := by
    rw [m_9, m_8, m_7, m_6, m_5, m_4, m_3, m_2, m_1]
  refine ⟨c, ?_, by rw [p9, pc_sha], ?_, ?_, a0c, a1c, ?_, ?_, ?_, ?_, ?_⟩
  · refine (g1.trans g2 |>.trans g3 |>.trans g4 |>.trans g5 |>.trans g6 |>.trans g7 |>.trans g8 |>.trans g9).cast
      ?_ rfl rfl
    rw [c10]
    simp only [preAcc, List.append_assoc, List.cons_append, List.nil_append]
  · rw [regSet (by decide) r_9]
  · rw [keepAll 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      r2_1]
  · intro x hx
    simp only [Machine.calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hx
    have ne : x ≠ 1 ∧ x ≠ 2 ∧ x ≠ 5 ∧ x ≠ 6 ∧ x ≠ 7 ∧ x ≠ 10 ∧ x ≠ 11 ∧ x ≠ 16 ∧ x ≠ 17 := by
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    obtain ⟨h1, h2, h5, h6, h7, h10, h11, h16, h17⟩ := ne
    rw [keepAll x h1 h5 h6 h7 h10 h11 h16 h17, rx_1 x h2]
  · intro k hk
    rw [hc, Ssz.RISCV64.Mem.writes_read64_outside, Ssz.RISCV64.Mem.writes_read64_outside,
      Ssz.RISCV64.FrameMacros.enter_read64 _ _ (by omega) hk]
    · intro w hw i hi
      simp only [copyWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;>
        exact (slot_apart_buf hS F.stSha shaF (buf1 shaF _ (by decide)) (by omega) hi).1
    · intro w hw i hi
      simp only [copyWrites, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl <;>
        exact (slot_apart_buf hS F.stSha shaF (buf2 shaF _ (by decide)) (by omega) hi).1
  · intro p ht hw
    unfold Within at hw
    rw [hc, Ssz.RISCV64.Copy32.copy_read8_out _ _ _ _ (by omega) (by rw [e2]; omega),
      Ssz.RISCV64.Copy32.copy_read8_out _ _ _ _ (by omega) (by rw [e1]; omega),
      Ssz.RISCV64.FrameMacros.enter_read8 _ _ (by omega) _ ht, adm.memory]
  · intro i hi
    have inL : ¬InTop (e.cpu.reg 2) (BitVec.ofNat 64 a.left + BitVec.ofNat 64 i) :=
      not_top_buf hS F.stL (by rw [addN (by omega)]; omega)
    rw [hc, Ssz.RISCV64.Copy32.copy_read8_out _ _ _ _ (by omega) (by rw [e2, addN' (by omega), e1]; omega),
      Ssz.RISCV64.Copy32.copy_read8_in _ _ _ (by omega) hi,
      Ssz.RISCV64.FrameMacros.enter_read8 _ _ (by omega) _ inL, adm.memory, BitVec.ofNat_add]
  · intro i hi
    have inR : ¬InTop (e.cpu.reg 2) (BitVec.ofNat 64 a.right + BitVec.ofNat 64 i) :=
      not_top_buf hS F.stR (by rw [addN (by omega)]; omega)
    rw [hc, Ssz.RISCV64.Copy32.copy_read8_in _ _ _ (by omega) hi,
      Ssz.RISCV64.Copy32.copy_read8_out _ _ _ _ (by omega) (by rw [e1, addN (by omega)]; omega),
      Ssz.RISCV64.FrameMacros.enter_read8 _ _ (by omega) _ inR, adm.memory, BitVec.ofNat_add]

end Ssz.RISCV64.ssz_hash_pair
