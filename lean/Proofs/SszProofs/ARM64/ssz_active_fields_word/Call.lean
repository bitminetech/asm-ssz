import SszProofs.ARM64.ssz_active_fields_word.Loop

/-!
The whole call of `ssz_active_fields_word(ctx, node, out)` on the machine, without a contract:
`run` gives the call (`Walk`, events `trAF`), X0 = 0 and the memory at return, `orAll` over the
cleared `out`. The facts it needs: `out` is 32 writable bytes (below 2^64), the loads of `ctx + 8`,
`node + 16`, `node + 8` and of each record's `flags` are outside `out`, and every position is below 256.
-/

namespace Ssz.ARM64.ssz_active_fields_word

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.ssz_value_level
open Ssz.ARM64.ssz_verify_merkle_proof (Keep RegOut FlagOut JumpOut subFlags)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The registers the call keeps: all but X0 and X9 to X14. -/
def fAF (n : Nat) : Bool := n != 0 && !(9 ≤ n && n ≤ 14)

/-- `out` after the two STPs of zero. -/
def clearOut (m : Memory) (O : BitVec 64) : Memory :=
  (((m.write64 (O + 0#64) 0#64).write64 (O + 0#64 + 8#64) 0#64).write64 (O + 16#64) 0#64).write64
    (O + 16#64 + 8#64) 0#64

/-- The first field record: `ctx.fields + 32 × node.element`. -/
abbrev firstRec (m : Memory) (C N : BitVec 64) : BitVec 64 := m.read64 (C + 8#64) + (m.read64 (N + 16#64) <<< 5)

/-- The events of the call. -/
def trAF (base S C N O : BitVec 64) (m : Memory) : List Event :=
  [pairEv base 2160 S true (O + 0#64), pairEv base 2164 S true (O + 16#64), aev base 2168 S false (C + 8#64),
    aev base 2172 S false (N + 16#64), pev base 2176 S, aev base 2180 S false (N + 8#64)] ++
  loopTr base S O m (m.read64 (N + 8#64)).toNat (firstRec m C N) ++ [pev base 2236 S, pev base 2240 S]

variable {base sha ret : BitVec 64} {s : State}

theorem ofNat_toNat64' (x : BitVec 64) : BitVec.ofNat 64 x.toNat = x := by simp

theorem within_stp {O p : BitVec 64} {c : Nat} (hc : c + 16 ≤ 32)
    (h : Within (O + BitVec.ofNat 64 c) 8 p ∨ Within (O + BitVec.ofNat 64 c + 8#64) 8 p) : Within O 32 p := by
  rcases h with h | h
  · exact within_shift_n (c := c) (n := 32) (hc := by omega) (hn := by norm_num) (h := h)
  · rw [add_lit' ] at h
    exact within_shift_n (c := c + 8) (n := 32) (hc := by omega) (hn := by norm_num) (h := h)
where
  add_lit' : O + BitVec.ofNat 64 c + 8#64 = O + BitVec.ofNat 64 (c + 8) := by
    rw [BitVec.add_assoc, BitVec.ofNat_add]

theorem run {C N O : BitVec 64} (linked : Linked base sha s.mem) (running : s.status = .Running)
    (pc : s.pc = base + BitVec.ofNat 64 2160)
    (h0 : s.readReg64 (.gpr 0#5) = C) (h1 : s.readReg64 (.gpr 1#5) = N) (h2 : s.readReg64 (.gpr 2#5) = O)
    (hO : O.toNat + 32 ≤ 2 ^ 64)
    (perm : ∀ p, Within O 32 p → s.mem.canRead p 1 = true ∧ s.mem.canWrite p 1 = true)
    (okF : RdOk s (Within O 32) (C + 8#64)) (okE : RdOk s (Within O 32) (N + 16#64))
    (okL : RdOk s (Within O 32) (N + 8#64))
    (okFl : FlagsOk s (Within O 32) (s.mem.read64 (N + 8#64)).toNat (firstRec s.mem C N)) :
    ∃ f, Walk base sha (s.readReg64 (.gpr 30#5)) s f (trAF base s.sp C N O s.mem) ∧
      f.readReg64 (.gpr 0#5) = 0#64 ∧
      f.mem = orAll O (clearOut s.mem O) (flagsList s.mem (s.mem.read64 (N + 8#64)).toNat (firstRec s.mem C N)) ∧
      Ctx base sha s fAF (Within O 32) f ∧ f.pc = s.readReg64 (.gpr 30#5) := by
  have c0 : Ctx base sha s fAF (Within O 32) s := Ctx.start linked running
  have wk : ∀ c, c + 8 ≤ 32 → s.mem.canWrite (O + BitVec.ofNat 64 c) 8 = true := fun c hc =>
    canWrite_range s.mem O 32 c 8 hc fun k hk => (perm _ (within_offset O k 32 hk (by omega))).2
  have wk1 : ∀ t : State, Keep s.mem t.mem → ∀ c, c + 8 ≤ 32 → t.mem.canWrite (O + BitVec.ofNat 64 c) 8 = true :=
    fun t kp c hc => canWrite_range t.mem O 32 c 8 hc fun k hk => by
      rw [(kp _).2]; exact (perm _ (within_offset O k 32 hk (by omega))).2
  obtain ⟨u1, s1, c1, p1, m1, g1, -, -⟩ := step_stp (ret := s.readReg64 (.gpr 30#5)) c0 pc (by decide) i2160 rfl
    (by rw [h2]; exact wk 0 (by omega)) (by rw [h2, add_lit]; exact wk 8 (by omega))
    (fun p hp => by rw [h2] at hp; exact within_stp (c := 0) (by omega) hp)
  obtain ⟨u2, s2, c2, p2, m2, g2, -, -⟩ := step_stp (ret := s.readReg64 (.gpr 30#5)) c1 p1 (by decide) i2164 rfl
    (by rw [g1, h2]; exact wk1 u1 c1.keep 16 (by omega)) (by rw [g1, h2, add_lit]; exact wk1 u1 c1.keep 24 (by omega))
    (fun p hp => by rw [g1, h2] at hp; exact within_stp (c := 16) (by omega) hp)
  obtain ⟨u3, s3, c3, r3⟩ := step_ld (ret := s.readReg64 (.gpr 30#5)) c2 p2 (by decide) i2168 (by decide) (by decide)
    (by rw [g2, g1, h0]) okF
  obtain ⟨u4, s4, c4, r4⟩ := step_ld (ret := s.readReg64 (.gpr 30#5)) c3 r3.pc (by decide) i2172 (by decide)
    (by decide) (by rw [r3.other _ (by decide), g2, g1, h1]) okE
  obtain ⟨u5, s5, c5, r5⟩ := step_addl (ret := s.readReg64 (.gpr 30#5)) c4 r4.pc (by decide) i2176 (by decide)
    (by decide) (by decide)
  obtain ⟨u6, s6, c6, r6⟩ := step_ld (ret := s.readReg64 (.gpr 30#5)) c5 r5.pc (by decide) i2180 (by decide)
    (by decide) (by rw [r5.other _ (by decide), r4.other _ (by decide), r3.other _ (by decide), g2, g1, h1]) okL
  have x9 : u6.readReg64 (.gpr 9#5) = firstRec s.mem C N := by
    rw [r6.other _ (by decide), r5.val, r4.other _ (by decide), r4.val, r3.val]
  have x10 : u6.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (s.mem.read64 (N + 8#64)).toNat := by
    rw [r6.val, ofNat_toNat64']
  obtain ⟨u7, s7, c7, pc7, m7, rest⟩ := loop (F := fAF) (ret := s.readReg64 (.gpr 30#5)) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) hO h2 perm (s.mem.read64 (N + 8#64)).toNat u6
    (firstRec s.mem C N) c6 r6.pc x9 x10 (BitVec.isLt _) okFl
  obtain ⟨u8, s8, c8, r8⟩ := step_movz (ret := s.readReg64 (.gpr 30#5)) c7 pc7 (by decide) i2236 (by decide)
    (by decide)
  have w := walk_ret c8 r8.pc (by decide) i2240 rfl
  refine ⟨u8.setPC (s.readReg64 (.gpr 30#5)), ?_, ?_, ?_, c8.regsOnly rfl rfl rfl (fun _ _ => rfl), by rw [setPC_pc]⟩
  · have h := (s1.trans (s2.trans (s3.trans (s4.trans (s5.trans (s6.trans (s7.trans s8))))))).walk w
    simp only [g1, h2] at h
    simpa only [trAF, List.cons_append, List.nil_append, List.append_assoc, Nat.reduceAdd] using h
  · rw [setPC_read, r8.val]; rfl
  · simp only [setPC_mem, r8.mem, m7, r6.mem, r5.mem, r4.mem, r3.mem, m2, m1, g1, h2, read_xzr, clearOut]

end Ssz.ARM64.ssz_active_fields_word
