import SszProofs.ARM64.ssz_deserialize_size.Mem

/-!
`ssz_deserialize_size` from the CBZ on `ssz_size` (7448) to the BL of `ssz_decode_value`
or to label 89 (7624). Machine level.

- `Pc`: a piece of a run: a segment whose events all meet `P`, with at most `n` events.
- `fix_refuse`: a fixed-size root whose kind is not a container or vector and whose
  `ssz_size` is not `count`: label 89 with X0 = COUNT (byte vector) or TRUNCATED.
- `fix_go`: a fixed-size root otherwise: the BL at 7528 with the slot form 0 and
  `cursor.next` := `mem_size` (`memP`).
- `var_go`: a variable-size root: the BL at 7568 with the slot form 2 (`memV`).
-/

namespace Ssz.ARM64.ssz_deserialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags pc_next flags_z xzr_read)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- A piece of a run from `u` to `t`: at most `n` events, each meeting `P`. -/
def Pc (base sha ret : BitVec 64) (P : Event → Prop) (n : Nat) (u t : State) : Prop :=
  ∃ L, Seg base sha ret u t L ∧ L.length ≤ n ∧ ∀ ev ∈ L, P ev

/-- A segment with its event list exposed. -/
def PcTrace (base sha ret : BitVec 64) (P : Event → Prop) (n : Nat)
    (u t : State) (events : List Event) : Prop :=
  Seg base sha ret u t events ∧ events.length ≤ n ∧ ∀ ev ∈ events, P ev

namespace PcTrace

theorem forget {base sha ret : BitVec 64} {P : Event → Prop} {n : Nat} {u t : State}
    {events : List Event} (h : PcTrace base sha ret P n u t events) :
    Pc base sha ret P n u t := ⟨events, h⟩

theorem trans {base sha ret : BitVec 64} {P : Event → Prop} {n k : Nat} {u t v : State}
    {a b : List Event} (h₁ : PcTrace base sha ret P n u t a) (h₂ : PcTrace base sha ret P k t v b) :
    PcTrace base sha ret P (n + k) u v (a ++ b) := by
  refine ⟨h₁.1.trans h₂.1, ?_, fun ev hev => ?_⟩
  · rw [List.length_append]
    exact Nat.add_le_add h₁.2.1 h₂.2.1
  · rcases List.mem_append.mp hev with ha | hb
    · exact h₁.2.2 ev ha
    · exact h₂.2.2 ev hb

theorem one {base sha ret : BitVec 64} {P : Event → Prop} {u t : State} {ev : Event}
    (s : Seg base sha ret u t [ev]) (h : P ev) : PcTrace base sha ret P 1 u t [ev] :=
  ⟨s, Nat.le_refl 1, fun ev' he => (List.mem_singleton.mp he).symm ▸ h⟩

theorem mono {base sha ret : BitVec 64} {P : Event → Prop} {n k : Nat} {u t : State}
    {events : List Event} (h : PcTrace base sha ret P n u t events) (size : n ≤ k) :
    PcTrace base sha ret P k u t events := ⟨h.1, Nat.le_trans h.2.1 size, h.2.2⟩

end PcTrace

theorem Pc.trans {base sha ret : BitVec 64} {P : Event → Prop} {n k : Nat} {u t v : State}
    (h1 : Pc base sha ret P n u t) (h2 : Pc base sha ret P k t v) : Pc base sha ret P (n + k) u v := by
  obtain ⟨L1, s1, l1, p1⟩ := h1
  obtain ⟨L2, s2, l2, p2⟩ := h2
  refine ⟨L1 ++ L2, s1.trans s2, by rw [List.length_append]; omega, fun ev hev => ?_⟩
  rcases List.mem_append.mp hev with h | h
  · exact p1 ev h
  · exact p2 ev h

theorem Pc.one {base sha ret : BitVec 64} {P : Event → Prop} {u t : State} {ev : Event}
    (s : Seg base sha ret u t [ev]) (h : P ev) : Pc base sha ret P 1 u t :=
  ⟨[ev], s, le_refl _, fun e he => by rw [List.mem_singleton.mp he]; exact h⟩

theorem Pc.mono {base sha ret : BitVec 64} {P : Event → Prop} {n k : Nat} {u t : State}
    (h : Pc base sha ret P n u t) (hk : n ≤ k) : Pc base sha ret P k u t := by
  obtain ⟨L, s, l, p⟩ := h
  exact ⟨L, s, by omega, p⟩

theorem qeq_iff (a b : BitVec 64) : ConditionHolds .EQ (subFlags a b) = decide (a = b) := by
  simp only [ConditionHolds, flags_z]

theorem qne_iff (a b : BitVec 64) : ConditionHolds .NE (subFlags a b) = !decide (a = b) := by
  simp only [ConditionHolds, flags_z]

/-- The registers at label 89 or a BL that the run keeps from the CBZ. -/
def KeepB (u t : State) : Prop := ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 25 → t.readReg64 (.gpr j) = u.readReg64 (.gpr j)

/-- The state at a BL of DE_TOP: the arguments and the memory `M`. -/
structure AtCall (base : BitVec 64) (s u t : State) (o : Nat) (M : Arm64.Memory) : Prop where
  pc : t.pc = base + BitVec.ofNat 64 o
  mem : t.mem = M
  sp : t.sp = S0 s
  x0 : t.readReg64 (.gpr 0#5) = cA s
  x1 : t.readReg64 (.gpr 1#5) = nodeA s
  x2 : t.readReg64 (.gpr 2#5) = S0 s + (0x060#12 : BitVec 12).zeroExtend 64
  x3 : t.readReg64 (.gpr 3#5) = S0 s + (0x080#12 : BitVec 12).zeroExtend 64
  keep : KeepB u t

variable {base sha ret : BitVec 64} {s : State} {W : BitVec 64 → Prop} {P : Event → Prop}

theorem nine : ((0x009#12 : BitVec 12).zeroExtend 64) = 9#64 := rfl
theorem seven : ((0x007#12 : BitVec 12).zeroExtend 64) = 7#64 := rfl
theorem three : ((0x003#12 : BitVec 12).zeroExtend 64) = 3#64 := rfl

/-- Events for the fixed-size root rejected before the decode call. -/
def fixRefuseEvents (base : BitVec 64) (s : State) : List Event :=
  (([7448, 7452, 7456, 7460, 7464, 7468, 7472, 7476, 7480, 7484] : List Nat).map
    (fun o => pev base o (S0 s))) ++
    (if kindW s = 3#64 then [pev base 7488 (S0 s), pev base 7492 (S0 s)] else [])

theorem fix_refuse_trace {u : State} (c : Ctx base sha (s0 s) F18 W u) (hb : SetB base s u)
    (hp : ∀ o, P (pev base o (S0 s))) (nz : szz s ≠ 0#64)
    (k9 : kindW s ≠ 9#64) (k7 : kindW s ≠ 7#64) (kc : cnt s ≠ szz s) :
    ∃ t, PcTrace base sha ret P 12 u t (fixRefuseEvents base s) ∧ Ctx base sha (s0 s) F18 W t ∧ t.pc = base + BitVec.ofNat 64 7624 ∧
      t.mem = u.mem ∧ t.sp = S0 s ∧ KeepB u t ∧
      t.readReg64 (.gpr 0#5) = (if kindW s = 3#64 then (0x001c#16 : BitVec 16).zeroExtend 64
        else (0x0005#16 : BitVec 16).zeroExtend 64) := by
  obtain ⟨u1, s1, c1, j1⟩ := qstep_cbz_next (ret := ret) c hb.pc (by decide) i7448 (by rw [hb.x12]; exact nz)
  have x24_1 : u1.readReg64 (.gpr 24#5) = kindW s := by rw [j1.regs, hb.x24]
  obtain ⟨u2, s2, c2, f2⟩ := qstep_cmpi (ret := ret) c1 j1.pc (by decide) i7452
  obtain ⟨u3, s3, c3, j3⟩ := qstep_bcond_next (ret := ret) c2 f2.pc (by decide) i7456
    (by rw [f2.pstate, qeq_iff, x24_1, nine]; exact decide_eq_false k9)
  obtain ⟨u4, s4, c4, f4⟩ := qstep_cmpi (ret := ret) c3 j3.pc (by decide) i7460
  have x24_3 : u3.readReg64 (.gpr 24#5) = kindW s := by rw [j3.regs, f2.regs, x24_1]
  obtain ⟨u5, s5, c5, j5⟩ := qstep_bcond_next (ret := ret) c4 f4.pc (by decide) i7464
    (by rw [f4.pstate, qeq_iff, x24_3, seven]; exact decide_eq_false k7)
  obtain ⟨u6, s6, c6, f6⟩ := qstep_cmp (ret := ret) c5 j5.pc (by decide) i7468
  have g5 : ∀ j, u5.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j => by
    rw [j5.regs, f4.regs, j3.regs, f2.regs, j1.regs]
  obtain ⟨u7, s7, c7, j7⟩ := qstep_bcond_next (ret := ret) c6 f6.pc (by decide) i7472
    (by rw [f6.pstate, qeq_iff, g5, g5, hb.x10, hb.x12]; exact decide_eq_false kc)
  obtain ⟨u8, s8, c8, r8⟩ := qstep_movz (ret := ret) c7 j7.pc (by decide) i7476 (by decide) (by decide)
  obtain ⟨u9, s9, c9, f9⟩ := qstep_cmpi (ret := ret) c8 r8.pc (by decide) i7480
  have x24_8 : u8.readReg64 (.gpr 24#5) = kindW s := by
    rw [r8.other 24#5 (by decide), j7.regs, f6.regs, g5, hb.x24]
  have g8 : ∀ j : BitVec 5, j ≠ 0#5 → u8.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j h => by
    rw [r8.other j h, j7.regs, f6.regs, g5]
  have pc : PcTrace base sha ret P 9 u u9
      (([7448, 7452, 7456, 7460, 7464, 7468, 7472, 7476, 7480] : List Nat).map
        (fun o => pev base o (S0 s))) :=
    (((((((((PcTrace.one s1 (hp _)).trans (PcTrace.one s2 (hp _))).trans (PcTrace.one s3 (hp _))).trans (PcTrace.one s4 (hp _))).trans
      (PcTrace.one s5 (hp _))).trans (PcTrace.one s6 (hp _))).trans (PcTrace.one s7 (hp _))).trans (PcTrace.one s8 (hp _))).trans
      (PcTrace.one s9 (hp _)))
  have mem9 : u9.mem = u.mem := by
    rw [f9.mem, r8.mem, j7.mem, f6.mem, j5.mem, f4.mem, j3.mem, f2.mem, j1.mem]
  by_cases k3 : kindW s = 3#64
  · obtain ⟨u10, s10, c10, j10⟩ := qstep_bcond_next (ret := ret) c9 f9.pc (by decide) i7484
      (by rw [f9.pstate, qne_iff, x24_8, three, k3]; rfl)
    obtain ⟨u11, s11, c11, r11⟩ := qstep_movz (ret := ret) c10 j10.pc (by decide) i7488 (by decide) (by decide)
    obtain ⟨u12, s12, c12, j12⟩ := qstep_b (ret := ret) (d := 7624) c11 r11.pc (by decide) i7492 (by decide)
    simp only [fixRefuseEvents, if_pos k3]
    refine ⟨u12, ((pc.trans (PcTrace.one s10 (hp _))).trans (PcTrace.one s11 (hp _))).trans (PcTrace.one s12 (hp _)), c12, j12.pc,
      by rw [j12.mem, r11.mem, j10.mem, mem9], c12.sp, fun j h1 h2 => ?_, ?_⟩
    · rw [j12.regs, r11.other j (by intro h; rw [h] at h1; simp at h1), j10.regs, f9.regs,
        g8 j (by intro h; rw [h] at h1; simp at h1)]
    · rw [j12.regs, r11.val]
  · obtain ⟨u10, s10, c10, j10⟩ := qstep_bcond_taken (ret := ret) (d := 7624) c9 f9.pc (by decide) i7484 (by decide)
      (by rw [f9.pstate, qne_iff, x24_8, three]; simp [k3])
    simp only [fixRefuseEvents, if_neg k3, List.append_nil]
    refine ⟨u10, (pc.trans (PcTrace.one s10 (hp _))).mono (by omega), c10, j10.pc,
      by rw [j10.mem, mem9], c10.sp, fun j h1 h2 => ?_, ?_⟩
    · rw [j10.regs, f9.regs, g8 j (by intro h; rw [h] at h1; simp at h1)]
    · rw [j10.regs, f9.regs, r8.val]

theorem fix_refuse {u : State} (c : Ctx base sha (s0 s) F18 W u) (hb : SetB base s u)
    (hp : ∀ o, P (pev base o (S0 s))) (nz : szz s ≠ 0#64)
    (k9 : kindW s ≠ 9#64) (k7 : kindW s ≠ 7#64) (kc : cnt s ≠ szz s) :
    ∃ t, Pc base sha ret P 12 u t ∧ Ctx base sha (s0 s) F18 W t ∧ t.pc = base + BitVec.ofNat 64 7624 ∧
      t.mem = u.mem ∧ t.sp = S0 s ∧ KeepB u t ∧
      t.readReg64 (.gpr 0#5) = (if kindW s = 3#64 then (0x001c#16 : BitVec 16).zeroExtend 64
        else (0x0005#16 : BitVec 16).zeroExtend 64) := by
  obtain ⟨t, seg, ctx, pc, mem, sp, regs, status⟩ := fix_refuse_trace c hb hp nz k9 k7 kc
  exact ⟨t, seg.forget, ctx, pc, mem, sp, regs, status⟩

end Ssz.ARM64.ssz_deserialize_size
