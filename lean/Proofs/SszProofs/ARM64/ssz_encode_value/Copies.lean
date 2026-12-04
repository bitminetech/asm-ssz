import SszProofs.ARM64.ssz_encode_value.Part

/-!
The other three `COPY_OUT` places of `ssz_encode_value`, with their set-up words:
- `bytelist_out`: 220 to 268 (a `ByteList`: X26 bytes from X27), then label 90;
- `packed_out`: 684 to 732 (packed basic elements: X26 × X10 bytes from X27), then label 90;
- `bitlist_copy`: 280 to 328 (a `BitList`: (X26 + 7) / 8 bytes from X27), up to 332.

`CurOk`: the cursor and `ctx.write` facts `copy_out` needs; `SrcOk`: the byte facts;
`CopyPost`: what the copy leaves.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags)
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The cursor at `K` and `ctx.write` at `X + 16`, apart. -/
def CurOk (m : Arm64.Memory) (W : BitVec 64 → Prop) (K X : BitVec 64) : Prop :=
  m.canRead (K + 0#64) 8 = true ∧ m.canWrite (K + 0#64) 8 = true ∧ (∀ p, Within (K + 0#64) 8 p → W p) ∧
    m.canRead (X + 16#64) 8 = true ∧ ∀ k, k < 8 → ¬Within (K + 0#64) 8 (X + 16#64 + BitVec.ofNat 64 k)

/-- In write mode, `n` bytes from `src` to `O`: readable, writable, in `W`, apart from each other and the cursor. -/
def SrcOk (s : State) (W : BitVec 64 → Prop) (K O wr src : BitVec 64) (n : Nat) : Prop :=
  wr ≠ 0#64 → (∀ j, j < n → s.mem.canRead (src + BitVec.ofNat 64 j) 1 = true ∧
      s.mem.canWrite (O + BitVec.ofNat 64 j) 1 = true ∧ W (O + BitVec.ofNat 64 j) ∧
      ¬Within (K + 0#64) 8 (src + BitVec.ofNat 64 j) ∧ ¬Within (K + 0#64) 8 (O + BitVec.ofNat 64 j)) ∧
    ∀ j j', j < n → j' < n → src + BitVec.ofNat 64 j ≠ O + BitVec.ofNat 64 j'

/-- After a copy of `n` bytes from `src` to `O` with cursor `K`. -/
def CopyPost (t u : State) (K O wr src : BitVec 64) (n : BitVec 64) : Prop :=
  u.mem.read64 (K + 0#64) = O + n ∧
    (wr ≠ 0#64 → ∀ j, j < n.toNat → u.mem.read8 (O + BitVec.ofNat 64 j) = t.mem.read8 (src + BitVec.ofNat 64 j)) ∧
    ∀ p, ¬Within (K + 0#64) 8 p → (wr ≠ 0#64 → ∀ j, j < n.toNat → p ≠ O + BitVec.ofNat 64 j) →
      u.mem.read8 p = t.mem.read8 p

variable {base sha ret : BitVec 64} {s : State} {F : Nat → Bool} {W : BitVec 64 → Prop}

/-- `copy_out` with the bundled facts, from a state whose memory is `t0`'s. -/
theorem copy_at {c : Nat} (cc : CopyCode c) (f1 : F 1 = false) (f2 : F 2 = false) (f9 : F 9 = false)
    (f10 : F 10 = false) (f11 : F 11 = false) (f12 : F 12 = false) {t0 t : State} {K X src n O wr : BitVec 64}
    (c0 : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 c) (mt : t.mem = t0.mem)
    (h21 : t.readReg64 (.gpr 21#5) = K) (h19 : t.readReg64 (.gpr 19#5) = X) (h2 : t.readReg64 (.gpr 2#5) = n)
    (h1 : t.readReg64 (.gpr 1#5) = src) (hO : t0.mem.read64 (K + 0#64) = O) (hwr : t0.mem.read64 (X + 16#64) = wr)
    (cur : CurOk t0.mem W K X) (src_ok : SrcOk s W K O wr src n.toNat) :
    ∃ u, Seg base sha ret t u (copyTr base c s.sp K X src O n.toNat wr) ∧ Ctx base sha s F W u ∧
      u.pc = base + BitVec.ofNat 64 (c + 40) ∧ CopyPost t0 u K O wr src n ∧
      (∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 →
        u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  rw [← mt] at hO hwr cur
  obtain ⟨rK, wK, WK, rX, XK⟩ := cur
  obtain ⟨u, sg, cu, pcu, mK, cop, oth, g⟩ := copy_out (ret := ret) cc f1 f2 f9 f10 f11 f12 c0 pc h21 h19 h2 h1 hO hwr
    rK wK WK rX XK (fun hw => (src_ok hw).1) (fun hw => (src_ok hw).2)
  exact ⟨u, sg, cu, pcu, ⟨mK, fun hw j hj => by rw [cop hw j hj, mt], fun p a b => by rw [oth p a b, mt]⟩, g⟩

theorem bytelist_out {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 3860)
    (f1 : F 1 = false) (f2 : F 2 = false) (f9 : F 9 = false) (f10 : F 10 = false) (f11 : F 11 = false)
    (f12 : F 12 = false) {K X O wr : BitVec 64}
    (h21 : t.readReg64 (.gpr 21#5) = K) (h19 : t.readReg64 (.gpr 19#5) = X)
    (hO : t.mem.read64 (K + 0#64) = O) (hwr : t.mem.read64 (X + 16#64) = wr) (cur : CurOk t.mem W K X)
    (src_ok : SrcOk s W K O wr (t.readReg64 (.gpr 27#5)) (t.readReg64 (.gpr 26#5)).toNat) :
    ∃ u, Seg base sha ret t u ([pev base 3860 s.sp, pev base 3864 s.sp] ++
        copyTr base 3868 s.sp K X (t.readReg64 (.gpr 27#5)) O (t.readReg64 (.gpr 26#5)).toNat wr ++
        [pev base 3908 s.sp]) ∧ Ctx base sha s F W u ∧ u.pc = base + BitVec.ofNat 64 4560 ∧
      CopyPost t u K O wr (t.readReg64 (.gpr 27#5)) (t.readReg64 (.gpr 26#5)) ∧
      (∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 →
        u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  obtain ⟨u1, s1, c1, r1⟩ := step_mov (ret := ret) c pc (by decide) i3860 f1 (by decide)
  obtain ⟨u2, s2, c2, r2⟩ := step_mov (ret := ret) c1 r1.pc (by decide) i3864 f2 (by decide)
  have g : ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → u2.readReg64 (.gpr j) = t.readReg64 (.gpr j) := fun j a b => by
    rw [r2.other _ b, r1.other _ a]
  obtain ⟨u3, s3, c3, pc3, post, g3⟩ := copy_at (ret := ret) (t0 := t) copyCode228 f1 f2 f9 f10 f11 f12 c2 r2.pc
    (by rw [r2.mem, r1.mem]) (by rw [g _ (by decide) (by decide), h21]) (by rw [g _ (by decide) (by decide), h19])
    (by rw [r2.val, r1.other _ (by decide)]) (by rw [r2.other _ (by decide), r1.val]) hO hwr cur src_ok
  obtain ⟨u4, s4, c4, j4⟩ := step_b (d := 4560) (ret := ret) c3 pc3 (by decide) i3908 (by decide)
  refine ⟨u4, ?_, c4, j4.pc, ?_, fun j a1 a2 a9 a10 a11 a12 => by rw [j4.regs, g3 j a1 a2 a9 a10 a11 a12, g j a1 a2]⟩
  · have h := s1.trans (s2.trans (s3.trans s4))
    simpa only [List.cons_append, List.nil_append, List.append_assoc] using h
  · obtain ⟨p1, p2, p3⟩ := post
    exact ⟨by rw [j4.mem]; exact p1, fun hw j hj => by rw [j4.mem]; exact p2 hw j hj,
      fun p a b => by rw [j4.mem]; exact p3 p a b⟩

theorem packed_out {t : State} (c : Ctx base sha s F W t) (pc : t.pc = base + BitVec.ofNat 64 4340)
    (f1 : F 1 = false) (f2 : F 2 = false) (f9 : F 9 = false) (f10 : F 10 = false) (f11 : F 11 = false)
    (f12 : F 12 = false) {K X O wr : BitVec 64}
    (h21 : t.readReg64 (.gpr 21#5) = K) (h19 : t.readReg64 (.gpr 19#5) = X)
    (hO : t.mem.read64 (K + 0#64) = O) (hwr : t.mem.read64 (X + 16#64) = wr) (cur : CurOk t.mem W K X)
    (src_ok : SrcOk s W K O wr (t.readReg64 (.gpr 27#5))
      (t.readReg64 (.gpr 26#5) * t.readReg64 (.gpr 10#5)).toNat) :
    ∃ u, Seg base sha ret t u ([pev base 4340 s.sp, pev base 4344 s.sp] ++
        copyTr base 4348 s.sp K X (t.readReg64 (.gpr 27#5)) O
          (t.readReg64 (.gpr 26#5) * t.readReg64 (.gpr 10#5)).toNat wr ++ [pev base 4388 s.sp]) ∧
      Ctx base sha s F W u ∧ u.pc = base + BitVec.ofNat 64 4560 ∧
      CopyPost t u K O wr (t.readReg64 (.gpr 27#5)) (t.readReg64 (.gpr 26#5) * t.readReg64 (.gpr 10#5)) ∧
      (∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → j ≠ 9#5 → j ≠ 10#5 → j ≠ 11#5 → j ≠ 12#5 →
        u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  obtain ⟨u1, s1, c1, r1⟩ := step_madd (ret := ret) c pc (by decide) i4340 f2 (by decide)
  obtain ⟨u2, s2, c2, r2⟩ := step_mov (ret := ret) c1 r1.pc (by decide) i4344 f1 (by decide)
  have g : ∀ j : BitVec 5, j ≠ 1#5 → j ≠ 2#5 → u2.readReg64 (.gpr j) = t.readReg64 (.gpr j) := fun j a b => by
    rw [r2.other _ a, r1.other _ b]
  have n2 : u2.readReg64 (.gpr 2#5) = t.readReg64 (.gpr 26#5) * t.readReg64 (.gpr 10#5) := by
    rw [r2.other _ (by decide), r1.val]
    show 0#64 + _ = _
    rw [BitVec.zero_add]
  obtain ⟨u3, s3, c3, pc3, post, g3⟩ := copy_at (ret := ret) (t0 := t) copyCode692 f1 f2 f9 f10 f11 f12 c2 r2.pc
    (by rw [r2.mem, r1.mem]) (by rw [g _ (by decide) (by decide), h21]) (by rw [g _ (by decide) (by decide), h19])
    n2 (by rw [r2.val, r1.other _ (by decide)]) hO hwr cur src_ok
  obtain ⟨u4, s4, c4, j4⟩ := step_b (d := 4560) (ret := ret) c3 pc3 (by decide) i4388 (by decide)
  refine ⟨u4, ?_, c4, j4.pc, ?_, fun j a1 a2 a9 a10 a11 a12 => by rw [j4.regs, g3 j a1 a2 a9 a10 a11 a12, g j a1 a2]⟩
  · have h := s1.trans (s2.trans (s3.trans s4))
    simpa only [List.cons_append, List.nil_append, List.append_assoc] using h
  · obtain ⟨p1, p2, p3⟩ := post
    exact ⟨by rw [j4.mem]; exact p1, fun hw j hj => by rw [j4.mem]; exact p2 hw j hj,
      fun p a b => by rw [j4.mem]; exact p3 p a b⟩

end Ssz.ARM64.ssz_encode_value
