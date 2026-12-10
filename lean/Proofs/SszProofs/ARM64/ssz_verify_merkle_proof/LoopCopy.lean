import SszProofs.ARM64.ssz_verify_merkle_proof.LoopHead

/-!
The bit test and the two copies of one level of `ssz_verify_merkle_proof`:
from offset 4668 to the address setup of the call at 3492. With bit `k` of
`g` set, the branch node goes left (`frameOf S + 120`) and the node right
(`frameOf S + 152`); with it clear, the other way round.
-/

namespace Ssz.ARM64.ssz_verify_merkle_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

variable {base sha : BitVec 64} {s : State} {W : BitVec 64 → Prop}

/-! ## Frame windows -/

theorem window_iff {S p : BitVec 64} (room : 640 ≤ S.toNat) (d n : Nat) (h : d + n ≤ 224) :
    Within (frameOf S + BitVec.ofNat 64 d) n p ↔ S.toNat - 224 + d ≤ p.toNat ∧ p.toNat < S.toNat - 224 + d + n := by
  have hS := S.isLt
  rw [within_iff_nat (by rw [frame_off_toNat room d (by omega)]; omega), frame_off_toNat room d (by omega)]

theorem window_region {S p : BitVec 64} (room : 640 ≤ S.toNat) (d n : Nat) (h1 : 96 ≤ d) (h2 : d + n ≤ 224)
    (hp : Within (frameOf S + BitVec.ofNat 64 d) n p) : InStack S p ∧ ¬Within (frameOf S) 96 p := by
  have hS := S.isLt
  rw [window_iff room d n h2] at hp
  rw [inStack_iff room, within_iff_nat (by rw [frame_toNat room]; omega), frame_toNat room]
  omega

theorem window_stack {S p : BitVec 64} (room : 640 ≤ S.toNat) (d n : Nat) (h2 : d + n ≤ 224)
    (hp : Within (frameOf S + BitVec.ofNat 64 d) n p) : InStack S p := by
  have hS := S.isLt
  rw [window_iff room d n h2] at hp
  rw [inStack_iff room]
  omega

theorem window_apart {S : BitVec 64} (room : 640 ≤ S.toNat) (d n e m : Nat) (h1 : d + n ≤ 224) (h2 : e + m ≤ 224)
    (h : d + n ≤ e ∨ e + m ≤ d) : Apart (frameOf S + BitVec.ofNat 64 d) n (frameOf S + BitVec.ofNat 64 e) m := by
  intro p ⟨a, b⟩
  rw [window_iff room d n h1] at a
  rw [window_iff room e m h2] at b
  omega

theorem window_at {S : BitVec 64} (room : 640 ≤ S.toNat) (d n i : Nat) (h : d + n ≤ 224) (hi : i < n) :
    Within (frameOf S + BitVec.ofNat 64 d) n (frameOf S + BitVec.ofNat 64 d + BitVec.ofNat 64 i) :=
  within_offset _ i n hi (by omega)

theorem stack_read {t : State} (F : Frame sha s) (c : Ctx base sha s W t) {p : BitVec 64} (h : InStack s.sp p) :
    t.mem.canRead p 1 = true := (c.keep p).1 (F.stackPerm p h).1

theorem stack_write {t : State} (F : Frame sha s) (c : Ctx base sha s W t) {p : BitVec 64} (h : InStack s.sp p) :
    t.mem.canWrite p 1 = true := by rw [(c.keep p).2]; exact (F.stackPerm p h).2

/-- A branch node and a stack window share no byte. -/
theorem node_apart {k : Nat} (E : MEntry base sha s) (hk : k < (cntOf s).toNat) (d : Nat) (h : d + 32 ≤ 224) :
    Apart (frameOf s.sp + BitVec.ofNat 64 d) 32 (nodeAddr s k) 32 := by
  intro p ⟨a, b⟩
  exact E.nodesOut k hk p b (window_stack E.frame.room d 32 h a)

theorem node_bytes {k : Nat} {t : State} (E : MEntry base sha s) (c : Ctx base sha s (fun _ => False) t)
    (hk : k < (cntOf s).toNat) : memBytes t.mem (nodeAddr s k) 32 = memBytes s.mem (nodeAddr s k) 32 := by
  apply memBytes_congr
  intro i hi
  exact c.same _ (E.nodesOut k hk _ (within_offset _ i 32 hi (by omega))) id

/-! ## The two copies -/

/-- The state at the call setup of level `k`. -/
structure AtSetup (base : BitVec 64) (s : State) (k : Nat) (t u : State) : Prop where
  pc : u.pc = base + BitVec.ofNat 64 4740
  saved : ∀ j : BitVec 5, 19 ≤ j.toNat → u.readReg64 (.gpr j) = t.readReg64 (.gpr j)
  header : ∀ p, Within (fpOf s + BitVec.ofNat 64 96) 24 p → u.mem.read8 p = t.mem.read8 p
  pair : memBytes u.mem (fpOf s + BitVec.ofNat 64 120) 64 =
    if (gOf s).toNat.testBit k then memBytes s.mem (nodeAddr s k) 32 ++ memBytes t.mem (fpOf s + BitVec.ofNat 64 184) 32
    else memBytes t.mem (fpOf s + BitVec.ofNat 64 184) 32 ++ memBytes s.mem (nodeAddr s k) 32

theorem halves (mem : Arm64.Memory) (fp : BitVec 64) :
    memBytes mem (fp + BitVec.ofNat 64 120) 64 =
      memBytes mem (fp + BitVec.ofNat 64 120) 32 ++ memBytes mem (fp + BitVec.ofNat 64 152) 32 := by
  have h := memBytes_append mem (fp + BitVec.ofNat 64 120) 32 32
  rw [add_lit] at h
  exact h

theorem copy_outside_bytes (m : Arm64.Memory) (src dst a : BitVec 64)
    (h : ∀ i, i < 32 → ¬Within dst 32 (a + BitVec.ofNat 64 i)) :
    memBytes (copyMem m src dst) a 32 = memBytes m a 32 :=
  memBytes_congr fun i hi => copyMem_outside m src dst _ (h i hi)

theorem iter_copies {k : Nat} {t u : State} (E : MEntry base sha s) (inv : LoopInv base sha s k t)
    (hk : k < (cntOf s).toNat) (hn : (cntOf s).toNat < 64) (cu : Ctx base sha s (fun _ => False) u)
    (at3420 : AtTest base s k t u) :
    ∃ w, Seg base sha (s.readReg64 (x 30)) u w
        (plainEv base 4668 s.sp ::
          ((if (gOf s).toNat.testBit k then
            copyTrace base 4672 (frameOf s.sp) (nodeAddr s k) (frameOf s.sp + BitVec.ofNat 64 120) ++
            copyTrace base 4688 (frameOf s.sp) (frameOf s.sp + BitVec.ofNat 64 184)
              (frameOf s.sp + BitVec.ofNat 64 152) ++ [plainEv base 4704 s.sp]
          else
            copyTrace base 4708 (frameOf s.sp) (frameOf s.sp + BitVec.ofNat 64 184)
              (frameOf s.sp + BitVec.ofNat 64 120) ++
            copyTrace base 4724 (frameOf s.sp) (nodeAddr s k) (frameOf s.sp + BitVec.ofNat 64 152)))) ∧
      Ctx base sha s (fun _ => False) w ∧ AtSetup base s k t w := by
  have room := E.frame.room
  obtain ⟨-, -, -, -, -, -, c6, c7, -, -, -, -, -⟩ := loop_code
  have bit : (u.readReg64 (x 12)).getLsbD 0 = (gOf s).toNat.testBit k := by
    rw [at3420.x12]; exact shift_bit _ k (by omega)
  have x19u : u.readReg64 (.gpr 19#5) = nodeAddr s k := by
    rw [at3420.saved _ (by decide)]; exact inv.x19
  have x9u : u.readReg64 (.gpr 9#5) = fpOf s + BitVec.ofNat 64 120 := at3420.x9
  have x10u : u.readReg64 (.gpr 10#5) = fpOf s + BitVec.ofNat 64 152 := at3420.x10
  have x11u : u.readReg64 (.gpr 11#5) = fpOf s + BitVec.ofNat 64 184 := at3420.x11
  have nodeR : ∀ v : State, Ctx base sha s (fun _ => False) v → ∀ i, i < 32 →
      v.mem.canRead (nodeAddr s k + BitVec.ofNat 64 i) 1 = true :=
    fun v cv i hi => (cv.keep _).1 (E.nodesRead k hk i hi)
  have winR : ∀ v : State, Ctx base sha s (fun _ => False) v → ∀ d i, d + 32 ≤ 224 → i < 32 →
      v.mem.canRead (fpOf s + BitVec.ofNat 64 d + BitVec.ofNat 64 i) 1 = true :=
    fun v cv d i h hi => stack_read E.frame cv (window_stack room d 32 h (window_at room d 32 i h hi))
  have winW : ∀ v : State, Ctx base sha s (fun _ => False) v → ∀ d i, d + 32 ≤ 224 → i < 32 →
      v.mem.canWrite (fpOf s + BitVec.ofNat 64 d + BitVec.ofNat 64 i) 1 = true :=
    fun v cv d i h hi => stack_write E.frame cv (window_stack room d 32 h (window_at room d 32 i h hi))
  have nb := node_bytes E cu hk
  have notIn : ∀ d e i, d + 32 ≤ 224 → e + 32 ≤ 224 → (d + 32 ≤ e ∨ e + 32 ≤ d) → i < 32 →
      ¬Within (fpOf s + BitVec.ofNat 64 d) 32 (fpOf s + BitVec.ofNat 64 e + BitVec.ofNat 64 i) := by
    intro d e i h1 h2 h hi w
    exact window_apart room d 32 e 32 h1 h2 h _ ⟨w, window_at room e 32 i h2 hi⟩
  have hdr : ∀ (m : Arm64.Memory) src d, d = 120 ∨ d = 152 → ∀ p, Within (fpOf s + BitVec.ofNat 64 96) 24 p →
      (copyMem m src (fpOf s + BitVec.ofNat 64 d)).read8 p = m.read8 p := by
    intro m src d hd p hp
    apply copyMem_outside
    intro w
    rw [window_iff room 96 24 (by omega)] at hp
    rcases hd with rfl | rfl
    · rw [window_iff room 120 32 (by omega)] at w; omega
    · rw [window_iff room 152 32 (by omega)] at w; omega
  cases hb : (gOf s).toNat.testBit k
  · -- bit clear: tbz jumps to 4708
    obtain ⟨u1, s1, k1, j1⟩ := step_tbz_taken (ret := s.readReg64 (x 30)) (d := 4708) cu at3420.pc
      (by decide) c6 (by decide) (by rw [bit, hb])
    have x11 : u1.readReg64 (.gpr 11#5) = fpOf s + BitVec.ofNat 64 184 := by rw [j1.regs]; exact x11u
    have x9 : u1.readReg64 (.gpr 9#5) = fpOf s + BitVec.ofNat 64 120 := by rw [j1.regs]; exact x9u
    obtain ⟨u2, s2, k2, pc2, mem2, regs2⟩ := step_copy k1 j1.pc copy_clear1
      (by intro i hi; rw [x11]; exact winR u1 k1 184 i (by omega) hi)
      (by intro i hi; rw [x9]; exact winW u1 k1 120 i (by omega) hi)
      (by rw [x11, x9]; exact window_apart room 120 32 184 32 (by omega) (by omega) (by omega))
      (by intro p hp; rw [x9] at hp; exact window_region room 120 32 (by omega) (by omega) hp)
    have x19 : u2.readReg64 (.gpr 19#5) = nodeAddr s k := by
      rw [regs2 _ (by decide) (by decide), j1.regs]; exact x19u
    have x10 : u2.readReg64 (.gpr 10#5) = fpOf s + BitVec.ofNat 64 152 := by
      rw [regs2 _ (by decide) (by decide), j1.regs]; exact x10u
    obtain ⟨u3, s3, k3, pc3, mem3, regs3⟩ := step_copy k2 pc2 copy_clear2
      (by intro i hi; rw [x19]; exact nodeR u2 k2 i hi)
      (by intro i hi; rw [x10]; exact winW u2 k2 152 i (by omega) hi)
      (by rw [x19, x10]; exact node_apart E hk 152 (by omega))
      (by intro p hp; rw [x10] at hp; exact window_region room 152 32 (by omega) (by omega) hp)
    refine ⟨u3, ?_, k3, pc3, ?_, ?_, ?_⟩
    · have h := (s1.trans s2).trans s3
      rw [x11, x9, x19, x10] at h
      simpa only [Bool.false_eq_true, if_false, List.append_assoc, List.singleton_append, List.cons_append,
        List.nil_append] using h
    · intro j hj
      rw [regs3 j (ne_low (by decide) hj) (ne_low (by decide) hj), regs2 j (ne_low (by decide) hj)
        (ne_low (by decide) hj), j1.regs, at3420.saved j hj]
    · intro p hp
      rw [mem3, x19, x10, hdr _ _ 152 (Or.inr rfl) p hp, mem2, x11, x9, hdr _ _ 120 (Or.inl rfl) p hp, j1.mem,
        at3420.mem]
    · have m3 : u3.mem = copyMem (copyMem t.mem (fpOf s + BitVec.ofNat 64 184) (fpOf s + BitVec.ofNat 64 120))
          (nodeAddr s k) (fpOf s + BitVec.ofNat 64 152) := by
        rw [mem3, x19, x10, mem2, x11, x9, j1.mem, at3420.mem]
      have e1 : memBytes u3.mem (fpOf s + BitVec.ofNat 64 120) 32 =
          memBytes t.mem (fpOf s + BitVec.ofNat 64 184) 32 := by
        rw [m3, copy_outside_bytes _ _ _ _ (fun i hi => notIn 152 120 i (by omega) (by omega) (by omega) hi),
          memBytes_copy _ _ _ (window_apart room 120 32 184 32 (by omega) (by omega) (by omega))]
      have e2 : memBytes u3.mem (fpOf s + BitVec.ofNat 64 152) 32 = memBytes s.mem (nodeAddr s k) 32 := by
        rw [m3, memBytes_copy _ _ _ (node_apart E hk 152 (by omega)), copy_outside_bytes _ _ _ _
          (fun i hi w => node_apart E hk 120 (by omega) _ ⟨w, within_offset _ i 32 hi (by omega)⟩),
          node_bytes E inv.ctx hk]
      rw [if_neg (by rw [hb]; decide), halves, e1, e2]
  · -- bit set: tbz falls through to 4672
    obtain ⟨u1, s1, k1, j1⟩ := step_tbz_next (ret := s.readReg64 (x 30)) cu at3420.pc
      (by decide) c6 (by rw [bit, hb])
    have x19 : u1.readReg64 (.gpr 19#5) = nodeAddr s k := by rw [j1.regs]; exact x19u
    have x9 : u1.readReg64 (.gpr 9#5) = fpOf s + BitVec.ofNat 64 120 := by rw [j1.regs]; exact x9u
    obtain ⟨u2, s2, k2, pc2, mem2, regs2⟩ := step_copy k1 j1.pc copy_set1
      (by intro i hi; rw [x19]; exact nodeR u1 k1 i hi)
      (by intro i hi; rw [x9]; exact winW u1 k1 120 i (by omega) hi)
      (by rw [x19, x9]; exact node_apart E hk 120 (by omega))
      (by intro p hp; rw [x9] at hp; exact window_region room 120 32 (by omega) (by omega) hp)
    have x11 : u2.readReg64 (.gpr 11#5) = fpOf s + BitVec.ofNat 64 184 := by
      rw [regs2 _ (by decide) (by decide), j1.regs]; exact x11u
    have x10 : u2.readReg64 (.gpr 10#5) = fpOf s + BitVec.ofNat 64 152 := by
      rw [regs2 _ (by decide) (by decide), j1.regs]; exact x10u
    obtain ⟨u3, s3, k3, pc3, mem3, regs3⟩ := step_copy k2 pc2 copy_set2
      (by intro i hi; rw [x11]; exact winR u2 k2 184 i (by omega) hi)
      (by intro i hi; rw [x10]; exact winW u2 k2 152 i (by omega) hi)
      (by rw [x11, x10]; exact window_apart room 152 32 184 32 (by omega) (by omega) (by omega))
      (by intro p hp; rw [x10] at hp; exact window_region room 152 32 (by omega) (by omega) hp)
    obtain ⟨u4, s4, k4, j4⟩ := step_b (d := 4740) k3 pc3 (by decide) c7 (by decide)
    refine ⟨u4, ?_, k4, j4.pc, ?_, ?_, ?_⟩
    · have h := ((s1.trans s2).trans s3).trans s4
      rw [x19, x9, x11, x10] at h
      simpa only [if_true, List.append_assoc, List.singleton_append, List.cons_append,
        List.nil_append] using h
    · intro j hj
      rw [j4.regs, regs3 j (ne_low (by decide) hj) (ne_low (by decide) hj), regs2 j (ne_low (by decide) hj)
        (ne_low (by decide) hj), j1.regs, at3420.saved j hj]
    · intro p hp
      rw [j4.mem, mem3, x11, x10, hdr _ _ 152 (Or.inr rfl) p hp, mem2, x19, x9, hdr _ _ 120 (Or.inl rfl) p hp,
        j1.mem, at3420.mem]
    · have m4 : u4.mem = copyMem (copyMem t.mem (nodeAddr s k) (fpOf s + BitVec.ofNat 64 120))
          (fpOf s + BitVec.ofNat 64 184) (fpOf s + BitVec.ofNat 64 152) := by
        rw [j4.mem, mem3, x11, x10, mem2, x19, x9, j1.mem, at3420.mem]
      have e1 : memBytes u4.mem (fpOf s + BitVec.ofNat 64 120) 32 = memBytes s.mem (nodeAddr s k) 32 := by
        rw [m4, copy_outside_bytes _ _ _ _ (fun i hi => notIn 152 120 i (by omega) (by omega) (by omega) hi),
          memBytes_copy _ _ _ (node_apart E hk 120 (by omega)), node_bytes E inv.ctx hk]
      have e2 : memBytes u4.mem (fpOf s + BitVec.ofNat 64 152) 32 =
          memBytes t.mem (fpOf s + BitVec.ofNat 64 184) 32 := by
        rw [m4, memBytes_copy _ _ _ (window_apart room 152 32 184 32 (by omega) (by omega) (by omega)),
          copy_outside_bytes _ _ _ _ (fun i hi => notIn 120 184 i (by omega) (by omega) (by omega) hi)]
      rw [if_pos hb, halves, e1, e2]

end Ssz.ARM64.ssz_verify_merkle_proof
