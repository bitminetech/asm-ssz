import SszProofs.ARM64.ssz_verify_merkle_proof.Step

/-!
The memory steps of `ssz_verify_merkle_proof` after ENTER: STR, COPY32 and
the call of `crypto_sha256` at offset 3500, with `Ctx` kept.

`memBytes mem a n` reads `n` bytes of the imported memory from `a` as a
`ByteArray`, the form the reference uses.
-/

namespace Ssz.ARM64.ssz_verify_merkle_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported

set_option maxRecDepth 100000

variable {base sha ret : BitVec 64} {s : State} {W : BitVec 64 → Prop}

/-! ## Bytes of memory -/

/-- `n` bytes of the imported memory from `a`. -/
def memBytes (mem : Arm64.Memory) (a : BitVec 64) (n : Nat) : ByteArray :=
  ⟨((List.range n).map fun i => (⟨mem.read8 (a + BitVec.ofNat 64 i)⟩ : UInt8)).toArray⟩

theorem memBytes_size (mem : Arm64.Memory) (a : BitVec 64) (n : Nat) : (memBytes mem a n).size = n := by
  simp [memBytes, ByteArray.size]

theorem memBytes_get (mem : Arm64.Memory) (a : BitVec 64) (n i : Nat) (h : i < n) :
    (memBytes mem a n).get! i = ⟨mem.read8 (a + BitVec.ofNat 64 i)⟩ := by
  simp [memBytes, ByteArray.get!, h]

theorem memBytes_congr {m₁ m₂ : Arm64.Memory} {a b : BitVec 64} {n : Nat}
    (h : ∀ k, k < n → m₁.read8 (a + BitVec.ofNat 64 k) = m₂.read8 (b + BitVec.ofNat 64 k)) :
    memBytes m₁ a n = memBytes m₂ b n := by
  unfold memBytes
  congr 1
  congr 1
  apply List.map_congr_left
  intro k hk
  rw [h k (List.mem_range.mp hk)]

theorem memBytes_append (mem : Arm64.Memory) (a : BitVec 64) (n k : Nat) :
    memBytes mem a (n + k) = memBytes mem a n ++ memBytes mem (a + BitVec.ofNat 64 n) k := by
  apply ByteArray.ext
  simp only [memBytes, ByteArray.data_append, List.range_add, List.map_append, List.map_map,
    List.append_toArray]
  congr 2
  apply List.map_congr_left
  intro i _
  simp only [Function.comp, add_lit, Nat.add_comm]

/-! ## STR -/

theorem step_str {t : State} {o : Nat} {rt b : BitVec 5} {off : BitVec 64}
    (c : Ctx base sha s W t) (pc : t.pc = base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.str .X64 (.gpr rt) (.Offset (.gpr b) off)))
    (writable : t.mem.canWrite (t.readReg64 (.gpr b) + off) 8 = true)
    (region : ∀ p, Within (t.readReg64 (.gpr b) + off) 8 p →
      (InStack s.sp p ∨ W p) ∧ ¬Within (frameOf s.sp) 96 p) :
    ∃ u, Seg base sha ret t u [oneEv base o s.sp true (t.readReg64 (.gpr b) + off)] ∧ Ctx base sha s W u ∧
      u.pc = base + BitVec.ofNat 64 (o + 4) ∧
      u.mem = t.mem.write64 (t.readReg64 (.gpr b) + off) (t.readReg64 (.gpr rt)) ∧
      ∀ j, u.readReg64 (.gpr j) = t.readReg64 (.gpr j) := by
  have h := seg_one (ret := ret) c pc ho code rfl
  rw [exec_str_off _ _ _ _ _ rfl writable] at h
  have ev : mkEvent sha (.str .X64 (.gpr rt) (.Offset (.gpr b) off)) t =
      oneEv base o s.sp true (t.readReg64 (.gpr b) + off) := by
    simp only [mkEvent, accessesOf, lowOf, targetOf, dataAccesses, evalAddrMode, oneEv, pc, c.sp]
  rw [ev] at h
  refine ⟨_, h, ?_, by rw [advance_pc, setMem_pc, pc, pc_next], by rw [advance_mem, setMem_mem],
    fun j => by rw [advance_read, setMem_read]⟩
  apply c.mem (u := (t.setMem (t.mem.write64 _ (t.readReg64 (.gpr rt)))).advancePC) rfl rfl rfl
  · rw [advance_mem, setMem_mem]; exact linked_write64 c.linked _ _ writable
  · rw [advance_mem, setMem_mem]; exact keep_write64 _ _ _
  · intro p hp
    rw [advance_mem, setMem_mem]
    apply read8_write64_out
    intro hw
    exact (region p hw).2 hp
  · intro p h1 h2
    rw [advance_mem, setMem_mem]
    apply read8_write64_out
    intro hw
    rcases (region p hw).1 with h | h
    · exact h1 h
    · exact h2 h

/-! ## COPY32 -/

theorem keep_copyMem (m : Arm64.Memory) (src dst : BitVec 64) : Keep m (copyMem m src dst) := by
  simp only [copyMem]
  exact (((keep_write64 _ _ _).trans (keep_write64 _ _ _)).trans (keep_write64 _ _ _)).trans (keep_write64 _ _ _)

theorem memBytes_copy (m : Arm64.Memory) (src dst : BitVec 64) (apart : Apart dst 32 src 32) :
    memBytes (copyMem m src dst) dst 32 = memBytes m src 32 :=
  memBytes_congr fun k hk => copyMem_bytes m src dst apart k hk

theorem step_copy {t : State} {o : Nat} {rs rd : BitVec 5}
    (c : Ctx base sha s W t) (pc : t.pc = base + BitVec.ofNat 64 o) (code : CopyCode o rs rd)
    (readable : ∀ k, k < 32 → t.mem.canRead (t.readReg64 (.gpr rs) + BitVec.ofNat 64 k) 1 = true)
    (writable : ∀ k, k < 32 → t.mem.canWrite (t.readReg64 (.gpr rd) + BitVec.ofNat 64 k) 1 = true)
    (apart : Apart (t.readReg64 (.gpr rd)) 32 (t.readReg64 (.gpr rs)) 32)
    (region : ∀ p, Within (t.readReg64 (.gpr rd)) 32 p → InStack s.sp p ∧ ¬Within (frameOf s.sp) 96 p) :
    ∃ u, Seg base sha ret t u (copyTrace base o (frameOf s.sp) (t.readReg64 (.gpr rs)) (t.readReg64 (.gpr rd))) ∧
      Ctx base sha s W u ∧ u.pc = base + BitVec.ofNat 64 (o + 16) ∧
      u.mem = copyMem t.mem (t.readReg64 (.gpr rs)) (t.readReg64 (.gpr rd)) ∧
      ∀ j, j ≠ 16#5 → j ≠ 17#5 → u.readReg64 (.gpr j) = t.readReg64 (.gpr j) := by
  have seg := copy32_seg (ret := ret) code c.linked c.running pc readable writable apart
  obtain ⟨_, mem, sp, st, upc, regs⟩ := copy32_run code c.linked c.running pc readable writable apart
  rw [c.sp] at seg
  refine ⟨_, seg, ?_, ?_, mem, regs⟩
  · apply c.mem (by rw [st, c.running]) sp (regs 18#5 (by decide) (by decide))
    · rw [mem]; exact copyMem_linked _ _ _ c.linked writable
    · rw [mem]; exact keep_copyMem _ _ _
    · intro p hp
      rw [mem]
      apply copyMem_outside
      intro hw
      exact (region p hw).2 hp
    · intro p h1 _
      rw [mem]
      apply copyMem_outside
      intro hw
      exact h1 (region p hw).1
  · rw [upc, pc]
    simp only [pc_next]

end Ssz.ARM64.ssz_verify_merkle_proof
