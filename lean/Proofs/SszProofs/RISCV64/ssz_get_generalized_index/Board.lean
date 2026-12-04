import SszProofs.RISCV64.Machine
import SszReference.Layout.Memory

/-! A concrete entry environment for the RISC-V contract machine, shared by the
non-vacuity examples of every function.

The Sail machine runs on the scalar board (`scalarBoardState`) with the integer
registers and the program counter set. The linked image sits at `base`
(0x80000000), readable and executable; the data window `[dataLo, dataHi)` is
readable and writable and holds the caller's buffers and the stack, whose top is
`dataHi`. No other byte is mapped. Sail's RAM holds every mapped byte. -/

namespace Ssz.RISCV64.Example

open Crypto.RISCV64
open Crypto.RISCV64.SailPort
open Ssz.RISCV64 (Routine routineBase shaBase)
open Ssz.RISCV64.SailRun (Placed imageSpan)

def base : Addr := 0x80000000
def dataLo : Nat := 0x80100000
def dataHi : Nat := 0x80200000

/-- The byte of the linked image at an image offset. -/
def imageByte (off : Nat) : BitVec 8 :=
  if off < Image.shaOffset then
    ((Image.routines.find? fun r => decide (r.offset ≤ off ∧ off < r.offset + r.image.size)).map
      fun r => r.read (off - r.offset)).getD 0
  else Crypto.RISCV64.image[off - Image.shaOffset]!.toBitVec

/-- The integer register values: `regs i` for register `i`. -/
def sailRegs (pc : Addr) (g : Nat → Addr) :=
  scalarBoardState.regs
    |>.insert .PC pc
    |>.insert .x1 (g 1) |>.insert .x2 (g 2) |>.insert .x3 (g 3) |>.insert .x4 (g 4)
    |>.insert .x5 (g 5) |>.insert .x6 (g 6) |>.insert .x7 (g 7) |>.insert .x8 (g 8)
    |>.insert .x9 (g 9) |>.insert .x10 (g 10) |>.insert .x11 (g 11) |>.insert .x12 (g 12)
    |>.insert .x13 (g 13) |>.insert .x14 (g 14) |>.insert .x15 (g 15) |>.insert .x16 (g 16)
    |>.insert .x17 (g 17) |>.insert .x18 (g 18) |>.insert .x19 (g 19) |>.insert .x20 (g 20)
    |>.insert .x21 (g 21) |>.insert .x22 (g 22) |>.insert .x23 (g 23) |>.insert .x24 (g 24)
    |>.insert .x25 (g 25) |>.insert .x26 (g 26) |>.insert .x27 (g 27) |>.insert .x28 (g 28)
    |>.insert .x29 (g 29) |>.insert .x30 (g 30) |>.insert .x31 (g 31)

def regMachine (pc : Addr) (g : Nat → Addr) : RegisterMachine :=
  { scalarBoardState with regs := sailRegs pc g }

def regFile (g : Nat → Addr) : Vector Addr 32 := Vector.ofFn fun i => if i.val = 0 then 0 else g i.val

theorem board_regs (pc : Addr) (g : Nat → Addr) : ScalarBoard (regMachine pc g) := by
  constructor <;> simp [regMachine, sailRegs, scalarBoardState, scalarRAMState, Std.ExtDHashMap.get?_insert]
  rfl

theorem regs_agree (pc : Addr) (g : Nat → Addr) (mem : Memory) :
    RegistersAgree (regMachine pc g) ⟨pc, regFile g, mem⟩ := by
  constructor
  · simp [regMachine, sailRegs, Std.ExtDHashMap.get?_insert]
  · intro r
    obtain ⟨n, hn⟩ : ∃ n, r.toNat = n := ⟨_, rfl⟩
    have h : n < 32 := by rw [← hn]; exact r.isLt
    have : r = BitVec.ofNat 5 n := by rw [← hn]; simp
    subst this
    interval_cases n
    · simp [readGpr, CPU.reg]
    all_goals
      unfold readGpr
      rw [if_neg (by decide)]
      simp (config := {decide := true}) only [regMachine, sailRegs, Std.ExtDHashMap.get?_insert,
        dite_false, dite_true, Option.map_some, cast_cast, cast_eq]
      simp [CPU.reg, regFile]

/-! ## Memory -/

theorem image_size : Crypto.RISCV64.image.size = 0x540 := by decide +kernel

theorem span_eq : imageSpan = 0x2d60 := by
  unfold imageSpan Image.shaOffset; rw [image_size]

/-- The permission of a byte: the image is `r-x`, the data window `rw-`. -/
def permOf (p : Addr) : Option Arm64.Perm :=
  if (p - base).toNat < imageSpan then some Arm64.Perm.rx
  else if dataLo ≤ p.toNat ∧ p.toNat < dataHi then some Arm64.Perm.rw else none

/-- The byte at an address: the image, then the caller's data. -/
def byteOf (data : Nat → BitVec 8) (p : Addr) : BitVec 8 :=
  if (p - base).toNat < imageSpan then imageByte (p - base).toNat else data p.toNat

def cpuMem (data : Nat → BitVec 8) : Memory := Arm64.Memory.ofFn (byteOf data) permOf

/-- The mapped addresses, as numbers. -/
def keys : List Nat := (List.range imageSpan).map (0x80000000 + ·) ++ List.range' dataLo (dataHi - dataLo)

def ram (data : Nat → BitVec 8) : Std.ExtHashMap Nat (BitVec 8) :=
  Std.ExtHashMap.ofList (keys.map fun a => (a, byteOf data (BitVec.ofNat 64 a)))

theorem base_toNat : base.toNat = 0x80000000 := rfl

theorem sub_base (p : Addr) (h : 0x80000000 ≤ p.toNat) : (p - base).toNat = p.toNat - 0x80000000 := by
  unfold base; bv_omega

theorem sub_base_low (p : Addr) (h : p.toNat < 0x80000000) : 0x2d60 ≤ (p - base).toNat := by
  unfold base; bv_omega

/-- A byte with an image offset below the span lies in `[base, base + span)`. -/
theorem in_image {p : Addr} (h : (p - base).toNat < imageSpan) :
    0x80000000 ≤ p.toNat ∧ p.toNat < 0x80000000 + 0x2d60 := by
  rw [span_eq] at h
  by_cases lo : 0x80000000 ≤ p.toNat
  · rw [sub_base p lo] at h; omega
  · have := sub_base_low p (by omega); omega

theorem perm_mem (data : Nat → BitVec 8) (p : Addr) : (cpuMem data).perm p = (permOf p).map Arm64.Perm.rwx := by
  simp only [cpuMem, Arm64.Memory.ofFn, Arm64.Memory.perm]
  cases permOf p <;> rfl

theorem read8_mem (data : Nat → BitVec 8) (p : Addr) : (cpuMem data).read8 p = byteOf data p := rfl

theorem lazy_mem (data : Nat → BitVec 8) (p : Addr) : (cpuMem data).isLazyFree p = false := by
  simp only [cpuMem, Arm64.Memory.ofFn, Arm64.Memory.isLazyFree, permOf]
  split_ifs <;> rfl

theorem keys_nodup : keys.Nodup := by
  unfold keys
  rw [List.nodup_append]
  refine ⟨List.Pairwise.map (0x80000000 + ·) (fun a b h => by simp only; omega) List.nodup_range, List.nodup_range', ?_⟩
  intro a ha b hb
  simp only [List.mem_map, List.mem_range] at ha
  simp only [List.mem_range'_1] at hb
  obtain ⟨i, hi, rfl⟩ := ha
  rw [span_eq] at hi
  unfold dataLo at hb
  omega

theorem ram_agrees (data : Nat → BitVec 8) : RAMAgrees (cpuMem data) { scalarBoardState with mem := ram data } := by
  intro a mapped
  rw [perm_mem] at mapped
  have hk : a.toNat ∈ keys := by
    unfold keys
    simp only [List.mem_append, List.mem_map, List.mem_range, List.mem_range'_1]
    unfold permOf at mapped
    split_ifs at mapped with h1 h2
    · left; have := in_image h1; refine ⟨a.toNat - 0x80000000, ?_, by omega⟩; rw [span_eq]; omega
    · right; unfold dataLo dataHi at h2 ⊢; omega
    · simp at mapped
  show (ram data).get? a.toNat = some ((cpuMem data).read8 a)
  rw [Std.ExtHashMap.get?_eq_getElem?, read8_mem]
  apply Std.ExtHashMap.getElem?_ofList_of_mem (k := a.toNat) (by simp)
  · rw [List.pairwise_map]
    refine List.Pairwise.imp ?_ keys_nodup
    intro x y hxy
    simpa using hxy
  · simp only [List.mem_map]
    exact ⟨a.toNat, hk, by simp⟩

/-! ## Placement -/

set_option maxRecDepth 100000 in
theorem routines_sorted : Image.routines.Pairwise fun a b => a.offset + a.image.size ≤ b.offset := by
  decide +kernel

theorem find_routine : ∀ (l : List Routine), l.Pairwise (fun a b => a.offset + a.image.size ≤ b.offset) →
    ∀ r ∈ l, ∀ q, r.offset ≤ q → q < r.offset + r.image.size →
    l.find? (fun r => decide (r.offset ≤ q ∧ q < r.offset + r.image.size)) = some r
  | [], _, r, hr, _, _, _ => absurd hr (List.not_mem_nil)
  | a :: l, hp, r, hr, q, h1, h2 => by
    rw [List.pairwise_cons] at hp
    rcases List.mem_cons.mp hr with rfl | hr
    · simp [h1, h2]
    · have := hp.1 r hr
      rw [List.find?_cons, show decide (a.offset ≤ q ∧ q < a.offset + a.image.size) = false by
        simp only [decide_eq_false_iff_not, not_and, Nat.not_lt]; intro; omega]
      exact find_routine l hp.2 r hr q h1 h2

theorem addr_off (i : Nat) (h : i < 0x2d60) : (base + BitVec.ofNat 64 i - base).toNat = i := by
  unfold base; bv_omega

theorem loaded (data : Nat → BitVec 8) : Ssz.RISCV64.Loaded base (cpuMem data) := by
  have inside := Ssz.RISCV64.SailRun.routines_inside
  refine ⟨?_, ?_⟩
  · intro r hr i hi
    have h := inside r hr
    rw [Ssz.RISCV64.SailRun.routine_address, read8_mem, byteOf, addr_off _ (by unfold Image.shaOffset at h; omega),
      if_pos (by rw [span_eq]; unfold Image.shaOffset at h; omega)]
    unfold imageByte
    rw [if_pos (by omega), find_routine _ routines_sorted r hr _ (by omega) (by omega)]
    simp
  · intro j hj
    rw [image_size] at hj
    rw [Ssz.RISCV64.SailRun.sha_address, read8_mem, byteOf, addr_off _ (by unfold Image.shaOffset; omega),
      if_pos (by rw [span_eq]; unfold Image.shaOffset; omega)]
    unfold imageByte
    rw [if_neg (by omega)]
    simp

theorem perm_image {i : Nat} (h : i < 0x2d60) : permOf (base + BitVec.ofNat 64 i) = some Arm64.Perm.rx := by
  unfold permOf; rw [addr_off i h, if_pos (by rw [span_eq]; exact h)]

theorem placed (data : Nat → BitVec 8) : Placed base (cpuMem data) where
  loaded := loaded data
  window := ⟨by rw [base_toNat], by rw [base_toNat, span_eq]; omega⟩
  aligned := by rw [base_toNat]
  exec := by
    apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
    intro i hi
    rw [span_eq] at hi
    rw [perm_mem, perm_image hi]; rfl
  ram := by
    intro p hp
    rw [perm_mem] at hp
    unfold permOf at hp
    split_ifs at hp with h1 h2
    · have := in_image h1; omega
    · unfold dataLo dataHi at h2; omega
    · simp at hp

theorem noLazy (data : Nat → BitVec 8) : ∀ (a : Addr) (n : Nat), (cpuMem data).allNoLazyFree a n = true
  | _, 0 => rfl
  | a, n + 1 => by simp [Arm64.Memory.allNoLazyFree, lazy_mem, noLazy data _ n]

theorem imageRead (data : Nat → BitVec 8) : (cpuMem data).canRead base imageSpan = true := by
  simp only [Arm64.Memory.canRead, Bool.and_eq_true]
  refine ⟨(Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr fun i hi => ?_, ?_⟩
  · rw [span_eq] at hi; rw [perm_mem, perm_image hi]; rfl
  · exact noLazy data base imageSpan

/-- A byte of the data window. -/
def InData (p : Addr) : Prop := dataLo ≤ p.toNat ∧ p.toNat < dataHi

theorem perm_data {p : Addr} (h : InData p) : permOf p = some Arm64.Perm.rw := by
  unfold permOf InData dataLo dataHi at *
  rw [if_neg (by have := sub_base p (by omega); rw [this, span_eq]; omega), if_pos h]

theorem data_rw (data : Nat → BitVec 8) {p : Addr} (h : InData p) :
    (cpuMem data).canRead p 1 = true ∧ (cpuMem data).canWrite p 1 = true := by
  simp [Arm64.Memory.canRead, Arm64.Memory.canWrite, Arm64.Memory.allPerm, Arm64.Memory.allNoLazyFree,
    perm_mem, perm_data h, lazy_mem]
  exact ⟨rfl, rfl, rfl⟩

theorem not_image_data {p : Addr} (h : InData p) : ¬(p - base).toNat < imageSpan := by
  unfold InData dataLo dataHi at h
  rw [sub_base p (by omega), span_eq]; omega

theorem read8_data (data : Nat → BitVec 8) {p : Addr} (h : InData p) : (cpuMem data).read8 p = data p.toNat := by
  rw [read8_mem, byteOf, if_neg (not_image_data h)]

/-! ## The entry environment -/

/-- The return address: outside the image, even, unmapped. -/
def raVal : Addr := 0x80300000

/-- The entry stack pointer: the top of the data window. -/
def spVal : Addr := BitVec.ofNat 64 dataHi

/-- Integer register values: ra, sp, the arguments from a0, and zero elsewhere. -/
def gOf (args : List Nat) (i : Nat) : Addr :=
  if i = 1 then raVal else if i = 2 then spVal else if 10 ≤ i then BitVec.ofNat 64 (args.getD (i - 10) 0) else 0

/-- The entry environment of a call of `r` with the integer arguments `args` and the data bytes `data`. -/
def env (r : Routine) (args : List Nat) (data : Nat → BitVec 8) : Machine.Env :=
  ⟨{ regMachine (routineBase base r) (gOf args) with mem := ram data },
    ⟨routineBase base r, regFile (gOf args), cpuMem data⟩, base⟩

theorem env_reg (r : Routine) (args : List Nat) (data : Nat → BitVec 8) {x : Reg} (hx : x ≠ 0) :
    (env r args data).cpu.reg x = gOf args x.toNat := by
  simp only [env, CPU.reg, if_neg hx, regFile, Vector.getElem_ofFn]
  rw [if_neg]
  intro h; exact hx (BitVec.eq_of_toNat_eq h)

theorem env_sp (r : Routine) (args : List Nat) (data : Nat → BitVec 8) :
    (env r args data).cpu.reg 2 = spVal := by
  rw [env_reg _ _ _ (by decide)]; rfl

theorem env_ra (r : Routine) (args : List Nat) (data : Nat → BitVec 8) :
    (env r args data).cpu.reg 1 = raVal := by
  rw [env_reg _ _ _ (by decide)]; rfl

theorem stack_data {bound : Nat} (hb : bound ≤ 0x1000) (r : Routine) (args : List Nat) (data : Nat → BitVec 8)
    {p : Addr} (h : Machine.stack bound (env r args data) p) :
    dataHi - 0x1000 ≤ p.toNat ∧ p.toNat < dataHi := by
  unfold Machine.stack at h
  rw [env_sp] at h
  unfold spVal dataHi at *
  bv_omega

theorem view (r : Routine) (args : List Nat) (data : Nat → BitVec 8) :
    StateAgrees (env r args data).sail (env r args data).cpu :=
  ⟨RegistersAgree.of_regs_eq (before := regMachine (routineBase base r) (gOf args)) (regs_agree _ _ _) rfl,
    RAMAgrees.of_mem_eq (ram_agrees data) rfl⟩

/-- The environment meets the RISC-V entry assumptions for every contract whose
readable and writable bytes lie in the data window below the top 4096 bytes. -/
theorem admissible (r : Routine) (args : List Nat) (data : Nat → BitVec 8) {bound : Nat}
    {readable writable : Machine.Address → Prop}
    (hb : bound ≤ 0x1000) (hlen : args.length ≤ 8) (hfit : ∀ x ∈ args, x < 2 ^ 64)
    (hdata : ∀ p, readable p ∨ writable p → dataLo ≤ p.toNat ∧ p.toNat + 0x1000 < dataHi) :
    Machine.Admissible r args bound readable writable (env r args data)
      (fun p => (env r args data).cpu.mem.read8 p) where
  board := ScalarBoard.replaceRAM (board_regs _ _) _
  view := view r args data
  placed := placed data
  imageRead := imageRead data
  memory _ := rfl
  pc := rfl
  argRegs i hi := by
    rw [env_reg _ _ _ (by rw [ne_eq, ← BitVec.toNat_inj]; simp; omega)]
    have : (BitVec.ofNat 5 (10 + i)).toNat = 10 + i := by simp; omega
    rw [this]; unfold gOf
    rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]
  argFit := hfit
  spAligned := by rw [env_sp]; rfl
  stackRAM := by rw [env_sp]; unfold spVal dataHi; simp; omega
  raEven := by rw [env_ra]; rfl
  raOutside := by
    rw [env_ra]
    show ¬(raVal - base).toNat < imageSpan
    rw [span_eq]; decide
  stackApart p hp := by
    have h := stack_data hb r args data hp
    have hd : InData p := ⟨by unfold dataLo dataHi at *; omega, h.2⟩
    refine ⟨not_image_data hd, fun hr => ?_, fun hw => ?_⟩
    · have := hdata p (.inl hr); omega
    · have := hdata p (.inr hw); omega
  dataApart p hp := not_image_data ⟨(hdata p (.inr hp)).1, by have := hdata p (.inr hp); omega⟩
  stackPerm p hp := by
    have h := stack_data hb r args data hp
    exact data_rw data ⟨by unfold dataLo dataHi at *; omega, h.2⟩
  readPerm p hp := (data_rw data ⟨(hdata p (.inl hp)).1, by have := hdata p (.inl hp); omega⟩).1
  writePerm p hp := data_rw data ⟨(hdata p (.inr hp)).1, by have := hdata p (.inr hp); omega⟩

/-- The contract memory of the environment reads the data bytes in the data window. -/
theorem mem_data (r : Routine) (args : List Nat) (data : Nat → BitVec 8) {p : Addr} (h : InData p) :
    (env r args data).cpu.mem.read8 p = data p.toNat := read8_data data h

/-! ## Data made of u64 words -/

/-- Data bytes that hold the little-endian u64 `w.2` at each address `w.1` of the list, and 0 elsewhere. -/
def wordData (ws : List (Nat × Nat)) (q : Nat) : BitVec 8 :=
  match ws.find? (fun w => decide (w.1 ≤ q ∧ q < w.1 + 8)) with
  | some w => BitVec.ofNat 8 (w.2 / 256 ^ (q - w.1))
  | none => 0

theorem u64_of_bytes (m : Crypto.Baseline.Memory) (a v : Nat) (hv : v < 2 ^ 64)
    (h : ∀ i, i < 8 → m (Ssz.Layout.addr (a + i)) = BitVec.ofNat 8 (v / 256 ^ i)) :
    Ssz.Layout.u64At m a = v := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega); have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [Ssz.Layout.u64At, Ssz.Layout.readLE, Ssz.Layout.byteAt, Nat.add_assoc] at *
  simp only [Nat.add_zero] at h0
  simp only [h0, h1, h2, h3, h4, h5, h6, h7, UInt8.toNat, BitVec.toNat_ofNat]
  simp only [Nat.reducePow, Nat.div_one, Nat.mul_zero, Nat.add_zero]
  omega

/-- A u64 of the environment's contract memory inside the data window. -/
theorem env_u64 (r : Routine) (args : List Nat) (data : Nat → BitVec 8) (a v : Nat) (hv : v < 2 ^ 64)
    (hin : dataLo ≤ a ∧ a + 8 ≤ dataHi)
    (h : ∀ i, i < 8 → data (a + i) = BitVec.ofNat 8 (v / 256 ^ i)) :
    Ssz.Layout.u64At (fun p => (env r args data).cpu.mem.read8 p) a = v := by
  apply u64_of_bytes _ _ _ hv
  intro i hi
  have hn : (Ssz.Layout.addr (a + i)).toNat = a + i := by
    simp only [Ssz.Layout.addr, BitVec.toNat_ofNat]; unfold dataHi at hin; omega
  show (env r args data).cpu.mem.read8 _ = _
  rw [mem_data _ _ _ ⟨by rw [hn]; omega, by rw [hn]; omega⟩, hn]
  exact h i hi

end Ssz.RISCV64.Example
