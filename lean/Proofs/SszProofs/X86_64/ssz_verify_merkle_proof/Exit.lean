import SszProofs.X86_64.ssz_verify_merkle_proof.Leave

/-! The exits of `ssz_verify_merkle_proof` to LEAVE at offset 386: after the loop,
the compare of the node with `root` and the store of `valid`; and the three
refusals, each a status move. -/
namespace Ssz.X86_64.ssz_verify_merkle_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.VerifyMerkleProof Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

theorem xor_eq_zero (x y : BitVec 64) : x ^^^ y = 0 ↔ x = y := by
  constructor
  · intro hx
    have : x ^^^ y ^^^ y = 0 ^^^ y := by rw [hx]
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero] at this; simpa using this
  · intro hx; subst hx; exact BitVec.xor_self

theorem or_eq_zero (x y : BitVec 64) : x ||| y = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro hx
    constructor <;> (ext i hi; have := congrArg (fun v : BitVec 64 => v[i]) hx; simp at this; simp [this])
  · rintro ⟨rfl, rfl⟩; rfl

/-- A 64-bit word is its eight bytes. -/
theorem word_ext (x y : BitVec 64) (hb : ∀ k < 8, (x >>> (8 * k)).setWidth 8 = (y >>> (8 * k)).setWidth 8) : x = y := by
  ext i hi
  have := congrArg (fun v : BitVec 8 => v.getLsbD (i % 8)) (hb (i / 8) (by omega))
  simp only [BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight] at this
  have e : 8 * (i / 8) + i % 8 = i := by omega
  simp only [e, show i % 8 < 8 by omega, decide_true, Bool.true_and] at this
  simpa [BitVec.getElem_eq_testBit_toNat, BitVec.getLsbD] using this

theorem load_eq_iff (M : Mem) (A B : Nat) :
    M.readSize .q (BitVec.ofNat 64 A) = M.readSize .q (BitVec.ofNat 64 B) ↔
      ∀ k < 8, M.read (BitVec.ofNat 64 (A + k)) = M.read (BitVec.ofNat 64 (B + k)) := by
  constructor
  · intro hx k hk
    rw [BitVec.ofNat_add, BitVec.ofNat_add, ← readN_byte M _ 8 k hk (Nat.le_refl _), ← readN_byte M _ 8 k hk (Nat.le_refl _)]
    simp only [Mem.readSize, Size.bytes] at hx
    rw [hx]
  · intro hx
    apply word_ext
    intro k hk
    simp only [Mem.readSize, Size.bytes]
    rw [readN_byte M _ 8 k hk (Nat.le_refl _), readN_byte M _ 8 k hk (Nat.le_refl _), ← BitVec.ofNat_add,
      ← BitVec.ofNat_add, hx k hk]

theorem rootAt_eq_iff (M M' : Bytes) (x y : Nat) :
    rootAt M x = rootAt M' y ↔ ∀ i < 32, M (BitVec.ofNat 64 (x + i)) = M' (BitVec.ofNat 64 (y + i)) := by
  constructor
  · intro hx i hi
    have := congrArg (fun b : ByteArray => b.data[i]!) hx
    simp only [rootAt, bytesAt] at this
    rw [getElem!_pos _ i (by simp; omega), getElem!_pos _ i (by simp; omega)] at this
    simp only [List.getElem_toArray, List.getElem_map, List.getElem_range, byteAt, addr] at this
    exact congrArg UInt8.toBitVec this
  · exact rootAt_congr M M' x y

/-- The status of the success path, as `crypto` compares it. -/
def validOf (b : Bool) : Val := if b then 1#64 else 0#64

/-- The accesses of the compare block. -/
def exitAcc (sp : Val) (root valid : Nat) : List DataAccess :=
  [⟨false, sp + 0x58, 8⟩, ⟨false, BitVec.ofNat 64 root, 8⟩, ⟨false, sp + 0x60, 8⟩,
   ⟨false, BitVec.ofNat 64 root + 8, 8⟩, ⟨false, sp + 0x68, 8⟩, ⟨false, BitVec.ofNat 64 root + 0x10, 8⟩,
   ⟨false, sp + 0x70, 8⟩, ⟨false, BitVec.ofNat 64 root + 0x18, 8⟩, ⟨true, BitVec.ofNat 64 valid, 8⟩]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem sp_word (c : Nat) (hc : c ≤ 184) (lit : Val) (hl : lit = BitVec.ofNat 64 c) :
    SP (e := e) + lit = BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 184 + c) := by
  rw [hl]; exact h.sp_lit c hc

/-- The OR of the word differences is 0 exactly when the node equals `root`. -/
theorem cmp_zero (s : Cpu) (hk : Keep e s.mem) (rs : s.regs.get .rsp = SP (e := e))
    (r13 : s.regs.get .r13 = BitVec.ofNat 64 a.root) :
    cmpX s = 0 ↔ rootAt s.mem.read ((e.cpu.regs.get .rsp).toNat - 96) = rootAt m a.root := by
  have room := h.room
  have rf := h.rootFits
  unfold cmpX
  rw [rs, r13, h.sp_word 88 (by omega) (0x58 : Val) rfl, h.sp_word 96 (by omega) (0x60 : Val) rfl, h.sp_word 104 (by omega) (0x68 : Val) rfl,
    h.sp_word 112 (by omega) (0x70 : Val) rfl, show (8 : Val) = BitVec.ofNat 64 8 from rfl,
    show (0x10 : Val) = BitVec.ofNat 64 16 from rfl, show (0x18 : Val) = BitVec.ofNat 64 24 from rfl,
    ← BitVec.ofNat_add, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  simp only [or_eq_zero, xor_eq_zero, load_eq_iff]
  have rootByte (i : Nat) (hi : i < 32) : s.mem.read (BitVec.ofNat 64 (a.root + i)) = m (BitVec.ofNat 64 (a.root + i)) :=
    h.keep_data hk _ (h.readable_not_stack (h.readable_root i hi))
  rw [rootAt_eq_iff]
  constructor
  · rintro ⟨⟨⟨w0, w1⟩, w2⟩, w3⟩ i hi
    rw [← rootByte i hi]
    rcases (by omega : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32)) with c | c | c | c
    · have := w0 i c; rwa [show (e.cpu.regs.get .rsp).toNat - 184 + 88 + i = (e.cpu.regs.get .rsp).toNat - 96 + i by omega] at this
    · have := w1 (i - 8) (by omega)
      rwa [show (e.cpu.regs.get .rsp).toNat - 184 + 96 + (i - 8) = (e.cpu.regs.get .rsp).toNat - 96 + i by omega,
        show a.root + 8 + (i - 8) = a.root + i by omega] at this
    · have := w2 (i - 16) (by omega)
      rwa [show (e.cpu.regs.get .rsp).toNat - 184 + 104 + (i - 16) = (e.cpu.regs.get .rsp).toNat - 96 + i by omega,
        show a.root + 16 + (i - 16) = a.root + i by omega] at this
    · have := w3 (i - 24) (by omega)
      rwa [show (e.cpu.regs.get .rsp).toNat - 184 + 112 + (i - 24) = (e.cpu.regs.get .rsp).toNat - 96 + i by omega,
        show a.root + 24 + (i - 24) = a.root + i by omega] at this
  · intro hb
    have b (i : Nat) (hi : i < 32) := (hb i hi).trans (rootByte i hi).symm
    refine ⟨⟨⟨fun k hk => ?_, fun k hk => ?_⟩, fun k hk => ?_⟩, fun k hk => ?_⟩
    · have := b k (by omega); rwa [show (e.cpu.regs.get .rsp).toNat - 96 + k = (e.cpu.regs.get .rsp).toNat - 184 + 88 + k by omega] at this
    · have := b (8 + k) (by omega)
      rwa [show (e.cpu.regs.get .rsp).toNat - 96 + (8 + k) = (e.cpu.regs.get .rsp).toNat - 184 + 96 + k by omega,
        show a.root + (8 + k) = a.root + 8 + k by omega] at this
    · have := b (16 + k) (by omega)
      rwa [show (e.cpu.regs.get .rsp).toNat - 96 + (16 + k) = (e.cpu.regs.get .rsp).toNat - 184 + 104 + k by omega,
        show a.root + (16 + k) = a.root + 16 + k by omega] at this
    · have := b (24 + k) (by omega)
      rwa [show (e.cpu.regs.get .rsp).toNat - 96 + (24 + k) = (e.cpu.regs.get .rsp).toNat - 184 + 112 + k by omega,
        show a.root + (24 + k) = a.root + 24 + k by omega] at this

/-- The success exit: from the head at the last level to LEAVE. -/
theorem exit_ok {cur : ByteArray} {s : Cpu} (hd : Head e m a (dOf m a) cur s) :
    ∃ Z tr, Piece e s Z tr (exitAcc (SP (e := e)) a.root a.valid) 18 0 ∧ Safe e m a (exitAcc (SP (e := e)) a.root a.valid) ∧
      Z.ms = none ∧ Z.rip = pcAt e.link 386 ∧ Z.regs.get .rsp = SP (e := e) ∧ Z.regs.get .rax = 0 ∧
      Z.mem = s.mem.writeSize .q (BitVec.ofNat 64 a.valid) (validOf (decide (cur = rootAt m a.root))) := by
  have room := h.room
  have dsp := h.depth_sp
  have t : TextLoaded e.link s.mem := h.keep_text hd.keep
  have lt := u64At_lt m (a.branch + 16)
  have s1 : X86.step cmpL s =
      {s with rip := s.rip + BitVec.ofNat 64 3, flags := Flags.sub .q (s.regs.get .r15) (s.regs.get .rbp) s.flags} :=
    cmpRegReg_step s hd.live _ _ _
  have cf1 : (X86.step cmpL s).flags.cf = false := by
    rw [s1]; simp only [Flags.sub, Flags.subCF, Value.uval, Value.trunc, and_mask_q, hd.r15, hd.rbp]; simp
  have p1 : (X86.step cmpL s).rip = pcAt e.link 135 := by rw [s1]; simp only; rw [hd.rip, pc_next]
  have l1 : (X86.step cmpL s).ms = none := by rw [s1]; exact hd.live
  have j : pcAt e.link 135 + BitVec.ofNat 64 6 + 0xa8 = pcAt e.link 309 := pc_jump e.link 135 6 309 _ (by decide)
  have s2 : X86.step jae5 (X86.step cmpL s) = {X86.step cmpL s with rip := pcAt e.link 309} := by
    rw [show jae5 = ⟨.jcc .ae 0xa8, 6⟩ from rfl,
      jcc_eq _ l1 _ _ _ (by rw [p1, j]; exact pc_canonical e.link h.adm.valid 309 (by omega))]
    simp only [Cc.eval, cf1, Bool.not_false, if_true, p1, j]
  have pc1 := one_piece e 132 cmpL cmpL_listed s hd.rip hd.live t rfl rfl (by rw [hd.rsp]; exact dsp)
  have pc2 := one_piece e 135 jae5 jae5_listed _ p1 l1 (by rw [s1]; exact t) rfl rfl
    (by rw [s1]; simp only; rw [hd.rsp]; exact dsp)
  generalize hX : X86.step jae5 (X86.step cmpL s) = X at s2 pc2
  have lX : X.ms = none := by rw [s2]; exact l1
  have rX (g : GPR) : X.regs.get g = s.regs.get g := by rw [s2, s1]
  have mX : X.mem = s.mem := by rw [s2, s1]
  have pX : X.rip = pcAt e.link 309 := by rw [s2]
  have r14 : X.regs.get .r14 = BitVec.ofNat 64 a.valid := by rw [rX, hd.r14]
  have apart : TextApart e.link (X.regs.get .r14) := by
    rw [r14]
    apply textApart_nat _ _ h.validFits
    intro p lo hi
    exact h.data_not_code p ⟨lo, hi⟩
  obtain ⟨l3, p3, a3, g3, m3⟩ := cmpB_facts X lX
  obtain ⟨tr3, pc3⟩ := block_piece e 309 cmpB cmpB_listed X pX (cmpB_straight X lX _ (by rw [mX]; exact t) apart)
    (by decide) (exitAcc (SP (e := e)) a.root a.valid)
    (by rw [cmpB_access X lX, rX, rX, rX, hd.rsp, hd.r13, hd.r14]; rfl)
    (fun x hx => by rw [cmpB_rsp X lX x hx, rX, hd.rsp]; exact dsp)
  generalize hX3 : runBlock cmpB X = X3 at l3 p3 a3 g3 m3 pc3
  have p3' : X3.rip = pcAt e.link 365 := by rw [p3, pX, pc_next]
  have rs3 : X3.regs.get .rsp = SP (e := e) := by rw [g3 .rsp (by simp), rX, hd.rsp]
  have mem3 : X3.mem = s.mem.writeSize .q (BitVec.ofNat 64 a.valid) (validOf (decide (cur = rootAt m a.root))) := by
    have hv : (if cmpX X = 0 then 1#64 else 0#64) = validOf (decide (cur = rootAt m a.root)) := by
      unfold validOf
      have hc := h.cmp_zero X (by rw [mX]; exact hd.keep) (by rw [rX, hd.rsp]) (by rw [rX, hd.r13])
      rw [mX, hd.node] at hc
      by_cases c : cur = rootAt m a.root
      · simp [c, hc.mpr c]
      · have : ¬cmpX X = 0 := fun z => c (hc.mp z)
        rw [if_neg this]; simp [c]
    rw [m3, mX, r14, hv]
  have t3 : TextLoaded e.link X3.mem := by
    rw [mem3]; exact (textLoaded_store (by rw [← r14]; exact apart)).mpr t
  have pc4 := one_piece e 365 jmpOk jmpOk_listed X3 p3' l3 t3 rfl rfl (by rw [rs3]; exact dsp)
  rw [show accessOf jmpOk X3 = [] from accessOf_jmp _ _ _] at pc4
  have jk : pcAt e.link 365 + BitVec.ofNat 64 2 + 0x13 = pcAt e.link 386 := pc_jump e.link 365 2 386 _ (by decide)
  have s4 : X86.step jmpOk X3 = {X3 with rip := pcAt e.link 386} := by
    rw [show jmpOk = ⟨.jmp (.rel 0x13), 2⟩ from rfl,
      jmp_eq _ l3 _ _ (by rw [p3', jk]; exact pc_canonical e.link h.adm.valid 386 (by omega)), p3', jk]
  refine ⟨_, _, (((pc1.append pc2).append pc3).append pc4).congr ?_ (by simp [cmpB]), ?_,
    by rw [s4]; exact l3, by rw [s4], by rw [s4]; exact rs3, by rw [s4]; exact a3, by rw [s4]; exact mem3⟩
  · rw [show accessOf cmpL s = [] from accessOf_binRegReg _ _ _ _ _ _,
      show accessOf jae5 (X86.step cmpL s) = [] from accessOf_jcc _ _ _ _]; simp
  · -- safety
    have rf := h.rootFits
    have vf := h.validFits
    have stk (c : Nat) (hc : c ≤ 112) (j : Nat) (hj : j < 8) :
        stack e (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 184 + c) + BitVec.ofNat 64 j) := by
      rw [← BitVec.ofNat_add, h.stack_iff, toNat_ofNat_lt (by omega)]; omega
    have rt (c : Nat) (hc : c ≤ 24) (lit : Val) (hl : lit = BitVec.ofNat 64 c) (j : Nat) (hj : j < 8) :
        readable m a (BitVec.ofNat 64 a.root + lit + BitVec.ofNat 64 j) := by
      rw [hl, ← BitVec.ofNat_add, ← BitVec.ofNat_add, Nat.add_assoc]; exact h.readable_root _ (by omega)
    intro acc hacc j hj
    simp only [exitAcc, List.mem_cons, List.not_mem_nil, or_false] at hacc
    rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Bool.false_eq_true,
      if_false, if_true] at hj ⊢
    · left; rw [h.sp_word 88 (by omega) (0x58 : Val) rfl]; exact stk 88 (by omega) j hj
    · right; right; rw [← BitVec.ofNat_add]; exact h.readable_root _ (by omega)
    · left; rw [h.sp_word 96 (by omega) (0x60 : Val) rfl]; exact stk 96 (by omega) j hj
    · right; right; exact rt 8 (by omega) (8 : Val) rfl j hj
    · left; rw [h.sp_word 104 (by omega) (0x68 : Val) rfl]; exact stk 104 (by omega) j hj
    · right; right; exact rt 16 (by omega) (0x10 : Val) rfl j hj
    · left; rw [h.sp_word 112 (by omega) (0x70 : Val) rfl]; exact stk 112 (by omega) j hj
    · right; right; exact rt 24 (by omega) (0x18 : Val) rfl j hj
    · right; right
      rw [← BitVec.ofNat_add]
      exact within_of vf (by omega) (by omega)

/-- A refusal: the status move at offset `j` and, unless it falls through, its jump. -/
theorem err_move (X : Cpu) (lX : X.ms = none) (j : Nat) (code : Val) (hc : code.toNat < 2 ^ 32)
    (hj : listed vmp j [⟨.mov .d (.reg .rax) (.imm code), 5⟩] = true) (pX : X.rip = pcAt e.link j)
    (rX : X.regs.get .rsp = SP (e := e)) (tX : TextLoaded e.link X.mem) :
    Piece e X (X86.step ⟨.mov .d (.reg .rax) (.imm code), 5⟩ X) [(X.rip, ⟨.mov .d (.reg .rax) (.imm code), 5⟩)] [] 1 0 ∧
    (X86.step ⟨.mov .d (.reg .rax) (.imm code), 5⟩ X).ms = none ∧
    (X86.step ⟨.mov .d (.reg .rax) (.imm code), 5⟩ X).rip = pcAt e.link (j + 5) ∧
    (X86.step ⟨.mov .d (.reg .rax) (.imm code), 5⟩ X).regs.get .rax = code ∧
    (X86.step ⟨.mov .d (.reg .rax) (.imm code), 5⟩ X).regs.get .rsp = SP (e := e) ∧
    (X86.step ⟨.mov .d (.reg .rax) (.imm code), 5⟩ X).mem = X.mem := by
  obtain ⟨l, p, ax, g, mm⟩ := movImmD_facts X lX code hc 5
  have pc := one_piece e j _ hj X pX lX tX rfl rfl (by rw [rX]; exact h.depth_sp)
  rw [show accessOf (⟨.mov .d (.reg .rax) (.imm code), 5⟩ : Instr) X = [] from accessOf_movImmD _ _ _] at pc
  exact ⟨pc, l, by rw [p, pX, pc_next], ax, by rw [g .rsp (by decide), rX], mm⟩

theorem err_jump (Y : Cpu) (lY : Y.ms = none) (j t : Nat) (d : Val) (ht : t < 404)
    (hj : listed vmp j [⟨.jmp (.rel d), 2⟩] = true) (pY : Y.rip = pcAt e.link j)
    (hd : BitVec.ofNat 64 (vmp.offset + j) + BitVec.ofNat 64 2 + d = BitVec.ofNat 64 (vmp.offset + t))
    (rY : Y.regs.get .rsp = SP (e := e)) (tY : TextLoaded e.link Y.mem) :
    Piece e Y (X86.step ⟨.jmp (.rel d), 2⟩ Y) [(Y.rip, ⟨.jmp (.rel d), 2⟩)] [] 1 0 ∧
    X86.step ⟨.jmp (.rel d), 2⟩ Y = {Y with rip := pcAt e.link t} := by
  have pc := one_piece e j _ hj Y pY lY tY rfl rfl (by rw [rY]; exact h.depth_sp)
  rw [show accessOf (⟨.jmp (.rel d), 2⟩ : Instr) Y = [] from accessOf_jmp _ _ _] at pc
  have jt := pc_jump e.link j 2 t d hd
  exact ⟨pc, by rw [jmp_eq _ lY _ _ (by rw [pY, jt]; exact pc_canonical e.link h.adm.valid t ht), pY, jt]⟩

end Setup

end Ssz.X86_64.ssz_verify_merkle_proof
