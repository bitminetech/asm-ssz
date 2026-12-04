import SszProofs.X86_64.ssz_verify_merkle_proof.Head

/-! One loop turn of `ssz_verify_merkle_proof`, first half: from the loop head at
level `k < count` through the loop test, the three pointers and the bit test, to
the two copies (branch node left when bit `k` is set) at offset 284. -/
namespace Ssz.X86_64.ssz_verify_merkle_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.VerifyMerkleProof Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- The branch node of level `k` at entry. -/
def nodeOf (m : Bytes) (a : Args) (k : Nat) : ByteArray := rootAt m (bOf m a + 32 * k)

/-- The SHA-256 input halves of level `k`. -/
def leftOf (bit : Bool) (cur sib : ByteArray) : ByteArray := if bit then sib else cur
def rightOf (bit : Bool) (cur sib : ByteArray) : ByteArray := if bit then cur else sib

/-- The accesses of the two copies. -/
def copiesAcc (sp node : Val) (bit : Bool) : List DataAccess :=
  if bit then copyAcc (sp + 0x18) node ++ copyAcc (sp + 0x38) (sp + 0x58)
  else copyAcc (sp + 0x18) (sp + 0x58) ++ copyAcc (sp + 0x38) node

/-- The state at offset 284, before the `crypto_sha256` arguments. -/
structure Mid (e : Env) (m : Bytes) (a : Args) (k : Nat) (cur : ByteArray) (s : Cpu) : Prop where
  live : s.ms = none
  rip : s.rip = pcAt e.link 284
  rsp : s.regs.get .rsp = BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 184)
  r15 : s.regs.get .r15 = BitVec.ofNat 64 k
  rbp : s.regs.get .rbp = BitVec.ofNat 64 (dOf m a)
  r12 : s.regs.get .r12 = BitVec.ofNat 64 (gOf m a)
  r13 : s.regs.get .r13 = BitVec.ofNat 64 a.root
  r14 : s.regs.get .r14 = BitVec.ofNat 64 a.valid
  rbx : s.regs.get .rbx = BitVec.ofNat 64 (bOf m a + 32 * k)
  keep : Setup.Keep e s.mem
  size : s.mem.readSize .q (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 184)) = 0x58
  offset : s.mem.readSize .q (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 184) + 8) = 0x18
  count : s.mem.readSize .q (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 184) + 0x10) = 0x40
  left : rootAt s.mem.read ((e.cpu.regs.get .rsp).toNat - 160) =
    leftOf ((gOf m a).testBit k) cur (nodeOf m a k)
  right : rootAt s.mem.read ((e.cpu.regs.get .rsp).toNat - 128) =
    rightOf ((gOf m a).testBit k) cur (nodeOf m a k)
  lt : k < dOf m a
  walk : verifyClimb (gOf m a) k cur ((nodesOf m a).drop k) = verifyClimb (gOf m a) 0 (leafOf m a) (nodesOf m a)
  depth : dOf m a = Nat.log2 (gOf m a)
  g0 : gOf m a ≠ 0

theorem Piece.congr {e : Env} {s t : Cpu} {tr : List (Val × Instr)} {A A' : List DataAccess} {n n' c c' : Nat}
    (p : Piece e s t tr A n c) (hA : A = A') (hn : n = n') (hc : c = c' := by rfl) : Piece e s t tr A' n' c' :=
  hA ▸ hn ▸ hc ▸ p

theorem lit_eq (c : Nat) : (no_index (OfNat.ofNat c : Val)) = BitVec.ofNat 64 c := rfl

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem sp_lit (c : Nat) (hc : c ≤ 184) :
    SP (e := e) + BitVec.ofNat 64 c = BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 184 + c) := by
  have room := h.room
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
    Nat.mod_eq_of_lt (by omega)]

omit h in
theorem not_scratch (g : GPR) (h8 : g ≠ .r8) (h9 : g ≠ .r9) (h10 : g ≠ .r10) (h11 : g ≠ .r11) : g ∉ scratch := by
  simp [scratch, h8, h9, h10, h11]

/-- The loop test and the bit test: from the head to offset 160. -/
theorem head_sel {k : Nat} {cur : ByteArray} {s : Cpu} (hd : Head e m a k cur s) (hk : k < dOf m a) :
    ∃ tr, Piece e s (runBlock sel (X86.step jae5 (X86.step cmpL s))) tr [] 6 0 ∧
      (runBlock sel (X86.step jae5 (X86.step cmpL s))).ms = none ∧
      (runBlock sel (X86.step jae5 (X86.step cmpL s))).rip = pcAt e.link 160 ∧
      (runBlock sel (X86.step jae5 (X86.step cmpL s))).regs.get .rax = SP (e := e) + 0x18 ∧
      (runBlock sel (X86.step jae5 (X86.step cmpL s))).regs.get .rdx = SP (e := e) + 0x38 ∧
      (runBlock sel (X86.step jae5 (X86.step cmpL s))).regs.get .rsi = SP (e := e) + 0x58 ∧
      (∀ g, g ∉ [GPR.rax, .rdx, .rsi] → (runBlock sel (X86.step jae5 (X86.step cmpL s))).regs.get g = s.regs.get g) ∧
      (runBlock sel (X86.step jae5 (X86.step cmpL s))).mem = s.mem ∧
      (runBlock sel (X86.step jae5 (X86.step cmpL s))).flags.cf = (gOf m a).testBit k := by
  have lt := u64At_lt m a.gindex
  have dl : dOf m a < 64 := by
    rw [hd.depth]; exact (Nat.log2_lt hd.g0).mpr lt
  have dlt : dOf m a < 2 ^ 64 := by omega
  have t : TextLoaded e.link s.mem := h.keep_text hd.keep
  -- cmp
  have s1 : X86.step cmpL s =
      {s with rip := s.rip + BitVec.ofNat 64 3, flags := Flags.sub .q (s.regs.get .r15) (s.regs.get .rbp) s.flags} :=
    cmpRegReg_step s hd.live _ _ _
  have cf1 : (X86.step cmpL s).flags.cf = true := by
    rw [s1]; simp only [Flags.sub, Flags.subCF, Value.uval, Value.trunc, and_mask_q, hd.r15, hd.rbp]
    rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt dlt]; simpa using hk
  have p1 : (X86.step cmpL s).rip = pcAt e.link 135 := by rw [s1]; simp only; rw [hd.rip, pc_next]
  have l1 : (X86.step cmpL s).ms = none := by rw [s1]; exact hd.live
  -- jae
  have j : pcAt e.link 135 + BitVec.ofNat 64 6 + 0xa8 = pcAt e.link 309 := pc_jump e.link 135 6 309 _ (by decide)
  have s2 : X86.step jae5 (X86.step cmpL s) = {X86.step cmpL s with rip := pcAt e.link 141} := by
    rw [show jae5 = ⟨.jcc .ae 0xa8, 6⟩ from rfl,
      jcc_eq _ l1 _ _ _ (by rw [p1, j]; exact pc_canonical e.link h.adm.valid 309 (by omega))]
    simp only [Cc.eval, cf1, Bool.not_true, Bool.false_eq_true, if_false, p1, pc_next]
  generalize hS2 : X86.step jae5 (X86.step cmpL s) = S2 at s2
  have l2 : S2.ms = none := by rw [s2]; exact l1
  have regs2 : S2.regs = s.regs := by rw [s2, s1]
  have mem2 : S2.mem = s.mem := by rw [s2, s1]
  obtain ⟨l3, p3, ax3, dx3, si3, g3, m3, cf3⟩ := sel_facts S2 l2
  have dsp := h.depth_sp
  have rs : s.regs.get .rsp = SP (e := e) := hd.rsp
  -- the piece
  have pc1 := one_piece e 132 cmpL cmpL_listed s hd.rip hd.live t rfl rfl (by rw [rs]; exact dsp)
  have pc2 := one_piece e 135 jae5 jae5_listed _ p1 l1 (by rw [s1]; exact t) rfl rfl
    (by rw [s1]; simp only; rw [rs]; exact dsp)
  rw [hS2] at pc2
  obtain ⟨tr3, pc3⟩ := block_piece e 141 sel sel_listed S2 (by rw [s2]) (sel_straight S2 l2 _ (by rw [mem2]; exact t))
    (by decide) [] (sel_access S2 l2)
    (fun x hx => by rw [sel_rsp S2 l2 x hx, ← regs2] at *; rw [regs2, rs]; exact dsp)
  refine ⟨_, ((pc1.append pc2).append pc3).congr ?_ rfl, l3, ?_, ?_, ?_, ?_, ?_, by rw [m3, mem2], ?_⟩
  · rw [show accessOf cmpL s = [] from accessOf_binRegReg _ _ _ _ _ _,
      show accessOf jae5 (X86.step cmpL s) = [] from accessOf_jcc _ _ _ _]; rfl
  · rw [p3, s2]; simp only; rw [pc_next]
  · rw [ax3, show S2.regs.get .rsp = s.regs.get .rsp by rw [regs2], rs]
  · rw [dx3, show S2.regs.get .rsp = s.regs.get .rsp by rw [regs2], rs]
  · rw [si3, show S2.regs.get .rsp = s.regs.get .rsp by rw [regs2], rs]
  · intro g hg; rw [g3 g hg, regs2]
  · rw [cf3, regs2, hd.r12, hd.r15, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega), BitVec.getLsbD_ofNat]
    simp [show k < 64 by omega]

/-- The memory after the two copies, at natural-number addresses. -/
abbrev twoCopy (M : Mem) (X Y : Nat) : Mem :=
  copy4 (copy4 M M ((e.cpu.regs.get .rsp).toNat - 160) X) (copy4 M M ((e.cpu.regs.get .rsp).toNat - 160) X)
    ((e.cpu.regs.get .rsp).toNat - 128) Y

theorem two_keep {M : Mem} (hk : Keep e M) (X Y : Nat) : Keep e (twoCopy (e := e) M X Y) := by
  have room := h.room
  exact h.keep_copy4 _ (h.keep_copy4 _ hk _ _ (by omega) (by omega)) _ _ (by omega) (by omega)

theorem two_outside (M : Mem) (X Y : Nat) (p : Val) (hp : p.toNat < (e.cpu.regs.get .rsp).toNat - 160 ∨
    (e.cpu.regs.get .rsp).toNat - 96 ≤ p.toNat) : (twoCopy (e := e) M X Y).read p = M.read p := by
  have room := h.room
  rw [copy4_outside _ _ _ _ (by omega) _ (by omega), copy4_outside _ _ _ _ (by omega) _ (by omega)]

theorem two_left (M : Mem) (X Y i : Nat) (hi : i < 32) :
    (twoCopy (e := e) M X Y).read (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 160 + i)) =
      M.read (BitVec.ofNat 64 (X + i)) := by
  have room := h.room
  rw [copy4_outside _ _ _ _ (by omega) _ (by rw [toNat_ofNat_lt (by omega)]; omega), copy4_inside _ _ _ _ (by omega) _ hi]

theorem two_right (M : Mem) (X Y i : Nat) (hi : i < 32)
    (hY : (BitVec.ofNat 64 (Y + i)).toNat < (e.cpu.regs.get .rsp).toNat - 160 ∨
      (e.cpu.regs.get .rsp).toNat - 128 ≤ (BitVec.ofNat 64 (Y + i)).toNat) :
    (twoCopy (e := e) M X Y).read (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 128 + i)) =
      M.read (BitVec.ofNat 64 (Y + i)) := by
  have room := h.room
  rw [copy4_inside _ _ _ _ (by omega) _ hi, copy4_outside _ _ _ _ (by omega) _ (by omega)]

theorem two_header (M : Mem) (X Y : Nat) (c : Nat) (hc : c ≤ 16) :
    (twoCopy (e := e) M X Y).readSize .q (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 184 + c)) =
      M.readSize .q (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 184 + c)) := by
  have room := h.room
  apply load_congr
  intro j hj
  rw [← BitVec.ofNat_add]
  exact h.two_outside M X Y _ (by rw [toNat_ofNat_lt (by omega)]; omega)

/-- The bytes of the node of level `k` in memory kept from entry. -/
theorem node_bytes {M : Mem} (hk : Keep e M) (k : Nat) (hk' : k < dOf m a) (i : Nat) (hi : i < 32) :
    M.read (BitVec.ofNat 64 (bOf m a + 32 * k + i)) = m (BitVec.ofNat 64 (bOf m a + 32 * k + i)) :=
  h.keep_data hk _ (h.readable_not_stack (h.readable_node k i hk' hi))

theorem node_off_stack (k : Nat) (hk' : k < dOf m a) (i : Nat) (hi : i < 32) :
    (BitVec.ofNat 64 (bOf m a + 32 * k + i)).toNat < (e.cpu.regs.get .rsp).toNat - 696 ∨
      (e.cpu.regs.get .rsp).toNat + 8 ≤ (BitVec.ofNat 64 (bOf m a + 32 * k + i)).toNat :=
  h.off_stack _ (Or.inl (h.readable_node k i hk' hi))

theorem nodeOf_eq {M : Mem} (hk : Keep e M) (k : Nat) (hk' : k < dOf m a) :
    rootAt M.read (bOf m a + 32 * k) = nodeOf m a k :=
  rootAt_congr _ _ _ _ (fun i hi => h.node_bytes hk k hk' i hi)

theorem nodeFit (k : Nat) (hk' : k < dOf m a) : bOf m a + 32 * k + 32 ≤ 2 ^ 64 := by
  have := h.nodesFit; have : 32 * k + 32 ≤ 32 * dOf m a := by omega
  omega

/-- From the bit test to offset 284: the jump on the bit and the two copies. -/
theorem copies {k : Nat} {cur : ByteArray} {s S3 : Cpu} (hd : Head e m a k cur s) (hk : k < dOf m a)
    (l3 : S3.ms = none) (p3 : S3.rip = pcAt e.link 160) (ax3 : S3.regs.get .rax = SP (e := e) + 0x18)
    (dx3 : S3.regs.get .rdx = SP (e := e) + 0x38) (si3 : S3.regs.get .rsi = SP (e := e) + 0x58)
    (g3 : ∀ g, g ∉ [GPR.rax, .rdx, .rsi] → S3.regs.get g = s.regs.get g) (m3 : S3.mem = s.mem)
    (cf3 : S3.flags.cf = (gOf m a).testBit k) :
    ∃ P tr, Piece e S3 P tr (copiesAcc (SP (e := e)) (BitVec.ofNat 64 (bOf m a + 32 * k)) ((gOf m a).testBit k))
      (if (gOf m a).testBit k then 18 else 17) 0 ∧ Mid e m a k cur P := by
  have room := h.room
  have dsp := h.depth_sp
  have t3 : TextLoaded e.link S3.mem := by rw [m3]; exact h.keep_text hd.keep
  have rs3 : S3.regs.get .rsp = SP (e := e) := by rw [g3 .rsp (by simp), hd.rsp]
  have bx3 : S3.regs.get .rbx = BitVec.ofNat 64 (bOf m a + 32 * k) := by rw [g3 .rbx (by simp), hd.rbx]
  have nf := h.nodeFit k hk
  have j1 : pcAt e.link 160 + BitVec.ofNat 64 2 + 0x3e = pcAt e.link 224 := pc_jump e.link 160 2 224 _ (by decide)
  have s4 : X86.step jnc S3 = {S3 with rip := if (gOf m a).testBit k then pcAt e.link 162 else pcAt e.link 224} := by
    rw [show jnc = ⟨.jcc .ae 0x3e, 2⟩ from rfl,
      jcc_eq _ l3 _ _ _ (by rw [p3, j1]; exact pc_canonical e.link h.adm.valid 224 (by omega))]
    cases hb : (gOf m a).testBit k <;> simp [Cc.eval, cf3, hb, p3, j1, pc_next]
  have pj := one_piece e 160 jnc jnc_listed S3 p3 l3 t3 rfl rfl (by rw [rs3]; exact dsp)
  rw [show accessOf jnc S3 = [] from accessOf_jcc _ _ _ _] at pj
  generalize hS4 : X86.step jnc S3 = S4 at s4 pj
  have l4 : S4.ms = none := by rw [s4]; exact l3
  have regs4 : S4.regs = S3.regs := by rw [s4]
  have mem4 : S4.mem = s.mem := by rw [s4]; exact m3
  have t4 : TextLoaded e.link S4.mem := by rw [mem4]; exact h.keep_text hd.keep
  have reg4 (g : GPR) : S4.regs.get g = S3.regs.get g := by rw [regs4]
  have A18 : SP (e := e) + 0x18 = BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 160) := by
    rw [lit_eq, h.sp_lit 24 (by omega)]; exact congrArg (BitVec.ofNat 64) (by omega)
  have A38 : SP (e := e) + 0x38 = BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 128) := by
    rw [lit_eq, h.sp_lit 56 (by omega)]; exact congrArg (BitVec.ofNat 64) (by omega)
  have A58 : SP (e := e) + 0x58 = BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 96) := by
    rw [lit_eq, h.sp_lit 88 (by omega)]; exact congrArg (BitVec.ofNat 64) (by omega)
  have apart (base : Val) (hb : base = SP (e := e) + 0x18 ∨ base = SP (e := e) + 0x38) :
      ∀ k : Nat, k ≤ 24 → TextApart e.link (base + BitVec.ofNat 64 k) := by
    intro c hc
    rcases hb with rfl | rfl
    · rw [A18, ← BitVec.ofNat_add]; exact h.textApart_stack _ (by omega) (by omega)
    · rw [A38, ← BitVec.ofNat_add]; exact h.textApart_stack _ (by omega) (by omega)
  have nsr (g : GPR) (h1 : g ≠ .r8) (h2 : g ≠ .r9) (h3 : g ≠ .r10) (h4 : g ≠ .r11) := not_scratch g h1 h2 h3 h4
  -- the common end: facts of the state at 284 from its memory
  have mid (P : Cpu) (lP : P.ms = none) (pP : P.rip = pcAt e.link 284)
      (gP : ∀ g, g ∉ scratch → P.regs.get g = S4.regs.get g) (X Y : Nat)
      (mP : P.mem = twoCopy (e := e) s.mem X Y)
      (hX : rootAt s.mem.read X = leftOf ((gOf m a).testBit k) cur (nodeOf m a k))
      (hY : rootAt s.mem.read Y = rightOf ((gOf m a).testBit k) cur (nodeOf m a k))
      (hYo : ∀ i < 32, (BitVec.ofNat 64 (Y + i)).toNat < (e.cpu.regs.get .rsp).toNat - 160 ∨
        (e.cpu.regs.get .rsp).toNat - 128 ≤ (BitVec.ofNat 64 (Y + i)).toNat) : Mid e m a k cur P := by
    have rg (g : GPR) (hg : g ∉ scratch) (hg' : g ∉ [GPR.rax, .rdx, .rsi]) : P.regs.get g = s.regs.get g := by
      rw [gP g hg, reg4, g3 g hg']
    refine ⟨lP, pP, by rw [rg .rsp (by simp [scratch]) (by simp), hd.rsp],
      by rw [rg .r15 (by simp [scratch]) (by simp), hd.r15], by rw [rg .rbp (by simp [scratch]) (by simp), hd.rbp],
      by rw [rg .r12 (by simp [scratch]) (by simp), hd.r12], by rw [rg .r13 (by simp [scratch]) (by simp), hd.r13],
      by rw [rg .r14 (by simp [scratch]) (by simp), hd.r14], by rw [rg .rbx (by simp [scratch]) (by simp), hd.rbx],
      by rw [mP]; exact h.two_keep hd.keep X Y, ?_, ?_, ?_, ?_, ?_, hk, hd.walk, hd.depth, hd.g0⟩
    · have := h.two_header s.mem X Y 0 (by omega)
      simp only [Nat.add_zero] at this
      rw [mP, this]; exact hd.size
    · rw [mP, lit_eq, h.sp_lit 8 (by omega), h.two_header _ _ _ 8 (by omega), ← h.sp_lit 8 (by omega), ← lit_eq]
      exact hd.offset
    · rw [mP, lit_eq, h.sp_lit 16 (by omega), h.two_header _ _ _ 16 (by omega), ← h.sp_lit 16 (by omega), ← lit_eq]
      exact hd.count
    · rw [← hX, mP]; exact rootAt_congr _ _ _ _ (fun i hi => h.two_left _ X Y i hi)
    · rw [← hY, mP]; exact rootAt_congr _ _ _ _ (fun i hi => h.two_right _ X Y i hi (hYo i hi))
  have curIs : rootAt s.mem.read ((e.cpu.regs.get .rsp).toNat - 96) = cur := hd.node
  have nodeIs : rootAt s.mem.read (bOf m a + 32 * k) = nodeOf m a k := h.nodeOf_eq hd.keep k hk
  have stackOut (i : Nat) (hi : i < 32) : (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 96 + i)).toNat <
      (e.cpu.regs.get .rsp).toNat - 160 ∨ (e.cpu.regs.get .rsp).toNat - 128 ≤
      (BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - 96 + i)).toNat := by
    rw [toNat_ofNat_lt (by omega)]; omega
  have nodeOut (i : Nat) (hi : i < 32) := by
    have := h.node_off_stack k hk i hi
    exact (show (BitVec.ofNat 64 (bOf m a + 32 * k + i)).toNat < (e.cpu.regs.get .rsp).toNat - 160 ∨
      (e.cpu.regs.get .rsp).toNat - 128 ≤ (BitVec.ofNat 64 (bOf m a + 32 * k + i)).toNat by omega)
  cases hb : (gOf m a).testBit k
  · -- bit clear: node left, branch node right
    simp only [hb, Bool.false_eq_true, if_false] at s4 ⊢
    have p4 : S4.rip = pcAt e.link 224 := by rw [s4]
    have ax4 : S4.regs.get .rax = SP (e := e) + 0x18 := by rw [reg4, ax3]
    have si4 : S4.regs.get .rsi = SP (e := e) + 0x58 := by rw [reg4, si3]
    obtain ⟨l5, p5, g5, m5⟩ := copy_facts S4 l4 .rax .rsi (by simp [scratch]) (by simp [scratch])
    have acc5 := copy_access S4 l4 .rax .rsi (by simp [scratch]) (by simp [scratch])
    have rsp5 := copy_rsp S4 l4 .rax .rsi (by simp [scratch]) (by simp [scratch])
    have st5 := copy_straight S4 l4 .rax .rsi (by simp [scratch]) (by simp [scratch]) e.link t4
      (by rw [ax4]; exact apart _ (Or.inl rfl))
    generalize hS5 : runBlock (copy .rax .rsi) S4 = S5 at l5 p5 g5 m5
    have dx5 : S5.regs.get .rdx = SP (e := e) + 0x38 := by rw [g5 .rdx (by simp [scratch]), reg4, dx3]
    have bx5 : S5.regs.get .rbx = BitVec.ofNat 64 (bOf m a + 32 * k) := by rw [g5 .rbx (by simp [scratch]), reg4, bx3]
    have t5 : TextLoaded e.link S5.mem := by
      rw [m5, ax4, si4, mem4, A18, A58, copyMem_nat]; exact h.keep_text (h.keep_copy4 _ hd.keep _ _ (by omega) (by omega))
    obtain ⟨l6, p6, g6, m6⟩ := copy_facts S5 l5 .rdx .rbx (by simp [scratch]) (by simp [scratch])
    have acc6 := copy_access S5 l5 .rdx .rbx (by simp [scratch]) (by simp [scratch])
    have rsp6 := copy_rsp S5 l5 .rdx .rbx (by simp [scratch]) (by simp [scratch])
    have st6 := copy_straight S5 l5 .rdx .rbx (by simp [scratch]) (by simp [scratch]) e.link t5
      (by rw [dx5]; exact apart _ (Or.inr rfl))
    have run : runBlock copyR S4 = runBlock (copy .rdx .rbx) S5 := by
      rw [show copyR = copy .rax .rsi ++ copy .rdx .rbx from rfl, runBlock_append, hS5]
    obtain ⟨tr, pc⟩ := block_piece e 224 copyR copyR_listed S4 p4
      (by rw [show copyR = copy .rax .rsi ++ copy .rdx .rbx from rfl]
          exact straight_append _ _ _ _ st5 (by rw [hS5]; exact st6))
      (fun i hi => by
        simp only [copyR, List.mem_append] at hi
        rcases hi with hi | hi
        · exact copy_plain _ _ i hi
        · exact copy_plain _ _ i hi)
      (copyAcc (SP (e := e) + 0x18) (SP (e := e) + 0x58) ++
        copyAcc (SP (e := e) + 0x38) (BitVec.ofNat 64 (bOf m a + 32 * k)))
      (by rw [show copyR = copy .rax .rsi ++ copy .rdx .rbx from rfl, observe_append, accessList_append, acc5,
            ax4, si4, hS5, acc6, dx5, bx5])
      (by
        intro x hx
        rw [show copyR = copy .rax .rsi ++ copy .rdx .rbx from rfl, observe_append, hS5] at hx
        rcases List.mem_append.mp hx with hx | hx
        · rw [rsp5 x hx, reg4, rs3]; exact dsp
        · rw [rsp6 x hx, g5 .rsp (by simp [scratch]), reg4, rs3]; exact dsp)
    rw [run] at pc
    refine ⟨_, _, (pj.append pc).congr (by simp [copiesAcc, hb]) (by simp [copyR, copy]), ?_⟩
    refine mid _ l6 (by rw [p6, p5, p4, rip_add, pc_next]) (fun g hg => by rw [g6 g hg, g5 g hg])
      ((e.cpu.regs.get .rsp).toNat - 96) (bOf m a + 32 * k) ?_ ?_ ?_ ?_
    · rw [m6, dx5, bx5, m5, ax4, si4, mem4, A18, A38, A58, copyMem_nat, copyMem_nat]
    · rw [curIs]; simp [leftOf, hb]
    · rw [nodeIs]; simp [rightOf, hb]
    · exact nodeOut
  · -- bit set: branch node left, node right
    simp only [hb, if_true] at s4 ⊢
    have p4 : S4.rip = pcAt e.link 162 := by rw [s4]
    have ax4 : S4.regs.get .rax = SP (e := e) + 0x18 := by rw [reg4, ax3]
    have bx4 : S4.regs.get .rbx = BitVec.ofNat 64 (bOf m a + 32 * k) := by rw [reg4, bx3]
    obtain ⟨l5, p5, g5, m5⟩ := copy_facts S4 l4 .rax .rbx (by simp [scratch]) (by simp [scratch])
    have acc5 := copy_access S4 l4 .rax .rbx (by simp [scratch]) (by simp [scratch])
    have rsp5 := copy_rsp S4 l4 .rax .rbx (by simp [scratch]) (by simp [scratch])
    have st5 := copy_straight S4 l4 .rax .rbx (by simp [scratch]) (by simp [scratch]) e.link t4
      (by rw [ax4]; exact apart _ (Or.inl rfl))
    generalize hS5 : runBlock (copy .rax .rbx) S4 = S5 at l5 p5 g5 m5
    have dx5 : S5.regs.get .rdx = SP (e := e) + 0x38 := by rw [g5 .rdx (by simp [scratch]), reg4, dx3]
    have si5 : S5.regs.get .rsi = SP (e := e) + 0x58 := by rw [g5 .rsi (by simp [scratch]), reg4, si3]
    have t5 : TextLoaded e.link S5.mem := by
      rw [m5, ax4, bx4, mem4, A18, copyMem_nat]; exact h.keep_text (h.keep_copy4 _ hd.keep _ _ (by omega) (by omega))
    obtain ⟨l6, p6, g6, m6⟩ := copy_facts S5 l5 .rdx .rsi (by simp [scratch]) (by simp [scratch])
    have acc6 := copy_access S5 l5 .rdx .rsi (by simp [scratch]) (by simp [scratch])
    have rsp6 := copy_rsp S5 l5 .rdx .rsi (by simp [scratch]) (by simp [scratch])
    have st6 := copy_straight S5 l5 .rdx .rsi (by simp [scratch]) (by simp [scratch]) e.link t5
      (by rw [dx5]; exact apart _ (Or.inr rfl))
    generalize hS6 : runBlock (copy .rdx .rsi) S5 = S6 at l6 p6 g6 m6
    have run : runBlock copyL S4 = S6 := by
      rw [show copyL = copy .rax .rbx ++ copy .rdx .rsi from rfl, runBlock_append, hS5, hS6]
    obtain ⟨tr, pc⟩ := block_piece e 162 copyL copyL_listed S4 p4
      (by rw [show copyL = copy .rax .rbx ++ copy .rdx .rsi from rfl]
          exact straight_append _ _ _ _ st5 (by rw [hS5]; exact st6))
      (fun i hi => by
        simp only [copyL, List.mem_append] at hi
        rcases hi with hi | hi
        · exact copy_plain _ _ i hi
        · exact copy_plain _ _ i hi)
      (copyAcc (SP (e := e) + 0x18) (BitVec.ofNat 64 (bOf m a + 32 * k)) ++
        copyAcc (SP (e := e) + 0x38) (SP (e := e) + 0x58))
      (by rw [show copyL = copy .rax .rbx ++ copy .rdx .rsi from rfl, observe_append, accessList_append, acc5,
            ax4, bx4, hS5, acc6, dx5, si5])
      (by
        intro x hx
        rw [show copyL = copy .rax .rbx ++ copy .rdx .rsi from rfl, observe_append, hS5] at hx
        rcases List.mem_append.mp hx with hx | hx
        · rw [rsp5 x hx, reg4, rs3]; exact dsp
        · rw [rsp6 x hx, g5 .rsp (by simp [scratch]), reg4, rs3]; exact dsp)
    rw [run] at pc
    have t6 : TextLoaded e.link S6.mem := by
      rw [m6, dx5, si5, m5, ax4, bx4, mem4, A18, A38, A58, copyMem_nat, copyMem_nat]
      exact h.keep_text (h.two_keep hd.keep _ _)
    have j2 : pcAt e.link 222 + BitVec.ofNat 64 2 + 0x3c = pcAt e.link 284 := pc_jump e.link 222 2 284 _ (by decide)
    have p6' : S6.rip = pcAt e.link 222 := by rw [p6, p5, p4, rip_add, pc_next]
    have rs6 : S6.regs.get .rsp = SP (e := e) := by rw [g6 .rsp (by simp [scratch]), g5 .rsp (by simp [scratch]), reg4, rs3]
    have pk := one_piece e 222 jmpL jmpL_listed S6 p6' l6 t6 rfl rfl (by rw [rs6]; exact dsp)
    rw [show accessOf jmpL S6 = [] from accessOf_jmp _ _ _] at pk
    have s7 : X86.step jmpL S6 = {S6 with rip := pcAt e.link 284} := by
      rw [show jmpL = ⟨.jmp (.rel 0x3c), 2⟩ from rfl,
        jmp_eq _ l6 _ _ (by rw [p6', j2]; exact pc_canonical e.link h.adm.valid 284 (by omega)), p6', j2]
    refine ⟨_, _, ((pj.append pc).append pk).congr (by simp [copiesAcc, hb]) (by simp [copyL, copy]), ?_⟩
    have l7 : (X86.step jmpL S6).ms = none := by rw [s7]; exact l6
    have p7 : (X86.step jmpL S6).rip = pcAt e.link 284 := by rw [s7]
    have g7 (g : GPR) : (X86.step jmpL S6).regs.get g = S6.regs.get g := by rw [s7]
    have m7 : (X86.step jmpL S6).mem = S6.mem := by rw [s7]
    refine mid _ l7 p7 (fun g hg => by rw [g7, g6 g hg, g5 g hg]) (bOf m a + 32 * k)
      ((e.cpu.regs.get .rsp).toNat - 96) ?_ ?_ ?_ ?_
    · rw [m7, m6, dx5, si5, m5, ax4, bx4, mem4, A18, A38, A58, copyMem_nat, copyMem_nat]
    · rw [nodeIs]; simp [leftOf, hb]
    · rw [curIs]; simp [rightOf, hb]
    · exact stackOut

end Setup

end Ssz.X86_64.ssz_verify_merkle_proof
