import SszProofs.X86_64.ssz_decode_value.PathC1
import SszProofs.X86_64.ssz_decode_value.PathG1
import SszProofs.X86_64.ssz_deserialize_size.PubBase

/-! Group (pro) on x86-64: ENTER and the head (offsets 0 to 73).

ENTER is `Setup.enter` (7 steps to offset 14). The head is 15 instructions (14 to 69): three
register moves, five loads and two stores of the cursor words (locals 0x20, 0x28), three loads
of the slot, two stores (locals 0x30, 0x38), one load of the node's kind and its store (0x40).

- `HS e m u`: the facts of every state of the head (live, DF, RSP = SP, text, the saved
  registers, memory off the stack as at entry).
- `Setup.hs_load`, `Setup.hs_store`, `Setup.hs_movReg`: one instruction of the head as a piece,
  with `HS` kept.
- `Setup.hs_word`: a word off the stack is the entry memory's. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

/-- The facts of every state of the head. -/
structure HS (e : Env) (m : Bytes) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rsp : u.regs.get .rsp = SP e
  text : TextLoaded e.link u.mem
  saved : Saved e u.mem
  off : ∀ p, ¬stack e p → u.mem.read p = m p

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem hs_enter {u : Cpu} (A : AtE e u) : HS e m u := by
  refine ⟨A.live, A.df, A.rsp, ?_, ?_, ?_⟩
  · rw [A.mem]; exact h.keep0_text h.keep0_M1
  · intro p _ _; rw [A.mem]
  · intro p hp; rw [A.mem, h.keep0_M1 p hp, h.adm.memory]

theorem sp_eq (d : Nat) : SP e + BitVec.ofNat 64 d = nv ((e.cpu.regs.get .rsp).toNat - 168 + d) := by
  unfold SP; rw [← BitVec.ofNat_add]

/-- A word of the entry memory, none of whose bytes is on the stack. -/
theorem hs_word {u : Cpu} (hs : HS e m u) (x : Nat) (hx : x + 8 ≤ 2 ^ 64)
    (hn : ∀ q : Address, Within x 8 q → ¬stack e q) : u.mem.readSize .q (nv x) = nv (u64At m x) := by
  apply u64_read_local m u.mem x
  intro j hj
  apply hs.off
  apply hn
  unfold Within
  rw [toNat_ofNat_lt (by omega)]
  omega

/-- A register move. -/
theorem hs_movReg {u : Cpu} (hs : HS e m u) (j : Nat) (dst src : GPR) (len : Nat) (hd : dst ≠ .rsp)
    (hl : listed dv j [⟨.mov .q (.reg dst) (.reg src), len⟩] = true) (pc : u.rip = pcOf dv e.link j) :
    ∃ tr s', DPiece e m a u s' tr 1 ∧ HS e m s' ∧ s'.rip = pcOf dv e.link (j + len) ∧
      s'.regs = u.regs.set dst (u.regs.get src) ∧ s'.mem = u.mem := by
  have st := movReg_step u hs.live dst src len
  refine ⟨_, _, one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member j _ hl u pc hs.live hs.text
    rfl rfl (by rw [accessOf_movReg]; exact safeAcc_nil _ _) (by rw [hs.rsp]; exact h.dsp), ?_, ?_, ?_, ?_⟩
  · rw [st]
    refine ⟨hs.live, hs.df, ?_, hs.text, hs.saved, hs.off⟩
    show (u.regs.set dst _).get .rsp = SP e
    rw [Regs.get_set_ne _ _ _ _ hd]; exact hs.rsp
  · rw [st]; show u.rip + _ = _; rw [pc, pcOf_next]
  · rw [st]
  · rw [st]

/-- A load of a word of the head (from a word off the stack, with the address given). -/
theorem hs_load {u : Cpu} (hs : HS e m u) (j : Nat) (dst base : GPR) (disp : Val) (len : Nat) (hd : dst ≠ .rsp)
    (hl : listed dv j [⟨.mov .q (.reg dst) (.mem {base := some base, disp := disp}), len⟩] = true)
    (pc : u.rip = pcOf dv e.link j)
    (safe : ∀ k < 8, stack e (u.regs.get base + disp + BitVec.ofNat 64 k) ∨
      Allowed m a false (u.regs.get base + disp + BitVec.ofNat 64 k)) :
    ∃ tr s', DPiece e m a u s' tr 1 ∧ HS e m s' ∧ s'.rip = pcOf dv e.link (j + len) ∧
      s'.regs = u.regs.set dst (u.mem.readSize .q (u.regs.get base + disp)) ∧ s'.mem = u.mem := by
  have st := movLoad_step u hs.live dst base disp len
  refine ⟨_, _, one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member j _ hl u pc hs.live hs.text
    rfl rfl (by
      rw [accessOf_load u len dst base disp]
      intro acc hacc k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      rcases safe k hk with s | w
      · exact Or.inl s
      · exact Or.inr (Or.inr w)) (by rw [hs.rsp]; exact h.dsp), ?_, ?_, ?_, ?_⟩
  · rw [st]
    refine ⟨hs.live, hs.df, ?_, hs.text, hs.saved, hs.off⟩
    show (u.regs.set dst _).get .rsp = SP e
    rw [Regs.get_set_ne _ _ _ _ hd]; exact hs.rsp
  · rw [st]; show u.rip + _ = _; rw [pc, pcOf_next]
  · rw [st]
  · rw [st]

/-- A store of a register to the local at `SP + d` (`0x20 ≤ d`, `d + 8 ≤ 0x48`). -/
theorem hs_store {u : Cpu} (hs : HS e m u) (j : Nat) (src : GPR) (d : Nat) (hd : 32 ≤ d ∧ d + 8 ≤ 72) (len : Nat)
    (hl : listed dv j [⟨.mov .q (.mem {base := some .rsp, disp := BitVec.ofNat 64 d}) (.reg src), len⟩] = true)
    (pc : u.rip = pcOf dv e.link j) :
    ∃ tr s', DPiece e m a u s' tr 1 ∧ HS e m s' ∧ s'.rip = pcOf dv e.link (j + len) ∧
      s'.regs = u.regs ∧ s'.mem = u.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 168 + d)) (u.regs.get src) := by
  have st := movStore_step u hs.live src .rsp (BitVec.ofNat 64 d) len
  have rr := h.room; have bg := h.big
  have ad : u.regs.get .rsp + BitVec.ofNat 64 d = nv ((e.cpu.regs.get .rsp).toNat - 168 + d) := by
    rw [hs.rsp]; exact h.sp_eq d
  refine ⟨_, _, one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member j _ hl u pc hs.live hs.text
    rfl rfl (by
      rw [accessOf_store u len .rsp src (BitVec.ofNat 64 d)]
      intro acc hacc k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left
      simp only at hk ⊢
      rw [ad, ← BitVec.ofNat_add]
      apply h.stack_frame <;> rw [toNat_ofNat_lt (by omega)] <;> omega) (by rw [hs.rsp]; exact h.dsp), ?_, ?_, ?_, ?_⟩
  · rw [st, ad]
    have ta : TextApart e.link (nv ((e.cpu.regs.get .rsp).toNat - 168 + d)) :=
      h.textApart_stack _ (by omega) (by omega)
    refine ⟨hs.live, hs.df, hs.rsp, ?_, ?_, ?_⟩
    · exact (textLoaded_store ta).mpr hs.text
    · intro p lo hi
      show (u.mem.writeSize .q _ _).read p = _
      rw [store_nat_outside _ _ (by omega) _ _ (by omega)]
      exact hs.saved p lo hi
    · intro p hp
      show (u.mem.writeSize .q _ _).read p = _
      rw [store_nat_outside _ _ (by omega) _ _ (by
        by_contra c
        exact hp (h.stack_frame p (by omega) (by omega)))]
      exact hs.off p hp
  · rw [st]; show u.rip + _ = _; rw [pc, pcOf_next]
  · rw [st]
  · rw [st, ad]


/-- The slot's bytes are readable. -/
theorem slot_byte (hsf : a.slot + 32 ≤ 2 ^ 64) (d k : Nat) (hd : d + 8 ≤ 32) (hk : k < 8) :
    readable m a (nv a.slot + BitVec.ofNat 64 d + BitVec.ofNat 64 k) := by
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
  right; left
  unfold Within
  rw [toNat_ofNat_lt (by omega)]
  omega

end Setup

/-- The facts at entry that the head's loads use: the words read at the cursor, the slot and the node. -/
theorem pro_cursor_ns {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) (x : Nat) (hx : x = a.cursor ∨ x = a.cursor + 8) :
    ∀ q : Address, Within x 8 q → ¬stack e q := by
  have cf := h.cursor_fits
  intro q hq
  apply h.cursor_not_stack
  unfold Within at hq ⊢
  omega

theorem pro_slot_ns {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) (hsf : a.slot + 32 ≤ 2 ^ 64) (x : Nat)
    (hx : a.slot ≤ x ∧ x + 8 ≤ a.slot + 32) : ∀ q : Address, Within x 8 q → ¬stack e q := by
  intro q hq
  apply h.readable_not_stack
  right; left
  unfold Within at hq ⊢
  omega

/-- Five consecutive 8-byte stores. -/
def five (M : Mem) (A0 A1 A2 A3 A4 : Nat) (w0 w1 w2 w3 w4 : Val) : Mem :=
  ((((M.writeSize .q (nv A0) w0).writeSize .q (nv A1) w1).writeSize .q (nv A2) w2).writeSize .q (nv A3) w3).writeSize
    .q (nv A4) w4

theorem five_reads (M : Mem) (A0 A1 A2 A3 A4 : Nat) (w0 w1 w2 w3 w4 : Val)
    (h01 : A0 + 8 ≤ A1) (h12 : A1 + 8 ≤ A2) (h23 : A2 + 8 ≤ A3) (h34 : A3 + 8 ≤ A4) (h4 : A4 + 8 ≤ 2 ^ 64) :
    (five M A0 A1 A2 A3 A4 w0 w1 w2 w3 w4).readSize .q (nv A0) = w0 ∧
    (five M A0 A1 A2 A3 A4 w0 w1 w2 w3 w4).readSize .q (nv A1) = w1 ∧
    (five M A0 A1 A2 A3 A4 w0 w1 w2 w3 w4).readSize .q (nv A2) = w2 ∧
    (five M A0 A1 A2 A3 A4 w0 w1 w2 w3 w4).readSize .q (nv A3) = w3 ∧
    (five M A0 A1 A2 A3 A4 w0 w1 w2 w3 w4).readSize .q (nv A4) = w4 := by
  unfold five
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [read_other _ A4 A0 (by omega) (by omega) (by omega), read_other _ A3 A0 (by omega) (by omega) (by omega),
      read_other _ A2 A0 (by omega) (by omega) (by omega), read_other _ A1 A0 (by omega) (by omega) (by omega)]
    exact load_store _ _ _
  · rw [read_other _ A4 A1 (by omega) (by omega) (by omega), read_other _ A3 A1 (by omega) (by omega) (by omega),
      read_other _ A2 A1 (by omega) (by omega) (by omega)]
    exact load_store _ _ _
  · rw [read_other _ A4 A2 (by omega) (by omega) (by omega), read_other _ A3 A2 (by omega) (by omega) (by omega)]
    exact load_store _ _ _
  · rw [read_other _ A4 A3 (by omega) (by omega) (by omega)]
    exact load_store _ _ _
  · exact load_store _ _ _

/-- The addresses accessed while loading the cursor and slot and setting the frame locals. -/
def head74Access (sp : Val) (a : Args) : List DataAccess :=
  [⟨false, nv a.cursor + 0, 8⟩, ⟨true, sp + 0x20, 8⟩,
    ⟨false, nv a.cursor + 8, 8⟩, ⟨true, sp + 0x28, 8⟩,
    ⟨false, nv a.slot + 0, 8⟩, ⟨false, nv a.slot + 8, 8⟩,
    ⟨false, nv a.slot + 24, 8⟩, ⟨false, nv a.slot + 16, 8⟩,
    ⟨true, sp + 0x30, 8⟩, ⟨true, sp + 0x38, 8⟩,
    ⟨false, nv a.node + 0, 8⟩, ⟨true, sp + 0x40, 8⟩]

private theorem head_one_obs {e : Env} {m : Bytes} {a : Args} {u v : Cpu} {t : List (Val × Instr)}
    (P : DPiece e m a u v t 1) (hs : HS e m u) {j : Nat} {i : Instr}
    (pc : u.rip = pcOf dv e.link j) (ok : listed dv j [i] = true) :
    observe u (t.map Prod.snd) = [(u, i)] := by
  obtain rfl := DeSer.piece_trace_eq P (one_run dv member e.link j i ok u pc hs.live hs.text) rfl
  rfl

private theorem head_append_obs {e : Env} {m : Bytes} {a : Args} {u v w : Cpu}
    {xs ys : List (Val × Instr)} {xObs yObs : List (Cpu × Instr)} {n k : Nat}
    (P : DPiece e m a u v xs n) (Q : DPiece e m a v w ys k)
    (xo : observe u (xs.map Prod.snd) = xObs) (yo : observe v (ys.map Prod.snd) = yObs) :
    observe u ((xs ++ ys).map Prod.snd) = xObs ++ yObs := by
  rw [List.map_append, observe_append, Run.final P.run, xo, yo]

/-- The head's state at label 74 after initializing the frame locals. -/
structure At74 (e : Env) (m : Bytes) (a : Args) (u : Cpu) : Prop where
  core : Core e m a u
  rip : u.rip = pcOf dv e.link 74
  dst : u.regs.get .r14 = nv (slotRef m a).p
  base : u.regs.get .r15 = nv (slotRef m a).b
  scope : u.regs.get .rbp = nv (scope m a)
  form : u.regs.get .rax = nv (slotRef m a).form
  kind : u.regs.get .rcx = nv (nd m a).kind
  cursor : CurAt e m a u (st0 m a)

set_option maxHeartbeats 4000000 in
/-- The head following ENTER gives the state at 74. -/
theorem Setup.head74 {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u0 : Cpu} (A : AtE e u0) :
    ∃ tr u, DPiece e m a u0 u tr 15 ∧ At74 e m a u ∧
      accessList (observe u0 (tr.map Prod.snd)) = head74Access (SP e) a ∧
      Machine.calls e.link (observe u0 (tr.map Prod.snd)) = [] := by
  have he := h.entry
  have cf := h.cursor_fits
  have hsf : a.slot + 32 ≤ 2 ^ 64 := by
    obtain ⟨_, _, _, hsF, _⟩ := he
    exact hsF
  have room := h.room
  have big := h.big
  have hs0 := h.hs_enter A
  have pc0 : u0.rip = pcOf dv e.link 14 := A.rip
  have rdi0 : u0.regs.get .rdi = nv a.ctx := by rw [A.regs .rdi (by decide), h.rdi]
  have rsi0 : u0.regs.get .rsi = nv a.node := by rw [A.regs .rsi (by decide), h.rsi]
  have rdx0 : u0.regs.get .rdx = nv a.slot := by rw [A.regs .rdx (by decide), h.rdx]
  have rcx0 : u0.regs.get .rcx = nv a.cursor := by rw [A.regs .rcx (by decide), h.rcx]
  -- 14, 17, 20: ctx, node, cursor into RBX, R12, R13
  obtain ⟨t1, s1, p1, hs1, pc1, rg1, mm1⟩ := h.hs_movReg hs0 14 .rbx .rdi 3 (by decide) i14_l pc0
  obtain ⟨t2, s2, p2, hs2, pc2, rg2, mm2⟩ := h.hs_movReg hs1 17 .r12 .rsi 3 (by decide) i17_l pc1
  obtain ⟨t3, s3, p3, hs3, pc3, rg3, mm3⟩ := h.hs_movReg hs2 20 .r13 .rcx 3 (by decide) i20_l pc2
  have rcx3 : s3.regs.get .rcx = nv a.cursor := by
    rw [rg3, rg2, rg1]; simp [Regs.get_set_ne, rcx0]
  have mem3 : s3.mem = u0.mem := by rw [mm3, mm2, mm1]
  -- 23: rax := [rcx]
  have hv4 : s3.mem.readSize .q (s3.regs.get .rcx + 0x0#64) = nv (u64At m a.cursor) := by
    rw [rcx3, show nv a.cursor + 0x0#64 = nv a.cursor by simp]
    exact h.hs_word (u := s3) ⟨hs3.live, hs3.df, hs3.rsp, hs3.text, hs3.saved, hs3.off⟩ a.cursor (by omega)
      (pro_cursor_ns h _ (Or.inl rfl))
  obtain ⟨t4, s4, p4, hs4, pc4, rg4, mm4⟩ := h.hs_load hs3 23 .rax .rcx 0x0#64 3 (by decide) i23_l pc3 (by
    intro k hk; rw [rcx3]; right; apply allowed_rd; left
    exact h.cursor_readable _ (h.cursor_byte 0 k (Or.inl rfl) hk))
  rw [hv4] at rg4
  -- 26: [rsp + 0x20] := rax
  obtain ⟨t5, s5, p5, hs5, pc5, rg5, mm5⟩ := h.hs_store hs4 26 .rax 0x20 (by omega) 5 i26_l pc4
  -- 31: rax := [rcx + 8]
  have rcx5 : s5.regs.get .rcx = nv a.cursor := by
    rw [rg5, rg4]; simp [Regs.get_set_ne, rg3, rg2, rg1, rcx0]
  have hv6 : s5.mem.readSize .q (s5.regs.get .rcx + 0x8#64) = nv (u64At m (a.cursor + 8)) := by
    rw [rcx5, show nv a.cursor + 0x8#64 = nv (a.cursor + 8) by rw [← BitVec.ofNat_add]]
    exact h.hs_word hs5 (a.cursor + 8) (by omega) (pro_cursor_ns h _ (Or.inr rfl))
  obtain ⟨t6, s6, p6, hs6, pc6, rg6, mm6⟩ := h.hs_load hs5 31 .rax .rcx 0x8#64 4 (by decide) i31_l pc5 (by
    intro k hk; rw [rcx5]; right; apply allowed_rd; left
    exact h.cursor_readable _ (h.cursor_byte 8 k (Or.inr rfl) hk))
  rw [hv6] at rg6
  -- 35: [rsp + 0x28] := rax
  obtain ⟨t7, s7, p7, hs7, pc7, rg7, mm7⟩ := h.hs_store hs6 35 .rax 0x28 (by omega) 5 i35_l pc6
  -- 40, 43, 47, 51: the slot words
  have rdx7 : s7.regs.get .rdx = nv a.slot := by
    rw [rg7, rg6, rg5, rg4]; simp [Regs.get_set_ne, rg3, rg2, rg1, rdx0]
  have hv8 : s7.mem.readSize .q (s7.regs.get .rdx + 0x0#64) = nv (u64At m a.slot) := by
    rw [rdx7, show nv a.slot + 0x0#64 = nv a.slot by simp]
    exact h.hs_word hs7 a.slot (by omega) (pro_slot_ns h hsf _ (by omega))
  obtain ⟨t8, s8, p8, hs8, pc8, rg8, mm8⟩ := h.hs_load hs7 40 .r14 .rdx 0x0#64 3 (by decide) i40_l pc7 (by
    intro k hk; rw [rdx7]; right; apply allowed_rd; left
    exact h.slot_byte hsf 0 k (by omega) hk)
  rw [hv8] at rg8
  have rdx8 : s8.regs.get .rdx = nv a.slot := by rw [rg8]; simp [Regs.get_set_ne, rdx7]
  have hv9 : s8.mem.readSize .q (s8.regs.get .rdx + 0x8#64) = nv (u64At m (a.slot + 8)) := by
    rw [rdx8, show nv a.slot + 0x8#64 = nv (a.slot + 8) by
      rw [← BitVec.ofNat_add]]
    exact h.hs_word hs8 (a.slot + 8) (by omega) (pro_slot_ns h hsf _ (by omega))
  obtain ⟨t9, s9, p9, hs9, pc9, rg9, mm9⟩ := h.hs_load hs8 43 .r15 .rdx 0x8#64 4 (by decide) i43_l pc8 (by
    intro k hk; rw [rdx8]; right; apply allowed_rd; left
    exact h.slot_byte hsf 8 k (by omega) hk)
  rw [hv9] at rg9
  have rdx9 : s9.regs.get .rdx = nv a.slot := by rw [rg9]; simp [Regs.get_set_ne, rdx8]
  have hv10 : s9.mem.readSize .q (s9.regs.get .rdx + 0x18#64) = nv (u64At m (a.slot + 24)) := by
    rw [rdx9, show nv a.slot + 0x18#64 = nv (a.slot + 24) by
      rw [← BitVec.ofNat_add]]
    exact h.hs_word hs9 (a.slot + 24) (by omega) (pro_slot_ns h hsf _ (by omega))
  obtain ⟨t10, s10, p10, hs10, pc10, rg10, mm10⟩ := h.hs_load hs9 47 .rbp .rdx 0x18#64 4 (by decide) i47_l pc9 (by
    intro k hk; rw [rdx9]; right; apply allowed_rd; left
    exact h.slot_byte hsf 24 k (by omega) hk)
  rw [hv10] at rg10
  have rdx10 : s10.regs.get .rdx = nv a.slot := by rw [rg10]; simp [Regs.get_set_ne, rdx9]
  have hv11 : s10.mem.readSize .q (s10.regs.get .rdx + 0x10#64) = nv (u64At m (a.slot + 16)) := by
    rw [rdx10, show nv a.slot + 0x10#64 = nv (a.slot + 16) by
      rw [← BitVec.ofNat_add]]
    exact h.hs_word hs10 (a.slot + 16) (by omega) (pro_slot_ns h hsf _ (by omega))
  obtain ⟨t11, s11, p11, hs11, pc11, rg11, mm11⟩ := h.hs_load hs10 51 .rax .rdx 0x10#64 4 (by decide) i51_l pc10 (by
    intro k hk; rw [rdx10]; right; apply allowed_rd; left
    exact h.slot_byte hsf 16 k (by omega) hk)
  rw [hv11] at rg11
  -- 55: [rsp + 0x30] := r14; 60: [rsp + 0x38] := rax
  obtain ⟨t12, s12, p12, hs12, pc12, rg12, mm12⟩ := h.hs_store hs11 55 .r14 0x30 (by omega) 5 i55_l pc11
  obtain ⟨t13, s13, p13, hs13, pc13, rg13, mm13⟩ := h.hs_store hs12 60 .rax 0x38 (by omega) 5 i60_l pc12
  -- 65: rcx := [r12]
  have hi := Ssz.Proofs.Reference.DecodeEntry3.nodeIndex_lt_of_entry m a he
  have nself := node_self he
  have nf : a.desc ≤ (D m a).nodeAddr (nodeIndex m a) ∧ (D m a).nodeAddr (nodeIndex m a) + 72 ≤ a.desc + (D m a).size ∧
      a.desc + (D m a).size ≤ 2 ^ 64 := node_fit (descValid_of_entry he) (nodeIndex m a) hi
  have r12_13 : s13.regs.get .r12 = nv a.node := by
    rw [rg13, rg12, rg11, rg10, rg9, rg8]
    simp [Regs.get_set_ne, rg7, rg6, rg5, rg4, rg3, rg2, rg1, rsi0]
  have hv14 : s13.mem.readSize .q (s13.regs.get .r12 + 0x0#64) = nv (nd m a).kind := by
    rw [r12_13, show nv a.node + 0x0#64 = nv a.node by simp]
    have := h.hs_word hs13 a.node (by
      obtain ⟨h1, h2, h3⟩ := nf
      rw [← nself]; omega) (by
      intro q hq
      apply h.readable_not_stack
      obtain ⟨h1, h2, h3⟩ := nf
      rw [← nself] at hq
      left; left
      show a.desc ≤ q.toNat ∧ q.toNat < a.desc + (D m a).size
      unfold Within at hq; omega)
    rw [this]
    congr 1
    show u64At m a.node = (nodeRec (D m a) (nodeIndex m a)).kind
    rw [← nself]; rfl
  obtain ⟨t14, s14, p14, hs14, pc14, rg14, mm14⟩ := h.hs_load hs13 65 .rcx .r12 0x0#64 4 (by decide) i65_l pc13 (by
    intro k hk; rw [r12_13]; right; apply allowed_rd; left
    obtain ⟨h1, h2, h3⟩ := nf
    rw [show nv a.node + 0x0#64 = nv ((D m a).nodeAddr (nodeIndex m a) + 0) by
      rw [nself]; simp]
    exact h.node_safe hi 0 (by omega) k hk)
  rw [hv14] at rg14
  -- 69: [rsp + 0x40] := rcx
  obtain ⟨t15, s15, p15, hs15, pc15, rg15, mm15⟩ := h.hs_store hs14 69 .rcx 0x40 (by omega) 5 i69_l pc14
  -- the final state
  have rdi_e : ∀ g, g ≠ .rsp → u0.regs.get g = e.cpu.regs.get g := A.regs
  have w0 : s4.regs.get .rax = nv (u64At m a.cursor) := by rw [rg4]; simp [Regs.get_set_same]
  have w1 : s6.regs.get .rax = nv (u64At m (a.cursor + 8)) := by rw [rg6]; simp [Regs.get_set_same]
  have w2 : s11.regs.get .r14 = nv (u64At m a.slot) := by
    rw [rg11, rg10, rg9, rg8]; simp [Regs.get_set_ne, Regs.get_set_same]
  have w3 : s12.regs.get .rax = nv (u64At m (a.slot + 16)) := by
    rw [rg12, rg11]; simp [Regs.get_set_same]
  have w4 : s14.regs.get .rcx = nv (nd m a).kind := by rw [rg14]; simp [Regs.get_set_same]
  have m15 : s15.mem = five u0.mem ((e.cpu.regs.get .rsp).toNat - 168 + 0x20) ((e.cpu.regs.get .rsp).toNat - 168 + 0x28)
      ((e.cpu.regs.get .rsp).toNat - 168 + 0x30) ((e.cpu.regs.get .rsp).toNat - 168 + 0x38)
      ((e.cpu.regs.get .rsp).toNat - 168 + 0x40) (nv (u64At m a.cursor)) (nv (u64At m (a.cursor + 8)))
      (nv (u64At m a.slot)) (nv (u64At m (a.slot + 16))) (nv (nd m a).kind) := by
    unfold five
    rw [mm15, mm14, mm13, mm12, mm11, mm10, mm9, mm8, mm7, mm6, mm5, mm4, mem3, w0, w1, w2, w3, w4]
  have fv := five_reads u0.mem ((e.cpu.regs.get .rsp).toNat - 168 + 0x20) ((e.cpu.regs.get .rsp).toNat - 168 + 0x28)
      ((e.cpu.regs.get .rsp).toNat - 168 + 0x30) ((e.cpu.regs.get .rsp).toNat - 168 + 0x38)
      ((e.cpu.regs.get .rsp).toNat - 168 + 0x40) (nv (u64At m a.cursor)) (nv (u64At m (a.cursor + 8)))
      (nv (u64At m a.slot)) (nv (u64At m (a.slot + 16))) (nv (nd m a).kind)
      (by omega) (by omega) (by omega) (by omega) (by omega)
  have sp20 : SP e + 0x20 = nv ((e.cpu.regs.get .rsp).toNat - 168 + 0x20) := by
    rw [show (0x20 : Val) = BitVec.ofNat 64 0x20 from rfl]; exact h.sp_eq _
  have sp28 : SP e + 0x28 = nv ((e.cpu.regs.get .rsp).toNat - 168 + 0x28) := by
    rw [show (0x28 : Val) = BitVec.ofNat 64 0x28 from rfl]; exact h.sp_eq _
  have sp30 : SP e + 0x30 = nv ((e.cpu.regs.get .rsp).toNat - 168 + 0x30) := by
    rw [show (0x30 : Val) = BitVec.ofNat 64 0x30 from rfl]; exact h.sp_eq _
  have sp38 : SP e + 0x38 = nv ((e.cpu.regs.get .rsp).toNat - 168 + 0x38) := by
    rw [show (0x38 : Val) = BitVec.ofNat 64 0x38 from rfl]; exact h.sp_eq _
  have sp40 : SP e + 0x40 = nv ((e.cpu.regs.get .rsp).toNat - 168 + 0x40) := by
    rw [show (0x40 : Val) = BitVec.ofNat 64 0x40 from rfl]; exact h.sp_eq _
  have m1w : ∀ x, (x = a.cursor ∨ x = a.cursor + 8) → (M1 e).readSize .q (nv x) = nv (u64At m x) := by
    intro x hx
    apply u64_read_local m (M1 e) x
    intro j hj
    have ns : ¬stack e (BitVec.ofNat 64 (x + j)) := by
      apply h.cursor_not_stack
      unfold Within
      rw [toNat_ofNat_lt (by omega)]
      omega
    rw [h.keep0_M1 _ ns, h.adm.memory]
  have fr : Fr e a s15 := by
    refine ⟨hs15.live, hs15.text, hs15.df, hs15.rsp, ?_, hs15.saved, ?_, ?_⟩
    · simp [rg15, rg14, rg13, rg12, rg11, rg10, rg9, rg8, rg7, rg6, rg5, rg4, rg3, rg2, rg1, Regs.get_set_ne,
        Regs.get_set_same, rcx0]
    · rw [m15, sp20, (fv.1), m1w a.cursor (Or.inl rfl)]
    · rw [m15, sp28, (fv.2.1), h.cur8, m1w (a.cursor + 8) (Or.inr rfl)]
  have core : Core e m a s15 := by
    refine ⟨fr, ?_, ?_, ?_, ?_, ?_⟩
    · simp [rg15, rg14, rg13, rg12, rg11, rg10, rg9, rg8, rg7, rg6, rg5, rg4, rg3, rg2, rg1, Regs.get_set_ne,
        Regs.get_set_same, rdi0]
    · simp [rg15, rg14, rg13, rg12, rg11, rg10, rg9, rg8, rg7, rg6, rg5, rg4, rg3, rg2, rg1, Regs.get_set_ne,
        Regs.get_set_same, rsi0]
    · rw [m15, sp30, fv.2.2.1] <;> rfl
    · rw [m15, sp38, fv.2.2.2.1] <;> rfl
    · rw [m15, sp40, fv.2.2.2.2]
  have c0 : CurAt e m a u0 (st0 m a) := by
    refine ⟨?_, ?_, ?_, fun p ns _ _ => hs0.off p ns, Ssz.Proofs.Reference.DecodeRequests.walkStoresIn_nil m a _ _⟩
    · show u64At u0.mem.read a.cursor = cursorPos m a.cursor
      unfold cursorPos
      apply u64At_congr'
      intro j hj
      apply hs0.off
      apply h.cursor_not_stack
      unfold Within addr
      rw [toNat_ofNat_lt (by omega)]
      omega
    · show u64At u0.mem.read (a.cursor + 8) = cursorNext m a.cursor % 2 ^ 64
      unfold cursorNext
      rw [Nat.mod_eq_of_lt (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt m (a.cursor + 8))]
      apply u64At_congr'
      intro j hj
      apply hs0.off
      apply h.cursor_not_stack
      unfold Within addr
      rw [toNat_ofNat_lt (by omega)]
      omega
    · intro _ p x hp
      simp [st0, Ssz.Proofs.Reference.DecodeWalk.lastStore] at hp
  have c15 : CurAt e m a s15 (st0 m a) :=
    h.curAt_stack h.regionOffStack c0 (fun p ns => by rw [hs15.off p ns, hs0.off p ns])
  have o1 := head_one_obs p1 hs0 pc0 i14_l
  have o2 := head_one_obs p2 hs1 pc1 i17_l
  have o3 := head_one_obs p3 hs2 pc2 i20_l
  have o4 := head_one_obs p4 hs3 pc3 i23_l
  have o5 := head_one_obs p5 hs4 pc4 i26_l
  have o6 := head_one_obs p6 hs5 pc5 i31_l
  have o7 := head_one_obs p7 hs6 pc6 i35_l
  have o8 := head_one_obs p8 hs7 pc7 i40_l
  have o9 := head_one_obs p9 hs8 pc8 i43_l
  have o10 := head_one_obs p10 hs9 pc9 i47_l
  have o11 := head_one_obs p11 hs10 pc10 i51_l
  have o12 := head_one_obs p12 hs11 pc11 i55_l
  have o13 := head_one_obs p13 hs12 pc12 i60_l
  have o14 := head_one_obs p14 hs13 pc13 i65_l
  have o15 := head_one_obs p15 hs14 pc14 i69_l
  have head2 := p1.append p2
  have obs2 := head_append_obs p1 p2 o1 o2
  have head3 := head2.append p3
  have obs3 := head_append_obs head2 p3 obs2 o3
  have head4 := head3.append p4
  have obs4 := head_append_obs head3 p4 obs3 o4
  have head5 := head4.append p5
  have obs5 := head_append_obs head4 p5 obs4 o5
  have head6 := head5.append p6
  have obs6 := head_append_obs head5 p6 obs5 o6
  have head7 := head6.append p7
  have obs7 := head_append_obs head6 p7 obs6 o7
  have head8 := head7.append p8
  have obs8 := head_append_obs head7 p8 obs7 o8
  have head9 := head8.append p9
  have obs9 := head_append_obs head8 p9 obs8 o9
  have head10 := head9.append p10
  have obs10 := head_append_obs head9 p10 obs9 o10
  have head11 := head10.append p11
  have obs11 := head_append_obs head10 p11 obs10 o11
  have head12 := head11.append p12
  have obs12 := head_append_obs head11 p12 obs11 o12
  have head13 := head12.append p13
  have obs13 := head_append_obs head12 p13 obs12 o13
  have head14 := head13.append p14
  have obs14 := head_append_obs head13 p14 obs13 o14
  have head15 := head14.append p15
  have obs15 := head_append_obs head14 p15 obs14 o15
  refine ⟨_, s15, head15, ⟨core, pc15,
    (by simp [rg15, rg14, rg13, rg12, rg11, rg10, rg9, rg8, Regs.get_set_ne, Regs.get_set_same] <;> rfl),
    (by simp [rg15, rg14, rg13, rg12, rg11, rg10, rg9, Regs.get_set_ne, Regs.get_set_same] <;> rfl),
    (by simp [rg15, rg14, rg13, rg12, rg11, rg10, Regs.get_set_ne, Regs.get_set_same] <;> rfl),
    (by simp [rg15, rg14, rg13, rg12, rg11, Regs.get_set_ne, Regs.get_set_same] <;> rfl),
    (by simp [rg15, rg14, Regs.get_set_ne, Regs.get_set_same]), c15⟩, ?_, ?_⟩
  · rw [obs15]
    simp [head74Access, accessList_append, accessList, accessOf_movReg, accessOf_load, accessOf_store,
      rcx3, rcx5, rdx7, rdx8, rdx9, rdx10, r12_13, hs4.rsp, hs6.rsp, hs11.rsp, hs12.rsp, hs14.rsp]
  · rw [obs15]
    rfl

/-- ENTER and the head give the continuation at 74. -/
theorem path_pro {SB : Bytes → Args → Nat} : PathPro SB := by
  intro e m a h j74
  obtain ⟨t₀, u₀, p₀, A⟩ := h.enter
  obtain ⟨t, u, p, H, _, _⟩ := h.head74 A
  exact j74 u 22 ⟨_, p₀.append p⟩ (by decide) H.core H.rip H.dst H.base H.scope H.form H.kind H.cursor

end Ssz.X86_64.ssz_decode_value
