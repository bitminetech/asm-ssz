import SszProofs.X86_64.ssz_decode_value.Equal
import SszProofs.X86_64.ssz_decode_value.Head

/-! The frame state of the body and label 280 (refusal: restore the cursor, offsets 2104 to
2121), to the exit at 2122.

- `Fr`: a state of the body: live, text loaded, DF clear, RSP = SP, R13 = cursor, the saved
  registers and the return slot (`Saved`), and the cursor words at entry in the locals
  `0x20` and `0x28` (copies of the entry memory `M1 e` at `cursor`).
- `KeepM`: off the stack and off `cursor`, memory is the entry memory (every refusal runs in
  measure mode: in write mode the walk accepts, `WriteOk`).
- `refuse`: from 2104 with RAX = the walk's refusal code, 4 steps to `Exit` with `Out`. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

/-- A state of the body. -/
structure Fr (e : Env) (a : Args) (u : Cpu) : Prop where
  live : u.ms = none
  text : TextLoaded e.link u.mem
  df : u.flags.df = false
  rsp : u.regs.get .rsp = SP e
  r13 : u.regs.get .r13 = nv a.cursor
  saved : Saved e u.mem
  pos0 : u.mem.readSize .q (SP e + 0x20) = (M1 e).readSize .q (nv a.cursor)
  next0 : u.mem.readSize .q (SP e + 0x28) = (M1 e).readSize .q (nv a.cursor + 0x8)

/-- Off the stack and off `cursor`, the entry memory. -/
def KeepM (e : Env) (m : Bytes) (a : Args) (M : Mem) : Prop :=
  ∀ p, ¬stack e p → ¬Within a.cursor 16 p → M.read p = m p

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem cursor_fits : a.cursor + 16 ≤ 2 ^ 64 := by
  obtain ⟨_, _, _, _, _, hcF, _⟩ := h.entry
  exact hcF

theorem cursor_readable (p : Address) (hp : Within a.cursor 16 p) : readable m a p :=
  Or.inr (Or.inr (Or.inl hp))

theorem cursor_not_stack (p : Address) (hp : Within a.cursor 16 p) : ¬stack e p :=
  h.readable_not_stack (h.cursor_readable p hp)

/-- A local of the frame at `SP + d` (`d + 8 ≤ 168`) is 8 stack bytes. -/
theorem stack_local (d : Nat) (hd : d + 8 ≤ 168) (j : Nat) (hj : j < 8) :
    stack e (SP e + BitVec.ofNat 64 d + BitVec.ofNat 64 j) := by
  have := h.room; have := h.big
  unfold SP
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
  apply h.stack_frame <;> rw [toNat_ofNat_lt (by omega)] <;> omega

/-- The bytes of the two cursor words. -/
theorem cursor_byte (d j : Nat) (hd : d = 0 ∨ d = 8) (hj : j < 8) :
    Within a.cursor 16 (nv a.cursor + BitVec.ofNat 64 d + BitVec.ofNat 64 j) := by
  have := h.cursor_fits
  rw [← BitVec.ofNat_add, ← BitVec.ofNat_add]
  unfold Within
  rw [toNat_ofNat_lt (by omega)]
  omega

/-- A stack byte lies off `cursor`. -/
theorem off_cursor (q : Val) (hq : stack e q) : q.toNat < a.cursor ∨ a.cursor + 16 ≤ q.toNat := by
  by_cases c : a.cursor ≤ q.toNat ∧ q.toNat < a.cursor + 16
  · exact absurd hq (h.cursor_not_stack q c)
  · omega

theorem cur_textApart (d : Nat) (hd : d ≤ 8) : TextApart e.link (nv (a.cursor + d)) := by
  have := h.cursor_fits
  exact textApart_nat _ _ (by omega) (fun p lo hi c => h.adm.dataApart p (Or.inl ⟨by omega, by omega⟩) c)

theorem cur8 : nv a.cursor + 0x8 = nv (a.cursor + 8) := by
  rw [show (0x8 : Val) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]

/-- A word of the frame after a store at a cursor word. -/
theorem local_after_store (M : Mem) (d : Nat) (hd : d ≤ 8) (v : Val) (c : Nat) (hc : c + 8 ≤ 168) :
    (M.writeSize .q (nv (a.cursor + d)) v).readSize .q (SP e + BitVec.ofNat 64 c) =
      M.readSize .q (SP e + BitVec.ofNat 64 c) := by
  have := h.cursor_fits
  apply load_congr
  intro k hk
  apply store_nat_outside _ _ (by omega)
  rcases h.off_cursor _ (h.stack_local c hc k hk) with x | x <;> omega

/-- The cursor bytes after the two stores of label 280 are the entry bytes. -/
theorem restore_bytes (M : Mem) (p : Address) (hp : Within a.cursor 16 p) :
    ((M.writeSize .q (nv a.cursor) ((M1 e).readSize .q (nv a.cursor))).writeSize .q (nv (a.cursor + 8))
      ((M1 e).readSize .q (nv (a.cursor + 8)))).read p = m p := by
  have cf := h.cursor_fits
  obtain ⟨lo, hi⟩ := hp
  have hpn : p = nv (a.cursor + (p.toNat - a.cursor)) := by
    apply BitVec.eq_of_toNat_eq; rw [toNat_ofNat_lt (by omega)]; omega
  have hm : (M1 e).read p = m p := by
    rw [h.keep0_M1 p (h.cursor_not_stack p ⟨lo, hi⟩), h.adm.memory]
  rw [← hm]
  by_cases k8 : p.toNat - a.cursor < 8
  · rw [store_nat_outside _ _ (by omega) _ _ (by omega), hpn]
    exact store_nat_copy _ _ _ _ _ k8
  · rw [hpn, show a.cursor + (p.toNat - a.cursor) = (a.cursor + 8) + (p.toNat - a.cursor - 8) by omega]
    exact store_nat_copy _ _ _ _ _ (by omega)

/-- Off `cursor`, the two stores of label 280 change nothing. -/
theorem restore_off (M : Mem) (p : Address) (hp : ¬Within a.cursor 16 p) (v w : Val) :
    ((M.writeSize .q (nv a.cursor) v).writeSize .q (nv (a.cursor + 8)) w).read p = M.read p := by
  have cf := h.cursor_fits
  unfold Within at hp
  rw [store_nat_outside _ _ (by omega) _ _ (by omega), store_nat_outside _ _ (by omega) _ _ (by omega)]

/-- Label 280 to the exit: the cursor words restored, RAX kept. -/
theorem refuse {u : Cpu} (hf : Fr e a u) (pc : u.rip = pcOf dv e.link 2104) (hk : KeepM e m a u.mem)
    {c : Nat} (hc : c < 2 ^ 64) (hrax : u.regs.get .rax = nv c) (hwk : walk m a = .error c) :
    ∃ tr t, DPiece e m a u t tr 4 ∧ Exit e t ∧ Out e m a t := by
  have room := h.room; have big := h.big
  have cf := h.cursor_fits
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ e.bound := by rw [h.depth_sp]; omega
  -- 2104: rcx := [SP + 0x20]
  have st1 := movLoad_step u hf.live .rcx .rsp 0x20 5
  have p1 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 2104 i2104 i2104_l u pc
    hf.live hf.text rfl rfl (by
      rw [show accessOf i2104 u = _ from accessOf_load u 5 .rcx .rsp 0x20]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left; rw [hf.rsp]; exact h.stack_local 0x20 (by omega) j hj)
    (by rw [hf.rsp]; exact dsp)
  generalize hs1 : X86.step i2104 u = s1 at p1 st1
  have l1 : s1.ms = none := by rw [st1]; exact hf.live
  have r1 : s1.rip = pcOf dv e.link 2109 := by rw [st1]; show u.rip + _ = _; rw [pc, pcOf_next]
  have m1 : s1.mem = u.mem := by rw [st1]
  have sp1 : s1.regs.get .rsp = SP e := by rw [st1]; simp [Regs.get_set_ne, hf.rsp]
  have c1 : s1.regs.get .r13 = nv a.cursor := by rw [st1]; simp [Regs.get_set_ne, hf.r13]
  have x1 : s1.regs.get .rcx = (M1 e).readSize .q (nv a.cursor) := by
    rw [st1]; simp only [Regs.get_set_same, hf.rsp]; exact hf.pos0
  have a1 : s1.regs.get .rax = nv c := by rw [st1]; simp [Regs.get_set_ne, hrax]
  -- 2109: [cursor] := rcx
  have st2 := movStore_step s1 l1 .rcx .r13 0x0 4
  have p2 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 2109 i2109 i2109_l s1 r1
    l1 (by rw [m1]; exact hf.text) rfl rfl (by
      rw [show accessOf i2109 s1 = _ from accessOf_store s1 4 .r13 .rcx 0x0]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      right; right
      show writableW m a _
      left; rw [c1]; exact h.cursor_byte 0 j (Or.inl rfl) hj)
    (by rw [sp1]; exact dsp)
  generalize hs2 : X86.step i2109 s1 = s2 at p2 st2
  have l2 : s2.ms = none := by rw [st2]; exact l1
  have r2 : s2.rip = pcOf dv e.link 2113 := by rw [st2]; show s1.rip + _ = _; rw [r1, pcOf_next]
  have m2 : s2.mem = u.mem.writeSize .q (nv (a.cursor + 0)) ((M1 e).readSize .q (nv a.cursor)) := by
    rw [st2]; simp only [c1, x1, m1, Nat.add_zero]
    congr 1; bv_omega
  have sp2 : s2.regs.get .rsp = SP e := by rw [st2]; exact sp1
  have c2 : s2.regs.get .r13 = nv a.cursor := by rw [st2]; exact c1
  have a2 : s2.regs.get .rax = nv c := by rw [st2]; exact a1
  -- 2113: rcx := [SP + 0x28]
  have st3 := movLoad_step s2 l2 .rcx .rsp 0x28 5
  have p3 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 2113 i2113 i2113_l s2 r2
    l2 (by rw [m2]; exact (textLoaded_store (h.cur_textApart 0 (by omega))).mpr hf.text) rfl rfl (by
      rw [show accessOf i2113 s2 = _ from accessOf_load s2 5 .rcx .rsp 0x28]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left; rw [sp2]; exact h.stack_local 0x28 (by omega) j hj)
    (by rw [sp2]; exact dsp)
  generalize hs3 : X86.step i2113 s2 = s3 at p3 st3
  have l3 : s3.ms = none := by rw [st3]; exact l2
  have r3 : s3.rip = pcOf dv e.link 2118 := by rw [st3]; show s2.rip + _ = _; rw [r2, pcOf_next]
  have m3 : s3.mem = s2.mem := by rw [st3]
  have sp3 : s3.regs.get .rsp = SP e := by rw [st3]; simp [Regs.get_set_ne, sp2]
  have c3 : s3.regs.get .r13 = nv a.cursor := by rw [st3]; simp [Regs.get_set_ne, c2]
  have a3 : s3.regs.get .rax = nv c := by rw [st3]; simp [Regs.get_set_ne, a2]
  have x3 : s3.regs.get .rcx = (M1 e).readSize .q (nv a.cursor + 0x8) := by
    rw [st3]; simp only [Regs.get_set_same, sp2]
    rw [m2, show (0x28 : Val) = BitVec.ofNat 64 0x28 from rfl, h.local_after_store _ 0 (by omega) _ 0x28 (by omega)]
    exact hf.next0
  -- 2118: [cursor + 8] := rcx
  have st4 := movStore_step s3 l3 .rcx .r13 0x8 4
  have p4 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 2118 i2118 i2118_l s3 r3
    l3 (by rw [m3, m2]; exact (textLoaded_store (h.cur_textApart 0 (by omega))).mpr hf.text) rfl rfl (by
      rw [show accessOf i2118 s3 = _ from accessOf_store s3 4 .r13 .rcx 0x8]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      right; right
      show writableW m a _
      left; rw [c3]; exact h.cursor_byte 8 j (Or.inr rfl) hj)
    (by rw [sp3]; exact dsp)
  generalize hs4 : X86.step i2118 s3 = t at p4 st4
  have m4 : t.mem = (u.mem.writeSize .q (nv (a.cursor + 0)) ((M1 e).readSize .q (nv a.cursor))).writeSize .q
      (nv (a.cursor + 8)) ((M1 e).readSize .q (nv (a.cursor + 8))) := by
    rw [st4]; simp only [c3, x3, m3, m2, h.cur8]
  rw [Nat.add_zero] at m4
  have a4 : t.regs.get .rax = nv c := by rw [st4]; exact a3
  have l4 : t.ms = none := by rw [st4]; exact l3
  have pc4 : t.rip = pcOf dv e.link 2122 := by rw [st4]; show s3.rip + _ = _; rw [r3, pcOf_next]
  have sp4 : t.regs.get .rsp = SP e := by rw [st4]; exact sp3
  have df4 : t.flags.df = false := by
    rw [st4, st3, st2, st1]; exact hf.df
  have tx4 : TextLoaded e.link t.mem := by
    rw [m4, textLoaded_store (h.cur_textApart 8 (by omega)),
      textLoaded_store (by have := h.cur_textApart 0 (by omega); rwa [Nat.add_zero] at this)]
    exact hf.text
  have sv4 : Saved e t.mem := by
    intro p lo hi
    rw [m4, h.restore_off _ p ?_]
    · exact hf.saved p lo hi
    · intro w
      exact h.cursor_not_stack p w (h.stack_frame p (by omega) hi)
  refine ⟨_, t, (((p1.append p2).append p3).append p4).congr rfl rfl, ⟨l4, tx4, df4, pc4, sp4, sv4⟩, ?_, ?_, ?_⟩
  · unfold resultW; rw [hwk]
    show (t.regs.get .rax).toNat = c
    rw [a4]; exact toNat_ofNat_lt hc
  · intro p nw ns
    have nc : ¬Within a.cursor 16 p := fun w => nw (Or.inl w)
    show t.mem.read p = m p
    rw [m4, h.restore_off _ p nc]
    exact hk p ns nc
  · intro _ p hp
    show t.mem.read p = m p
    rw [m4]; exact h.restore_bytes _ p hp

end Setup

end Ssz.X86_64.ssz_decode_value
