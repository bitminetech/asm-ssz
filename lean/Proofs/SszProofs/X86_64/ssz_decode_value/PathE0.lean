import SszProofs.X86_64.ssz_decode_value.PathD
import SszProofs.X86_64.ssz_decode_value.PathC4

/-! Group (e) on x86-64, the engine: one instruction at a time with a short proof.

- `Gd e m a s n j st`: a state of the body at offset `j` after `n` steps from the entry, with
  the facts of every label (`Core`), the cursor words of the walk state `st` (`CurAt`).
- `Setup.adv`: an instruction that leaves the memory alone (registers and flags change): `Gd`
  at the next offset. `Setup.advS`: an 8-byte store to a local of the frame. `Setup.jt`,
  `Setup.jf`, `Setup.jm`: a taken or a fall-through conditional jump, a jump.
- `lw e s c`: the local word at `SP + c`.
- `Setup.refuse_at`: a refusal block (`mov $code, %eax; jmp 2131`) to `Fin`. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Crypto.ARM64.Imported (DataAccess)

/-- The local word at `SP + c`. -/
abbrev lw (e : Env) (s : Cpu) (c : Nat) : Val := s.mem.readSize .q (nv (rE e - 168 + c))

/-- A state of the body at offset `j` after `n` steps. -/
structure Gd (e : Env) (m : Bytes) (a : Args) (s : Cpu) (n j : Nat) (st : DState) : Prop where
  reach : Reach e m a s n
  core : Core e m a s
  cur : CurAt e m a s st
  rip : s.rip = pcOf dv e.link j

theorem keepR (dst : GPR) (hd : dst ≠ .rsp ∧ dst ≠ .r13 ∧ dst ≠ .rbx ∧ dst ≠ .r12) (R : Regs) (v : Val) :
    ∀ x, (x = .rsp ∨ x = .r13 ∨ x = .rbx ∨ x = .r12) → (R.set dst v).get x = R.get x := by
  intro x hx
  apply Regs.get_set_ne
  rcases hx with rfl | rfl | rfl | rfl
  · exact hd.1
  · exact hd.2.1
  · exact hd.2.2.1
  · exact hd.2.2.2

theorem keepR0 (R : Regs) : ∀ x, (x = .rsp ∨ x = .r13 ∨ x = .rbx ∨ x = .r12) → R.get x = R.get x := fun _ _ => rfl

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- An instruction that leaves the memory alone. -/
theorem adv {s : Cpu} {n j : Nat} {st : DState} (g : Gd e m a s n j st) {i : Instr}
    (ok : listed dv j [i] = true) (nr : Crypto.X86_64.isReturn i = false) (nc : isCall i = false)
    (safe : SafeAcc e (Allowed m a) (accessOf i s)) {R : Regs} {F : Flags} {O : Oracle}
    (hst : X86.step i s = {s with regs := R, rip := s.rip + BitVec.ofNat 64 i.len, flags := F, oracle := O})
    (hk : ∀ x, (x = .rsp ∨ x = .r13 ∨ x = .rbx ∨ x = .r12) → R.get x = s.regs.get x)
    (hdf : F.df = s.flags.df) :
    ∃ s', Gd e m a s' (n + 1) (j + i.len) st ∧ s'.regs = R ∧ s'.mem = s.mem ∧ s'.flags = F := by
  have hc := g.core
  have p := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member j i ok s g.rip hc.fr.live
    hc.fr.text nr nc safe (by rw [hc.fr.rsp]; exact h.dsp)
  rw [hst] at p
  have R1 := g.reach.append p
  have df : ({s with regs := R, rip := s.rip + BitVec.ofNat 64 i.len, flags := F, oracle := O} : Cpu).flags.df = false := by
    show F.df = false; rw [hdf]; exact hc.fr.df
  refine ⟨_, ⟨R1, Core.same hc rfl hc.fr.live df (hk _ (Or.inl rfl)) (hk _ (Or.inr (Or.inl rfl)))
    (hk _ (Or.inr (Or.inr (Or.inl rfl)))) (hk _ (Or.inr (Or.inr (Or.inr rfl)))), CurAt.same g.cur rfl, ?_⟩,
    rfl, rfl, rfl⟩
  show s.rip + BitVec.ofNat 64 i.len = _
  rw [g.rip, pcOf_next]

/-- A conditional jump, taken. -/
theorem jt {s : Cpu} {n j : Nat} {st : DState} (g : Gd e m a s n j st) {c : Cc} {d : Val} {len : Nat}
    (ok : listed dv j [⟨.jcc c d, len⟩] = true) (T : Nat) (hT : T < 2164)
    (target : BitVec.ofNat 64 (dv.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (dv.offset + T))
    (hc : c.eval s.flags = true) : Gd e m a {s with rip := pcOf dv e.link T} (n + 1) T st := by
  have co := g.core
  have p := jcc_taken_piece (m := m) (a := a) j c d len ok T hT target s g.rip co.fr.live co.fr.text hc
    (by rw [co.fr.rsp]; exact h.dsp) h.adm.valid
  have R1 := g.reach.append p
  exact ⟨R1, Core.same co rfl co.fr.live co.fr.df rfl rfl rfl rfl, CurAt.same g.cur rfl, rfl⟩

/-- A conditional jump, not taken. -/
theorem jf {s : Cpu} {n j : Nat} {st : DState} (g : Gd e m a s n j st) {c : Cc} {d : Val} {len : Nat}
    (ok : listed dv j [⟨.jcc c d, len⟩] = true) (hc : c.eval s.flags = false) :
    Gd e m a {s with rip := pcOf dv e.link (j + len)} (n + 1) (j + len) st := by
  have co := g.core
  have p := jcc_fall_piece (m := m) (a := a) j c d len ok s g.rip co.fr.live co.fr.text hc
    (by rw [co.fr.rsp]; exact h.dsp)
  have R1 := g.reach.append p
  exact ⟨R1, Core.same co rfl co.fr.live co.fr.df rfl rfl rfl rfl, CurAt.same g.cur rfl, rfl⟩

/-- An unconditional jump. -/
theorem jm {s : Cpu} {n j : Nat} {st : DState} (g : Gd e m a s n j st) {d : Val} {len : Nat}
    (ok : listed dv j [⟨.jmp (.rel d), len⟩] = true) (T : Nat) (hT : T < 2164)
    (target : BitVec.ofNat 64 (dv.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (dv.offset + T)) :
    Gd e m a {s with rip := pcOf dv e.link T} (n + 1) T st := by
  have co := g.core
  have p := jmp_piece (m := m) (a := a) j d len ok T hT target s g.rip co.fr.live co.fr.text
    (by rw [co.fr.rsp]; exact h.dsp) h.adm.valid
  have R1 := g.reach.append p
  exact ⟨R1, Core.same co rfl co.fr.live co.fr.df rfl rfl rfl rfl, CurAt.same g.cur rfl, rfl⟩

theorem rsp_add {s : Cpu} (co : Core e m a s) (d : Nat) : s.regs.get .rsp + BitVec.ofNat 64 d = nv (rE e - 168 + d) := by
  rw [co.fr.rsp]; exact h.sp_add d

/-- An 8-byte store to the local at `SP + d` (the instruction's accesses are all at it). -/
theorem advS {s : Cpu} {n j : Nat} {st : DState} (g : Gd e m a s n j st) (rs : RegionOffStack e m a) {i : Instr}
    (ok : listed dv j [i] = true) (nr : Crypto.X86_64.isReturn i = false) (nc : isCall i = false)
    (d : Nat) (hd : d + 8 ≤ 0x20 ∨ 0x48 ≤ d ∧ d + 8 ≤ 0x78) {A w : Val} (hA : A = nv (rE e - 168 + d))
    (hacc : ∀ acc ∈ accessOf i s, acc.address = A ∧ acc.bytes = 8) {F : Flags}
    (hst : X86.step i s = {s with rip := s.rip + BitVec.ofNat 64 i.len, flags := F, mem := s.mem.writeSize .q A w})
    (hdf : F.df = s.flags.df) :
    ∃ s', Gd e m a s' (n + 1) (j + i.len) st ∧ s'.regs = s.regs ∧ s'.flags = F ∧ lw e s' d = w ∧
      (∀ c, c + 8 ≤ 176 → (c + 8 ≤ d ∨ d + 8 ≤ c) → lw e s' c = lw e s c) := by
  have hc := g.core
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  have p := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member j i ok s g.rip hc.fr.live
    hc.fr.text nr nc (by
      intro acc hacc' k hk
      obtain ⟨ha, hb⟩ := hacc acc hacc'
      have hk8 : k < 8 := by omega
      left
      rw [ha, hA]
      rw [show nv (rE e - 168 + d) + BitVec.ofNat 64 k = nv (rE e - 168 + d + k) by rw [← BitVec.ofNat_add]]
      exact h.stack_nat _ (by omega) (by omega)) (by rw [hc.fr.rsp]; exact h.dsp)
  rw [hst] at p
  have R1 := g.reach.append p
  subst hA
  have FF := h.frame_store (u := s) (v := {s with mem := s.mem.writeSize .q (nv (rE e - 168 + d)) w}) d hd w rfl
  have tx : TextLoaded e.link (s.mem.writeSize .q (nv (rE e - 168 + d)) w) :=
    (textLoaded_store (h.textApart_stack _ (by omega) (by omega))).mpr hc.fr.text
  have df : ({s with rip := s.rip + BitVec.ofNat 64 i.len, flags := F, mem := s.mem.writeSize .q (nv (rE e - 168 + d)) w}
      : Cpu).flags.df = false := by
    show F.df = false; rw [hdf]; exact hc.fr.df
  refine ⟨_, ⟨R1, h.core_keep hc hc.fr.live df rfl rfl rfl rfl tx ?_ ?_, h.curAt_stack rs g.cur ?_, ?_⟩, rfl, rfl,
    FF.2.2.1, fun c hc1 hc2 => FF.2.1 c hc1 hc2⟩
  · intro c hc'
    exact FF.2.1 c (by rcases hc' with rfl | rfl | rfl | rfl | rfl <;> omega)
      (by rcases hc' with rfl | rfl | rfl | rfl | rfl <;> omega)
  · intro q hq _; exact FF.2.2.2 q hq
  · exact FF.1
  · show s.rip + BitVec.ofNat 64 i.len = _
    rw [g.rip, pcOf_next]

/-- A refusal block `mov $c, %eax; jmp 2131`: `Fin`, from a refusal of the walk. -/
theorem refuse_at {SB : Bytes → Args → Nat} {s : Cpu} {n J : Nat} {st : DState} (g : Gd e m a s n J st)
    {c : Nat} (hc : c < 2 ^ 32) (hv : BitVec.ofNat 64 c &&& Size.d.mask &&& Size.d.mask = nv c) {d : Val}
    (ok1 : listed dv J [⟨.mov .d (.reg .rax) (.imm (BitVec.ofNat 64 c)), 5⟩] = true)
    (ok2 : listed dv (J + 5) [⟨.jmp (.rel d), 2⟩] = true)
    (target : BitVec.ofNat 64 (dv.offset + (J + 5)) + BitVec.ofNat 64 2 + d = BitVec.ofNat 64 (dv.offset + 2131))
    (hn : n + 14 ≤ SB m a) (hwk : walk m a = .error c) : Fin SB e m a := by
  have co := g.core
  have st1 := Ssz.X86_64.ssz_get_generalized_index.movImmD_step s co.fr.live .rax (BitVec.ofNat 64 c) 5
  have g1 := h.adv g ok1 rfl rfl (by
    rw [show accessOf ⟨.mov .d (.reg .rax) (.imm (BitVec.ofNat 64 c)), 5⟩ s = [] from by
      simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]]
    exact safeAcc_nil _ _) st1 (keepR .rax (by decide) _ _) rfl
  obtain ⟨s1, g1, rg1, mm1, ff1⟩ := g1
  have g2 := h.jm g1 ok2 2131 (by decide) target
  have co2 := g2.core
  have hw0 : writes m a = false := by
    cases hw : writes m a
    · rfl
    · obtain ⟨r', hr', _⟩ := Ssz.Proofs.Reference.DecodeEntry3.walk_of_write m a h.entry hw
      rw [← walk_eq, hwk] at hr'; cases hr'
  refine refuse_fin h g2.reach (by omega) co2.fr rfl ?_ (by omega) ?_ hwk
  · exact g2.cur.keepM hw0
  · show s1.regs.get .rax = _
    rw [rg1, Regs.get_set_same]
    exact hv

end Setup

end Ssz.X86_64.ssz_decode_value
