import SszProofs.X86_64.ssz_decode_value.DecodePubSequenceInit

/-! The sequence loop's checked instruction pieces from their local label facts. -/
namespace Ssz.X86_64.ssz_decode_value

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)

structure TracePoint (e : Env) (m : Bytes) (a : Args) (u : Cpu) (j : Nat) (s : DState) : Prop where
  core : Core e m a u
  cur : CurAt e m a u s
  rip : u.rip = pcOf dv e.link j

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- An instruction that leaves the memory alone. -/
theorem piece_adv {s : Cpu} {j : Nat} {st : DState} (g : TracePoint e m a s j st) {i : Instr}
    (ok : listed dv j [i] = true) (nr : Crypto.X86_64.isReturn i = false) (nc : isCall i = false)
    (safe : SafeAcc e (Allowed m a) (accessOf i s)) {R : Regs} {F : Flags} {O : Oracle}
    (hst : X86.step i s = {s with regs := R, rip := s.rip + BitVec.ofNat 64 i.len, flags := F, oracle := O})
    (hk : ∀ x, (x = .rsp ∨ x = .r13 ∨ x = .rbx ∨ x = .r12) → R.get x = s.regs.get x)
    (hdf : F.df = s.flags.df) :
    ∃ s', DPiece e m a s s' [(s.rip, i)] 1 ∧ TracePoint e m a s' (j + i.len) st ∧ s'.regs = R ∧ s'.mem = s.mem ∧ s'.flags = F := by
  have hc := g.core
  have p := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member j i ok s g.rip hc.fr.live
    hc.fr.text nr nc safe (by rw [hc.fr.rsp]; exact h.dsp)
  rw [hst] at p
  have df : ({s with regs := R, rip := s.rip + BitVec.ofNat 64 i.len, flags := F, oracle := O} : Cpu).flags.df = false := by
    show F.df = false; rw [hdf]; exact hc.fr.df
  refine ⟨_, p, ⟨Core.same hc rfl hc.fr.live df (hk _ (Or.inl rfl)) (hk _ (Or.inr (Or.inl rfl)))
    (hk _ (Or.inr (Or.inr (Or.inl rfl)))) (hk _ (Or.inr (Or.inr (Or.inr rfl)))), CurAt.same g.cur rfl, ?_⟩,
    rfl, rfl, rfl⟩
  show s.rip + BitVec.ofNat 64 i.len = _
  rw [g.rip, pcOf_next]

/-- A conditional jump, taken. -/
theorem piece_jt {s : Cpu} {j : Nat} {st : DState} (g : TracePoint e m a s j st) {c : Cc} {d : Val} {len : Nat}
    (ok : listed dv j [⟨.jcc c d, len⟩] = true) (T : Nat) (hT : T < 2164)
    (target : BitVec.ofNat 64 (dv.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (dv.offset + T))
    (hc : c.eval s.flags = true) :
    DPiece e m a s {s with rip := pcOf dv e.link T} [(s.rip, ⟨.jcc c d, len⟩)] 1 ∧
      TracePoint e m a {s with rip := pcOf dv e.link T} T st := by
  have co := g.core
  have p := jcc_taken_piece (m := m) (a := a) j c d len ok T hT target s g.rip co.fr.live co.fr.text hc
    (by rw [co.fr.rsp]; exact h.dsp) h.adm.valid
  exact ⟨p, ⟨Core.same co rfl co.fr.live co.fr.df rfl rfl rfl rfl, CurAt.same g.cur rfl, rfl⟩⟩

/-- A conditional jump, not taken. -/
theorem piece_jf {s : Cpu} {j : Nat} {st : DState} (g : TracePoint e m a s j st) {c : Cc} {d : Val} {len : Nat}
    (ok : listed dv j [⟨.jcc c d, len⟩] = true) (hc : c.eval s.flags = false) :
    DPiece e m a s {s with rip := pcOf dv e.link (j + len)} [(s.rip, ⟨.jcc c d, len⟩)] 1 ∧
      TracePoint e m a {s with rip := pcOf dv e.link (j + len)} (j + len) st := by
  have co := g.core
  have p := jcc_fall_piece (m := m) (a := a) j c d len ok s g.rip co.fr.live co.fr.text hc
    (by rw [co.fr.rsp]; exact h.dsp)
  exact ⟨p, ⟨Core.same co rfl co.fr.live co.fr.df rfl rfl rfl rfl, CurAt.same g.cur rfl, rfl⟩⟩

/-- An unconditional jump. -/
theorem piece_jm {s : Cpu} {j : Nat} {st : DState} (g : TracePoint e m a s j st) {d : Val} {len : Nat}
    (ok : listed dv j [⟨.jmp (.rel d), len⟩] = true) (T : Nat) (hT : T < 2164)
    (target : BitVec.ofNat 64 (dv.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (dv.offset + T)) :
    DPiece e m a s {s with rip := pcOf dv e.link T} [(s.rip, ⟨.jmp (.rel d), len⟩)] 1 ∧
      TracePoint e m a {s with rip := pcOf dv e.link T} T st := by
  have co := g.core
  have p := jmp_piece (m := m) (a := a) j d len ok T hT target s g.rip co.fr.live co.fr.text
    (by rw [co.fr.rsp]; exact h.dsp) h.adm.valid
  exact ⟨p, ⟨Core.same co rfl co.fr.live co.fr.df rfl rfl rfl rfl, CurAt.same g.cur rfl, rfl⟩⟩

/-- An 8-byte store to the local at `SP + d` (the instruction's accesses are all at it). -/
theorem piece_advS {s : Cpu} {j : Nat} {st : DState} (g : TracePoint e m a s j st) (rs : RegionOffStack e m a) {i : Instr}
    (ok : listed dv j [i] = true) (nr : Crypto.X86_64.isReturn i = false) (nc : isCall i = false)
    (d : Nat) (hd : d + 8 ≤ 0x20 ∨ 0x48 ≤ d ∧ d + 8 ≤ 0x78) {A w : Val} (hA : A = nv (rE e - 168 + d))
    (hacc : ∀ acc ∈ accessOf i s, acc.address = A ∧ acc.bytes = 8) {F : Flags}
    (hst : X86.step i s = {s with rip := s.rip + BitVec.ofNat 64 i.len, flags := F, mem := s.mem.writeSize .q A w})
    (hdf : F.df = s.flags.df) :
    ∃ s', DPiece e m a s s' [(s.rip, i)] 1 ∧ TracePoint e m a s' (j + i.len) st ∧ s'.regs = s.regs ∧ s'.flags = F ∧ lw e s' d = w ∧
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
  subst hA
  have FF := h.frame_store (u := s) (v := {s with mem := s.mem.writeSize .q (nv (rE e - 168 + d)) w}) d hd w rfl
  have tx : TextLoaded e.link (s.mem.writeSize .q (nv (rE e - 168 + d)) w) :=
    (textLoaded_store (h.textApart_stack _ (by omega) (by omega))).mpr hc.fr.text
  have df : ({s with rip := s.rip + BitVec.ofNat 64 i.len, flags := F, mem := s.mem.writeSize .q (nv (rE e - 168 + d)) w}
      : Cpu).flags.df = false := by
    show F.df = false; rw [hdf]; exact hc.fr.df
  refine ⟨_, p, ⟨h.core_keep hc hc.fr.live df rfl rfl rfl rfl tx ?_ ?_, h.curAt_stack rs g.cur ?_, ?_⟩, rfl, rfl,
    FF.2.2.1, fun c hc1 hc2 => FF.2.1 c hc1 hc2⟩
  · intro c hc'
    exact FF.2.1 c (by rcases hc' with rfl | rfl | rfl | rfl | rfl <;> omega)
      (by rcases hc' with rfl | rfl | rfl | rfl | rfl <;> omega)
  · intro q hq _; exact FF.2.2.2 q hq
  · exact FF.1
  · show s.rip + BitVec.ofNat 64 i.len = _
    rw [g.rip, pcOf_next]

/-- A word of a node record, read through a register holding the node's address. -/
theorem piece_rdN {s : Cpu} {j : Nat} {st : DState} (g : TracePoint e m a s j st) {jn : Nat} (hj : jn < (D m a).nodesCount)
    {b : Val} (hb : b = nv ((D m a).nodeAddr jn)) (k : Nat) (hk : k + 8 ≤ 72) :
    SafeAcc e (Allowed m a) [⟨false, b + BitVec.ofNat 64 k, 8⟩] ∧
      s.mem.readSize .q (b + BitVec.ofNat 64 k) = nv (u64At m ((D m a).nodeAddr jn + k)) := by
  refine ⟨h.sf1 (fun i hi => Or.inr (Or.inr (allowed_rd (Or.inl ?_)))), ?_⟩
  · rw [hb]
    rw [show nv ((D m a).nodeAddr jn) + BitVec.ofNat 64 k + BitVec.ofNat 64 i =
      nv ((D m a).nodeAddr jn + k) + BitVec.ofNat 64 i by rw [← BitVec.ofNat_add]]
    exact h.node_safe hj k hk i hi
  · rw [hb, ← BitVec.ofNat_add]
    exact h.node_word g.cur hj k hk

end Setup

end Ssz.X86_64.ssz_decode_value
