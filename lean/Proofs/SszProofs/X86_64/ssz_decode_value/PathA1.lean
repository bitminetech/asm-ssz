import SszProofs.X86_64.ssz_decode_value.PathA0

/-! Group (a) on x86-64, part 1: one-instruction pieces with the facts of a label.

- `pa_hg`: a register write other than RSP, R12, R13, RBX keeps those four.
- `Setup.pa_load`: `mov (base + k), dst` of a word whose bytes the call may read: a piece, `Core`
  kept, RIP moved on, the register file with `dst` replaced.
- `Setup.pa_store_cur`: `mov src, (R13 + d)` (a cursor word).
- `Setup.pa_regstep`: an instruction that changes one register and reads no memory.
- `Setup.pa_cj_taken`, `Setup.pa_cj_fall`: a flag-setting instruction without memory access and
  the following conditional jump (2 steps), registers and memory kept.
- `Setup.pa_refuse`: a refusal block (`mov $c, %eax`, `jmp 2131`) to `Fin`.
- Reads of the node record, the `Ctx` and the cursor words at a label. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Crypto.ARM64.Imported (DataAccess)

theorem pa_hg {R : Regs} {dst : GPR} {v : Val} (hd : dst ≠ GPR.rsp ∧ dst ≠ GPR.r12 ∧ dst ≠ GPR.r13 ∧ dst ≠ GPR.rbx) :
    ∀ g, (g = GPR.rsp ∨ g = GPR.r12 ∨ g = GPR.r13 ∨ g = GPR.rbx) → (R.set dst v).get g = R.get g := by
  intro g hg
  rcases hg with rfl | rfl | rfl | rfl
  · exact Regs.get_set_ne _ _ _ _ hd.1
  · exact Regs.get_set_ne _ _ _ _ hd.2.1
  · exact Regs.get_set_ne _ _ _ _ hd.2.2.1
  · exact Regs.get_set_ne _ _ _ _ hd.2.2.2

namespace Machine
variable (s : Cpu) (len : Nat)

theorem accessOf_cmpMIb (b : GPR) (d imm : Val) :
    accessOf ⟨.bin .cmp .b (.mem {base := some b, disp := d}) (.imm imm), len⟩ s = [⟨false, s.regs.get b + d, 1⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset, Size.bytes]

theorem accessOf_movzxb (b : GPR) (d : Val) :
    accessOf ⟨.movx .zero .d .b .rax (.mem {base := some b, disp := d}), len⟩ s = [⟨false, s.regs.get b + d, 1⟩] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses, Ea.addr, Ea.offset, Size.bytes]

end Machine

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem pa_load {u : Cpu} (hc : Core e m a u) {j len : Nat} {dst base : GPR} {X k V : Nat}
    (ok : listed dv j [⟨.mov .q (.reg dst) (.mem {base := some base, disp := BitVec.ofNat 64 k}), len⟩] = true)
    (pc : u.rip = pcOf dv e.link j) (hd : dst ≠ GPR.rsp ∧ dst ≠ GPR.r12 ∧ dst ≠ GPR.r13 ∧ dst ≠ GPR.rbx)
    (hb : u.regs.get base = nv X)
    (safe : ∀ i < 8, Allowed m a false (nv (X + k) + BitVec.ofNat 64 i))
    (hv : u.mem.readSize .q (nv (X + k)) = nv V) :
    ∃ tr s, DPiece e m a u s tr 1 ∧ Core e m a s ∧ s.mem = u.mem ∧ s.rip = pcOf dv e.link (j + len) ∧
      s.regs = u.regs.set dst (nv V) := by
  have st := movLoad_step u hc.fr.live dst base (BitVec.ofNat 64 k) len
  have hadr : u.regs.get base + BitVec.ofNat 64 k = nv (X + k) := by rw [hb, ← BitVec.ofNat_add]
  rw [hadr, hv] at st
  obtain ⟨tr, p, C⟩ := h.pa_gstep hc ok pc rfl rfl (by
      rw [accessOf_load u len dst base (BitVec.ofNat 64 k), hadr]
      intro acc hacc i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      right; right
      exact safe i hi)
    (by rw [st]) (by rw [st]; exact hc.fr.live) (by intro g hg; rw [st]; exact pa_hg hd g hg)
  exact ⟨tr, _, p, C, by rw [st], by rw [st]; show u.rip + _ = _; rw [pc, pcOf_next], by rw [st]⟩

theorem pa_store_cur {u : Cpu} (hc : Core e m a u) {j len : Nat} {src : GPR} {d : Nat} (hd : d = 0 ∨ d = 8)
    (ok : listed dv j [⟨.mov .q (.mem {base := some .r13, disp := BitVec.ofNat 64 d}) (.reg src), len⟩] = true)
    (pc : u.rip = pcOf dv e.link j) :
    ∃ tr s, DPiece e m a u s tr 1 ∧ Core e m a s ∧ s.rip = pcOf dv e.link (j + len) ∧ s.regs = u.regs ∧
      s.mem = u.mem.writeSize .q (nv (a.cursor + d)) (u.regs.get src) := by
  have st := movStore_step u hc.fr.live src .r13 (BitVec.ofNat 64 d) len
  have hadr : u.regs.get .r13 + BitVec.ofNat 64 d = nv (a.cursor + d) := by rw [hc.fr.r13, ← BitVec.ofNat_add]
  rw [hadr] at st
  have p := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member j _ ok u pc hc.fr.live
    hc.fr.text rfl rfl (by
      rw [accessOf_store u len .r13 src (BitVec.ofNat 64 d)]
      intro acc hacc i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      right; right
      apply allowed_wr
      left
      simp only
      rw [hc.fr.r13]
      exact h.cursor_byte d i hd hi)
    (by rw [hc.fr.rsp]; exact h.dsp)
  rw [st] at p
  refine ⟨_, _, p, ?_, by show u.rip + _ = _; rw [pc, pcOf_next], rfl, rfl⟩
  exact h.pa_core_cur hc d hd _ rfl hc.fr.live (by rw [p.run.df]; exact hc.fr.df) rfl rfl rfl rfl

theorem pa_regstep {u : Cpu} (hc : Core e m a u) {j len : Nat} {i : Instr} (ok : listed dv j [i] = true)
    (pc : u.rip = pcOf dv e.link j) (hr : Crypto.X86_64.isReturn i = false) (hcl : isCall i = false)
    (hacc : accessOf i u = []) {dst : GPR} (hd : dst ≠ GPR.rsp ∧ dst ≠ GPR.r12 ∧ dst ≠ GPR.r13 ∧ dst ≠ GPR.rbx)
    {v : Val} (hs : (X86.step i u).regs = u.regs.set dst v)
    (hrip : (X86.step i u).rip = pcOf dv e.link (j + len)) (hm : (X86.step i u).mem = u.mem)
    (hl : (X86.step i u).ms = none) :
    ∃ tr s, DPiece e m a u s tr 1 ∧ Core e m a s ∧ s.mem = u.mem ∧ s.rip = pcOf dv e.link (j + len) ∧
      s.regs = u.regs.set dst v ∧ s = X86.step i u := by
  obtain ⟨tr, p, C⟩ := h.pa_gstep hc ok pc hr hcl (by rw [hacc]; exact safeAcc_nil _ _) hm hl
    (by intro g hg; rw [hs]; exact pa_hg hd g hg)
  exact ⟨tr, _, p, C, hm, hrip, hs, rfl⟩

theorem pa_cj_taken {u : Cpu} (hc : Core e m a u) {j len1 : Nat} {i1 : Instr} (ok1 : listed dv j [i1] = true)
    (pc : u.rip = pcOf dv e.link j) (hr1 : Crypto.X86_64.isReturn i1 = false) (hcl1 : isCall i1 = false)
    (hacc : accessOf i1 u = []) {F : Flags} {O : Oracle}
    (hs : X86.step i1 u = {u with rip := u.rip + BitVec.ofNat 64 len1, flags := F, oracle := O})
    {cc : Cc} {d : Val} {len2 : Nat} (ok2 : listed dv (j + len1) [⟨.jcc cc d, len2⟩] = true) (T : Nat)
    (hT : T < 2164)
    (tgt : BitVec.ofNat 64 (dv.offset + (j + len1)) + BitVec.ofNat 64 len2 + d = BitVec.ofNat 64 (dv.offset + T))
    (hcond : cc.eval F = true) :
    ∃ tr s, DPiece e m a u s tr 2 ∧ Core e m a s ∧ s.mem = u.mem ∧ s.regs = u.regs ∧
      s.rip = pcOf dv e.link T := by
  have hrip : (X86.step i1 u).rip = pcOf dv e.link (j + len1) := by
    rw [hs]; show u.rip + _ = _; rw [pc, pcOf_next]
  have hm : (X86.step i1 u).mem = u.mem := by rw [hs]
  have hrg : (X86.step i1 u).regs = u.regs := by rw [hs]
  have hl : (X86.step i1 u).ms = none := by rw [hs]; exact hc.fr.live
  have p1 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member j i1 ok1 u pc hc.fr.live
    hc.fr.text hr1 hcl1 (by rw [hacc]; exact safeAcc_nil _ _) (by rw [hc.fr.rsp]; exact h.dsp)
  have p2 := jcc_taken_piece (m := m) (a := a) (j + len1) cc d len2 ok2 T hT tgt (X86.step i1 u) hrip hl
    (by rw [hm]; exact hc.fr.text) (by rw [hs]; exact hcond) (by rw [hrg, hc.fr.rsp]; exact h.dsp) h.adm.valid
  have P := p1.append p2
  refine ⟨_, _, P, ?_, hm, hrg, rfl⟩
  exact Core.same hc hm hl (by rw [P.run.df]; exact hc.fr.df) (by show (X86.step i1 u).regs.get _ = _; rw [hrg])
    (by show (X86.step i1 u).regs.get _ = _; rw [hrg]) (by show (X86.step i1 u).regs.get _ = _; rw [hrg])
    (by show (X86.step i1 u).regs.get _ = _; rw [hrg])

theorem pa_cj_fall {u : Cpu} (hc : Core e m a u) {j len1 : Nat} {i1 : Instr} (ok1 : listed dv j [i1] = true)
    (pc : u.rip = pcOf dv e.link j) (hr1 : Crypto.X86_64.isReturn i1 = false) (hcl1 : isCall i1 = false)
    (hacc : accessOf i1 u = []) {F : Flags} {O : Oracle}
    (hs : X86.step i1 u = {u with rip := u.rip + BitVec.ofNat 64 len1, flags := F, oracle := O})
    {cc : Cc} {d : Val} {len2 : Nat} (ok2 : listed dv (j + len1) [⟨.jcc cc d, len2⟩] = true)
    (hcond : cc.eval F = false) :
    ∃ tr s, DPiece e m a u s tr 2 ∧ Core e m a s ∧ s.mem = u.mem ∧ s.regs = u.regs ∧
      s.rip = pcOf dv e.link (j + len1 + len2) := by
  have hrip : (X86.step i1 u).rip = pcOf dv e.link (j + len1) := by
    rw [hs]; show u.rip + _ = _; rw [pc, pcOf_next]
  have hm : (X86.step i1 u).mem = u.mem := by rw [hs]
  have hrg : (X86.step i1 u).regs = u.regs := by rw [hs]
  have hl : (X86.step i1 u).ms = none := by rw [hs]; exact hc.fr.live
  have p1 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member j i1 ok1 u pc hc.fr.live
    hc.fr.text hr1 hcl1 (by rw [hacc]; exact safeAcc_nil _ _) (by rw [hc.fr.rsp]; exact h.dsp)
  have p2 := jcc_fall_piece (m := m) (a := a) (j + len1) cc d len2 ok2 (X86.step i1 u) hrip hl
    (by rw [hm]; exact hc.fr.text) (by rw [hs]; exact hcond) (by rw [hrg, hc.fr.rsp]; exact h.dsp)
  have P := p1.append p2
  refine ⟨_, _, P, ?_, hm, hrg, rfl⟩
  exact Core.same hc hm hl (by rw [P.run.df]; exact hc.fr.df) (by show (X86.step i1 u).regs.get _ = _; rw [hrg])
    (by show (X86.step i1 u).regs.get _ = _; rw [hrg]) (by show (X86.step i1 u).regs.get _ = _; rw [hrg])
    (by show (X86.step i1 u).regs.get _ = _; rw [hrg])

/-- A refusal block: `mov $c, %eax` at `j`, `jmp 2131` at `j + 5`. -/
theorem pa_refuse {SB : Bytes → Args → Nat} {u : Cpu} {n : Nat} (hr : Reach e m a u n) (hn : n + 14 ≤ SB m a)
    (hf : Fr e a u) {j c : Nat} {v d : Val} (hc : c < 2 ^ 64)
    (okm : listed dv j [⟨.mov .d (.reg .rax) (.imm v), 5⟩] = true)
    (okj : listed dv (j + 5) [⟨.jmp (.rel d), 2⟩] = true) (hv : v &&& Size.d.mask &&& Size.d.mask = nv c)
    (tgt : BitVec.ofNat 64 (dv.offset + (j + 5)) + BitVec.ofNat 64 2 + d = BitVec.ofNat 64 (dv.offset + 2131))
    (pc : u.rip = pcOf dv e.link j) (hk : KeepM e m a u.mem) (hwk : walk m a = .error c) : Fin SB e m a := by
  have ds := h.dsp
  have st1 := Ssz.X86_64.ssz_get_generalized_index.movImmD_step u hf.live .rax v 5
  have p1 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member j _ okm u pc
    hf.live hf.text rfl rfl (by
      rw [show accessOf ⟨.mov .d (.reg .rax) (.imm v), 5⟩ u = _ from Machine.accessOf_movImmD u 5 v]
      exact safeAcc_nil _ _)
    (by rw [hf.rsp]; exact ds)
  generalize hs1 : X86.step ⟨.mov .d (.reg .rax) (.imm v), 5⟩ u = s1 at p1 st1
  have l1 : s1.ms = none := by rw [st1]; exact hf.live
  have r1 : s1.rip = pcOf dv e.link (j + 5) := by rw [st1]; show u.rip + _ = _; rw [pc, pcOf_next]
  have sp1 : s1.regs.get .rsp = SP e := by rw [st1]; simp [Regs.get_set_ne, hf.rsp]
  have f1 : Fr e a s1 := ⟨l1, by rw [st1]; exact hf.text, by rw [st1]; exact hf.df, sp1,
    by rw [st1]; simp [Regs.get_set_ne, hf.r13], by rw [st1]; exact hf.saved, by rw [st1]; exact hf.pos0,
    by rw [st1]; exact hf.next0⟩
  have pj := jmp_piece (m := m) (a := a) (j + 5) d 2 okj 2131 (by decide) tgt
    s1 r1 l1 f1.text (by rw [sp1]; exact ds) h.adm.valid
  have R := (hr.append p1).append pj
  have hk1 : KeepM e m a s1.mem := by rw [st1]; exact hk
  have x1 : s1.regs.get .rax = nv c := by
    rw [st1]; simp only [Regs.get_set_same]; exact hv
  exact refuse_fin h R (by omega) ⟨f1.live, f1.text, f1.df, f1.rsp, f1.r13, f1.saved, f1.pos0, f1.next0⟩ rfl hk1
    hc x1 hwk

/-! ## Reads at a label -/

theorem pa_node_read {u : Cpu} {st : DState} (hc : Core e m a u) (cur : CurAt e m a u st) (k : Nat) (hk : k + 8 ≤ 72) :
    u.mem.readSize .q (nv ((D m a).nodeAddr (nodeIndex m a) + k)) =
      nv (u64At m ((D m a).nodeAddr (nodeIndex m a) + k)) :=
  h.node_word cur (Ssz.Proofs.Reference.DecodeEntry3.nodeIndex_lt_of_entry m a h.entry) k hk

theorem pa_node_allowed (k : Nat) (hk : k + 8 ≤ 72) (i : Nat) (hi : i < 8) :
    Allowed m a false (nv ((D m a).nodeAddr (nodeIndex m a) + k) + BitVec.ofNat 64 i) :=
  allowed_rd (Or.inl (h.node_safe (Ssz.Proofs.Reference.DecodeEntry3.nodeIndex_lt_of_entry m a h.entry) k hk i hi))

/-- A word of the `Ctx` at a label. -/
theorem pa_ctx_read {u : Cpu} {st : DState} (cur : CurAt e m a u st) (k : Nat) (hk : k + 8 ≤ 64) :
    u.mem.readSize .q (nv (a.ctx + k)) = nv (u64At m (a.ctx + k)) := by
  have hc64 : a.ctx + 64 ≤ 2 ^ 64 := ctxFits_of_entry h.entry
  exact h.shared_word cur (a.ctx + k) (by omega) (fun q hq => by
    right; left; unfold Within at hq ⊢; omega)

theorem pa_ctx_allowed (k : Nat) (hk : k + 8 ≤ 64) (i : Nat) (hi : i < 8) :
    Allowed m a false (nv (a.ctx + k) + BitVec.ofNat 64 i) := by
  have hc64 : a.ctx + 64 ≤ 2 ^ 64 := ctxFits_of_entry h.entry
  apply allowed_rd; left; left; right; left
  rw [← BitVec.ofNat_add]
  unfold Within; rw [toNat_ofNat_lt (by omega)]; omega

/-- A cursor word at a label. -/
theorem pa_cur_read {u : Cpu} {st : DState} (cur : CurAt e m a u st) :
    u.mem.readSize .q (nv a.cursor) = nv st.pos := by
  have := u64_read u.mem.read u.mem (fun _ => rfl) a.cursor
  rw [this, cur.pos]

theorem pa_cur_allowed (d : Nat) (hd : d = 0 ∨ d = 8) (i : Nat) (hi : i < 8) :
    Allowed m a false (nv (a.cursor + d) + BitVec.ofNat 64 i) := by
  have cf := h.cursor_fits
  apply allowed_rd; left; right; right; left
  rw [← BitVec.ofNat_add]
  unfold Within; rw [toNat_ofNat_lt (by omega)]; omega

end Setup

end Ssz.X86_64.ssz_decode_value
