import SszProofs.X86_64.ssz_decode_value.PathB4

/-! Group (b) on x86-64: the `ByteList` part (label 31).

- `Setup.bd_addRR`, `Setup.bd_andRI`: `add` and `and` forms.
- `Setup.bl_tail`: 579 to 594: `cursor.next := c + ROUND8 scope`, then label 288.
- `Setup.bl_store`: 541 to 579: the `PartRef` and the copy (write mode), or nothing (measure mode).
- `Setup.bl_head`: 498 to 541: LIMIT, TRUNCATED, `cursor.pos` moves. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore finish_ok)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt PartAt step_part)
open Crypto.ARM64.Imported (DataAccess)
open Ssz.X86_64.ssz_level_leaf (movsbI)

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem andRI_step' (a : GPR) (imm : Val) (len : Nat) :
    X86.step ⟨.bin .and .q (.reg a) (.imm imm), len⟩ s = {s with
      regs := s.regs.set a (s.regs.get a &&& imm), rip := s.rip + BitVec.ofNat 64 len,
      flags := Flags.logic .q (s.regs.get a &&& imm) (s.oracle.bits s.oracle.cursor) s.flags,
      oracle := s.oracle.draw.2} := by
  simp [X86.step, Cpu.stopped, live, Cpu.readOperand, Cpu.getReg, wellFormed2, Operand.isMem,
    Cpu.writeOperand, Cpu.setReg, Value.writeView, Cpu.setRip, Cpu.setFlags, Value.trunc, Op.lockIllegal,
    and_mask_q, Cpu.undefBit]

end

/-- The registers the part code keeps: R14, R15, RBP. -/
def Rk (u : Cpu) (r bb S : Nat) : Prop :=
  u.regs.get .r14 = nv r ∧ u.regs.get .r15 = nv bb ∧ u.regs.get .rbp = nv S

theorem Rk.step {u v : Cpu} {r bb S : Nat} (hu : Rk u r bb S) {d : GPR} (hg : ∀ g, g ≠ d → v.regs.get g = u.regs.get g)
    (hd : d ≠ .r14 ∧ d ≠ .r15 ∧ d ≠ .rbp) : Rk v r bb S :=
  ⟨by rw [hg _ (Ne.symm hd.1)]; exact hu.1, by rw [hg _ (Ne.symm hd.2.1)]; exact hu.2.1,
    by rw [hg _ (Ne.symm hd.2.2)]; exact hu.2.2⟩

theorem Rk.same {u v : Cpu} {r bb S : Nat} (hu : Rk u r bb S) (hg : ∀ g, v.regs.get g = u.regs.get g) : Rk v r bb S :=
  ⟨by rw [hg]; exact hu.1, by rw [hg]; exact hu.2.1, by rw [hg]; exact hu.2.2⟩

theorem Bd.store_meas {e : Env} {m : Bytes} {a : Args} {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st)
    (hw : writes m a = false) (w : Nat × ByteArray) : Bd e m a u n (st.store w) :=
  ⟨b.reach, b.core, CurAt.store_meas b.cur hw w⟩

theorem scope_lt64 (m : Bytes) (a : Args) : scope m a < 2 ^ 64 :=
  Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _

theorem end_lt64 (m : Bytes) (a : Args) : endAddr m a < 2 ^ 64 :=
  Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- `add r64, r64`. -/
theorem bd_addRR {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st) {j len : Nat} {d r : GPR} (hd : Wr d)
    (ok : listed dv j [⟨.bin .add .q (.reg d) (.reg r), len⟩] = true) (pc : u.rip = pcOf dv e.link j) :
    ∃ v, Bd e m a v (n + 1) st ∧ v.rip = pcOf dv e.link (j + len) ∧ v.mem = u.mem ∧
      v.regs.get d = u.regs.get d + u.regs.get r ∧ (∀ g, g ≠ d → v.regs.get g = u.regs.get g) := by
  have st1 := Ssz.X86_64.ssz_get_generalized_index.addRR_step u b.core.fr.live d r len
  refine ⟨_, h.bd_adv b ok pc rfl rfl (by
      rw [show accessOf ⟨.bin .add .q (.reg d) (.reg r), len⟩ u = _ from accessOf_binRegReg u len .add .q d r]
      exact safeAcc_nil _ _)
    (by rw [st1]; exact b.core.fr.live) (by rw [st1])
    (fun g hg => by
      have hne : g ≠ d := fun e' => hg (by rw [e']; exact hd)
      rw [st1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hne)]),
    by rw [st1]; show u.rip + _ = _; rw [pc, pcOf_next], by rw [st1],
    by rw [st1]; simp, fun g hg => by rw [st1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]⟩

/-- `and r64, imm`. -/
theorem bd_andRI {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st) {j len : Nat} {d : GPR} {imm : Val}
    (hd : Wr d) (ok : listed dv j [⟨.bin .and .q (.reg d) (.imm imm), len⟩] = true)
    (pc : u.rip = pcOf dv e.link j) :
    ∃ v, Bd e m a v (n + 1) st ∧ v.rip = pcOf dv e.link (j + len) ∧ v.mem = u.mem ∧
      v.regs.get d = u.regs.get d &&& imm ∧ (∀ g, g ≠ d → v.regs.get g = u.regs.get g) := by
  have st1 := andRI_step' u b.core.fr.live d imm len
  refine ⟨_, h.bd_adv b ok pc rfl rfl (by
      rw [show accessOf ⟨.bin .and .q (.reg d) (.imm imm), len⟩ u = _ from accessOf_binRegImm u len .and .q d imm]
      exact safeAcc_nil _ _)
    (by rw [st1]; exact b.core.fr.live) (by rw [st1])
    (fun g hg => by
      have hne : g ≠ d := fun e' => hg (by rw [e']; exact hd)
      rw [st1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hne)]),
    by rw [st1]; show u.rip + _ = _; rw [pc, pcOf_next], by rw [st1],
    by rw [st1]; simp, fun g hg => by rw [st1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]⟩

set_option maxHeartbeats 4000000 in
/-- 579 to 594: `cursor.next := c + ROUND8 scope`, then to label 288. -/
theorem bl_tail {SB : Bytes → Args → Nat} (hSB : 2 ^ 72 ≤ SB m a) (j1967 : J1967 SB e m a) {u : Cpu} {n : Nat} {s3 : DState}
    (b : Bd e m a u n s3) (pc : u.rip = pcOf dv e.link 579) {c : Nat} (hS : scope m a < 2 ^ 64)
    (rbp : u.regs.get .rbp = nv (scope m a)) (r8 : u.regs.get .r8 = nv c) (hc : c < 2 ^ 64)
    (hnx : c + roundUp8 (scope m a) < 2 ^ 64) (hs57 : scope m a < 2 ^ 57) (hnb : n ≤ 2 ^ 60)
    (hstep : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok {s3 with next := c + roundUp8 (scope m a)})) : Fin SB e m a := by
  -- 579: rax := rbp + 7
  obtain ⟨v1, b1, r1, m1, x1, g1, _⟩ := h.bd_lea (u := u) b (j := 579) (len := 4) (dst := .rax) (base := .rbp)
    (disp := 7#64) (by decide) i579_l pc
  have x1' : v1.regs.get .rax = nv (scope m a + 7) := by
    rw [x1, rbp, nv_add]; rfl
  -- 583: and $-8
  obtain ⟨v2, b2, r2, m2, x2, g2⟩ := h.bd_andRI b1 (j := 583) (len := 4) (d := .rax) (imm := 0xfffffffffffffff8#64)
    (by decide) i583_l r1
  have x2' : v2.regs.get .rax = nv (roundUp8 (scope m a)) := by
    rw [x2, x1']; exact rnd8 (by omega)
  -- 587: add rax, r8
  obtain ⟨v3, b3, r3, m3, x3, g3⟩ := h.bd_addRR b2 (j := 587) (len := 3) (d := .rax) (r := .r8) (by decide) i587_l r2
  have r8' : v3.regs.get .r8 = nv c := by rw [g3 _ (by decide), g2 _ (by decide), g1 _ (by decide)]; exact r8
  have x3' : v3.regs.get .rax = nv (c + roundUp8 (scope m a)) := by
    rw [x3, x2', g2 _ (by decide), g1 _ (by decide), r8, Nat.add_comm, nv_addm (by omega)]
  -- 590: cursor.next := rax
  obtain ⟨v4, b4, r4, m4, g4⟩ := h.bd_stNext b3 (j := 590) (len := 4) (src := .rax) i590_l r3 hnx x3'
  have b5 := h.bd_jmp b4 (j := 594) (len := 5) (d := 0x573#64) i594_l r4 1994 (by decide)
    (by rw [offset_eq]; rfl)
  exact j1967 _ _ _ b5.reach (by omega) b5.core rfl hstep b5.cur

set_option maxHeartbeats 4000000 in
/-- 541 to 579: the `PartRef` and the copy (write mode); nothing in measure mode. -/
theorem bl_store {SB : Bytes → Args → Nat} (hSB : 2 ^ 72 ≤ SB m a) (j1967 : J1967 SB e m a) {u : Cpu} {n : Nat} {stp : DState}
    {r bb : Nat} (hp : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r bb stp)
    (b : Bd e m a u n {stp with pos := stp.pos + scope m a}) (pc : u.rip = pcOf dv e.link 541)
    (rk : Rk u r bb (scope m a)) (rsi : u.regs.get .rsi = nv stp.pos) (r8 : u.regs.get .r8 = nv stp.next)
    (hnT : ¬endAddr m a < stp.pos + scope m a) (hnb : n ≤ 2 ^ 58)
    (hstep : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok (blSt m a r bb stp))) : Fin SB e m a := by
  have he := h.entry
  obtain ⟨hw0, hpos, hbn⟩ := partAt_facts he hp
  have hS := scope_lt64 m a
  have hE := e56_of_entry he
  have hPE := pe_of_entry he
  have hnx := h.next_lt hstep
  have hnx' : stp.next + roundUp8 (scope m a) < 2 ^ 64 := hnx
  have hle := le_rnd8 (scope m a)
  have hc : stp.next < 2 ^ 64 := by have := le_rnd8 (scope m a); omega
  have hS57 : scope m a < 2 ^ 57 := by omega
  -- the tail from 579
  have key : ∀ (v : Cpu) (n' : Nat), Bd e m a v n' ((({stp with pos := stp.pos + scope m a}.store
        (partRefWrite r stp.next bb (scope m a))).store (stp.next, bytesAt m stp.pos (scope m a)))) →
      v.rip = pcOf dv e.link 579 → v.regs.get .rbp = nv (scope m a) → v.regs.get .r8 = nv stp.next →
      n' ≤ 2 ^ 60 → Fin SB e m a := fun v n' bv pcv rbpv r8v hn' =>
    h.bl_tail hSB j1967 bv pcv hS rbpv r8v hc hnx' hS57 hn' hstep
  -- 541: cmp $0, 0x10(%rbx)
  obtain ⟨v1, b1, r1, m1, g1, f1⟩ := h.bd_cmpMI b (j := 541) (len := 5) (base := .rbx) (disp := 0x10#64) (imm := 0#64)
    i541_l pc (h.ctx_safe b.core 16 (by omega))
  have wv := h.wr_word b.core b.cur
  have rk1 := rk.same g1
  have rsi1 : v1.regs.get .rsi = nv stp.pos := by rw [g1]; exact rsi
  have r81 : v1.regs.get .r8 = nv stp.next := by rw [g1]; exact r8
  have fl : ∀ x : Nat, Cc.e.eval v1.flags = decide (nv (ctxWrite m a.ctx) = 0#64) := fun _ => by
    rw [f1, e_sub', wv]
  rcases h.write_cases with w0 | w1
  · -- measure mode
    have hw : writes m a = false := by
      cases hw' : writes m a
      · rfl
      · rw [(writes_iff m a).mp hw'] at w0; exact absurd w0 (by decide)
    have hold : Cc.e.eval v1.flags = true := by rw [fl 0, w0]; rfl
    have b2 := h.bd_jt b1 (j := 546) (len := 2) (c := .e) (d := 0xd#64) i546_l r1 561 (by decide)
      (by rw [offset_eq]; rfl) hold
    have b2' := b2.store_meas hw (partRefWrite r stp.next bb (scope m a))
    -- 561: cmp, 566: je
    obtain ⟨v3, b3, r3, m3, g3, f3⟩ := h.bd_cmpMI b2' (j := 561) (len := 5) (base := .rbx) (disp := 0x10#64)
      (imm := 0#64) i561_l rfl (h.ctx_safe b2'.core 16 (by omega))
    have hold3 : Cc.e.eval v3.flags = true := by
      rw [f3, e_sub', h.wr_word b2'.core b2'.cur, w0]; rfl
    have b4 := h.bd_jt b3 (j := 566) (len := 2) (c := .e) (d := 0xb#64) i566_l r3 579 (by decide)
      (by rw [offset_eq]; rfl) hold3
    have b4' := b4.store_meas hw (stp.next, bytesAt m stp.pos (scope m a))
    exact key _ _ b4' rfl (by show v3.regs.get .rbp = _; rw [g3]; exact (rk1.same (fun _ => rfl)).2.2) (by
      show v3.regs.get .r8 = _; rw [g3]; exact r81) (by omega)
  · -- write mode
    have hw : writes m a = true := (writes_iff m a).mpr w1
    have hold : Cc.e.eval v1.flags = false := by rw [fl 0, w1]; rfl
    have b2 := h.bd_jn b1 (j := 546) (len := 2) (c := .e) (d := 0xd#64) i546_l r1 hold
    obtain ⟨fin, hfin, ws0, hfw⟩ := h.fin_of_step hstep
    -- 548: rdx := r8; 551: rdx -= r15
    obtain ⟨v3, b3, r3, m3, x3, g3, _⟩ := h.bd_movR b2 (j := 548) (len := 3) (dst := .rdx) (src := .r8) (by decide)
      i548_l rfl
    obtain ⟨v4, b4, r4, m4, x4, g4⟩ := h.bd_subRR b3 (j := 551) (len := 3) (d := .rdx) (r := .r15) (by decide)
      i551_l r3
    have rk4 : Rk v4 r bb (scope m a) := by
      refine ⟨?_, ?_, ?_⟩
      · rw [g4 _ (by decide), g3 _ (by decide)]; exact rk1.1
      · rw [g4 _ (by decide), g3 _ (by decide)]; exact rk1.2.1
      · rw [g4 _ (by decide), g3 _ (by decide)]; exact rk1.2.2
    have x4' : v4.regs.get .rdx = nv (stp.next - bb) := by
      rw [x4, x3, g3 _ (by decide), r81, rk1.2.1, nv_sub hbn hc]
    have r8_4 : v4.regs.get .r8 = nv stp.next := by rw [g4 _ (by decide), g3 _ (by decide)]; exact r81
    have rsi4 : v4.regs.get .rsi = nv stp.pos := by rw [g4 _ (by decide), g3 _ (by decide)]; exact rsi1
    -- 554, 557: the PartRef
    obtain ⟨v5, b5, r5, g5, _⟩ := h.bd_pr2 b4 (j := 554) (cnt := .rbp) i554_l i557_l r4 rk4.1 x4' rk4.2.2 hbn hc hS
      hw hfin (by
        rw [hfw]
        show _ ∈ (blSt m a r bb stp).writes ++ ws0
        simp [blSt, DState.store, hw0])
      ⟨[(stp.next, bytesAt m stp.pos (scope m a))] ++ ws0, by
        rw [hfw]; simp [blSt, DState.store, hw0]⟩
    -- 561: cmp, 566: je (not taken)
    obtain ⟨v6, b6, r6, m6, g6, f6⟩ := h.bd_cmpMI b5 (j := 561) (len := 5) (base := .rbx) (disp := 0x10#64)
      (imm := 0#64) i561_l r5 (h.ctx_safe b5.core 16 (by omega))
    have hold6 : Cc.e.eval v6.flags = false := by
      rw [f6, e_sub', h.wr_word b5.core b5.cur, w1]; rfl
    have b7 := h.bd_jn b6 (j := 566) (len := 2) (c := .e) (d := 0xb#64) i566_l r6 hold6
    have rbp7 : v6.regs.get .rbp = nv (scope m a) := by rw [g6, g5, g4 _ (by decide), g3 _ (by decide)]; exact rk1.2.2
    have r87 : v6.regs.get .r8 = nv stp.next := by rw [g6, g5, r8_4]
    have rsi7 : v6.regs.get .rsi = nv stp.pos := by rw [g6, g5, rsi4]
    -- 568: rsi := rsi; 571: rdi := r8; 574: rcx := rbp
    obtain ⟨v8, b8, r8', m8, x8, g8, _⟩ := h.bd_movR b7 (j := 568) (len := 3) (dst := .rsi) (src := .rsi) (by decide)
      i568_l rfl
    obtain ⟨v9, b9, r9, m9, x9, g9, _⟩ := h.bd_movR b8 (j := 571) (len := 3) (dst := .rdi) (src := .r8) (by decide)
      i571_l r8'
    obtain ⟨v10, b10, r10, m10, x10, g10, _⟩ := h.bd_movR b9 (j := 574) (len := 3) (dst := .rcx) (src := .rbp)
      (by decide) i574_l r9
    have e8 : v8.regs.get .rsi = nv stp.pos := by rw [x8]; exact rsi7
    have e9 : v9.regs.get .rdi = nv stp.next := by rw [x9, g8 _ (by decide)]; exact r87
    have e10 : v10.regs.get .rcx = nv (scope m a) := by rw [x10, g9 _ (by decide), g8 _ (by decide)]; exact rbp7
    have s10 : v10.regs.get .rsi = nv stp.pos := by rw [g10 _ (by decide), g9 _ (by decide)]; exact e8
    have d10 : v10.regs.get .rdi = nv stp.next := by rw [g10 _ (by decide)]; exact e9
    obtain ⟨v11, b11, r11, c11, g11, _⟩ := h.bd_copy b10 (j := 577) i577_l r10 (S := stp.pos) (T := stp.next)
      (k := scope m a) s10 d10 e10 hS (by omega) (by omega)
      (fun q h1 h2 => by
        unfold Within addr; rw [toNat_ofNat_lt (by omega)]; omega)
      hw hfin (by
        rw [hfw]
        show _ ∈ (blSt m a r bb stp).writes ++ ws0
        simp [blSt, DState.store, hw0])
      ⟨ws0, by rw [hfw]; simp [blSt, DState.store, hw0]⟩
    exact key _ _ b11 r11 (by rw [g11 _ (by decide) (by decide) (by decide), g10 _ (by decide), g9 _ (by decide),
        g8 _ (by decide), rbp7]) (by
      rw [g11 _ (by decide) (by decide) (by decide), g10 _ (by decide), g9 _ (by decide), g8 _ (by decide)]; exact r87)
      (by omega)

end Setup

end Ssz.X86_64.ssz_decode_value
