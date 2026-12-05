import SszProofs.X86_64.ssz_decode_value.PathB3

/-! Group (b) on x86-64: the walk of a part, words of the frame, refusals.

- `blSt`, `step_bl`: the `ByteList` part of `decPart`.
- `partAt_facts`, `Setup.next_lt`, `Setup.fin_of_step`, `Setup.meas_of_err`: reference facts.
- `Setup.len_word`, `end_word`, `wr_word`, `cur0_word`, `cur8_word` (and `*_safe`): the words the
  part code reads.
- `Setup.refuse_bd`: `mov $code, %eax; jmp 2131` from a `Bd`, to `Fin`.
- `rnd8`: `ROUND8` as `lea 7(x); and $-8`. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore finish_ok)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt PartAt step_part)
open Crypto.ARM64.Imported (DataAccess)

/-! ## Arithmetic -/

theorem andM8 (x : Nat) (hx : x < 2 ^ 64) : x &&& (2 ^ 64 - 8) = x / 8 * 8 := by
  apply Nat.eq_of_testBit_eq
  intro i
  have e1 : (2 ^ 64 - 8 : Nat) = 2 ^ 3 * (2 ^ 61 - 1) := by decide
  have e2 : x / 8 * 8 = 2 ^ 3 * (x / 2 ^ 3) := by rw [show (2 : Nat) ^ 3 = 8 from rfl, Nat.mul_comm]
  rw [Nat.testBit_and, e1, e2, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  by_cases h3 : 3 ≤ i
  · by_cases h64 : i < 64
    · simp [h3, show i - 3 < 61 by omega, show i - 3 + 3 = i by omega]
    · have : x.testBit i = false :=
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [h3, show ¬ (i - 3 < 61) by omega, show i - 3 + 3 = i by omega, this]
  · simp [h3]

/-- `and $-8` after `lea 7(x)`. -/
theorem rnd8 {x : Nat} (hx : x + 7 < 2 ^ 64) : (nv (x + 7) &&& 0xfffffffffffffff8#64) = nv (roundUp8 x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, toNat_ofNat_lt hx, show (0xfffffffffffffff8#64).toNat = 2 ^ 64 - 8 from rfl,
    andM8 _ hx]
  unfold roundUp8
  rw [toNat_ofNat_lt (by omega)]

theorem le_rnd8 (x : Nat) : x ≤ roundUp8 x := by unfold roundUp8; omega

theorem nv_sub {x y : Nat} (hy : y ≤ x) (hx : x < 2 ^ 64) : nv x - nv y = nv (x - y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, toNat_ofNat_lt hx, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  omega

theorem nv_addm {x y : Nat} (hxy : x + y < 2 ^ 64) : nv x + nv y = nv (x + y) := by
  rw [← BitVec.ofNat_add]

/-! ## The walk of a part -/

section
variable {m : Bytes} {a : Args}

theorem partAt_facts (he : entry m a) {r b : Nat} {stp : DState}
    (hp : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp) :
    stp.writes = [] ∧ stp.pos = pos m a ∧ b ≤ stp.next := by
  rcases hp with ⟨hpl, hk, rfl, rfl, rfl⟩ | ⟨hpl, hs, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, Nat.le_add_right _ _⟩
  · exact ⟨rfl, rfl, (Ssz.Proofs.Reference.DecodeRequests.part_base_le m a he hpl hs).2.2⟩

/-- The `ByteList` part's accepted state. -/
def blSt (m : Bytes) (a : Args) (r b : Nat) (stp : DState) : DState :=
  { (({ stp with pos := stp.pos + scope m a }.store (partRefWrite r stp.next b (scope m a))).store
      (stp.next, bytesAt m stp.pos (scope m a))) with next := stp.next + roundUp8 (scope m a) }

theorem step_bl {r b : Nat} {stp : DState}
    (hp : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp) (hk : (nd m a).kind = kindByteList) :
    decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a)
        (if (nd m a).length < scope m a then .error Ssz.Status.LIMIT
        else if endAddr m a < stp.pos + scope m a then .error Ssz.Status.TRUNCATED
        else .ok (blSt m a r b stp)) := by
  rw [step_part hp (kid m a)]
  unfold decPart
  rw [if_neg (by rw [hk]; decide), if_pos hk]
  rfl

end

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- An accepted step ends below 2^64. -/
theorem next_lt {st : DState}
    (hstep : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok st)) : st.next < 2 ^ 64 := by
  have hwk : walk m a = .ok (if (slotRef m a).form = formNested then
      st.store ((slotRef m a).p, u64Bytes (st.next - (slotRef m a).p)) else st) := by
    rw [walk_step, hstep, finish_ok]
  have := (Ssz.Proofs.Reference.DecodeEntry3.walk_bounds_entry m a h.entry _ (walk_ok_eq hwk)).2
  split at this <;> exact this

/-- An accepted step: the accepted walk, whose stores are those of the step and maybe one more. -/
theorem fin_of_step {st : DState}
    (hstep : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok st)) :
    ∃ fin, walk m a = .ok fin ∧ ∃ ws0, fin.writes = st.writes ++ ws0 := by
  refine ⟨if (slotRef m a).form = formNested then
      st.store ((slotRef m a).p, u64Bytes (st.next - (slotRef m a).p)) else st, ?_, ?_⟩
  · rw [walk_step, hstep, finish_ok]
  · split
    · exact ⟨_, rfl⟩
    · exact ⟨[], by simp⟩

/-- A refusal of the walk is a measure mode run. -/
theorem meas_of_err {c : Nat} (hwk : walk m a = .error c) : writes m a = false := by
  cases hw : writes m a
  · rfl
  · obtain ⟨r, hr, _⟩ := Ssz.Proofs.Reference.DecodeEntry3.walk_of_write m a h.entry hw
    rw [walk_eq, hr] at hwk
    cases hwk

theorem len_word {u : Cpu} {st : DState} (c : Core e m a u) (cur : CurAt e m a u st) :
    u.mem.readSize .q (u.regs.get .r12 + 8#64) = nv (nd m a).length := by
  have hi := Ssz.Proofs.Reference.DecodeEntry3.nodeIndex_lt_of_entry m a h.entry
  have nself := node_self h.entry
  rw [c.r12, ← nself, nv_add, show (8#64).toNat = 8 from rfl]
  have := h.node_word cur hi 8 (by omega)
  rw [this]
  rfl

theorem len_safe {u : Cpu} (c : Core e m a u) :
    ∀ k < 8, stack e (u.regs.get .r12 + 8#64 + BitVec.ofNat 64 k) ∨
      Allowed m a false (u.regs.get .r12 + 8#64 + BitVec.ofNat 64 k) := by
  intro k hk
  have hi := Ssz.Proofs.Reference.DecodeEntry3.nodeIndex_lt_of_entry m a h.entry
  have nself := node_self h.entry
  rw [c.r12, ← nself, nv_add, show (8#64).toNat = 8 from rfl]
  exact Or.inr (allowed_rd (Or.inl (h.node_safe hi 8 (by omega) k hk)))

theorem ctx_word {u : Cpu} {st : DState} (cur : CurAt e m a u st) (d : Nat) (hd : d + 8 ≤ 64) :
    u.mem.readSize .q (nv a.ctx + BitVec.ofNat 64 d) = nv (u64At m (a.ctx + d)) := by
  have hcf := ctxFits_of_entry h.entry
  rw [show nv a.ctx + BitVec.ofNat 64 d = nv (a.ctx + d) by rw [← BitVec.ofNat_add]]
  exact h.shared_word cur (a.ctx + d) (by omega) (fun q hq => by
    right; left; unfold Within at hq ⊢; omega)

theorem ctx_safe {u : Cpu} (c : Core e m a u) (d : Nat) (hd : d + 8 ≤ 64) :
    ∀ k < 8, stack e (u.regs.get .rbx + BitVec.ofNat 64 d + BitVec.ofNat 64 k) ∨
      Allowed m a false (u.regs.get .rbx + BitVec.ofNat 64 d + BitVec.ofNat 64 k) := by
  intro k hk
  have hcf := ctxFits_of_entry h.entry
  right
  apply allowed_rd; left; left; right; left
  rw [c.rbx, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  unfold Within; rw [toNat_ofNat_lt (by omega)]; omega

theorem end_word {u : Cpu} {st : DState} (c : Core e m a u) (cur : CurAt e m a u st) :
    u.mem.readSize .q (u.regs.get .rbx + 0x18#64) = nv (endAddr m a) := by
  rw [c.rbx, show (0x18#64 : Val) = BitVec.ofNat 64 24 from rfl]
  exact h.ctx_word cur 24 (by omega)

theorem wr_word {u : Cpu} {st : DState} (c : Core e m a u) (cur : CurAt e m a u st) :
    u.mem.readSize .q (u.regs.get .rbx + 0x10#64) = nv (ctxWrite m a.ctx) := by
  rw [c.rbx, show (0x10#64 : Val) = BitVec.ofNat 64 16 from rfl]
  exact h.ctx_word cur 16 (by omega)

theorem cur0_word {u : Cpu} {st : DState} (c : Core e m a u) (cur : CurAt e m a u st) :
    u.mem.readSize .q (u.regs.get .r13 + 0#64) = nv st.pos := by
  rw [c.fr.r13, BitVec.add_zero, u64_read u.mem.read u.mem (fun _ => rfl), cur.pos]

theorem cur8_word {u : Cpu} {st : DState} (c : Core e m a u) (cur : CurAt e m a u st) :
    u.mem.readSize .q (u.regs.get .r13 + 8#64) = nv st.next := by
  rw [c.fr.r13, nv_add, show (8#64).toNat = 8 from rfl]
  exact cur.nextWord

theorem cur_safe {u : Cpu} (c : Core e m a u) (d : Nat) (hd : d = 0 ∨ d = 8) :
    ∀ k < 8, stack e (u.regs.get .r13 + BitVec.ofNat 64 d + BitVec.ofNat 64 k) ∨
      Allowed m a false (u.regs.get .r13 + BitVec.ofNat 64 d + BitVec.ofNat 64 k) := by
  intro k hk
  right
  apply allowed_rd; left
  rw [c.fr.r13, nv_add, show (BitVec.ofNat 64 d).toNat = d from toNat_ofNat_lt (by omega)]
  exact h.cursor_readable _ (h.cur_within d k hd hk)

/-! ## A refusal -/

set_option maxHeartbeats 1000000 in
/-- `mov $code, %eax` at `J`, `jmp 2131`: the refusal `c` of the walk. -/
theorem refuse_bd {SB : Bytes → Args → Nat} {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st) {J : Nat}
    {v d : Val}
    (ok1 : listed dv J [⟨.mov .d (.reg .rax) (.imm v), 5⟩] = true)
    (ok2 : listed dv (J + 5) [⟨.jmp (.rel d), 2⟩] = true)
    (pc : u.rip = pcOf dv e.link J)
    (target : BitVec.ofNat 64 (dv.offset + (J + 5)) + BitVec.ofNat 64 2 + d = BitVec.ofNat 64 (dv.offset + 2131))
    {c : Nat} (hc : c < 2 ^ 64) (hv : (v &&& Size.d.mask &&& Size.d.mask) = nv c) (hn : n + 14 ≤ SB m a)
    (hwk : walk m a = .error c) : Fin SB e m a := by
  have st1 := Ssz.X86_64.ssz_get_generalized_index.movImmD_step u b.core.fr.live .rax v 5
  have b1 := h.bd_adv b ok1 pc rfl rfl (by
      rw [show accessOf ⟨.mov .d (.reg .rax) (.imm v), 5⟩ u = [] from by
        simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]]
      exact safeAcc_nil _ _)
    (by rw [st1]; exact b.core.fr.live) (by rw [st1])
    (fun g hg => by
      have hne : g ≠ .rax := fun e' => hg (by rw [e']; simp [Wr])
      rw [st1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hne)])
  have r1 : (X86.step ⟨.mov .d (.reg .rax) (.imm v), 5⟩ u).rip = pcOf dv e.link (J + 5) := by
    rw [st1]; show u.rip + _ = _; rw [pc, pcOf_next]
  have b2 := h.bd_jmp b1 ok2 r1 2131 (by decide) target
  have hw0 := h.meas_of_err hwk
  have x1 : (X86.step ⟨.mov .d (.reg .rax) (.imm v), 5⟩ u).regs.get .rax = nv c := by
    rw [st1]; simp only [Regs.get_set_same]; exact hv
  exact refuse_fin h b2.reach (by omega) b2.core.fr rfl (b2.cur.keepM hw0) hc x1 hwk

end Setup

end Ssz.X86_64.ssz_decode_value
