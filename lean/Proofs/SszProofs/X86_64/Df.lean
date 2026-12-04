import SszProofs.X86_64.Fetch
import Proofs.X86_64.PlatformFrame

/-! The direction flag along a run of the linked machine.

- `keepsDf`: the operation forms that leave the direction flag as it is. In
  x86lean only `cld` and `std` change it.
- `decodeAt_keeps`: every form the asm-ssz decoder returns keeps it.
- `step_df`: `X86.step` of such a form keeps it.
- `Run.df`: a run of the linked machine (asm-ssz text and the asm-crypto image)
  ends with the direction flag it started with. -/
namespace Ssz.X86_64
open X86
def keepsDf : Op → Bool
  | .push .. | .pop .. | .mov .. | .jcc .. | .bin .. | .ret | .call .. | .jmp .. | .cmov .. | .setcc .. | .bit ..
  | .dshift .. | .imulr .. | .movx .. | .bitcnt .. | .lea .. | .shift .. | .un .. | .muldiv .. | .repstrop .. => true
  | _ => false

def Good (x : Reader Op) : Prop := ∀ pos op stop, x.run pos = some (op, stop) → keepsDf op = true

theorem good_bind {α : Type} (x : Reader α) (f : α → Reader Op) (h : ∀ a, Good (f a)) : Good (x >>= f) := by
  intro pos op stop hr
  simp only [StateT.run, bind, StateT.bind] at hr
  cases hx : x pos with
  | none => simp [hx] at hr
  | some p => simp [hx, Option.bind] at hr; exact h p.1 _ _ _ hr

theorem good_pure (op : Op) (h : keepsDf op = true) : Good (pure op) := by
  intro pos o stop hr
  simp [StateT.run, pure, StateT.pure] at hr
  rw [← hr.1]; exact h

theorem good_failure : Good (failure : Reader Op) := by
  intro pos o stop hr
  simp [StateT.run, failure, StateT.failure, Alternative.failure] at hr

theorem good_ite (c : Prop) [Decidable c] (t e : Reader Op) (ht : Good t) (he : Good e) : Good (if c then t else e) := by
  split <;> assumption

theorem operation_good (bytes : Array UInt8) : Good (operation bytes) := by
  unfold operation
  repeat (first
    | exact good_failure
    | (apply good_pure; rfl)
    | (apply good_bind; intro _)
    | (apply good_ite)
    | split)

theorem decodeAt_keeps {bytes : Array UInt8} {j : Nat} {i : X86.Instr} (h : decodeAt bytes j = some i) :
    keepsDf i.op = true := by
  unfold decodeAt at h
  cases hr : (operation bytes).run j with
  | none => simp [hr] at h
  | some p =>
    simp only [hr] at h
    by_cases g : j < p.snd ∧ p.snd ≤ 15 + j
    · simp [g, guard, Option.bind] at h
      subst h
      exact operation_good bytes j p.1 p.2 hr
    · simp [g, guard, failure, Option.bind] at h

namespace Df

@[local simp] theorem halt_df (s : Cpu) (e : MsErr) : (s.halt e).flags = s.flags := by
  cases h : s.ms <;> simp [Cpu.halt, h]
@[local simp] theorem wo_df (s : Cpu) (sz : Size) (nr : Val) (dst : Operand) (v : Val) :
    (s.writeOperand sz nr dst v).flags = s.flags := by
  cases dst <;> first | rfl | exact halt_df _ _
@[local simp] theorem chk_df (s : Cpu) (nr : Val) : (s.setRipChecked nr).flags = s.flags := by
  unfold Cpu.setRipChecked; split <;> first | rfl | exact halt_df _ _
@[local simp] theorem rip_df (s : Cpu) (nr : Val) : (s.setRip nr).flags = s.flags := rfl
@[local simp] theorem reg_df (s : Cpu) (sz : Size) (r : GPR) (v : Val) (h : Bool) : (s.setReg sz r v h).flags = s.flags := rfl
@[local simp] theorem undef_df (s : Cpu) : s.undefBit.2.flags = s.flags := rfl
@[local simp] theorem push_df (s : Cpu) (sz : Size) (v : Val) : (s.push sz v).flags = s.flags := rfl
@[local simp] theorem pop_df (s : Cpu) (sz : Size) : (s.popValue sz).2.flags = s.flags := rfl
@[local simp] theorem md_df (s : Cpu) (sz : Size) (l h : Val) : (s.setMdPair sz l h).flags = s.flags := by
  unfold Cpu.setMdPair; split <;> rfl

@[local simp] theorem bitscan_df (rev : Bool) (sz : Size) (dst : GPR) (a : Val) (nr : BitVec 64) (s : Cpu) :
    (bitScanStep rev sz dst a nr s).flags.df = s.flags.df := by
  unfold bitScanStep
  simp only [Cpu.undefBit]
  split <;> simp [Flags.bitScan] <;> rfl

@[local simp] theorem string_df (k : StringOp) (sz : Size) (s : Cpu) :
    (stringIter k sz s).flags.df = s.flags.df := by
  cases k <;> simp [stringIter, Flags.sub, Flags.fromResult] <;> rfl


theorem bit_df (k : BitKind) (sz : Size) (d o : Operand) (len : Nat) (s : Cpu) (live : s.stopped = false) :
    (X86.step ⟨.bit k sz d o, len⟩ s).flags.df = s.flags.df := by
  cases k <;> cases d <;> cases o
  all_goals simp [X86.step, live] <;> repeat first | rfl | (split <;> try simp)

set_option maxHeartbeats 4000000 in
theorem step_df (i : Instr) (s : Cpu) (h : keepsDf i.op = true) :
    (X86.step i s).flags.df = s.flags.df := by
  rcases i with ⟨op, len⟩
  by_cases stopped : s.stopped = true
  · rw [X86.step_stopped _ _ stopped]
  have live : s.stopped = false := Bool.eq_false_iff.mpr stopped
  cases op <;> simp only [keepsDf, Bool.false_eq_true] at h
  all_goals first
    | exact bit_df _ _ _ _ _ _ live
    | ((try cases ‹BinKind›) <;> (try cases ‹UnKind›) <;> (try cases ‹ShiftKind›)
        <;> (try cases ‹DShiftKind›) <;> (try cases ‹BitCntKind›) <;> (try cases ‹MulDivKind›)
        <;> simp [X86.step, live] <;> repeat first | rfl | (split <;> try simp))
end Df

theorem instrAt_keeps {link : Link} {r : Routine} {j : Nat} {i : Instr} (h : instrAt link r j = some i) :
    keepsDf i.op = true := by
  unfold instrAt at h
  cases hd : decodeAt r.bytes j with
  | none => simp [hd] at h
  | some d =>
    simp only [hd, Option.bind_eq_bind, Option.bind_some] at h
    split at h
    · simp [pure] at h; subst h; rfl
    · simp [pure] at h; subst h; exact decodeAt_keeps hd

theorem fetch_keeps {link : Link} {s : Cpu} {i : Instr} (h : fetch link s = some i) : keepsDf i.op = true := by
  unfold fetch at h
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨r, -, i', hi, rest⟩ := h
  simp only [guard] at rest
  split at rest
  · simp at rest
    rw [← rest.2]; exact instrAt_keeps hi
  · simp [failure] at rest

/-- One step of the linked machine keeps the direction flag. -/
theorem fetchLinked_df {link : Link} {s : Cpu} {i : Instr} (h : fetchLinked link s = some i) :
    (X86.step i s).flags.df = s.flags.df := by
  unfold fetchLinked at h
  cases hf : fetch link s with
  | some i' =>
    rw [hf] at h; simp at h; subst h
    exact Df.step_df _ s (fetch_keeps hf)
  | none =>
    rw [hf] at h; simp at h
    have := Crypto.X86_64.scalar_platform_frame i s (Crypto.X86_64.fetched_scalar h)
    simp only [Crypto.X86_64.platformState, Prod.mk.injEq] at this
    exact this.2.2.2.2.2

/-- A run of the linked machine ends with the direction flag it started with. -/
theorem Run.df {link : Link} {s f : Cpu} {trace : List (Val × Instr)} (run : Run link s trace f) :
    f.flags.df = s.flags.df := by
  induction run with
  | nil => rfl
  | step _ fetched _ ih => exact ih.trans (fetchLinked_df fetched)
