import SszProofs.RISCV64.ssz_encode_value.Run
import SszProofs.Reference.CallSiteEncodeChildCall
import SszProofs.Reference.CallSiteEncodeChildLen
import SszProofs.Reference.FrameContractLevel
import SszProofs.Reference.FrameCodec

/-! The parameters of one call of `ssz_encode_value`, its admissible entries, and blocks
whose trace depends only on the parameters (`RunG`).

A proof of one call fixes `C : Call`: the load base, the entry `sp`, the stack bound, a
reference memory `C.m` and the arguments. `Good C e m'` is an entry `e` with memory `m'`
that agrees with `C.m` on `pubRead`. For `EqualAt` the memory is `C.m` itself; for the
trace (`TraceAt`) it is any memory that agrees. The values a block reads are the
reference memory's, and the facts here move them to `m'`. -/

namespace Ssz.RISCV64.ssz_encode_value

open Crypto.RISCV64
open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.Proofs.Reference.Frame
open Ssz.Contract.L0 (slotSpan)

local notation "ofN" => BitVec.ofNat 64

/-- The parameters of one call proof. -/
structure Call where
  base : Addr
  sp : Addr
  B : Nat
  m : Bytes
  a : Args

/-- The call's `sp`. -/
abbrev Call.spc (C : Call) : Addr := C.sp + -(BitVec.ofNat 64 144)

/-- An admissible entry of the call whose memory agrees with the reference on `pubRead`. -/
structure Good (C : Call) (e : Env) (m' : Bytes) : Prop where
  base : e.base = C.base
  sp : e.cpu.reg 2 = C.sp
  ref : entry C.m C.a
  ent : entry m' C.a
  adm : AdmB C.B e m' C.a
  agree : ∀ p, pubRead C.m C.a p → m' p = C.m p
  hB : 144 ≤ C.B

/-- The footprint check of one access. -/
abbrev Q (C : Call) (e : Env) (m' : Bytes) : Access → Prop :=
  Footprint.Ok C.B e (readable m' C.a) (writable m' C.a)

/-- A block of at most `c` instructions whose accesses, count and calls depend only on `C`. -/
def RunG (C : Call) (N : Nat) (R : Env → Bytes → E.Regs) (M : Env → Bytes → Memory → Prop) (N' : Nat)
    (R' : Env → Bytes → E.Regs) (M' : Env → Bytes → Memory → Prop) (c : Nat) : Prop :=
  ∃ A n cs, n ≤ c ∧ (∀ x ∈ cs, x = "ssz_encode_value") ∧ ∀ e m', Good C e m' →
    E.Run C.base e.cpu.mem N (R e m') (M e m') N' (R' e m') (M' e m') A n cs ∧
    ∀ s, Ssz.RISCV64.SailRun.Placed C.base e.cpu.mem → E.St C.base e.cpu.mem N (R e m') (M e m') s →
      ∀ x ∈ A, Q C e m' x

namespace RunG
variable {C : Call}

theorem trans {N N1 N2 : Nat} {R R1 R2 : Env → Bytes → E.Regs} {M M1 M2 : Env → Bytes → Memory → Prop}
    {c1 c2 : Nat} (h1 : RunG C N R M N1 R1 M1 c1) (h2 : RunG C N1 R1 M1 N2 R2 M2 c2) :
    RunG C N R M N2 R2 M2 (c1 + c2) := by
  obtain ⟨A1, n1, cs1, l1, k1, r1⟩ := h1
  obtain ⟨A2, n2, cs2, l2, k2, r2⟩ := h2
  refine ⟨A1 ++ A2, n1 + n2, cs1 ++ cs2, by omega, fun x hx => ?_, fun e m g => ?_⟩
  · rcases List.mem_append.mp hx with h | h
    · exact k1 x h
    · exact k2 x h
  · obtain ⟨a1, q1⟩ := r1 e m g
    obtain ⟨a2, q2⟩ := r2 e m g
    refine ⟨a1.trans a2, fun s pl st x hx => (List.mem_append.mp hx).elim (q1 s pl st x) ?_⟩
    obtain ⟨t, -, st1⟩ := a1 pl s st
    exact q2 t pl st1 x

theorem le {N N' : Nat} {R R' : Env → Bytes → E.Regs} {M M' : Env → Bytes → Memory → Prop} {c c' : Nat}
    (h : RunG C N R M N' R' M' c) (hc : c ≤ c') : RunG C N R M N' R' M' c' := by
  obtain ⟨A, n, cs, l, k, r⟩ := h
  exact ⟨A, n, cs, by omega, k, r⟩

theorem mono {N N' : Nat} {R R1 R2 R0 : Env → Bytes → E.Regs} {M M1 M2 M0 : Env → Bytes → Memory → Prop}
    {c : Nat} (h : RunG C N R1 M1 N' R2 M2 c)
    (hR : ∀ e m', Good C e m' → ∀ x v, R1 e m' x = some v → R e m' x = some v)
    (hM : ∀ e m', Good C e m' → ∀ mem, M e m' mem → M1 e m' mem)
    (hR' : ∀ e m', Good C e m' → ∀ x v, R0 e m' x = some v → R2 e m' x = some v)
    (hM' : ∀ e m', Good C e m' → ∀ mem, M2 e m' mem → M0 e m' mem) : RunG C N R M N' R0 M0 c := by
  obtain ⟨A, n, cs, l, k, r⟩ := h
  exact ⟨A, n, cs, l, k, fun e m g => ⟨(r e m g).1.mono (hR e m g) (hM e m g) (hR' e m g) (hM' e m g),
    fun s pl st => (r e m g).2 s pl ⟨st.pc, st.auth, fun x v hx => st.known x v (hR e m g x v hx),
      hM e m g _ st.mem⟩⟩⟩

/-- A block with no call from a run per entry. -/
theorem ofRun {N N' : Nat} {R R' : Env → Bytes → E.Regs} {M M' : Env → Bytes → Memory → Prop}
    {A : List Access} {n c : Nat}
    (h : ∀ e m', Good C e m' → E.Run C.base e.cpu.mem N (R e m') (M e m') N' (R' e m') (M' e m') A n [] ∧
      ∀ x ∈ A, Q C e m' x) (hn : n ≤ c) : RunG C N R M N' R' M' c :=
  ⟨A, n, [], hn, fun x hx => by simp at hx, fun e m g => ⟨(h e m g).1, fun _ _ _ => (h e m g).2⟩⟩

/-- A case split on a fact that holds for every good entry or for none. -/
theorem cases {N N' : Nat} {R R' : Env → Bytes → E.Regs} {M M' : Env → Bytes → Memory → Prop} {c : Nat}
    (P : Prop) (h1 : P → RunG C N R M N' R' M' c) (h2 : ¬P → RunG C N R M N' R' M' c) :
    RunG C N R M N' R' M' c := by
  by_cases hp : P
  · exact h1 hp
  · exact h2 hp

end RunG

/-! ## The reference values at a good entry -/

section
variable {C : Call} {e : Env} {m' : Bytes} (g : Good C e m')
include g

theorem Good.desc : AgreeOn (descriptorBytes C.m C.a.desc) C.m m' := fun p hp => g.agree p (Or.inl hp)

theorem Good.same : DescSame (D C.m C.a) (D m' C.a) := descSame_of_agree g.ref.1.1 g.desc

theorem Good.sameBytes {x n : Nat} (hf : Fits x n) (h : ∀ p, Within x n p → pubRead C.m C.a p) :
    SameBytes C.m m' x n := by
  intro i hi
  apply g.agree
  apply h
  unfold Within; unfold Fits at hf
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega

theorem Good.u64 {x : Nat} (hf : Fits x 8) (h : ∀ p, Within x 8 p → pubRead C.m C.a p) :
    u64At m' x = u64At C.m x :=
  Ssz.Proofs.Reference.Frame.u64At_same (g.sameBytes hf h)

theorem Good.idx : nodeIndex m' C.a = nodeIndex C.m C.a := nodeIndex_same g.same _

theorem Good.sref : slotRef m' C.a = slotRef C.m C.a := by
  have hf := g.ref.2.2.2.1
  unfold Fits at hf
  exact slotAt_same (g.sameBytes (by unfold Fits; omega) fun p hp => Or.inr (Or.inr (Or.inl hp)))

theorem Good.outEq : out m' C.a = out C.m C.a := by
  have hf := g.ref.2.2.2.2.2.2.1
  unfold Fits at hf
  exact g.u64 (by unfold Fits; omega) fun p hp => Or.inr (Or.inr (Or.inr (Or.inl hp)))

theorem Good.ctxW : ctxWrite m' C.a.ctx = ctxWrite C.m C.a.ctx := by
  have hf := g.ref.1.2.2.1
  unfold Fits at hf
  refine g.u64 (by unfold Fits; omega) fun p hp => Or.inr (Or.inl ?_)
  unfold Within at *; omega

theorem Good.wrEq : writes m' C.a = writes C.m C.a := by
  unfold writes; rw [g.ctxW]

theorem Good.slotAgree : SlotAgree C.m m' C.a.desc (nodeIndex C.m C.a) (slotRef C.m C.a) :=
  ⟨g.ref.1.1, g.ref.2.2.2.2.1, g.desc, fun p hp => g.agree p (Or.inr (Or.inr (Or.inr (Or.inr hp))))⟩

theorem Good.spanEq : slotSpan (D m' C.a) m' (nodeIndex m' C.a) (slotRef m' C.a) =
    slotSpan (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) := by
  rw [g.idx, g.sref]; exact g.slotAgree.slotSame.span

theorem Good.encEq : Ssz.Reference.encodeValue (D m' C.a) m' (nodeIndex m' C.a) (slotRef m' C.a) =
    Ssz.Reference.encodeValue (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) := by
  rw [g.idx, g.sref]
  exact encodeValue_frame_at g.ref.1.1 g.desc g.ref.2.2.2.2.1 g.slotAgree.span

theorem Good.lenEq : encodedLength m' C.a = encodedLength C.m C.a := by
  unfold encodedLength
  rw [g.idx, g.sref]
  exact congrArg ByteArray.size (Ssz.Proofs.Reference.Frame.encodeWalk_frame g.slotAgree)

/-- A byte of `pubRead` is readable at the actual entry. -/
theorem Good.rd {p : Crypto.Baseline.Address} (h : pubRead C.m C.a p) : readable m' C.a p := by
  rcases h with h | h | h | h | h
  · left; left; unfold descriptorBytes; have := g.same.size; unfold D at this; rw [this]; exact h
  · left; right; left; unfold Within at *; omega
  · right; left; unfold Within at *; omega
  · right; right; left; unfold Within at *; omega
  · right; right; right; rw [g.spanEq]; exact h

end

end Ssz.RISCV64.ssz_encode_value
