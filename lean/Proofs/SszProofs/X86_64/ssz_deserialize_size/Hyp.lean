import SszProofs.X86_64.ssz_decode_value.Lift

/-! The callee hypothesis of `ssz_deserialize_size` and `ssz_deserialize` on x86-64: the
decode contract with the stack grant by frames.

`ssz_decode_value.spec.stackBound` is the constant `decodeStack .x86_64` = 4224 bytes (24
frames of 176). At the top call of the deserialize pair the frame of the caller (128 bytes)
is already used, and the grant of the pair is `deserializeStack .x86_64` = 4000, so the
callee gets 3872 = 22 frames (`top_stack_exact`: exact at 12 levels). `spec.Equal` of the
decode contract (bound 4224) cannot be applied there. The hypothesis is the same contract
with the stack bound `boundW` (`rank` frames of 176 bytes, `DecodeBounds.dv_stack_spec`):

* `bspec`: `ssz_decode_value.spec` with `stackBound := boundW`;
* `bmachine`: its x86-64 machine (the bound of the admissible environment is `boundW m a`);
* `DecodeFrame SB`: `bspec.Equal .x86_64 SB bmachine`.

The decode proof gives it from the induction's contract: `equalB_of_W` below turns
`specW.Equal .x86_64 SB machineW` (`ssz_decode_value.equalW_of_body`) into `DecodeFrame SB`
with the reference fact `StoresIn` (`ssz_decode_value.storesIn`, Paths.lean). -/
namespace Ssz.X86_64.DeSer
open X86 Ssz.X86_64 Machine Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.X86_64.ssz_decode_value (boundW rank specW machineW StoresIn args dv readableW writableW resultW
  equalAt_change writableW_sub result_of_W)

/-- The decode contract with the stack grant by frames. -/
def bspec : Ssz.Contract.Spec Ssz.Contract.DecodeValue.Args :=
  { Ssz.Contract.DecodeValue.spec with stackBound := fun _ => boundW }

/-- Its x86-64 machine. -/
def bmachine : Ssz.Contract.Machine Ssz.Contract.DecodeValue.Args :=
  Machine.machine dv args boundW readable writable

/-- The callee hypothesis: `ssz_decode_value` meets its contract at every entry with a stack
grant of `rank` frames, in at most `SB` steps. -/
def DecodeFrame (SB : Bytes → Ssz.Contract.DecodeValue.Args → Nat) : Prop :=
  bspec.Equal .x86_64 SB bmachine

theorem DecodeFrame.at_entry {SB : Bytes → Ssz.Contract.DecodeValue.Args → Nat}
    (h : DecodeFrame SB) {m : Bytes} {a : Ssz.Contract.DecodeValue.Args}
    (ent : Ssz.Contract.DecodeValue.entry m a) : LocalCall.EqualAt bspec .x86_64 SB bmachine m a := by
  intro e adm
  exact h e m a ent adm

theorem decode_frame_admissible {e : Env} {m : Bytes} {a : Ssz.Contract.DecodeValue.Args}
    (adm : Admissible dv (args a) (readable m a) (writable m a) e m)
    (bound : e.bound = boundW m a) : bmachine.admissible e m a :=
  ⟨adm, bound⟩

/-- The induction's `Spec.Equal` gives `DecodeFrame`. -/
theorem equalB_of_W (hR : StoresIn) {SB : Bytes → Ssz.Contract.DecodeValue.Args → Nat}
    (h : specW.Equal .x86_64 SB machineW) : DecodeFrame SB := by
  unfold DecodeFrame
  rw [LocalCall.equal_iff] at h ⊢
  intro m a he
  have h0 : ∀ p, readableW m a p → readable m a p ∨ writable m a p := fun p hp => by
    rcases hp with r | ⟨hw, hr⟩
    · exact Or.inl r
    · exact Or.inr ((Ssz.X86_64.ssz_decode_value.writable_iff m a p).mpr (Or.inr ⟨hw, hr⟩))
  exact equalAt_change (sp := bspec) (R := readableW) (W := writableW) (Res := resultW) (b := boundW)
    (B := boundW) (r := dv) (argsOf := args) (Nat.le_refl _) (Nat.le_refl _) h0
    (writableW_sub hR he) (result_of_W he) (h m a he)

end Ssz.X86_64.DeSer
