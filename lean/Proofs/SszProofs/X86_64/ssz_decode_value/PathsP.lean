import SszProofs.X86_64.ssz_decode_value.SelfCall5

/-! The statements of groups (c) and (d) on x86-64 with the two changes their proofs need
(handoff note, "Self call C D run (x86-64)", Paths.lean change requests).

- `RegionOffStack` (SelfCall.lean): every group with a child call needs it in write mode
  (the child's entry), and `Setup` does not give it. `PathCV`, `PathDV` take it next to
  `Setup`; `pathC_of`, `pathD_of` give `PathC`, `PathD` from a proof that every `Setup`
  meets it.
- `J486P`: label 31 (486) with a budget of 96 steps. Label 30 (381, budget 64) reaches 486
  after 3 more steps (381 load, 386 `cmp`, 390 `jne`), so `J381` cannot be proved from
  `J486` with the budget 64. `j486_of_P`: `J486P` gives `J486`.

The x86-64 labels are continuations from one state (`∀ u n, Reach e m a u n → …`, with the
trace chosen after the state): the RISC-V problem P1 (a run statement that fixes the
accesses and the step count before the start state) does not arise here, so a child call
fits every label as it is. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt PartAt)

/-! ## The entry through projections

The only positional patterns on `entry` in the self call and the groups (c), (d) files. -/

section
variable {m : Bytes} {a : Args}

theorem context_of_entry' (he : entry m a) : Context m a.ctx a.desc := he.1

theorem descValid_of_entry (he : entry m a) : DescriptorValid m a.desc := (context_of_entry' he).1

theorem ctxFits_of_entry (he : entry m a) : a.ctx + 64 ≤ 2 ^ 64 := (context_of_entry' he).2.2.1

theorem ctxNodes_of_entry (he : entry m a) : ctxNodes m a.ctx = a.desc + (D m a).nodesOffset :=
  (context_of_entry' he).2.2.2.1

theorem isNodeAddr_of_entry (he : entry m a) : (D m a).IsNodeAddr a.node := he.2.1

end

section
variable (SB : Bytes → Args → Nat) (e : Env) (m : Bytes) (a : Args)

/-- 486 (label 31) with a budget of 96 steps. -/
def J486P : Prop :=
  ∀ u n r b stp, Reach e m a u n → n ≤ 96 → Core e m a u → u.rip = pcOf dv e.link 486 →
    PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp →
    (nd m a).kind ≠ kindContainer →
    u.regs.get .r14 = nv r → u.regs.get .r15 = nv b → u.regs.get .rbp = nv (scope m a) →
    u.regs.get .rcx = nv (nd m a).kind → CurAt e m a u stp → Fin SB e m a

end

theorem j486_of_P {SB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args} (h : J486P SB e m a) :
    J486 SB e m a :=
  fun u n r b stp hr hn hc pc hp hk r14 r15 rbp rcx cur => h u n r b stp hr (by omega) hc pc hp hk r14 r15 rbp rcx cur

/-- (c) with `RegionOffStack`. -/
def PathCV (SB : Bytes → Args → Nat) : Prop :=
  ∀ e m a, Setup e m a → RegionOffStack e m a → IH SB m a → J1967 SB e m a → J244 SB e m a

/-- (d) with `RegionOffStack` and `J486P`. -/
def PathDV (SB : Bytes → Args → Nat) : Prop :=
  ∀ e m a, Setup e m a → RegionOffStack e m a → IH SB m a → J486P SB e m a → J1967 SB e m a → J381 SB e m a

theorem pathC_of {SB : Bytes → Args → Nat} (P : PathCV SB) (hV : ∀ e m a, Setup e m a → RegionOffStack e m a) :
    PathC SB :=
  fun e m a h ih j1967 => P e m a h (hV e m a h) ih j1967

theorem pathD_of {SB : Bytes → Args → Nat} (P : PathDV SB) (hV : ∀ e m a, Setup e m a → RegionOffStack e m a)
    (hB : ∀ e m a, Setup e m a → J1342 SB e m a → J1967 SB e m a → J486P SB e m a) (hE : PathE SB) :
    PathD SB :=
  fun e m a h ih _ j1967 => P e m a h (hV e m a h) ih (hB e m a h (hE e m a h ih j1967) j1967) j1967

end Ssz.X86_64.ssz_decode_value
