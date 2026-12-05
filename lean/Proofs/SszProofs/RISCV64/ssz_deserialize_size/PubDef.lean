import SszProofs.RISCV64.ssz_deserialize_size.Main

/-! The public trace of `ssz_deserialize_size` on RISC-V (section 8, confidentiality): the
statement of the callee's trace that the proof needs (`DecTraceTop`), and the facts that two
runs with the same public values and memories that agree on the readable bytes call the callee
with call memories that agree on the bytes the callee's trace depends on.

`DecTraceTop m a` is the narrow decode trace statement at the top call: every finished run from
an admissible entry (stack bound `cBound = 4224`) whose memory `m'` agrees with `m` on `pubReadT m a`,
with the same load base and the same `sp`, has the accesses, the length and the calls fixed by
`base`, `sp`, `m`, `a`. The agreement set `pubReadT` is the decode `pubRead` (descriptor, the four
`Ctx` words the routine loads, the slot, the cursor and the encoded bytes) without the
`cursor.next` word for a slot whose form is not `SSZ_FORM_PLACE`: the caller of a variable-size
root does not store `next` (the stack word holds whatever it held), and the callee stores
`p + value_fixed` there before it reads it. -/

namespace Ssz.RISCV64.ssz_deserialize_size

open Crypto.RISCV64
open Ssz.Contract.DeserializeSize
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- The bytes the callee's trace may depend on at a top call: the descriptor, bytes 0 to 31 of the
`Ctx`, the slot, `cursor.pos`, `cursor.next` when the slot's form is `SSZ_FORM_PLACE`, and the
encoded bytes. -/
def pubReadT (m : Bytes) (a : Ssz.Contract.DecodeValue.Args) (p : Crypto.Baseline.Address) : Prop :=
  Within a.desc (descriptorAt m a.desc).size p ∨ Within a.ctx 32 p ∨ Within a.slot 32 p ∨
    Within a.cursor 8 p ∨
    ((Ssz.Contract.DecodeValue.slotRef m a).form = formPlace ∧ Within (a.cursor + 8) 8 p) ∨
    Within (Ssz.Contract.DecodeValue.pos m a)
      (Ssz.Contract.DecodeValue.endAddr m a - Ssz.Contract.DecodeValue.pos m a) p

/-- The callee's trace statement at the top call (stack bound `cBound`). -/
def DecTraceTop (m : Bytes) (a : Ssz.Contract.DecodeValue.Args) : Prop :=
  ∀ base sp : Addr, ∃ (A : List Access) (n : Nat) (cs : List String),
    ∀ (e : Env) (m' : Bytes), e.base = base → e.cpu.reg 2 = sp → Ssz.Contract.DecodeValue.entry m' a →
      ssz_decode_value.AdmB cBound e m' a → (∀ p, pubReadT m a p → m' p = m p) →
      ∀ fuel out trace, Ssz.RISCV64.runCall e.base e.cpu 0 fuel = some (out, trace) →
        Machine.accesses trace = A ∧ trace.length = n ∧ Machine.calls e.base trace = cs

/-- **The hypothesis of `public_trace_of`.** `DecTraceTop` at every entry of the callee that fits
the stack bound `cBound = 4224` (22 frames of 192 bytes). -/
def DecTraceTop4224 : Prop :=
  ∀ (m : Bytes) (a : Ssz.Contract.DecodeValue.Args), Ssz.Contract.DecodeValue.entry m a →
    ssz_decode_value.frameBytes * ssz_decode_value.rank m a ≤ cBound → DecTraceTop m a

/-! ## Words and bytes -/

theorem bytes_of_read64 {m1 m2 : Memory} {a : Addr} (h : m1.read64 a = m2.read64 a) {i : Nat} (hi : i < 8) :
    m1.read8 (a + ofN i) = m2.read8 (a + ofN i) := by
  rw [← Ssz.RISCV64.Bytes.read64_byte _ _ _ hi, ← Ssz.RISCV64.Bytes.read64_byte _ _ _ hi, h]

theorem read64_of_u64 {mem : Memory} {x v : Nat} (h : u64At (fun p => mem.read8 p) x = v) :
    mem.read64 (ofN x) = ofN v := by
  apply BitVec.eq_of_toNat_eq
  rw [← Ssz.RISCV64.ContractBridge.u64At_read64 _ mem (fun _ => rfl), h, toNat_of]
  rw [← h]; exact u64_lt _ _

/-- Two memories whose word at `x` holds the same number agree on its bytes. -/
theorem word_bytes {M1 M2 : Memory} {x v : Nat} (hx : x + 8 ≤ 2 ^ 64)
    (h1 : u64At (fun p => M1.read8 p) x = v) (h2 : u64At (fun p => M2.read8 p) x = v) :
    ∀ p : Crypto.Baseline.Address, Within x 8 p → M1.read8 p = M2.read8 p := by
  intro p hp
  unfold Within at hp
  have e1 := read64_of_u64 h1
  have e2 := read64_of_u64 h2
  have hpe : p = ofN x + ofN (p.toNat - x) := by
    apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
  rw [hpe]
  exact bytes_of_read64 (e1.trans e2.symm) (by omega)

/-! ## The public values of two entries -/

/-- A readable word holds the same number in two memories that agree on readable bytes. -/
theorem u64_agree {m₁ m₂ : Bytes} {a : Args} {x : Nat} (h : ReadOk m₁ a x)
    (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) : u64At m₂ x = u64At m₁ x := by
  apply Ssz.Proofs.Reference.Frame.u64At_same
  apply Ssz.Proofs.Reference.Frame.sameBytes_of_agree _ h.fit
  intro p hp
  unfold Within at hp
  have hpe : p = ofN (x + (p.toNat - x)) := by
    apply BitVec.eq_of_toNat_eq; rw [toNat_of (by omega)]; omega
  rw [hpe]
  exact (agree _ (h.rd _ (by omega))).symm

/-- The public values of two entries that agree on the readable bytes are equal. -/
theorem pub_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (ent₁ : entry m₁ a)
    (hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2) (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    pubOf e₂ m₂ a = pubOf e₁ m₁ a := by
  have r8 := u64_agree (rd_desc ent₁ (k := 8) (by decide) (by decide)) agree
  have r40 := u64_agree (rd_desc ent₁ (k := 40) (by decide) (by decide)) agree
  have r24 := u64_agree (rd_desc ent₁ (k := 24) (by decide) (by decide)) agree
  have rs := u64_agree (rd_scr ent₁) agree
  have hnd : nd m₂ a = nd m₁ a := by unfold nd nOff rootI; rw [r8, r40]
  have n64 := u64_agree (rd_node ent₁ (k := 64) (by decide) (by decide)) agree
  have n24 := u64_agree (rd_node ent₁ (k := 24) (by decide) (by decide)) agree
  have n0 := u64_agree (rd_node ent₁ (k := 0) (by decide) (by decide)) agree
  have n32 := u64_agree (rd_node ent₁ (k := 32) (by decide) (by decide)) agree
  have b8 := u64_agree (rd_bl ent₁ (k := 8) (by decide) (by decide)) agree
  have b16 := u64_agree (rd_bl ent₁ (k := 16) (by decide) (by decide)) agree
  simp only [Nat.add_zero] at n0
  unfold pubOf nOff rootI fOff scr nScr nSsz nKind nMem bOff bCnt
  rw [hsp, r8, r40, r24, rs, hnd, n64, n24, n0, n32, b8, b16]

/-- The callee's arguments in the public values. -/
theorem calleeA_eq {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    (C : CallFacts e m a P) :
    calleeA m a P = ⟨a.scratch + 96, ndP a P, slN P, slN P + 32, a.type, 0⟩ := by
  unfold calleeA Ssz.Proofs.Reference.CallSite.DecodeTop.topArgs; rw [nodeAddr_eq g C]

end Ssz.RISCV64.ssz_deserialize_size
