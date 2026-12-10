import SszProofs.ARM64.ssz_decode_value.PathF47A

/-!
Group (f), labels 47 and 49: the facts of the loops and the `NEXT_END` macro.

- `LS e m a v stf s1 st w u`: the state of the span loop and the bodies loop (the walk after pass 1
  is `s1`, the cursor holds `st`; the word at `S0 + 176` is `w`); `LS.kp`, `LS.of_PS`, `off_in2`.
- `NE N`: the words of `NEXT_END` at `N` (7508 in label 47, 7608 in label 49) and its branch targets.
- `ne_scan`: the loop over the fixed fields (`N + 8`).
- `next_end`: `N` to `N + 56`: X9 = the next variable field's record (0 when none), X10 = where
  the body of the current variable field ends.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut subFlags flags_c)
open Ssz.Layout (u64At TypeField SlotRef)
open Ssz.Reference (u32At DState nodeRec fieldRecs fieldVariable decFixedPass decFields decFinish varSpans
  checkSpans decBodies)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt DecCall fields_err fields_eq step_fields)
open Ssz.Proofs.Reference.EncodeComposes (fw)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The state of the loops of labels 47 and 49. -/
structure LS (e : Env) (m : Bytes) (a : Args) (v : Nat) (stf s1 st : DState) (w : Nat) (u : State) : Prop where
  hF : FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf
  pass : decFixedPass (D m a) (kid m a) v (endAddr m a) (fsl m a) stf = .ok s1
  pos : s1.pos = stf.pos + (((fsl m a).take (nd m a).length).map (fw (D m a))).sum
  pe : s1.pos ≤ endAddr m a
  x22 : u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 v
  x25 : u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (scope m a)
  l184 : u.mem.read64 (S0 e.state + 184#64) = BitVec.ofNat 64 (fa m a (nd m a).length)
  l168 : u.mem.read64 (S0 e.state + 168#64) = BitVec.ofNat 64 stf.pos
  l176 : u.mem.read64 (S0 e.state + 176#64) = BitVec.ofNat 64 w
  cur : CurAt m a u st
  so : StoresIn m a st

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

theorem LS.kp {v w : Nat} {stf s1 st : DState} {x u : State} (p : LS e m a v stf s1 st w u) (hm : x.mem = u.mem)
    (r22 : x.readReg64 (.gpr 22#5) = u.readReg64 (.gpr 22#5))
    (r25 : x.readReg64 (.gpr 25#5) = u.readReg64 (.gpr 25#5)) : LS e m a v stf s1 st w x :=
  ⟨p.hF, p.pass, p.pos, p.pe, by rw [r22]; exact p.x22, by rw [r25]; exact p.x25, by rw [hm]; exact p.l184,
    by rw [hm]; exact p.l168, by rw [hm]; exact p.l176, p.cur.mem_eq hm, p.so⟩

theorem LS.of_PS {v : Nat} {stf st : DState} {u : State} (p : PS e m a v stf (nd m a).length st u) :
    LS e m a v stf st st (fv m a (nd m a).length) u :=
  ⟨p.hF, pass_all p, p.pos, p.pe, p.x22, p.x25, p.l184, p.l168, p.l176, p.cur, p.so⟩

/-- The first variable field's offset word (any variable field's) lies in the bytes read. -/
theorem off_in2 (he : entry m a) {v w : Nat} {stf s1 st : DState} {u : State} (p : LS e m a v stf s1 st w u)
    {i : Nat} (hi : i < (fsl m a).length) (hv : fieldVariable (fsl m a)[i] = true) :
    pos m a ≤ stf.pos + (fsl m a)[i].sszOffset ∧ stf.pos + (fsl m a)[i].sszOffset + 4 ≤ s1.pos := by
  have hk := p.hF.1
  obtain ⟨_, hfv, ho⟩ := ffacts he hk hi
  have hp0 : stf.pos = pos m a := by
    obtain ⟨_, _, h⟩ := p.hF
    rcases h with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ <;> rfl
  have h4 : fw (D m a) (fsl m a)[i] = 4 := by
    rw [hv] at hfv
    rw [fw_eq, if_pos (by simpa using hfv.symm)]
  have hs := sum_succ (D m a) hi
  have hall : (((fsl m a).take (i + 1)).map (fw (D m a))).sum ≤
      (((fsl m a).take (nd m a).length).map (fw (D m a))).sum := by
    rw [← fsl_len, List.take_length]
    have := congrArg (fun l => (l.map (fw (D m a))).sum) (List.take_append_drop (i + 1) (fsl m a))
    simp only [List.map_append, List.sum_append] at this
    omega
  have hpos := p.pos
  omega

theorem fa_succ (k : Nat) : fa m a (k + 1) = fa m a k + 32 := by
  unfold fa Ssz.Layout.Descriptor.fieldAddr; simp only [Ssz.Layout.fieldStride]; omega

theorem ofNat_fa_succ (k : Nat) : BitVec.ofNat 64 (fa m a k) + (0x020#12 : BitVec 12).zeroExtend 64 =
    BitVec.ofNat 64 (fa m a (k + 1)) := by
  rw [fa_succ, ← ofNat_add]; rfl

/-- The flag word of record `r` has bit 0 set exactly for a variable field. -/
theorem lsb_of {r : Nat} (hr : r < (fsl m a).length) {t : BitVec 64}
    (h : t = BitVec.ofNat 64 (u64At m (fa m a r + 24))) : t.getLsbD 0 = fieldVariable (fsl m a)[r] := by
  have hflag : u64At m (fa m a r + 24) = (fsl m a)[r].flags := by rw [fsl_get]; rfl
  rw [h, hflag, BitVec.getLsbD_ofNat]
  simp [Nat.testBit_zero, fieldVariable]

/-- The words of `NEXT_END` at `N`. -/
structure NE (N : Nat) : Prop where
  pN : Plain N
  pE : Plain (N + 56)
  i0 : instrAt N = some (.ldr .W64 .X64 false (.gpr 11#5) (.Offset .sp (BitVec.ofNat 64 184)))
  i4 : instrAt (N + 4) = some (.addSubImm .W64 .ADD (.gpr 9#5) (.gpr 28#5) 0x020#12 false)
  i8 : instrAt (N + 8) = some (.addSubShift .W64 .SUBS .xzr (.gpr 9#5) (.gpr 11#5) .LSL 0)
  i12 : instrAt (N + 12) = some (.bCond .CS 0x0000000000000024#64)
  i16 : instrAt (N + 16) = some (.ldr .W64 .X64 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x0000000000000018#64))
  i20 : instrAt (N + 20) = some (.tbz .W32 true (.gpr 12#5) 0 0x000000000000000c#64)
  i24 : instrAt (N + 24) = some (.addSubImm .W64 .ADD (.gpr 9#5) (.gpr 9#5) 0x020#12 false)
  i28 : instrAt (N + 28) = some (.b 0xffffffffffffffec#64)
  i32 : instrAt (N + 32) = some (.ldr .W64 .X64 false (.gpr 12#5) (.Offset (.gpr 9#5) 0x0000000000000010#64))
  i36 : instrAt (N + 36) = some (.ldr .W64 .X64 false (.gpr 13#5) (.Offset .sp (BitVec.ofNat 64 168)))
  i40 : instrAt (N + 40) = some (.ldr .W32 .W32 false (.gpr 10#5) (.RegOffset (.gpr 13#5) (.gpr 12#5) .UXTX 0))
  i44 : instrAt (N + 44) = some (.b 0x000000000000000c#64)
  i48 : instrAt (N + 48) = some (.moveWide .W64 .MOVZ (.gpr 9#5) 0x0000#16 0)
  i52 : instrAt (N + 52) = some (.logicalShift .W64 .ORR (.gpr 10#5) .xzr (.gpr 25#5) .LSL 0)
  d12 : BitVec.ofNat 64 (N + 12) + 0x0000000000000024#64 = BitVec.ofNat 64 (N + 48)
  d20 : BitVec.ofNat 64 (N + 20) + 0x000000000000000c#64 = BitVec.ofNat 64 (N + 32)
  d28 : BitVec.ofNat 64 (N + 28) + 0xffffffffffffffec#64 = BitVec.ofNat 64 (N + 8)
  d44 : BitVec.ofNat 64 (N + 44) + 0x000000000000000c#64 = BitVec.ofNat 64 (N + 56)

theorem NE.p {N : Nat} (ne : NE N) {k : Nat} (hk : k ≤ 56) (h4 : k % 4 = 0) : Plain (N + k) := by
  have h1 := ne.pN
  have h2 := ne.pE
  unfold Plain at *
  omega

end

theorem ne6260 : NE 7508 :=
  ⟨by decide, by decide, i7508, i7512, i7516, i7520, i7524, i7528, i7532, i7536, i7540, i7544, i7548, i7552, i7556,
    i7560, by decide, by decide, by decide, by decide⟩

theorem ne6360 : NE 7608 :=
  ⟨by decide, by decide, i7608, i7612, i7616, i7620, i7624, i7628, i7632, i7636, i7640, i7644, i7648, i7652, i7656,
    i7660, by decide, by decide, by decide, by decide⟩

end Ssz.ARM64.ssz_decode_value
