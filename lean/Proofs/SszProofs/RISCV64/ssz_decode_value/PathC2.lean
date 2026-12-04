import SszProofs.RISCV64.ssz_decode_value.PathC1

/-! Group C, the loop at 0x127c: the exit when every entry is done (`c20Exit`, `beqz s9` to
288) and one entry (`c20Iter`): `ld s6 ssz_size`, `DE_CHILD` (the child slot at `sp`, a0 to
a3), the self call at 0x1296, `bnez a0` (a refusal to 280), then `s10 += mem_size`,
`s9 −= 1`, `j 0x127c`. -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.RISCV64.ssz_decode_value.PathE (en eAddr nodeWords)
open Ssz.Proofs.Reference.CallSite.DecodeRel (DecCall)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem decOne (m : Nat) : ofN (m + 1) + 0xffffffffffffffff = ofN m := by
  rw [BitVec.ofNat_add, BitVec.add_assoc, show (ofN 1 + 0xffffffffffffffff : BitVec 64) = 0 from by decide]
  exact BitVec.add_zero _

section
variable {C : Call} (g : Good C)
include g

/-- The exit run: `beqz s9` taken. -/
theorem Good.exitRun (st : DState) :
    RunC C 0x127c (VLc C (nd C).length) (MLc C st) 0x18a2 (viewOk C) (MLc C st) 1 := by
  have hs := span_ge
  have h25 : Function.update (VLc C (nd C).length) 0 (some 0) 25 = some (ofN 0) := by
    rw [Function.update_of_ne (by decide)]
    show MerkleRec.regsOf _ 25 = _
    rw [Nat.sub_self]
    rfl
  have B := RunC.zero (RunC.f1 (C := C) (ssz_encode_value.E.brT (R := Function.update (VLc C (nd C).length) 0 (some 0))
    (M := MLc C st) (T := 0x18a2) (vx := ofN 0) (vy := 0) at_fc (by omega) (by decide) h25 rfl (by decide)
    (by decide)))
  refine B.mono (fun _ _ h => h) (fun _ h => h) ?_ (fun _ h => h)
  unfold viewOk VLc keep
  wkrF

/-- Every entry done: `beqz s9` to 288. -/
theorem Good.c20Exit : LoopC C (nd C).length := by
  intro st _ _
  rw [restC_end]
  exact OutcomeP.ofOk rfl ((RunP.ofC (g.exitRun st)).le (by omega))

/-- `bnez a0` after the call, taken (a refusal). -/
theorem Good.bnezT {R : Regs} {M : Memory → Prop} {x : Nat} (hx0 : x ≠ 0) (hx64 : x < 2 ^ 64)
    (h10 : R 10 = some (ofN x)) : RunC C 0x129a R M 0x18fe (Function.update R 0 (some 0)) M 1 := by
  have hs := span_ge
  exact RunC.zero (RunC.f1 (ssz_encode_value.E.brT (R := Function.update R 0 (some 0)) (M := M) (T := 0x18fe)
    (vx := ofN x) (vy := 0) at_11a (by omega) (by decide) (by rw [Function.update_of_ne (by decide)]; exact h10)
    (by rw [Function.update_self])
    (by rw [show (0 : Addr) = ofN 0 from rfl, tkF_ne hx64 (by decide)]; simp [hx0]) (by decide)))

/-- `bnez a0` not taken, then `s10 += mem_size`, `s9 −= 1`, `j 0x127c`. -/
theorem Good.c20Next {R : Regs} {M : Memory → Prop} (cf : CF C) {k : Nat} (hk : k < (nd C).length)
    (h10 : R 10 = some (ofN 0)) (h24 : R 24 = some (ofN (eAddr C)))
    (h25 : R 25 = some (ofN ((nd C).length - k))) (h26 : R 26 = some (ofN ((sl C).p + k * (en C).memSize)))
    (hM : ∀ mem, M mem → Frm C mem) :
    RunC C 0x129a R M 0x127c (Function.update (Function.update (Function.update (Function.update R 0 (some 0)) 6 (some (ofN (en C).memSize)))
      26 (some (ofN ((sl C).p + (k + 1) * (en C).memSize)))) 25 (some (ofN ((nd C).length - (k + 1))))) M 5 := by
  have hs := span_ge
  have B1 := RunC.zero (RunC.f1 (C := C) (ssz_encode_value.E.brF (R := Function.update R 0 (some 0)) (M := M)
    (vx := ofN 0) (vy := 0) at_11a (by omega) (by decide) (by rw [Function.update_of_ne (by decide)]; exact h10)
    (by rw [Function.update_self]) (by decide)))
  have B2 := RunC.snoc B1 (PathE.ldNode g (j := (nd C).element) (k := 32) at_11e (by omega) (by decide) (by decide)
    cf.eLt h24 rfl (by decide) (by decide) hM)
  rw [(nodeWords C _).2.2.2] at B2
  have e1 : (sl C).p + k * (en C).memSize + (en C).memSize = (sl C).p + (k + 1) * (en C).memSize := by ring
  have B3 := RunC.snoc B2 (RunC.f1 (ssz_encode_value.E.add (vx := ofN ((sl C).p + k * (en C).memSize))
    (vy := ofN (en C).memSize) (val := ofN ((sl C).p + (k + 1) * (en C).memSize)) at_122 (by omega) (by decide)
    (by decide) h26 rfl
    (by rw [← BitVec.ofNat_add, e1])))
  have e2 : (nd C).length - k = (nd C).length - (k + 1) + 1 := by omega
  have B4 := RunC.snoc B3 (RunC.f1 (ssz_encode_value.E.addi (v := ofN ((nd C).length - k))
    (val := ofN ((nd C).length - (k + 1))) at_124 (by omega) (by decide) (by decide)
    h25
    (by rw [e2, decOne])))
  have B5 := RunC.snoc B4 (RunC.f1 (ssz_encode_value.E.jump (T := 0x127c) at_126 (by omega) (by decide) (by decide)))
  exact B5

/-- **One entry.** -/
theorem Good.c20Iter (hHR : HoldsOfResult) (hEP : CallErrPos) (hKW : KidWrite) (hVF : VecFit)
    (h20 : Is20 C) (cf : CF C) (hsc : scope C.m C.a = (nd C).sszSize) {k : Nat} (hk : k < (nd C).length)
    (hJ : LoopC C (k + 1)) : LoopC C k := by
  intro st hpre si
  have hs := span_ge
  obtain ⟨tp, nx⟩ := hVF C g h20 hsc k st hk hpre
  have hcall : KidF C (nd C).element (tC C k) (en C).sszSize st :=
    DecCall.vec cf.pl cf.ss cf.kc cf.kv hsc k hk st hpre
  have hps : st.pos < 2 ^ 64 := by
    obtain ⟨⟨⟨_, _, _, hpe, _⟩, _, _, he63, _⟩, _⟩ :=
      (Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk g.ent hcall).1
    omega
  have hl64 : (nd C).length - k < 2 ^ 64 := by have := cf.len64; omega
  -- 0x127c .. 0x1296
  have R1 := RunC.zero (RunC.f1 (C := C) (ssz_encode_value.E.brF (R := Function.update (VLc C k) 0 (some 0))
    (M := fun mem => Frm C mem ∧ CurF C st mem ∧ LocW C [] mem) at_fc (by omega) (by decide) rfl rfl
    (by rw [show (0 : Addr) = ofN 0 from rfl, tkF_eq hl64 (by decide)]; simp only [decide_eq_false_iff_not]; omega)))
  have R2 := RunC.snoc R1 (PathE.ldNode g (j := (nd C).element) (k := 24) at_100 (by omega) (by decide) (by decide)
    cf.eLt rfl rfl (by decide) (by decide) (fun _ h => h.1))
  rw [(nodeWords C _).2.2.1] at R2
  have R3 := RunC.snoc R2 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ CurF C st mem ∧ LocW C [(0, ofN ((sl C).p + k * (en C).memSize))] mem)
    at_104 (by omega) (by decide) rfl rfl (g.slotAl (k := 0) (by decide) (by decide)) (g.slotW (k := 0) (by decide))
    (fun mem H => ⟨Frm.locStore g H.1 (j := 0) (by decide) (by decide) _, CurF.locStore g H.2.1 (j := 0) (by decide) _,
      LocW.ofStore g H.2.2 (by simp) (j := 0) (by decide) (by simp) _⟩))
    (g.qSlot (k := 0) (by decide) .double (by decide) true))
  have R4 := RunC.snoc R3 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ CurF C st mem ∧
      LocW C [(8, ofN (sl C).b), (0, ofN ((sl C).p + k * (en C).memSize))] mem)
    at_106 (by omega) (by decide) rfl rfl (g.slotAl (k := 8) (by decide) (by decide)) (g.slotW (k := 8) (by decide))
    (fun mem H => ⟨Frm.locStore g H.1 (j := 8) (by decide) (by decide) _, CurF.locStore g H.2.1 (j := 8) (by decide) _,
      LocW.ofStore g H.2.2 (by simp) (j := 8) (by decide) (by simp) _⟩))
    (g.qSlot (k := 8) (by decide) .double (by decide) true))
  have R5 := RunC.snoc R4 (RunC.f1 (ssz_encode_value.E.li at_108 (by omega) (by decide) (by decide)))
  have R6 := RunC.snoc R5 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ CurF C st mem ∧
      LocW C [(16, 0x0), (8, ofN (sl C).b), (0, ofN ((sl C).p + k * (en C).memSize))] mem)
    at_10a (by omega) (by decide) rfl rfl (g.slotAl (k := 16) (by decide) (by decide)) (g.slotW (k := 16) (by decide))
    (fun mem H => ⟨Frm.locStore g H.1 (j := 16) (by decide) (by decide) _, CurF.locStore g H.2.1 (j := 16) (by decide) _,
      LocW.ofStore g H.2.2 (by simp) (j := 16) (by decide) (by simp) _⟩))
    (g.qSlot (k := 16) (by decide) .double (by decide) true))
  have R7 := RunC.snoc R6 (RunC.f2 (ssz_encode_value.E.sd
    (M' := fun mem => Frm C mem ∧ CurF C st mem ∧
      LocW C [(24, ofN (en C).sszSize), (16, 0x0), (8, ofN (sl C).b), (0, ofN ((sl C).p + k * (en C).memSize))] mem)
    at_10c (by omega) (by decide) rfl rfl (g.slotAl (k := 24) (by decide) (by decide)) (g.slotW (k := 24) (by decide))
    (fun mem H => ⟨Frm.locStore g H.1 (j := 24) (by decide) (by decide) _, CurF.locStore g H.2.1 (j := 24) (by decide) _,
      LocW.ofStore g H.2.2 (by simp) (j := 24) (by decide) (by simp) _⟩))
    (g.qSlot (k := 24) (by decide) .double (by decide) true))
  have R8 := RunC.snoc R7 (RunC.f1 (ssz_encode_value.E.mv at_10e (by omega) (by decide) (by decide) rfl))
  have R9 := RunC.snoc R8 (RunC.f1 (ssz_encode_value.E.mv at_110 (by omega) (by decide) (by decide) rfl))
  have R10 := RunC.snoc R9 (RunC.f1 (ssz_encode_value.E.mv at_112 (by omega) (by decide) (by decide) rfl))
  have R11 := RunC.snoc R10 (RunC.f1 (ssz_encode_value.E.mv at_114 (by omega) (by decide) (by decide) rfl))
  have Rc := (RunP.ofC R11).mono (fun _ _ h => h)
    (fun mem (H : MLc C st mem) => (⟨H.1, ⟨H.2, sIn_of_walk si⟩, fun _ h => by simp at h⟩ :
      Frm C mem ∧ CurF C st mem ∧ LocW C [] mem))
    (fun _ _ h => h)
    (M0 := CallM C (tC C k) (en C).sszSize st (fun _ => True))
    (fun mem H => by
      obtain ⟨F, cu, L⟩ := H
      refine ⟨F, cu.1, ?_, ?_, ?_, ?_, trivial⟩
      · exact L (0, ofN ((sl C).p + k * (en C).memSize)) (by simp)
      · exact L (8, ofN (sl C).b) (by simp)
      · exact L (16, 0x0) (by simp)
      · exact L (24, ofN (en C).sszSize) (by simp))
  have S := Rc.trans (g.selfCall hHR at_116 (by omega) (by decide) (by decide) hcall
    (fun hw => hKW C g hw _ _ _ _ hcall (sIn_of_walk si))
    ⟨(show (tC C k).p < 2 ^ 64 from tp), cf.b64, (show formPlace < 2 ^ 64 by unfold formPlace; omega), cf.esz64⟩
    ⟨hps, nx⟩ (fun _ _ _ h => h) rfl rfl rfl rfl rfl)
  have hbk : iterC C ≤ ((nd C).length - k) * iterC C := Nat.le_mul_of_pos_left _ (by omega)
  rcases hres : childOf C (nd C).element (tC C k) (en C).sszSize st with x | st2
  · -- the child refuses
    rw [hres] at S
    obtain ⟨hx0, hx64⟩ := hEP C.m C.a _ _ _ _ x g.ent hcall (by rw [← childOf_eq]; exact hres)
    have hv : restC C k st = .error x := by
      rw [restC_succ C hk st]
      show (childOf C (nd C).element (tC C k) (en C).sszSize st >>= restC C (k + 1)) = _
      rw [hres]; rfl
    refine OutcomeP.ofErr hv hx64 (((S.trans (RunP.ofC (g.bnezT hx0 hx64 rfl))).mono (fun _ _ h => h) (fun _ h => h) ?_
      (fun mem H => H.1)).le ?_)
    · unfold viewErr keep
      wkrF
    · unfold iterC at hbk ⊢; omega
  · -- the child accepts
    rw [hres] at S
    have si2 := g.walkCall hcall si hres
    have hpre2 : preC C (k + 1) = .ok st2 := by rw [preC_succ C k hpre]; exact hres
    have hv : restC C k st = restC C (k + 1) st2 := by
      rw [restC_succ C hk st]
      show (childOf C (nd C).element (tC C k) (en C).sszSize st >>= restC C (k + 1)) = _
      rw [hres]; rfl
    have B5 := S.trans (RunP.ofC (g.c20Next cf hk rfl rfl rfl rfl (fun _ h => h.1)))
    have O := hJ st2 hpre2 si2
    rw [hv]
    refine (OutcomeP.pre B5 (O.weak ?_ ?_)).le ?_
    · unfold VLc keep
      wkrF
    · intro mem H
      exact ⟨H.1, H.2.1 st2 rfl⟩
    · have e2 : (nd C).length - k = (nd C).length - (k + 1) + 1 := by omega
      have e3 : ((nd C).length - k) * iterC C = ((nd C).length - (k + 1)) * iterC C + iterC C := by
        rw [e2, Nat.succ_mul]
      unfold iterC at e3 ⊢; omega

end

end Ssz.RISCV64.ssz_decode_value
