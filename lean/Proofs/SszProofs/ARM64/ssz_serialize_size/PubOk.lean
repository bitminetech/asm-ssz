import SszProofs.ARM64.ssz_serialize_size.PubAgree
import SszProofs.ARM64.ssz_serialize_size.SOk

/-!
`ssz_serialize_size` with its events exposed: the run after the scratch check without the
call (`small_x`, any `o0`), and the run with the call (`ok_x`): SETUP_CTX, the call of
`ssz_encode_value`, the CBNZ on its status and the end (`tailX`).
-/

namespace Ssz.ARM64.ssz_serialize_size

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut JumpOut)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

/-- The events after the call: a refusal leaves through the CBNZ, else the size store. -/
def tailX (base : BitVec 64) (s : State) (n : Nat) : Bool → List Event
  | false => pev base 4812 (S0 s) :: leaveTrace base (4608 + lvO 4608) (S0 s) 144
  | true => pev base 4812 (S0 s) :: aev base 4816 (S0 s) false (S0 s + 0x80#64) :: pev base 4820 (S0 s) ::
      aev base 4824 (S0 s) true (BitVec.ofNat 64 n + 0#64) :: pev base 4828 (S0 s) :: pev base 4832 (S0 s) ::
      leaveTrace base (4608 + lvO 4608) (S0 s) 144

section
variable {o0 t v sc x3 : Nat} {R W : Address → Prop} {e : Env} {m : Bytes}

/-- The run of the BUFFER_TOO_SMALL path, with its events. -/
theorem small_x (h : Off o0) (A : Adm o0 t v sc x3 R W e m) (L : L2In m t v sc R W)
    (sm : scratchSize m sc < (rootNode m t).scratch)
    {u : State} (c0 : Ctx e.base e.sha (s0 e.state) F18 (W0 e) u) (ho : HeadOut o0 e.base e.state u) :
    ∃ fn, Walk e.base e.sha (ret e) u fn
      (pev e.base (o0 + 72) (S0 e.state) :: pev e.base (o0 + smO o0) (S0 e.state) ::
        leaveTrace e.base (o0 + lvO o0) (S0 e.state) 144) := by
  obtain ⟨u1, s1, c1, j1⟩ := zstep_bcond_taken (ret := ret e) (d := o0 + smO o0) c0 ho.pc (by zp) (c72 h)
    (bc_tgt h) (by rw [ho.flags, cc_iff L A]; exact decide_eq_true sm)
  obtain ⟨fn, w, out⟩ := tail_small h c1 j1.pc (al0 A) (frame_out A (fun _ h => h.elim)) (frame_perm A)
  exact ⟨fn, by simpa only [List.singleton_append, List.cons_append, List.nil_append, S0] using s1.walk w⟩

end

section
open Ssz.Contract.SerializeSize
variable {e : Env} {m : Bytes} {a : Args}

theorem ok_x (hEnc : EncEqual) (he : entry m a)
    (A : Adm 4608 a.type a.value a.scratch a.size (readable m a) (writable m a) e m)
    (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {u : State} (c0 : Ctx e.base e.sha (s0 e.state) F18 (W0 e) u) (ho : HeadOut 4608 e.base e.state u) :
    ∃ (ok : Bool) (bytes : ByteArray) (u2 f : State) (evs : List Event),
      SetOut 4608 e.base e.state u2 ∧
      Ssz.Reference.encodeWalkC (descriptorAt m a.type) m (descriptorAt m a.type).root
        (Ssz.Reference.topSlot (descriptorAt m a.type) a.value) = Ssz.Proofs.Reference.EncodeComposes.verdict ok bytes ∧
      COut e (readable m a) (writable m a) (4608 + 200) (blO 4608) (mB e) (encA m a.type a.scratch e) u2 f evs ∧
      ∃ fn, Walk e.base e.sha (ret e) u fn
        ((pev e.base (4608 + 72) (S0 e.state) :: setTr 4608 e.base e.state) ++
          ((mkEvent e.sha (.bl (blO 4608)) u2 :: evs) ++ tailX e.base e.state a.size ok)) := by
  have h : Off 4608 := Or.inl rfl
  have L := sIn he
  have sF := size_fit he
  have r := room A
  have al := al0 A
  obtain ⟨u2, s2, c2, so⟩ := to_call h L A big c0 ho
  obtain ⟨bytes, ok, f, evs, hb, hwalk, hwc, hlt, sg, co, steps, hok, hbad, kept⟩ :=
    call1 hEnc h L A big c2 so (out := a.size) (outN := 8) sF (by omega) (fun p hp => Or.inl hp)
  have pcf : f.pc = e.base + BitVec.ofNat 64 4812 := co.pc
  have spf : f.sp = S0 e.state := co.sp
  refine ⟨ok, bytes, u2, f, evs, so, hwc, co, ?_⟩
  cases ok
  · have x0 := hbad rfl
    have nz : f.readReg64 (.gpr 0#5) ≠ 0#64 := by
      intro h0; rw [h0] at x0; revert x0; decide
    obtain ⟨u3, s3, c3, j3⟩ := zstep_cbnz_taken (ret := ret e) (d := 4840) co.ctx pcf (by decide) i4812 (by decide) nz
    obtain ⟨fn, w, out⟩ := tail_end h c3 (by rw [j3.pc]; rfl) al (frame_out A (fun p hp => notStack A (Or.inr hp)))
      (frame_perm A)
    exact ⟨fn, by
      simpa only [tailX, List.cons_append, List.nil_append, List.singleton_append, List.append_assoc]
        using s2.walk (sg.walk (s3.walk w))⟩
  · obtain ⟨x0, hcur⟩ := hok rfl
    have z : f.readReg64 (.gpr 0#5) = 0#64 := by
      apply BitVec.eq_of_toNat_eq; rw [x0]; rfl
    obtain ⟨ua, sa, ca, ja⟩ := zstep_cbnz_next (ret := ret e) co.ctx pcf (by decide) i4812 z
    have spa : ua.sp = S0 e.state := ca.sp
    obtain ⟨u3, s3, c3, r3⟩ := zstep_ldr_sp (ret := ret e) ca ja.pc (by decide) i4816 (by decide) (by decide)
      (by rw [spa]; exact al) (by rw [spa]; exact cr_frame A ca (j := 128) (by omega))
    rw [spa] at s3 r3
    obtain ⟨u4, s4, c4, r4⟩ := zstep_addi (ret := ret e) c3 r3.pc (by decide) i4820 (by decide) (by decide)
    have x22_4 : u4.readReg64 (.gpr 22#5) = BitVec.ofNat 64 a.size := by
      rw [r4.other _ (by decide), r3.other _ (by decide), ja.regs,
        co.regs _ (Or.inr ⟨by decide, by decide⟩), so.x22, reg3 A]
    obtain ⟨u5, s5, c5, pc5, m5, g5, _⟩ := zstep_str (ret := ret e) c4 r4.pc (by decide) i4824
      (by rw [x22_4]; exact cw_out A c4 (j := 0) sF (by omega) (fun p hp => Or.inl hp))
      (fun p hp => by
        rw [x22_4, BitVec.add_zero] at hp
        exact Or.inl (Or.inl ((within_nat_iff sF p).mp hp)))
    rw [x22_4] at s5 m5
    obtain ⟨u6, s6, c6, r6⟩ := zstep_movz (ret := ret e) c5 pc5 (by decide) i4828 (by decide) (by decide)
    obtain ⟨u7, s7, c7, j7⟩ := zstep_b (ret := ret e) (d := 4840) c6 r6.pc (by decide) i4832 rfl
    obtain ⟨fn, w, out⟩ := tail_end h c7 (by rw [j7.pc]; rfl) al (frame_out A (fun p hp => notStack A (Or.inr hp)))
      (frame_perm A)
    exact ⟨fn, by
      simpa only [tailX, List.cons_append, List.nil_append, List.singleton_append, List.append_assoc]
        using s2.walk (sg.walk (sa.walk (s3.walk (s4.walk (s5.walk (s6.walk (s7.walk w)))))))⟩

end

end Ssz.ARM64.ssz_serialize_size
