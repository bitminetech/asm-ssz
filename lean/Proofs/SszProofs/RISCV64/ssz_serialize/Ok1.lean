import SszProofs.RISCV64.ssz_serialize.Setup2b
import SszProofs.RISCV64.ssz_serialize.Small

/-! From the entry through the first (measuring) call of `ssz_encode_value`, to linked
0x4a6: the state after the call (`AfterOne`), the callee's trace and its facts. The code
before the call enters as uniform data (`H1`, from `okRun`). -/

namespace Ssz.RISCV64.ssz_serialize

open Crypto.RISCV64
open Ssz.Contract.Serialize
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (Op localAt Event runCall routineBase)
open Ssz.RISCV64.VL
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites leaveAcc)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

/-- The state after the first call. -/
structure AfterOne (base : Addr) (e : Env) (m : Bytes) (a : Args) (P : Pub) (len : Nat) (c0 : CPU) : Prop where
  pc : c0.pc = base + ofN 0x4a6
  known : ∀ x v, viewM a P x = some v → c0.reg x = v
  s0 : c0.reg 8 = e.cpu.reg 8
  s11 : c0.reg 27 = e.cpu.reg 27
  slots : ∀ k, k < 11 → c0.mem.read64 (slot P.sp k) = e.cpu.reg (savedReg k)
  mid : MidPre e m a P len (outSize m a) c0
  keep : ∀ p, ¬Within (slN P + 32) 8 p → ¬Deep P p → c0.mem.read8 p = mcOf base e a P p
  placed : Placed base c0.mem

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) (W : WordFacts e m a P)
include g W

/-- The frame slots of the call memory hold the entry's saved registers. -/
theorem mc_slot {k : Nat} (hk : k < 11) :
    (writes e.cpu.mem (WL base e a P)).read64 (slot P.sp k) = e.cpu.reg (savedReg k) := by
  have big := spBig W
  have C := W.C
  rw [WL_eq, Ssz.RISCV64.Mem.writes_append, Ssz.RISCV64.Mem.writes_read64_outside _ _ _ ?ap]
  · rw [C.sp]; exact Ssz.RISCV64.FrameMacros.enter_read64 _ _ (by rw [← C.sp]; omega) hk
  intro w hw i hi
  rcases List.mem_append.mp hw with h | h
  · obtain ⟨j, hj8, hj, hwj⟩ := inScr_scrW base a P w (by rw [scrW_eq]; exact h)
    rw [hwj]
    by_contra hc
    apply W.ns (j + (slot P.sp k + ofN i - ofN (a.scratch + j)).toNat) (by omega)
    generalize hd : (slot P.sp k + ofN i - ofN (a.scratch + j)).toNat = d at *
    have : ofN (a.scratch + (j + d)) = slot P.sp k + ofN i := by
      rw [← hd]; apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat]; bv_omega
    rw [this]; unfold slot; generalize P.sp = sp at *; bv_omega
  · simp only [slotN, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> (unfold slot; generalize P.sp = sp at *; bv_omega)

/-- The encoding length the callee reports is the caller's. -/
theorem enc_len {bytes : ByteArray} (CF : CalleeFacts m a P (mcOf base e a P) bytes) {st : Nat} {m' : Bytes}
    (hr : Ssz.Contract.EncodeValue.result (mcOf base e a P) (calleeA m a P) st m') :
    Ssz.Contract.EncodeValue.encodedLength (mcOf base e a P) (calleeA m a P) = bytes.size := by
  have hcur := (CF.result _ _ hr).2
  have sl := slN_eq g W
  have big := spBig W
  have hr' := hr
  unfold Ssz.Contract.EncodeValue.result at hr'
  obtain ⟨b, hb, -, hh, -⟩ := hr'
  have o0 : Ssz.Contract.EncodeValue.out (mcOf base e a P) (calleeA m a P) = 0 := by
    show u64At (mcOf base e a P) (slN P + 32) = 0
    have : slN P + 32 = (P.sp - ofN 112).toNat := by rw [sl]; generalize P.sp = sp at *; bv_omega
    rw [this]; exact w_cur W
  rw [o0, Nat.zero_add] at hh
  have : b.size = bytes.size := by rw [← hh.2, ← hcur.2]; rfl
  unfold Ssz.Contract.EncodeValue.encodedLength; rw [hb]; exact this

end

/-- Through the first call. -/
theorem toMid (hE : ssz_encode_value.EncAll) {base : Addr} {a : Args} {P : Pub} {A1 : List Access} {n1 : Nat}
    (H1 : ∀ e m, Good base e m a P → RQ base e m a 0x400 [] (view0 a e.cpu) 0x4a2 (WL base e a P) (viewJ a P) A1 n1)
    {e : Env} {m : Bytes} (g : Good base e m a P) (hp : P.nScr ≤ P.scr) {bytes : ByteArray}
    (CF : CalleeFacts m a P (mcOf base e a P) bytes) :
    ∃ (e1 : Env) (c0 : CPU) (tr : List Event),
      Seg base e.cpu.mem e.cpu 0 c0 0 (A1 ++ Access.fetch (base + ofN 0x4a2) 4 :: Machine.accesses tr)
        (n1 + (1 + tr.length)) ([] ++ "ssz_encode_value" :: Machine.calls base tr) ∧
      AfterOne base e m a P bytes.size c0 ∧
      (∀ x ∈ Machine.accesses tr, Q e m a x) ∧ tr.length ≤ ssz_encode_value.stepsFor bytes.size (lvTop m a) ∧
      (∀ c ∈ Machine.calls base tr, c = "ssz_encode_value") ∧
      e1.base = base ∧ e1.cpu.reg 2 = spc P ∧
      ssz_encode_value.AdmB ssz_encode_value.bound e1 (mcOf base e a P) (calleeA m a P) ∧
      runCall base e1.cpu 0 tr.length = some (c0, tr) := by
  have W := wordFacts g hp
  have F := facts g.ent g.adm
  have V := pubv g
  have adm := g.adm
  have placed : Placed base e.cpu.mem := g.base ▸ adm.placed
  obtain ⟨R1, Q1⟩ := H1 e m g
  obtain ⟨s, seg1, stJ⟩ := R1 placed e.cpu (st0 g)
  have hfoot : CalleeFoot base m a P (mcOf base e a P) := by
    refine ⟨CF.entry, fun p hp => ?_, fun p hp => Or.inl (CF.writes p hp)⟩
    rcases CF.reads p hp with h | h | h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · rw [zero_eq g W] at h; exact Or.inr (Or.inr (Or.inr (Or.inl h)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  have J : AtJal base e m a P (mcOf base e a P) 0x4a2 s :=
    ⟨stJ.auth, fun p => by rw [stJ.mem]; rfl, stJ.pc, stJ.known 2 _ rfl, stJ.known 10 _ rfl, stJ.known 11 _ rfl,
      stJ.known 12 _ rfl, stJ.known 13 _ rfl,
      fun p hi => mc_eq g W p (fun hs => (adm.stackApart p hs).1 hi) (fun hc =>
        adm.dataApart p (show writable m a p from scr_w g W (by
          have := W.C.sF; have := W.C.big; unfold scr at *; unfold Within scratchSize; omega)) hi)⟩
  obtain ⟨lvE, lvL⟩ := lv_of g W (setup g W hp).desc
  obtain ⟨e1, out, tr, he1c, he1b, adm1, hrun, segC, Qc, hlen, hcalls, hres, opc, osp, osaved, opl, ounch⟩ :=
    callStep g W hE (N := 0x4a2) (rel := 0xfffffffffffffb5e) (by decide) (by decide) (by decide) Listed.at_a2
      hfoot J (by rw [lvE]; exact lvL)
  have big := spBig W
  have sl := slN_eq g W
  have hcur := (CF.result _ _ hres).2
  have K1 : ∀ p, ¬Within (slN P + 32) 8 p → ¬Deep P p → out.mem.read8 p = mcOf base e a P p :=
    fun p h1 h2 => ounch p (fun hw => h1 (CF.writes p hw)) h2
  have cur : out.mem.read64 (spc P + 0x20) = ofN bytes.size := by
    have := Ssz.RISCV64.ContractBridge.u64At_read64 (fun p => out.mem.read8 p) out.mem (fun _ => rfl) (slN P + 32)
    have hx : ofN (slN P + 32) = spc P + 0x20 := by
      unfold spc
      apply BitVec.eq_of_toNat_eq; rw [toNat_of (by rw [sl]; omega), sl]; generalize P.sp = sp at *; bv_omega
    rw [hx] at this
    apply BitVec.eq_of_toNat_eq
    rw [← this, show u64At (fun p => out.mem.read8 p) (slN P + 32) = bytes.size from hcur.2,
      toNat_of (by have := CF.lt; omega)]
  have sz : out.mem.read64 (ofN a.serialized + 0x0) = ofN (outSize m a) := by
    obtain ⟨-, -, -, -, -, -, apS, -⟩ := g.ent
    have sF := W.C.sF; have sb := W.C.big; unfold scr at sF sb
    have hk : u64At (fun p => out.mem.read8 p) a.serialized = outSize m a := by
      unfold outSize byteListSize
      refine u64_keep (by have := F.zF; omega) fun p hw => ?_
      have hwr : writable m a p := Or.inl (within_sub g W (by omega) (by have := F.oS; omega) hw)
      have hns : ¬Machine.stack bound e p := fun hs => (adm.stackApart p hs).2.2 hwr
      rw [K1 p ?_ ?_]
      · refine mc_eq g W p hns ?_
        unfold Within at hw; unfold Apart scratchSize at apS; have := F.oS; omega
      · exact fun h => hns (loc_stack g W (within_sub g W (by omega) (by omega) h))
      · intro h; apply hns; rw [stk_iff g W]; unfold Deep at h; omega
    have := Ssz.RISCV64.ContractBridge.u64At_read64 (fun p => out.mem.read8 p) out.mem (fun _ => rfl) a.serialized
    rw [add0]
    apply BitVec.eq_of_toNat_eq
    rw [← this, hk, toNat_of (by have := F.oF; omega)]
  have slotOut : ∀ k, k < 11 → out.mem.read64 (slot P.sp k) = e.cpu.reg (savedReg k) := by
    intro k hk
    rw [← mc_slot g W hk]
    apply Ssz.RISCV64.Bytes.read64_eq
    intro i hi
    rw [K1 _ ?_ ?_]
    · rfl
    · unfold Within slot; rw [sl]; generalize P.sp = sp at *; bv_omega
    · unfold Deep slot; generalize P.sp = sp at *; bv_omega
  have kn : ∀ x v, viewJ a P x = some v → s.reg x = v := stJ.known
  have hsb : ssz_encode_value.stepBound (mcOf base e a P) (calleeA m a P) =
      ssz_encode_value.stepsFor bytes.size (lvTop m a) := by
    unfold ssz_encode_value.stepBound; rw [enc_len g W CF hres, lvE]
  refine ⟨e1, out, tr, seg1.trans segC, ⟨?_, ?_, ?_, ?_, slotOut, ⟨segC.auth, cur, sz, rfl⟩, K1, opl⟩, Qc,
    by rw [← hsb]; exact hlen, hcalls, he1b, ?_, adm1, by rw [he1c]; exact hrun⟩
  · rw [opc]
  · intro x v hx
    unfold viewM at hx
    have l := Ssz.RISCV64.ssz_child_level.regsOf_weaken (R := fun x => some (out.reg x))
      (l := [(0, 0), (2, spc P), (9, ofN (a.scratch + 96)), (18, ofN (ndP a P)), (19, ofN a.value),
        (20, ofN a.serialized), (21, ofN a.scratch)]) (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      exact ⟨⟨by decide, by simp [CPU.reg]⟩, ⟨by decide, congrArg some osp⟩,
        ⟨by decide, congrArg some ((osaved 9 (by decide)).trans (kn 9 _ rfl))⟩,
        ⟨by decide, congrArg some ((osaved 18 (by decide)).trans (kn 18 _ rfl))⟩,
        ⟨by decide, congrArg some ((osaved 19 (by decide)).trans (kn 19 _ rfl))⟩,
        ⟨by decide, congrArg some ((osaved 20 (by decide)).trans (kn 20 _ rfl))⟩,
        ⟨by decide, congrArg some ((osaved 21 (by decide)).trans (kn 21 _ rfl))⟩⟩) x v hx
    simpa using l
  · rw [osaved 8 (by decide)]; exact stJ.frame 8 rfl
  · rw [osaved 27 (by decide)]; exact stJ.frame 27 rfl
  · rw [he1c, jalR_reg' _ s (by decide) (by decide)]; exact stJ.known 2 _ rfl

end Ssz.RISCV64.ssz_serialize
