import SszProofs.RISCV64.ssz_serialize.Ok1

/-! From the state after the first call when `serialized` holds the encoding: the block
between the calls (uniform data `HM`, from `midHead` and `midOk`), the second (writing) call
of `ssz_encode_value`, `li a0, 0` and LEAVE. -/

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

/-- A byte of the saved-register slots is not changed before the second call. -/
theorem notChanged_frame {a : Args} {P : Pub} (big : 0x80000000 + 1872 ≤ P.sp.toNat) (sl : slN P = P.sp.toNat - 144)
    {p : Crypto.Baseline.Address} (h1 : 0 < (P.sp - p).toNat) (h2 : (P.sp - p).toNat ≤ 96)
    (hw : ¬Within (a.serialized + 8) 16 p) (hc : ¬Within (a.scratch + 112) 8 p) : ¬Changed a P p := by
  intro h
  rcases h with h | h | h | h
  · unfold Within at h; rw [sl] at h; generalize P.sp = sp at *; bv_omega
  · unfold Deep at h; omega
  · exact hw h
  · exact hc h

/-- The fetches and the frame loads of the end are in the footprint. -/
theorem fin_q {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) (W : WordFacts e m a P)
    (N : Nat) (pre : List Access) (hpre : ∀ x ∈ pre, ∃ ad k, x = .fetch ad k) :
    ∀ x ∈ pre ++ leaveAcc base N P.sp, Q e m a x := by
  have big := spBig W
  have stkN : ∀ q : Addr, 0 < (P.sp - q).toNat → (P.sp - q).toNat ≤ 1872 → Machine.stack bound e q := by
    intro q h1 h2; rw [stk_iff g W]; exact ⟨h1, h2⟩
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · obtain ⟨ad, k, rfl⟩ := hpre x h; exact Footprint.ok_fetch _ _
  · simp only [leaveAcc, List.mem_append, List.mem_flatMap, List.mem_range'_1, List.mem_cons,
      List.not_mem_nil, or_false] at h
    rcases h with ⟨k, hk, rfl | rfl⟩ | rfl | rfl
    · exact Footprint.ok_fetch _ _
    · apply Footprint.ok_read
      intro i hi hs
      have hi' : i < 8 := hi
      exact absurd (stkN _ (by unfold slot; generalize P.sp = sp at *; bv_omega)
        (by unfold slot; generalize P.sp = sp at *; bv_omega)) hs
    · exact Footprint.ok_fetch _ _
    · exact Footprint.ok_fetch _ _

/-- The second call and the end, when `serialized` holds the encoding. -/
theorem afterOk (hE : ssz_encode_value.EncAll) {base : Addr} {a : Args} {P : Pub} {len osz : Nat}
    {AM : List Access} {nM : Nat}
    (HM : ∀ e m c0, Good base e m a P → P.nScr ≤ P.scr → MidPre e m a P len osz c0 →
      RQ2 base e m a c0 0x4a6 [] (viewM a P) 0x4d2 (W2 a P len) (viewJ2 a P len) AM nM)
    {e : Env} {m : Bytes} (g : Good base e m a P) (hp : P.nScr ≤ P.scr) {bytes : ByteArray}
    (hb : Ssz.Reference.encodeValue (descriptorAt m a.type) m (descriptorAt m a.type).root
      (Ssz.Reference.topSlot (descriptorAt m a.type) a.value) = .ok bytes) (hlt : bytes.size < 2 ^ 32)
    (hlen : bytes.size = len) (hosz : outSize m a = osz) (fits : 24 + bytes.size ≤ outSize m a)
    {c0 : CPU} (O : AfterOne base e m a P len c0) :
    ∃ (e2 : Env) (out2 : CPU) (tr : List Event) (t : CPU),
      Done base c0 t ((AM ++ Access.fetch (base + ofN 0x4d2) 4 :: Machine.accesses tr) ++
          ([.fetch (base + ofN 0x4d6) 2, .fetch (base + ofN 0x4d8) 2] ++ leaveAcc base 0x4dc P.sp))
        (nM + (1 + tr.length) + 15) (([] ++ "ssz_encode_value" :: Machine.calls base tr) ++ []) ∧
      (∀ x ∈ AM ++ Access.fetch (base + ofN 0x4d2) 4 :: Machine.accesses tr, Q e m a x) ∧
      tr.length ≤ ssz_encode_value.stepsFor bytes.size (lvTop m a) ∧
      (∀ c ∈ Machine.calls base tr, c = "ssz_encode_value") ∧
      e2.base = base ∧ e2.cpu.reg 2 = spc P ∧
      ssz_encode_value.AdmB ssz_encode_value.bound e2 (mc2 c0 a P len) (calleeA m a P) ∧
      runCall base e2.cpu 0 tr.length = some (out2, tr) ∧
      Ends e t ∧ t.reg 10 = 0 ∧ t.mem = out2.mem ∧
      (∀ p, ¬Ssz.Contract.EncodeValue.writable (mc2 c0 a P len) (calleeA m a P) p → ¬Deep P p →
        out2.mem.read8 p = mc2 c0 a P len p) ∧
      (∀ p, Ssz.Contract.EncodeValue.writable (mc2 c0 a P len) (calleeA m a P) p →
        Within (slN P + 32) 8 p ∨ Within (a.serialized + 24) bytes.size p) ∧
      HoldsBytes (fun p => out2.mem.read8 p) (a.serialized + 24) bytes := by
  have W := wordFacts g hp
  have F := facts g.ent g.adm
  have V := pubv g
  have adm := g.adm
  have placed : Placed base e.cpu.mem := g.base ▸ adm.placed
  have big := spBig W
  have sl := slN_eq g W
  have spA : P.sp.toNat % 16 = 0 := W.C.spA
  have h24 : 24 ≤ outSize m a := by omega
  -- the block between the calls
  have M : MidPre e m a P len osz c0 := by
    obtain ⟨au, cu, sz, oe⟩ := O.mid
    exact ⟨au, cu, by rw [sz, oe, hosz], hosz⟩
  obtain ⟨RM, QM⟩ := HM e m c0 g hp M
  obtain ⟨s, segM, stM⟩ := RM O.placed c0 ⟨O.pc, rfl, Ssz.RISCV64.Bytes.Auth.refl _, fun _ _ => rfl, O.known⟩
  have segM' := ssz_serialize_size.Seg.reauth segM O.mid.auth
  -- the second call
  have K1 := O.keep
  obtain ⟨F2, WR2, R2⟩ := foot2 g W hp K1 h24 (len := len) hb hlt fits
  have kn : ∀ x v, viewJ2 a P len x = some v → s.reg x = v := stM.known
  have J : AtJal base e m a P (mc2 c0 a P len) 0x4d2 s :=
    ⟨Ssz.RISCV64.LocalCallL.Auth.trans O.mid.auth stM.auth, fun p => by rw [stM.mem]; rfl, stM.pc,
      kn 2 _ rfl, kn 10 _ rfl, kn 11 _ rfl, kn 12 _ rfl, kn 13 _ rfl, fun p hi => mc2_img g W hp K1 h24 p hi⟩
  obtain ⟨lvE, lvL⟩ := lv_of g W (setup2 g W hp K1 h24 (len := len)).desc
  obtain ⟨e2, out2, tr, he2c, he2b, adm2, hrun, segC, Qc, hlen2, hcalls, hres, opc, osp, osaved, opl, ounch⟩ :=
    callStep g W hE (N := 0x4d2) (rel := 0xfffffffffffffb2e) (by decide) (by decide) (by decide) Listed.at_d2
      F2 J (by rw [lvE]; exact lvL)
  obtain ⟨-, hcur2, hbytes⟩ := R2 _ _ hres
  -- the end
  have stkN : ∀ q : Addr, 0 < (P.sp - q).toNat → (P.sp - q).toNat ≤ 1872 → Machine.stack bound e q := by
    intro q h1 h2; rw [stk_iff g W]; exact ⟨h1, h2⟩
  have canR : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canRead (P.sp - BitVec.ofNat 64 j) 1 = true := by
    intro j h0 hj
    exact (adm.stackPerm _ (stkN _ (by generalize P.sp = sp at *; bv_omega) (by generalize P.sp = sp at *; bv_omega))).1
  obtain ⟨t, dT, tpc, t2, tk, t10, tx, tm⟩ := finOk placed segC.auth (by rw [opc]) P.sp osp
    (by omega) spA canR
  -- the frame slots after the second call
  have hlenE : Ssz.Contract.EncodeValue.encodedLength (mc2 c0 a P len) (calleeA m a P) = bytes.size := by
    have hr' := hres
    unfold Ssz.Contract.EncodeValue.result at hr'
    obtain ⟨b, hb2, -, hh, -⟩ := hr'
    have o0 : Ssz.Contract.EncodeValue.out (mc2 c0 a P len) (calleeA m a P) = a.serialized + 24 :=
      w2_cur g W hp K1 h24
    rw [o0] at hh
    have : b.size = bytes.size := by
      have h1 : u64At (fun p => out2.mem.read8 p) (slN P + 32) = a.serialized + 24 + b.size := hh.2
      rw [hcur2.2] at h1; omega
    unfold Ssz.Contract.EncodeValue.encodedLength; rw [hb2]; exact this
  have slotOut : ∀ k, k < 11 → out2.mem.read64 (slot P.sp k) = e.cpu.reg (savedReg k) := by
    intro k hk
    rw [← mc_slot g W hk]
    apply Ssz.RISCV64.Bytes.read64_eq
    intro i hi
    have hst : 0 < (P.sp - (slot P.sp k + ofN i)).toNat ∧ (P.sp - (slot P.sp k + ofN i)).toNat ≤ 96 := by
      unfold slot; generalize P.sp = sp at *; bv_omega
    have ls : ¬writable m a (slot P.sp k + ofN i) := (adm.stackApart _ (stkN _ hst.1 (by omega))).2.2
    have sF := W.C.sF; have sb := W.C.big; unfold scr at sF sb
    rw [ounch _ ?_ ?_, mc2_eq g W K1 h24 _ (notChanged_frame big sl hst.1 hst.2
      (fun h => ls (Or.inl (within_sub g W (by omega) (by omega) h)))
      (fun h => ls (scr_w g W (within_sub g W (by omega) (by unfold scratchSize; omega) h))))]
    · rfl
    · intro hw
      rcases F2.writes _ hw with h | h
      · unfold Within at h; unfold slot at h; rw [sl] at h; generalize P.sp = sp at *; bv_omega
      · exact ls (Or.inl h)
    · omega
  have hsb : ssz_encode_value.stepBound (mc2 c0 a P len) (calleeA m a P) =
      ssz_encode_value.stepsFor bytes.size (lvTop m a) := by
    unfold ssz_encode_value.stepBound; rw [hlenE, lvE]
  refine ⟨e2, out2, tr, t, (segM'.trans segC).done dT, ?_, by rw [← hsb]; exact hlen2, hcalls, he2b, ?_, adm2,
    by rw [he2c]; exact hrun, ⟨?_, by rw [t2, V.1], ?_⟩, t10, tm, ounch, WR2, hbytes⟩
  · intro x hx
    rcases List.mem_append.mp hx with h | h
    · exact QM x h
    · simp only [List.mem_cons] at h
      rcases h with rfl | h
      · exact Footprint.ok_fetch _ _
      · exact Qc x h
  · rw [he2c, jalR_reg' _ s (by decide) (by decide)]; exact kn 2 _ rfl
  · rw [tpc, slotOut 0 (by omega)]; exact aligned_ret _ adm.raEven
  · refine saved_regs (by have := F.sp; unfold bound at this; omega) (fun k hk => by rw [tk k hk, V.1])
      (fun k hk => by rw [← V.1]; exact slotOut k hk) ?_ ?_
    · rw [tx 8 (by decide) (by decide) (by decide), osaved 8 (by decide), stM.frame 8 rfl, O.s0]
    · rw [tx 27 (by decide) (by decide) (by decide), osaved 27 (by decide), stM.frame 27 rfl, O.s11]

end Ssz.RISCV64.ssz_serialize
