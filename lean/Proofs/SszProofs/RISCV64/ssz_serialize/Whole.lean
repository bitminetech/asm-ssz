import SszProofs.RISCV64.ssz_serialize.Ok2
import SszProofs.RISCV64.ssz_serialize.Ok3
import SszProofs.RISCV64.ssz_serialize.Hdr
import SszProofs.RISCV64.ssz_serialize.Refuse

/-! The whole run when the scratch is large enough: both calls (`serialized` large enough)
or the first call only (`serialized` too small). The code's own blocks enter as uniform data,
and the runs expose the callees' traces for the public trace. -/

namespace Ssz.RISCV64.ssz_serialize

open Crypto.RISCV64
open Ssz.Contract.Serialize
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (Event runCall)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites leaveAcc)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem viewB2 (a : Args) (P : Pub) (len osz : Nat) : viewB a P len osz 2 = some (spc P) := rfl

/-- Both calls. -/
theorem runOkOk (hEq : EncEq) {base : Addr} {a : Args} {P : Pub} {A1 : List Access} {n1 : Nat}
    (hn1 : n1 ≤ 64)
    (H1 : ∀ e m, Good base e m a P → RQ base e m a 0x1080 [] (view0 a e.cpu) 0x1122 (WL base e a P) (viewJ a P) A1 n1)
    {len osz : Nat} {AM : List Access} {nM : Nat} (hnM : nM ≤ 15)
    (HM : ∀ e m c0, Good base e m a P → P.nScr ≤ P.scr → MidPre e m a P len osz c0 →
      RQ2 base e m a c0 0x1128 [] (viewM a P) 0x1154 (W2 a P len) (viewJ2 a P len) AM nM)
    {e : Env} {m : Bytes} (g : Good base e m a P) (hp : P.nScr ≤ P.scr) {bytes : ByteArray}
    {ok : Bool} (CF : CalleeFacts m a P (mcOf base e a P) bytes ok) (hok : ok = true)
    (hlen : bytes.size = len) (hosz : outSize m a = osz)
    (fits : 24 + bytes.size ≤ outSize m a) :
    ∃ (t : CPU) (evs : List Event) (e1 e2 : Env) (c0 out1 out2 : CPU) (tr1 tr2 : List Event),
      runCall base e.cpu 0 evs.length = some (t, evs) ∧
      Machine.accesses evs = ((A1 ++ Access.fetch (base + ofN 0x1122) 4 :: Machine.accesses tr1) ++
        [Access.fetch (base + ofN 0x1126) 2]) ++
        ((AM ++ Access.fetch (base + ofN 0x1154) 4 :: Machine.accesses tr2) ++
          ([.fetch (base + ofN 0x1158) 2, .fetch (base + ofN 0x115a) 2] ++ leaveAcc base 0x115e P.sp)) ∧
      evs.length = n1 + (1 + tr1.length) + 1 + (nM + (1 + tr2.length) + 15) ∧
      Machine.calls base evs = (([] ++ "ssz_encode_value" :: Machine.calls base tr1) ++ []) ++
        (([] ++ "ssz_encode_value" :: Machine.calls base tr2) ++ []) ∧
      e1.base = base ∧ e1.cpu.reg 2 = spc P ∧
      ssz_encode_value.AdmB ssz_encode_value.bound e1 (mcOf base e a P) (calleeA m a P) ∧
      runCall base e1.cpu 0 tr1.length = some (out1, tr1) ∧
      e2.base = base ∧ e2.cpu.reg 2 = spc P ∧
      Ssz.Contract.EncodeValue.entry (mc2 c0 a P len) (calleeA m a P) ∧
      ssz_encode_value.AdmB ssz_encode_value.bound e2 (mc2 c0 a P len) (calleeA m a P) ∧
      runCall base e2.cpu 0 tr2.length = some (out2, tr2) ∧
      (∀ p, ¬Within (slN P + 32) 8 p → ¬Deep P p → c0.mem.read8 p = mcOf base e a P p) ∧
      (∀ x ∈ Machine.accesses evs, Q e m a x) ∧
      evs.length ≤ 97 + 2 * ssz_encode_value.stepsFor bytes.size (lvTop m a) ∧
      (∀ c ∈ Machine.calls base evs, c = "ssz_encode_value") ∧
      Ends e t ∧ t.reg 10 = 0 ∧
      u64At (fun p => t.mem.read8 p) a.serialized = outSize m a ∧
      HoldsU64 (fun p => t.mem.read8 p) (a.serialized + 8) 24 ∧
      HoldsU64 (fun p => t.mem.read8 p) (a.serialized + 16) bytes.size ∧
      HoldsBytes (fun p => t.mem.read8 p) (a.serialized + 24) bytes ∧
      (∀ p, ¬writable m a p → ¬Machine.stack bound e p → t.mem.read8 p = m p) := by
  subst hok
  have W := wordFacts g hp
  have F := facts g.ent g.adm
  have adm := g.adm
  have h24 : 24 ≤ outSize m a := by omega
  obtain ⟨e1, c0, out1, tr1, seg1, O, Q1, l1, cs1, e1b, e1sp, adm1, run1⟩ := toMid hEq H1 g hp CF rfl
  have K1 := O.keep
  subst hlen
  obtain ⟨e2, out2, tr2, t, dT, QM2, l2, cs2, e2b, e2sp, adm2, run2, E, t10, tm, ounch, wr2, hbytes⟩ :=
    afterOk hEq HM g hp CF.enc CF.walkB rfl hosz fits O
  have ent2 := (foot2 g W hp K1 h24 (len := bytes.size) CF.enc CF.walkB fits).1.entry
  obtain ⟨evs, hrun, hacc, hlenE, hcalls⟩ := seg1.done dT
  have big := spBig W
  have sl := slN_eq g W
  have oF := F.oF
  have stkN : ∀ q : Addr, 0 < (P.sp - q).toNat → (P.sp - q).toNat ≤ 1872 → Machine.stack bound e q := by
    intro q h1 h2; rw [stk_iff g W]; exact ⟨h1, h2⟩
  -- a byte that is neither writable by the second callee nor below the frame
  have out2eq : ∀ p, ¬Within (slN P + 32) 8 p → ¬Within (a.serialized + 24) bytes.size p → ¬Deep P p →
      out2.mem.read8 p = mc2 c0 a P bytes.size p := by
    intro p h1 h2 h3
    refine ounch p (fun hw => ?_) h3
    rcases wr2 p hw with h | h
    · exact h1 h
    · exact h2 h
  -- serialized bytes are not stack bytes
  have serNs : ∀ p, Within a.serialized (outSize m a) p → ¬Machine.stack bound e p := fun p hw hs =>
    (adm.stackApart p hs).2.2 (Or.inl hw)
  have nsDeep : ∀ p, ¬Machine.stack bound e p → ¬Deep P p := fun p hs h => hs (stkN p (by unfold Deep at h; omega) h.2)
  have nsCur : ∀ p, ¬Machine.stack bound e p → ¬Within (slN P + 32) 8 p :=
    fun p hs h => hs (loc_stack g W (within_sub g W (by omega) (by omega) h))
  have hdr : ∀ j, j + 8 ≤ 24 → u64At (fun p => t.mem.read8 p) (a.serialized + j) =
      u64At (mc2 c0 a P bytes.size) (a.serialized + j) := by
    intro j hj
    refine u64_keep (by omega) fun p hp' => ?_
    have hw : Within a.serialized (outSize m a) p := within_sub g W (by omega) (by omega) hp'
    rw [tm]
    exact out2eq p (nsCur p (serNs p hw)) (by unfold Within at *; omega) (nsDeep p (serNs p hw))
  refine ⟨t, evs, e1, e2, c0, out1, out2, tr1, tr2, by rw [hlenE]; exact hrun, hacc, hlenE, hcalls, e1b, e1sp, adm1, run1,
    e2b, e2sp, ent2, adm2, run2, K1, ?_, by rw [hlenE]; omega, ?_, E, t10, ?_, ⟨by omega, ?_⟩,
    ⟨by have := CF.lt; omega, ?_⟩, ?_, ?_⟩
  · intro x hx
    rw [show Machine.accesses evs = List.flatMap (fun x => x.1) evs from rfl, hacc] at hx
    rcases List.mem_append.mp hx with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact (H1 e m g).2 x h
        · simp only [List.mem_cons] at h
          rcases h with rfl | h
          · exact Footprint.ok_fetch _ _
          · exact Q1 x h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; exact Footprint.ok_fetch _ _
    · rcases List.mem_append.mp h with h | h
      · exact QM2 x h
      · exact fin_q g W 0x115e _ (by
          intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl <;> exact ⟨_, _, rfl⟩) x h
  · intro c hc
    rw [hcalls] at hc
    simp only [List.nil_append, List.append_nil, List.mem_append, List.mem_cons] at hc
    rcases hc with (hc | hc) | hc | hc
    · exact hc
    · exact cs1 c hc
    · exact hc
    · exact cs2 c hc
  · -- the size field
    unfold outSize byteListSize
    have := hdr 0 (by omega)
    rw [Nat.add_zero] at this
    rw [this]
    refine u64_keep (by omega) fun p hp' => ?_
    have hw : Within a.serialized (outSize m a) p := within_sub g W (by omega) (by omega) hp'
    obtain ⟨-, -, -, -, -, apS, -⟩ := g.ent
    have sF := W.C.sF; have sb := W.C.big; unfold scr at sF sb
    rw [mc2_eq g W K1 h24 p ?_]
    · refine mc_eq g W p (serNs p hw) ?_
      unfold Within at hw; unfold Apart scratchSize at apS; omega
    · intro h
      rcases h with h | h | h | h
      · exact nsCur p (serNs p hw) h
      · exact nsDeep p (serNs p hw) h
      · unfold Within at *; omega
      · unfold Within at *; unfold Apart scratchSize at apS; omega
  · rw [hdr 8 (by omega)]; exact w2_h8 g W hp K1 h24
  · rw [hdr 16 (by omega)]; exact w2_h16 g W hp K1 h24 (by have := CF.lt; omega)
  · intro i; rw [tm]; exact hbytes i
  · intro p hw hs
    rw [tm, out2eq p (nsCur p hs) (fun h => hw (Or.inl (within_sub g W (by omega) (by omega) h))) (nsDeep p hs)]
    rw [mc2_eq g W K1 h24 p ?_]
    · exact mc_keep g W p hw hs
    · intro h
      rcases h with h | h | h | h
      · exact nsCur p hs h
      · exact nsDeep p hs h
      · exact hw (Or.inl (within_sub g W (by omega) (by omega) h))
      · have sF := W.C.sF; have sb := W.C.big; unfold scr at sF sb
        exact hw (scr_w g W (within_sub g W (by omega) (by unfold scratchSize; omega) h))


/-- The first call only: `serialized` is too small. -/
theorem runOkSmall (hEq : EncEq) {base : Addr} {a : Args} {P : Pub} {A1 : List Access} {n1 : Nat}
    (hn1 : n1 ≤ 64)
    (H1 : ∀ e m, Good base e m a P → RQ base e m a 0x1080 [] (view0 a e.cpu) 0x1122 (WL base e a P) (viewJ a P) A1 n1)
    {len osz : Nat} {AM : List Access} {nM : Nat} (hnM : nM ≤ 4)
    (HM : ∀ e m c0, Good base e m a P → P.nScr ≤ P.scr → MidPre e m a P len osz c0 →
      RQ2 base e m a c0 0x1128 [] (viewM a P) 0x115c [] (viewB a P len osz) AM nM)
    {e : Env} {m : Bytes} (g : Good base e m a P) (hp : P.nScr ≤ P.scr) {bytes : ByteArray}
    {ok : Bool} (CF : CalleeFacts m a P (mcOf base e a P) bytes ok) (hok : ok = true)
    (hlen : bytes.size = len) (hosz : outSize m a = osz) :
    ∃ (t : CPU) (evs : List Event) (e1 : Env) (c0 out1 : CPU) (tr1 : List Event),
      runCall base e.cpu 0 evs.length = some (t, evs) ∧
      Machine.accesses evs = ((A1 ++ Access.fetch (base + ofN 0x1122) 4 :: Machine.accesses tr1) ++
        [Access.fetch (base + ofN 0x1126) 2]) ++
        (AM ++ ([.fetch (base + ofN 0x115c) 2] ++ leaveAcc base 0x115e P.sp)) ∧
      evs.length = n1 + (1 + tr1.length) + 1 + (nM + 14) ∧
      Machine.calls base evs = (([] ++ "ssz_encode_value" :: Machine.calls base tr1) ++ []) ++ ([] ++ []) ∧
      e1.base = base ∧ e1.cpu.reg 2 = spc P ∧
      ssz_encode_value.AdmB ssz_encode_value.bound e1 (mcOf base e a P) (calleeA m a P) ∧
      runCall base e1.cpu 0 tr1.length = some (out1, tr1) ∧
      (∀ x ∈ Machine.accesses evs, Q e m a x) ∧
      evs.length ≤ 84 + ssz_encode_value.stepsFor bytes.size (lvTop m a) ∧
      (∀ c ∈ Machine.calls base evs, c = "ssz_encode_value") ∧
      Ends e t ∧ t.reg 10 = 1 ∧
      (∀ p, ¬writable m a p → ¬Machine.stack bound e p → t.mem.read8 p = m p) := by
  subst hok
  have W := wordFacts g hp
  obtain ⟨e1, c0, out1, tr1, seg1, O, Q1, l1, cs1, e1b, e1sp, adm1, run1⟩ := toMid hEq H1 g hp CF rfl
  subst hlen
  obtain ⟨t, dT, QM, E, t10, tm⟩ := afterSmall (viewB2 a P bytes.size osz) HM g hp hosz O
  obtain ⟨evs, hrun, hacc, hlenE, hcalls⟩ := seg1.done dT
  have big := spBig W
  have stkN : ∀ q : Addr, 0 < (P.sp - q).toNat → (P.sp - q).toNat ≤ 1872 → Machine.stack bound e q := by
    intro q h1 h2; rw [stk_iff g W]; exact ⟨h1, h2⟩
  refine ⟨t, evs, e1, c0, out1, tr1, by rw [hlenE]; exact hrun, hacc, hlenE, hcalls, e1b, e1sp, adm1, run1, ?_,
    by rw [hlenE]; omega, ?_, E, t10, ?_⟩
  · intro x hx
    rw [show Machine.accesses evs = List.flatMap (fun x => x.1) evs from rfl, hacc] at hx
    rcases List.mem_append.mp hx with h | h
    · rcases List.mem_append.mp h with h | h
      · rcases List.mem_append.mp h with h | h
        · exact (H1 e m g).2 x h
        · simp only [List.mem_cons] at h
          rcases h with rfl | h
          · exact Footprint.ok_fetch _ _
          · exact Q1 x h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; exact Footprint.ok_fetch _ _
    · rcases List.mem_append.mp h with h | h
      · exact QM x h
      · exact fin_q g W 0x115e _ (by
          intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
          subst hx; exact ⟨_, _, rfl⟩) x h
  · intro c hc
    rw [hcalls] at hc
    simp only [List.nil_append, List.append_nil, List.mem_cons] at hc
    rcases hc with hc | hc
    · exact hc
    · exact cs1 c hc
  · intro p hw hs
    rw [tm, O.keep p (fun h => hs (loc_stack g W (within_sub g W (by omega) (by omega) h)))
      (fun h => hs (stkN p (by unfold Deep at h; omega) h.2))]
    exact mc_keep g W p hw hs

end Ssz.RISCV64.ssz_serialize
