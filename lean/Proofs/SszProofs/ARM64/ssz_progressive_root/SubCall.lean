import SszProofs.ARM64.ssz_progressive_root.Inv
import SszProofs.ARM64.ssz_progressive_root.Call

/-!
The BL to `ssz_subtree_root` (2064) of the second loop of `ssz_progressive_root` and the whole
callee, from the induction hypothesis (`IHSub`), under `ProgressiveCall.subtreeRoot_call`:
the buffer `t` at SP + 112 := the subtree root of the range `(lo', d')` at SP + 96, `Inv` kept.
-/

namespace Ssz.ARM64.ssz_progressive_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.ProgressiveCall
  Ssz.Proofs.Reference.CallSite.ProgressiveBounds Ssz.Proofs.Reference.CallSite.MeasureP
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The induction hypothesis for `ssz_subtree_root` below a `ssz_progressive_root` call. -/
def IHSub (m : Bytes) (a : ProgressiveRoot.Args) : Prop :=
  ∀ e' m' a', SubtreeRoot.entry m' a' →
    measure4 (SubtreeRoot.D m' a') a'.node .subtree < measure4 (ProgressiveRoot.D m a) a.node .progressive →
    subM.admissible e' m' a' → EqualAt subSpec stSub subM e' m' a'

theorem holds_of_read {M : Arm64.Memory} {A v : Nat} (h : M.read64 (BitVec.ofNat 64 A) = BitVec.ofNat 64 v)
    (hv : v < 2 ^ 64) : HoldsU64 (fun p => M.read8 p) A v := by
  refine ⟨hv, ?_⟩
  rw [read64_u64At (fun p => M.read8 p) M (fun _ => rfl) A] at h
  have := congrArg BitVec.toNat h
  rwa [toNat_ofNat_lt (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _), toNat_ofNat_lt hv] at this

theorem sb_args {t : State} {a' : SubtreeRoot.Args} (h0 : t.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a'.ctx)
    (h1 : t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a'.level) (h2 : t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 a'.range)
    (h3 : t.readReg64 (.gpr 3#5) = BitVec.ofNat 64 a'.work) (h4 : t.readReg64 (.gpr 4#5) = BitVec.ofNat 64 a'.out) :
    ∀ i (h : i < (subArgs a').length), t.readReg64 (x i) = BitVec.ofNat 64 (subArgs a')[i] := by
  intro i hi
  simp only [subArgs, List.length_cons, List.length_nil] at hi
  interval_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4

theorem sb_fit {a' : SubtreeRoot.Args} (f1 : a'.ctx < 2 ^ 64) (f2 : a'.level < 2 ^ 64) (f3 : a'.range < 2 ^ 64)
    (f4 : a'.work < 2 ^ 64) (f5 : a'.out < 2 ^ 64) : ∀ v ∈ subArgs a', v < 2 ^ 64 := by
  intro v hv
  simp only [subArgs, List.mem_cons, List.mem_nil_iff, or_false] at hv
  rcases hv with h | h | h | h | h <;> rw [h]
  · exact f1
  · exact f2
  · exact f3
  · exact f4
  · exact f5

theorem sb_len (a' : SubtreeRoot.Args) : (subArgs a').length ≤ 30 := by
  simp only [subArgs, List.length_cons, List.length_nil]; omega

/-- The range word's address and the subtree root buffer's address. -/
abbrev rN (s : State) : Nat := (S0 s + 96#64).toNat
abbrev tN (s : State) : Nat := (S0 s + 112#64).toNat

/-- A byte range of the locals, as a range in the base form. -/
theorem lw_bv {S : BitVec 64} {n : Nat} (fits : S.toNat + n ≤ 2 ^ 64) {p : BitVec 64}
    (h : Ssz.Layout.Within S.toNat n p) : Ssz.ARM64.Within S n p := by
  have := (within_nat_iff fits p).mpr h
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

/-- A range of the locals is in the locals. -/
theorem local_within' {S p : BitVec 64} {c k : Nat} (hc : 96 ≤ c) (hc' : c + k ≤ 144)
    (h : Ssz.ARM64.Within (S + BitVec.ofNat 64 c) k p) : Ssz.ARM64.Within (S + 96#64) 48 p := by
  unfold Ssz.ARM64.Within at *
  have e : p - (S + 96#64) = (p - (S + BitVec.ofNat 64 c)) + BitVec.ofNat 64 (c - 96) := by
    have : BitVec.ofNat 64 c = 96#64 + BitVec.ofNat 64 (c - 96) := by
      rw [show (96#64 : BitVec 64) = BitVec.ofNat 64 96 from rfl, ← BitVec.ofNat_add]; congr 1; omega
    rw [this]; bv_omega
  rw [e, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c - 96 < 2 ^ 64)]
  omega

/-- The facts after the subtree root call. -/
structure SubOut (e : Env) (m : Bytes) (a : ProgressiveRoot.Args) (s1 t g : State) (lo' d' : Nat)
    (evs : List Event) : Prop where
  ctx : Ctx e.base e.sha s1 FL (Wall e m a) g
  pc : g.pc = e.base + BitVec.ofNat 64 2068
  regs : ∀ j : BitVec 5, Kept j → g.readReg64 (.gpr j) = t.readReg64 (.gpr j)
  good : Good e (ProgressiveRoot.readable m a) (ProgressiveRoot.writable m a) names (Bnd m a)
    (mkEvent e.sha (.bl 0xfffffffffffffd80#64) t :: evs)
  steps : evs.length ≤ subStepsP cst K (progLv m a)
  res : rootAt (fun p => g.mem.read8 p) (tN e.state) =
    Ssz.Reference.subtreeWith (leafRoot (ProgressiveRoot.D m a) m (valueFuel (ProgressiveRoot.D m a))
      (ProgressiveRoot.L m a)) (cnt m a) lo' d'
  inv : Inv e m a g
  outk : ∀ p, Ssz.Layout.Within a.out 32 p → g.mem.read8 p = t.mem.read8 p
  ent : SubtreeRoot.entry (fun p => t.mem.read8 p) (stArgs a (rN e.state) (tN e.state))
  adm : subM.admissible (calleeEnv e.base e.sha (.bl 0xfffffffffffffd80#64) t
    (tS (subLv (fun p => t.mem.read8 p) (stArgs a (rN e.state) (tN e.state))))) (fun p => t.mem.read8 p)
    (stArgs a (rN e.state) (tN e.state))
  dw : DWalk e.base e.sha 0 (calleeEnv e.base e.sha (.bl 0xfffffffffffffd80#64) t
    (tS (subLv (fun p => t.mem.read8 p) (stArgs a (rN e.state) (tN e.state))))).state g evs
  meas : measure4 (SubtreeRoot.D (fun p => t.mem.read8 p) (stArgs a (rN e.state) (tN e.state)))
    (stArgs a (rN e.state) (tN e.state)).node .subtree < measure4 (ProgressiveRoot.D m a) a.node .progressive
  lv : subLv (fun p => t.mem.read8 p) (stArgs a (rN e.state) (tN e.state)) = progLv m a

section
variable {e : Env} {m : Bytes} {a : ProgressiveRoot.Args}

theorem rN_toNat (he : ProgressiveRoot.entry m a) (A : Adm e m a) : rN e.state = e.state.sp.toNat - 144 + 96 :=
  frame_toNat (room he A).1 (c := 96) (by omega)

theorem tN_toNat (he : ProgressiveRoot.entry m a) (A : Adm e m a) : tN e.state = e.state.sp.toNat - 144 + 112 :=
  frame_toNat (room he A).1 (c := 112) (by omega)

/-- A byte range of the locals is apart from a range that has no stack bytes. -/
theorem apart_loc (he : ProgressiveRoot.entry m a) (A : Adm e m a) {c k X n : Nat} (hc : c + k ≤ 144) (hk : 0 < k)
    (hn : 0 < n) (hX : X + n ≤ 2 ^ 64) (h : ∀ p, Ssz.Layout.Within X n p → ¬stack e p) :
    Ssz.Layout.Apart ((S0 e.state + BitVec.ofNat 64 c).toNat) k X n := by
  have r := room he A
  have hsp := e.state.sp.isLt
  have hpos : (S0 e.state + BitVec.ofNat 64 c).toNat = e.state.sp.toNat - 144 + c :=
    frame_toNat r.1 (c := c) (by omega)
  have fa : (S0 e.state + BitVec.ofNat 64 c).toNat + k ≤ 2 ^ 64 := by rw [hpos]; omega
  apply MerkleRec.apart_of_disjoint fa hX hk hn
  intro p h1 h2
  apply h p h2
  apply frame_within he A (c := c) (k := k) hc
  have := (within_nat_iff fa p).mpr h1
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

theorem apart_loc' (he : ProgressiveRoot.entry m a) (A : Adm e m a) {c k X n : Nat} (hc : c + k ≤ 144) (hk : 0 < k)
    (hn : 0 < n) (hX : X + n ≤ 2 ^ 64) (h : ∀ p, Ssz.Layout.Within X n p → ¬stack e p) :
    Ssz.Layout.Apart X n ((S0 e.state + BitVec.ofNat 64 c).toNat) k :=
  (apart_loc he A hc hk hn hX h).symm

theorem ns_work (A : Adm e m a) : ∀ p, Ssz.Layout.Within a.work (workSize m a.work) p → ¬stack e p :=
  fun p hp => notStack A (Or.inr (Or.inr (Or.inl hp)))
theorem ns_level (A : Adm e m a) : ∀ p, Ssz.Layout.Within a.level levelSize p → ¬stack e p :=
  fun p hp => notStack A (Or.inl (Or.inr (Or.inl hp)))
theorem ns_out (A : Adm e m a) : ∀ p, Ssz.Layout.Within a.out 32 p → ¬stack e p :=
  fun p hp => notStack A (Or.inr (Or.inl hp))
theorem ns_ctx (A : Adm e m a) : ∀ p, Ssz.Layout.Within a.ctx 64 p → ¬stack e p :=
  fun p hp => notStack A (Or.inl (Or.inl (Or.inr (Or.inl hp))))
theorem ns_sha (A : Adm e m a) : ∀ p, Ssz.Layout.Within (ctxSha m a.ctx) 88 p → ¬stack e p :=
  fun p hp => notStack A (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl hp)))))
theorem ns_zero (A : Adm e m a) : ∀ p, Ssz.Layout.Within (ctxZero m a.ctx) (65 * 32) p → ¬stack e p :=
  fun p hp => notStack A (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr hp)))))
theorem ns_desc (A : Adm e m a) : ∀ p, Ssz.Layout.Within a.desc (descriptorAt m a.desc).size p → ¬stack e p :=
  fun p hp => notStack A (Or.inl (Or.inl (Or.inl hp)))
theorem ns_value (A : Adm e m a) : ∀ p, slotSpan (ProgressiveRoot.D m a) m a.node a.slot p → ¬stack e p :=
  fun p hp => notStack A (Or.inl (Or.inr (Or.inr (Or.inr hp))))

theorem desc_pos (he : ProgressiveRoot.entry m a) : 0 < (descriptorAt m a.desc).size := by
  obtain ⟨_, _, h1, _, h2, _, h3, _⟩ := he.1.1
  have : Ssz.Layout.descFixed = 48 := rfl
  omega

theorem ctx_fits (he : ProgressiveRoot.entry m a) : a.ctx + 64 ≤ 2 ^ 64 := he.1.2.2.1
theorem sha_fits (he : ProgressiveRoot.entry m a) : ctxSha m a.ctx + 88 ≤ 2 ^ 64 := he.1.2.2.2.2.2.1.2.1
theorem zero_fits (he : ProgressiveRoot.entry m a) : ctxZero m a.ctx + 65 * 32 ≤ 2 ^ 64 :=
  he.1.2.2.2.2.2.2.1.1
theorem desc_fits (he : ProgressiveRoot.entry m a) : a.desc + (descriptorAt m a.desc).size ≤ 2 ^ 64 :=
  he.1.1.2.1

end

end Ssz.ARM64.ssz_progressive_root
