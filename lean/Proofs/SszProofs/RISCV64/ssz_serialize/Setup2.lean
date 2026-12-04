import SszProofs.RISCV64.ssz_serialize.Mid2

/-! The memory at the second call (`mc2`): the CPU memory after the first call and the
stores between the calls. It agrees with the first call memory `mcOf` outside the cursor,
the stack below the frame, the header words of `serialized` and `ctx.write`, so the second
call's `StackSetup` follows from the first one's. -/

namespace Ssz.RISCV64.ssz_serialize

open Crypto.RISCV64
open Ssz.Contract.Serialize
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.EncodeTop (StackSetup)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- The memory at the second call. -/
def mc2 (c0 : CPU) (a : Args) (P : Pub) (len : Nat) : Bytes := fun p => (writes c0.mem (W2 a P len)).read8 p

/-- The stores between the calls with addresses in normal form. -/
def W2N (a : Args) (P : Pub) (len : Nat) : List (Addr × Addr) :=
  [(ofN (a.serialized + 8), 0x18), (ofN (a.serialized + 16), ofN len), (ofN (a.scratch + 112), 1),
   (P.sp - ofN 112, ofN (a.serialized + 24))]

theorem W2_eq (a : Args) (P : Pub) (len : Nat) : W2 a P len = W2N a P len := by
  unfold W2 W2N
  rw [show ofN a.serialized + 0x8 = ofN (a.serialized + 8) by addrEqT,
    show ofN a.serialized + 0x10 = ofN (a.serialized + 16) by addrEqT,
    show ofN (a.scratch + 96) + 0x10 = ofN (a.scratch + 112) by addrEqT,
    show spc P + 0x20 = P.sp - ofN 112 by unfold spc; bv_omega,
    show ofN a.serialized + 0x18 = ofN (a.serialized + 24) by addrEqT]

/-- The stack below the frame: the callees' region. -/
def Deep (P : Pub) (p : Crypto.Baseline.Address) : Prop := 144 < (P.sp - p).toNat ∧ (P.sp - p).toNat ≤ 1872

/-- The bytes that may differ between the two call memories. -/
def Changed (a : Args) (P : Pub) (p : Crypto.Baseline.Address) : Prop :=
  Within (slN P + 32) 8 p ∨ Deep P p ∨ Within (a.serialized + 8) 16 p ∨ Within (a.scratch + 112) 8 p

theorem u64_keep {m1 m2 : Bytes} {x : Nat} (hf : x + 8 ≤ 2 ^ 64) (h : ∀ p, Within x 8 p → m2 p = m1 p) :
    u64At m2 x = u64At m1 x :=
  Ssz.Proofs.Reference.Frame.u64At_same (Ssz.Proofs.Reference.Frame.sameBytes_of_agree h hf)

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) (W : WordFacts e m a P)
  {c0 : CPU} {len : Nat}
  (K1 : ∀ p, ¬Within (slN P + 32) 8 p → ¬Deep P p → c0.mem.read8 p = mcOf base e a P p)
include g W K1

theorem mc2_eq (h24 : 24 ≤ outSize m a) (p : Crypto.Baseline.Address) (hp : ¬Changed a P p) :
    mc2 c0 a P len p = mcOf base e a P p := by
  have F := facts g.ent g.adm
  have zF := F.zF
  have oF := F.oF
  have o8 := F.oS
  have sF := W.C.sF; have sb := W.C.big; unfold scr at sF sb
  have big := spBig W
  have sl := slN_eq g W
  unfold mc2
  rw [W2_eq, Ssz.RISCV64.Mem.writes_read8_outside]
  · exact K1 p (fun h => hp (Or.inl h)) (fun h => hp (Or.inr (Or.inl h)))
  intro w hw
  simp only [W2N, List.mem_cons, List.not_mem_nil, or_false] at hw
  unfold Changed Within Deep at hp
  rw [sl] at hp
  rcases hw with rfl | rfl | rfl | rfl
  · rw [BitVec.toNat_sub, toNat_of (by omega)]; omega
  · rw [BitVec.toNat_sub, toNat_of (by omega)]; omega
  · rw [BitVec.toNat_sub, toNat_of (by omega)]; omega
  · generalize P.sp = sp at *; bv_omega

/-- A byte that is neither a stack byte nor in `serialized` nor in the `ctx.write` word keeps
its first call value. -/
theorem mc2_keep (h24 : 24 ≤ outSize m a) (p : Crypto.Baseline.Address) (hs : ¬Machine.stack bound e p)
    (ho : ¬Within a.serialized (outSize m a) p) (hw : ¬Within (a.scratch + 112) 8 p) :
    mc2 c0 a P len p = mcOf base e a P p := by
  apply mc2_eq g W K1 h24
  have big := spBig W
  have sl := slN_eq g W
  rw [stk_iff g W] at hs
  unfold Changed Deep Within at *
  rw [sl]
  generalize P.sp = sp at *
  intro h
  rcases h with h | h | h | h
  · apply hs; bv_omega
  · exact hs ⟨by omega, h.2⟩
  · exact ho (by omega)
  · exact hw h

end

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) (W : WordFacts e m a P)
  (hp : P.nScr ≤ P.scr) {c0 : CPU} {len : Nat}
  (K1 : ∀ p, ¬Within (slN P + 32) 8 p → ¬Deep P p → c0.mem.read8 p = mcOf base e a P p) (h24 : 24 ≤ outSize m a)
include g W hp K1 h24

/-- Descriptor bytes hold their entry value at the second call. -/
theorem mc2_desc (p : Crypto.Baseline.Address) (hd : descriptorBytes m a.type p) : mc2 c0 a P len p = m p := by
  obtain ⟨-, -, -, -, -, -, -, ⟨apO, -⟩, ⟨apS, -⟩, -⟩ := g.ent
  have sF := W.C.sF; have sb := W.C.big; unfold scr at sF sb
  rw [mc2_keep g W K1 h24 p (notStack g.adm (Or.inl hd)) ?_ ?_]
  · exact (setup g W hp).desc p hd
  · unfold descriptorBytes Within at hd; unfold Apart at apO; unfold Within; omega
  · unfold descriptorBytes Within at hd; unfold Apart scratchSize at apS; unfold Within; omega

/-- Value bytes hold their entry value at the second call. -/
theorem mc2_val (p : Crypto.Baseline.Address) (hd : valueBytes m a.type a.value p) : mc2 c0 a P len p = m p := by
  obtain ⟨-, -, -, -, -, -, -, ⟨-, apO⟩, ⟨-, apS⟩, -⟩ := g.ent
  have sF := W.C.sF; have sb := W.C.big; unfold scr at sF sb
  rw [mc2_keep g W K1 h24 p (notStack g.adm (Or.inr (Or.inl hd))) (apO p hd) ?_]
  · exact (setup g W hp).val p hd
  · intro hw; apply apS p hd; unfold Within scratchSize at *; omega

/-- Image bytes hold their entry value at the second call. -/
theorem mc2_img (p : Crypto.Baseline.Address) (hi : Machine.image e p) : mc2 c0 a P len p = m p := by
  have sF := W.C.sF; have sb := W.C.big; unfold scr at sF sb
  rw [mc2_keep g W K1 h24 p (fun hs => (g.adm.stackApart p hs).1 hi) (fun h => g.adm.dataApart p (Or.inl h) hi)
    (fun h => g.adm.dataApart p (scr_w g W (by unfold Within scratchSize at *; omega)) hi)]
  refine mc_eq g W p (fun hs => (g.adm.stackApart p hs).1 hi) ?_
  intro hc
  exact g.adm.dataApart p (show writable m a p from scr_w g W (by unfold Within scratchSize; omega)) hi

/-- A scratch word other than `ctx.write` keeps its first call value. -/
theorem mc2_scr {j : Nat} (hj : j + 8 ≤ 144) (hj2 : j + 8 ≤ 112 ∨ 120 ≤ j) :
    u64At (mc2 c0 a P len) (a.scratch + j) = u64At (mcOf base e a P) (a.scratch + j) := by
  obtain ⟨-, -, -, -, -, -, apO, -⟩ := g.ent
  have sF := W.C.sF; have sb := W.C.big; unfold scr at sF sb
  refine u64_keep (by omega) fun p hp => mc2_keep g W K1 h24 p ?_ ?_ ?_
  · intro hs
    have hw : writable m a p := scr_w g W (by unfold Within scratchSize at *; omega)
    exact (g.adm.stackApart p hs).2.2 hw
  · unfold Within at *; unfold Apart scratchSize at apO; omega
  · unfold Within at *; omega

/-- A slot word keeps its first call value. -/
theorem mc2_slot {j : Nat} (hj : j + 8 ≤ 24) :
    u64At (mc2 c0 a P len) (slN P + j) = u64At (mcOf base e a P) (slN P + j) := by
  have sl := slN_eq g W
  have big := spBig W
  refine u64_keep (by rw [sl]; omega) fun p hp => mc2_eq g W K1 h24 p ?_
  have ls := loc_apart g W (p := p) (within_sub g W (by omega) (by omega) hp)
  intro h
  rcases h with h | h | h | h
  · unfold Within at *; omega
  · unfold Deep Within at *; rw [sl] at hp; generalize P.sp = sp at *; bv_omega
  · exact ls.2.2 (Or.inl (by unfold Within at *; omega))
  · have sF := W.C.sF; have sb := W.C.big; unfold scr at sF sb
    exact ls.2.2 (scr_w g W (by unfold Within scratchSize at *; omega))

end

end Ssz.RISCV64.ssz_serialize
