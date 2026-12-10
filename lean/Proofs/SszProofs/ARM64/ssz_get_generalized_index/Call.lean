import SszProofs.ARM64.ssz_get_generalized_index.LoopSim
import SszProofs.ARM64.ssz_get_generalized_index.Final
import SszProofs.ARM64.ssz_get_generalized_index.Length
import SszProofs.ARM64.Projection
import SszProofs.ARM64.Bridge
import SszReference.Contract.ssz_get_generalized_index

/-!
The whole call of `ssz_get_generalized_index` on ARM64 from an admissible entry
that meets the contract entry (`call`): one `Walk` whose events are
`traceOf`, a function of the placement, SP, the arguments, the readable bytes
(`rdR`) and the step count; the status and memory after it against the node
walk `Ssz.Reference.gindexWalk`; and the registers the ABI keeps.
-/

namespace Ssz.ARM64.ssz_get_generalized_index

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Layout Ssz.Reference Ssz.Contract.GetGeneralizedIndex
open Ssz.Proofs.Reference.GindexStep Ssz.Proofs.Reference.GindexArith

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

/-- Argument registers in ABI order. -/
def argList (a : Args) : List Nat := [a.type, a.path, a.gindex]

/-- The ARM64 machine of `ssz_get_generalized_index`: text offset 2000. -/
def machine : Ssz.Contract.Machine Args := Ssz.ARM64.Contract.machine spec 2544 argList

/-- The ARM64 instruction bound: 14 prologue steps, at most 400 per path step (the spine
placement takes at most 358) and 400 for the pass that ends the loop, and at most 4 after it. -/
def stepBound (m : Crypto.Baseline.Memory) (a : Args) : Nat := 400 * pathCount m a.path + 420

abbrev Adm (e : Env) (m : Crypto.Baseline.Memory) (a : Args) : Prop :=
  Admissible 2544 (argList a) 0 (readable m a) (writable m a) e m

theorem adm_of {e : Env} {m : Crypto.Baseline.Memory} {a : Args} (h : machine.admissible e m a) : Adm e m a := h

open Classical in
/-- The loads of the call: a u64 of 8 readable bytes, else 0. -/
noncomputable def rdR (m : Crypto.Baseline.Memory) (a : Args) (x : BitVec 64) : BitVec 64 :=
  if Rd m a.type a.path x.toNat then BitVec.ofNat 64 (u64At m x.toNat) else 0#64

def ctxOf (e : Env) : Ctx := ⟨e.base, e.sha, ret e, e.state.sp, e.state.mem⟩

/-- The events after the loop: `90:` with or without the store, or a refusal exit. -/
def finEvs (C : Ctx) (o : Out) (x2 : BitVec 64) : List Event :=
  match o with
  | .done l =>
    if l.x1 = 0#64 then evs C (Ps [3304]) ++ ev C 3308 [⟨true, x2, 8⟩] :: evs C (Ps [3312, 3316])
    else evs C (Ps [3304, 3360, 3364])
  | .fail o => evs C (Ps [o, o + 4])
  | .next _ => []

/-- The model run of the loop. -/
def loopRes (rd : BitVec 64 → BitVec 64) (a : Args) (count : Nat) : List MEv × Out :=
  loop (proK rd (BitVec.ofNat 64 a.type) (BitVec.ofNat 64 a.path)) rd (count + 1) (proL rd (BitVec.ofNat 64 a.type))

/-- The events of one call. -/
def traceOf (C : Ctx) (a : Args) (rd : BitVec 64 → BitVec 64) (count : Nat) : List Event :=
  evs C (proEvs (BitVec.ofNat 64 a.type) (BitVec.ofNat 64 a.path) ++ (loopRes rd a count).1) ++
    finEvs C (loopRes rd a count).2 (BitVec.ofNat 64 a.gindex)

section

variable {e : Env} {m : Crypto.Baseline.Memory} {a : Args}

theorem reg (adm : Adm e m a) (i : Nat) (h : i < 3) :
    e.state.regs.read (BitVec.ofNat 5 i) = BitVec.ofNat 64 ((argList a)[i]'(by simp [argList]; omega)) := by
  have := adm.argRegs i (by simp [argList]; omega)
  simp only [x, State.readReg64] at this
  have h31 : (BitVec.ofNat 5 i == 31#5) = false := by
    interval_cases i <;> decide
  rw [h31] at this
  exact this

theorem rd_lt (he : entry m a) {x : Nat} (h : Rd m a.type a.path x) : x + 8 ≤ 2 ^ 64 := by
  obtain ⟨hv, ⟨_, h24, _, hps, hfit⟩, _, _, _⟩ := he
  have dfit := hv.2.1
  unfold Fits at dfit hfit
  rcases h with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h⟩ <;> omega

theorem rdR_eq (he : entry m a) {x : Nat} (h : Rd m a.type a.path x) :
    rdR m a (BitVec.ofNat 64 x) = BitVec.ofNat 64 (u64At m x) := by
  have hl := rd_lt he h
  unfold rdR
  rw [toNat_ofNat_lt (by omega), if_pos h]

/-- The bytes of an 8-byte read are readable. -/
theorem rd_readable (he : entry m a) {x : Nat} (h : Rd m a.type a.path x) (i : Nat) (hi : i < 8) :
    readable m a (BitVec.ofNat 64 x + BitVec.ofNat 64 i) := by
  have hl := rd_lt he h
  unfold readable descriptorBytes Ssz.Layout.Within
  rw [toNat_offset (by omega)]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left; omega
  · right; left; omega
  · right; right; omega

theorem good_of (he : entry m a) (adm : Adm e m a) {x : Nat} (h : Rd m a.type a.path x) :
    Good (ctxOf e) (rdR m a) (BitVec.ofNat 64 x) := by
  refine ⟨?_, ?_⟩
  · rw [rdR_eq he h]; exact (read64_u64At m _ adm.memory x).symm
  · apply caller_read_of_bytes
    intro i hi
    exact adm.readPerm _ (rd_readable he h i hi)

theorem rdOk_of (he : entry m a) (adm : Adm e m a) {xs : List MEv} (h : LoadsOk m a.type a.path xs) :
    RdOk (ctxOf e) (rdR m a) xs := by
  intro x hx
  obtain ⟨y, rfl, hy⟩ := h x hx
  exact good_of he adm hy

/-- Header reads of the descriptor and of the `Path`. -/
theorem hdr_rd (he : entry m a) (c : Nat) (hc : c + 8 ≤ 48) : Rd m a.type a.path (a.type + c) := by
  obtain ⟨hv, _⟩ := he
  obtain ⟨_, _, h2, _, h3, _, h5, _⟩ := hv
  left
  simp only [descriptorAt, descFixed, nodeStride, fieldStride] at *
  constructor <;> omega

theorem path_rd (he : entry m a) (c : Nat) (hc : c + 8 ≤ 24) : Rd m a.type a.path (a.path + c) := by
  right; left; constructor <;> omega

theorem w_of (he : entry m a) :
    W m a.type a.path (rdR m a) (proK (rdR m a) (BitVec.ofNat 64 a.type) (BitVec.ofNat 64 a.path)) where
  valid := he.1
  hdr := he.2.1
  rd := fun x h => rdR_eq he h
  k9 := by
    simp only [proK]; rw [bv_add, rdR_eq he (hdr_rd he 8 (by decide)), bv_add]; rfl
  k10 := by
    simp only [proK]; rw [bv_add, rdR_eq he (hdr_rd he 24 (by decide)), bv_add]; rfl
  k12 := by
    simp only [proK]; rw [bv_add, rdR_eq he (path_rd he 8 (by decide)), bv_add]; rfl
  k13 := by
    simp only [proK]; rw [bv_add, rdR_eq he (path_rd he 16 (by decide))]; rfl

end

section

variable {e : Env} {m : Crypto.Baseline.Memory} {a : Args}

theorem pro_loads (he : entry m a) :
    LoadsOk m a.type a.path (proEvs (BitVec.ofNat 64 a.type) (BitVec.ofNat 64 a.path)) := by
  simp only [proEvs, bv_add]
  exact (loadsOk_cons_R (hdr_rd he 8 (by decide)) (loadsOk_cons_P (loadsOk_cons_R (hdr_rd he 24 (by decide)) (loadsOk_cons_P (loadsOk_cons_R (hdr_rd he 40 (by decide)) (loadsOk_cons_P (loadsOk_cons_P (loadsOk_cons_R (path_rd he 8 (by decide)) (loadsOk_cons_P (loadsOk_cons_R (path_rd he 16 (by decide)) (loadsOk_cons_P (loadsOk_cons_P (loadsOk_cons_P (loadsOk_cons_P loadsOk_nil))))))))))))))

/-- The walk invariant and the loop registers at `1:` after the prologue. -/
theorem start_rel (he : entry m a) :
    ∃ desc, Inv (descriptorAt m a.type) ⟨(descriptorAt m a.type).root, 1, false, false⟩ desc 1 ∧
      LRel (descriptorAt m a.type) (proL (rdR m a) (BitVec.ofNat 64 a.type))
        ⟨(descriptorAt m a.type).root, 1, false, false⟩ 0 := by
  obtain ⟨desc, hdesc, _⟩ := he.1.2.2.2.2.2.2.2.2.2.2.1
  refine ⟨desc, ⟨Nat.le_refl _, Or.inl ⟨by simp, by simp⟩, Or.inr ⟨rfl, _, hdesc⟩⟩, ?_⟩
  refine ⟨rfl, rfl, fun _ => ?_, ⟨by simp [proL], fun _ => rfl⟩, by show (1 : Nat) < 2 ^ 64; decide⟩
  simp only [proL]
  rw [bv_add, rdR_eq he (hdr_rd he 8 (by decide)), bv_add, bv_add, rdR_eq he (hdr_rd he 40 (by decide)), bv_lin]
  have e : (descriptorAt m a.type).nodeAddr (descriptorAt m a.type).root =
      a.type + u64At m (a.type + 8) + u64At m (a.type + 40) * 72 := by
    simp only [Descriptor.nodeAddr, descriptorAt, nodeStride]; omega
  rw [e]

end

end Ssz.ARM64.ssz_get_generalized_index
