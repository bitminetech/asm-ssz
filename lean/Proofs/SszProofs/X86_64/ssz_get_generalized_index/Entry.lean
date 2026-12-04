import SszProofs.X86_64.ssz_get_generalized_index.Code
import SszProofs.X86_64.ssz_get_generalized_index.Arith
import SszProofs.X86_64.ssz_get_generalized_index.Walk
import SszProofs.X86_64.ssz_hash_pair.Entry
import SszReference.Contract.ssz_get_generalized_index

/-! The x86-64 machine of `ssz_get_generalized_index` and what an admissible entry
gives at the level of natural-number addresses: the stack region, the bytes the
call may change (`Keep`), and loads of descriptor and path bytes. -/
namespace Ssz.X86_64.ssz_get_generalized_index
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.GetGeneralizedIndex

def args (a : Args) : List Nat := [a.type, a.path, a.gindex]

/-- The x86-64 machine of `ssz_get_generalized_index`. -/
def machine : Ssz.Contract.Machine Args :=
  Machine.machine gi args (spec.stackBound .x86_64) readable writable

/-- An entry that meets the contract and the admissible assumptions. -/
structure Setup (e : Env) (m : Bytes) (a : Args) : Prop where
  entry : Ssz.Contract.GetGeneralizedIndex.entry m a
  adm : Admissible gi (args a) (readable m a) (writable m a) e m
  bound : e.bound = 96


/-- The descriptor, the step base, the node and field bases. -/
abbrev dOf (m : Bytes) (a : Args) : Descriptor := descriptorAt m a.type
def stepsBase (m : Bytes) (a : Args) : Nat := a.path + pathOffset m a.path
def nodesBase (m : Bytes) (a : Args) : Nat := a.type + (dOf m a).nodesOffset
def fieldsBase (m : Bytes) (a : Args) : Nat := a.type + (dOf m a).fieldsOffset
def cnt (m : Bytes) (a : Args) : Nat := pathCount m a.path
/-- Step `k` of the path. -/
def stepAt (m : Bytes) (a : Args) (k : Nat) : Nat := u64At m (stepsBase m a + 8 * k)

theorem nodeAddr_eq (m : Bytes) (a : Args) (i : Nat) : (dOf m a).nodeAddr i = nodesBase m a + 72 * i := rfl
theorem fieldAddr_eq (m : Bytes) (a : Args) (k : Nat) : (dOf m a).fieldAddr k = fieldsBase m a + 32 * k := rfl

theorem pathSteps_eq (m : Bytes) (a : Args) : pathSteps m a.path = (List.range (cnt m a)).map (stepAt m a) := rfl


/-- Every byte outside `[R - 88, R - 48)` is as ENTER left it. -/
def Keep (e : Env) (M : Mem) : Prop :=
  ∀ p : Val, ¬((e.cpu.regs.get .rsp).toNat - 88 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 48) →
    M.read p = (pushMem e.cpu.mem (e.cpu.regs.get .rsp) e.cpu).read p

theorem u64_lt (m : Bytes) (x : Nat) : u64At m x < 2 ^ 64 :=
  Ssz.Proofs.Reference.MerklePacked.readLE_lt m 8 x

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem rdi : e.cpu.regs.get .rdi = nv a.type := h.adm.argValues 0 (by simp [args])
theorem rsi : e.cpu.regs.get .rsi = nv a.path := h.adm.argValues 1 (by simp [args])
theorem rdx : e.cpu.regs.get .rdx = nv a.gindex := h.adm.argValues 2 (by simp [args])

theorem room : 88 ≤ (e.cpu.regs.get .rsp).toNat ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := by
  have := h.adm.stackFits; rw [h.bound] at this; omega

theorem stack_iff (p : Address) : stack e p ↔ (e.cpu.regs.get .rsp).toNat - 88 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat + 8 := by
  have r := h.room
  have low : (stackLow e).toNat = (e.cpu.regs.get .rsp).toNat - 88 := by
    unfold stackLow
    rw [h.bound, BitVec.toNat_sub, BitVec.toNat_add]
    simp only [BitVec.toNat_ofNat]
    have := (e.cpu.regs.get .rsp).isLt
    rw [show (8 : Val).toNat = 8 from rfl]
    omega
  unfold stack
  rw [h.bound, delta_toNat, low]
  have := p.isLt
  omega

theorem rsp_sub (k : Nat) (hk : k ≤ 88) : e.cpu.regs.get .rsp - BitVec.ofNat 64 k = nv ((e.cpu.regs.get .rsp).toNat - k) := by
  have := h.room
  have := (e.cpu.regs.get .rsp).isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show (e.cpu.regs.get .rsp).toNat - k < 2 ^ 64 by omega)]
  omega

theorem readable_not_stack {p : Val} (hp : readable m a p) : ¬stack e p :=
  fun st => (h.adm.stackApart p st).2.1 hp

theorem writable_not_stack {p : Val} (hp : writable m a p) : ¬stack e p :=
  fun st => (h.adm.stackApart p st).2.2 hp

theorem stack_not_code (p : Val) (hp : (e.cpu.regs.get .rsp).toNat - 88 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat + 8) : ¬code e.link p :=
  (h.adm.stackApart p ((h.stack_iff p).mpr hp)).1

/-- An 8-byte store inside the stack region is apart from the code. -/
theorem textApart_stack (A : Nat) (lo : (e.cpu.regs.get .rsp).toNat - 88 ≤ A) (hi : A + 8 ≤ (e.cpu.regs.get .rsp).toNat + 8) :
    TextApart e.link (nv A) := by
  have := h.room
  apply textApart_nat _ _ (by omega)
  intro p plo phi
  exact h.stack_not_code p (by omega)

theorem keep_push : Keep e (pushMem e.cpu.mem (e.cpu.regs.get .rsp) e.cpu) := fun _ _ => rfl

theorem keep_store {M : Mem} (hk : Keep e M) (A : Nat) (lo : (e.cpu.regs.get .rsp).toNat - 88 ≤ A) (hi : A + 8 ≤ (e.cpu.regs.get .rsp).toNat - 48) (v : Val) :
    Keep e (M.writeSize .q (nv A) v) := by
  intro p hp
  have := h.room
  rw [store_nat_outside _ _ (by omega) _ _ (by omega)]
  exact hk p hp

theorem keep_data {M : Mem} (hk : Keep e M) (p : Val) (ns : ¬stack e p) : M.read p = m p := by
  have := h.room
  rw [h.stack_iff] at ns
  rw [hk p (by omega), pushMem_outside _ _ _ (by omega) _ (by omega), h.adm.memory]

theorem keep_text {M : Mem} (hk : Keep e M) : TextLoaded e.link M :=
  h.adm.loaded.text.frame (fun p hp => by
    have c : code e.link p := Or.inl hp
    have ns : ¬stack e p := fun st => (h.adm.stackApart p st).1 c
    rw [h.keep_data hk p ns, h.adm.memory])

/-- A load of 8 readable bytes. -/
theorem keep_u64 {M : Mem} (hk : Keep e M) (x : Nat) (rd : ∀ j < 8, readable m a (nv (x + j))) :
    M.readSize .q (nv x) = nv (u64At m x) :=
  u64_read_local m M x (fun j hj => h.keep_data hk _ (h.readable_not_stack (rd j hj)))

/-! ## Contract facts -/

theorem dvalid : DescriptorValid m a.type := h.entry.1
theorem header : PathHeader m a.path := h.entry.2.1
theorem gbuf : GindexBuffer a.gindex := h.entry.2.2.1

theorem dfits : a.type + (dOf m a).size ≤ 2 ^ 64 := h.dvalid.2.1

theorem pfits : a.path + pathSize m a.path ≤ 2 ^ 64 := h.header.2.2.2.2

/-- A descriptor byte at `x` is readable. -/
theorem desc_readable (x : Nat) (lo : a.type ≤ x) (hi : x < a.type + (dOf m a).size) : readable m a (nv x) := by
  have := h.dfits
  refine Or.inl ⟨?_, ?_⟩ <;> rw [nv_toNat (by omega)] <;> omega

theorem desc_u64 {M : Mem} (hk : Keep e M) (x : Nat) (lo : a.type ≤ x) (hi : x + 8 ≤ a.type + (dOf m a).size) :
    M.readSize .q (nv x) = nv (u64At m x) :=
  h.keep_u64 hk x (fun j hj => h.desc_readable _ (by omega) (by omega))

theorem path_readable (x : Nat) (lo : a.path ≤ x) (hi : x < a.path + 24) : readable m a (nv x) := by
  have := h.pfits
  have hh := h.header
  unfold PathHeader at hh
  refine Or.inr (Or.inl ⟨?_, ?_⟩) <;> rw [nv_toNat (by omega)] <;> omega

theorem path_u64 {M : Mem} (hk : Keep e M) (x : Nat) (lo : a.path ≤ x) (hi : x + 8 ≤ a.path + 24) :
    M.readSize .q (nv x) = nv (u64At m x) :=
  h.keep_u64 hk x (fun j hj => h.path_readable _ (by omega) (by omega))

theorem steps_fit : stepsBase m a + 8 * cnt m a ≤ 2 ^ 64 := by
  have := h.pfits
  have hh := h.header
  unfold PathHeader at hh
  unfold stepsBase cnt; omega

theorem step_readable (k : Nat) (hk : k < cnt m a) (j : Nat) (hj : j < 8) :
    readable m a (nv (stepsBase m a + 8 * k + j)) := by
  have := h.steps_fit
  unfold cnt at hk this
  unfold stepsBase at this ⊢
  refine Or.inr (Or.inr ⟨?_, ?_⟩) <;> rw [nv_toNat (by omega)] <;> omega

theorem step_u64 {M : Mem} (hk : Keep e M) (k : Nat) (hkc : k < cnt m a) :
    M.readSize .q (nv (stepsBase m a + 8 * k)) = nv (stepAt m a k) :=
  h.keep_u64 hk _ (fun j hj => h.step_readable k hkc j hj)

/-- The layout bounds of a valid descriptor. -/
theorem layout : descFixed ≤ (dOf m a).nodesOffset ∧
    (dOf m a).nodesOffset + nodeStride * (dOf m a).nodesCount ≤ (dOf m a).fieldsOffset ∧
    (dOf m a).fieldsOffset + fieldStride * (dOf m a).fieldsCount ≤ (dOf m a).size := by
  obtain ⟨_, _, h1, _, h2, _, h3, _⟩ := h.dvalid
  exact ⟨h1, h2, h3⟩

theorem node_in (i : Nat) (hi : i < (dOf m a).nodesCount) (off : Nat) (ho : off + 8 ≤ 72) :
    a.type ≤ nodesBase m a + 72 * i + off ∧ nodesBase m a + 72 * i + off + 8 ≤ a.type + (dOf m a).size := by
  obtain ⟨h1, h2, h3⟩ := h.layout
  unfold nodesBase
  unfold nodeStride fieldStride at *
  constructor
  · omega
  · have : 72 * i + 72 ≤ 72 * (dOf m a).nodesCount := by omega
    omega

theorem field_in (k : Nat) (hk : k < (dOf m a).fieldsCount) :
    a.type ≤ fieldsBase m a + 32 * k ∧ fieldsBase m a + 32 * k + 8 ≤ a.type + (dOf m a).size := by
  obtain ⟨h1, h2, h3⟩ := h.layout
  unfold fieldsBase
  unfold nodeStride fieldStride at *
  constructor
  · omega
  · have : 32 * k + 32 ≤ 32 * (dOf m a).fieldsCount := by omega
    omega

/-- A field of node `i` read by the loop. -/
theorem node_u64 {M : Mem} (hk : Keep e M) (i : Nat) (hi : i < (dOf m a).nodesCount) (off : Nat) (ho : off + 8 ≤ 72) :
    M.readSize .q (nv (nodesBase m a + 72 * i + off)) = nv (u64At m (nodesBase m a + 72 * i + off)) :=
  h.desc_u64 hk _ (h.node_in i hi off ho).1 (h.node_in i hi off ho).2

theorem field_u64 {M : Mem} (hk : Keep e M) (k : Nat) (hkc : k < (dOf m a).fieldsCount) :
    M.readSize .q (nv (fieldsBase m a + 32 * k)) = nv (u64At m (fieldsBase m a + 32 * k)) :=
  h.desc_u64 hk _ (h.field_in k hkc).1 (h.field_in k hkc).2

end Setup

end Ssz.X86_64.ssz_get_generalized_index
