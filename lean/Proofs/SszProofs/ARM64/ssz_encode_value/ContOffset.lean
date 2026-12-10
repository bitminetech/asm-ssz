import SszProofs.ARM64.ssz_encode_value.Cont5
import SszProofs.ARM64.ssz_encode_value.Refused

/-! Container pass 2 rejects a variable field whose offset cannot fit four bytes. -/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue
open Ssz.ARM64.ssz_value_level (pev aev)
open Ssz.Layout (u64At TypeField)
open Ssz.Reference (fieldVariable)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody)
open Ssz.Proofs.Reference.CallSite.EncodeLevels (encMeasure)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem shr32_overflow {n : Nat} (h : 2 ^ 32 ≤ n) (fit : n < 2 ^ 64) :
    (BitVec.ofNat 64 n) >>> 32 ≠ 0#64 := by
  intro zero
  have eq := congrArg BitVec.toNat zero
  rw [BitVec.toNat_ushiftRight, toNat_ofNat_lt fit, Nat.shiftRight_eq_div_pow] at eq
  change n / 2 ^ 32 = 0 at eq
  omega

theorem offset_events_good {e : Env} {m : Bytes} {a : Args} (A : Adm e m a) (he : entry m a) (o : Nat) :
    GoodE e m a (offsetRefusalTrace e.base (T0 e).sp (Kc a) o) := by
  have low := low0' he A
  apply good_of_own
  simp only [offsetRefusalTrace, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ⟨ok_rd low (fun p hp => Or.inr (cur_w he p hp)), ok_pev low, ok_pev low, ok_pev low, ok_pev low⟩

def fieldOffsetTrace (e : Env) (m : Bytes) (a : Args) (k : Nat) : List Event :=
  [pev e.base 5444 (T0 e).sp, pev e.base 5448 (T0 e).sp] ++
    [pev e.base 5452 (T0 e).sp, aev e.base 5456 (T0 e).sp false
      (BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k)) + 0x18#64), pev e.base 5460 (T0 e).sp]

theorem p2_variable_start {e : Env} {m : Bytes} {a : Args} (he : entry m a) (A : Adm e m a)
    {v k : Nat} {u : State} {evs : List Event}
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
    (inv : P2 e m a v k u evs) (hk : k < (fsl m a).length)
    (variableField : fieldVariable ((fsl m a)[k]'hk) = true) :
    ∃ t, At e m a t (evs ++ fieldOffsetTrace e m a k) ∧
      t.pc = e.base + BitVec.ofNat 64 5464 ∧ t.mem = u.mem ∧
      t.readReg64 (.gpr 24#5) = BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k)) ∧
      (∀ j : BitVec 5, j ≠ 10#5 → j ≠ 24#5 → t.readReg64 (.gpr j) = u.readReg64 (.gpr j)) := by
  have low := low0' he A
  obtain ⟨hfl, hcnt⟩ := fsl_len he hb
  have hn64 := (nd_lt he).2.2.1
  have hj : (nd m a).element + k < (D m a).fieldsCount := by omega
  obtain ⟨_, _, _, flags⟩ := fval (m := m) (a := a) hk
  obtain ⟨okG, vG, fG⟩ := frec he A hj 24 (by omega)
  obtain ⟨u1, s1, c1, t1⟩ := p2_test (ret := ret e) inv.at_.ctx inv.pc
  rw [inv.x26, inv.x28, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), if_neg (by omega)] at t1
  have hR1 : recAt u1 = BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k)) :=
    recAt_eq (by rw [t1.regs]; exact inv.x25) (by rw [t1.regs]; exact inv.x28)
  obtain ⟨u2, s2, c2, m2, pc2, x24, _, r2⟩ := flag_test (o := 5452) (d := 5560) (ret := ret e) c1 t1.pc (by decide)
    (by decide) (by decide) i5452 i5456 i5460 (by decide) rfl rfl (by rw [hR1]; exact okG)
  rw [hR1, vG, flags, fvar_lsb hk, variableField, if_pos rfl] at pc2
  rw [hR1] at s2 x24
  have mu2 : u2.mem = u.mem := m2.trans t1.mem
  have ru2 : ∀ j : BitVec 5, j ≠ 10#5 → j ≠ 24#5 → u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
    fun j a b => by rw [r2 j a b, t1.regs]
  have g12 : GoodE e m a ([pev e.base 5444 (T0 e).sp, pev e.base 5448 (T0 e).sp] ++
      [pev e.base 5452 (T0 e).sp, aev e.base (5452 + 4) (T0 e).sp false
        (BitVec.ofNat 64 ((D m a).fieldAddr ((nd m a).element + k)) + 0x18#64), pev e.base (5452 + 8) (T0 e).sp]) := by
    apply good_of_own
    simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨ok_pev low, ok_pev low, ok_pev low, ok_rd low fG, ok_pev low⟩
  have at2 := inv.at_.ext (s1.trans s2) c2 g12 (fun j hj => ru2 j
    (by rcases hj with rfl | rfl | rfl <;> decide) (by rcases hj with rfl | rfl | rfl <;> decide))
  exact ⟨u2, at2, pc2, mu2, x24, ru2⟩

theorem p2_offset_refusal {e : Env} {m : Bytes} {a : Args} (he : entry m a) (A : Adm e m a)
    {v k : Nat} {u : State} {evs : List Event}
    (hb : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
    (inv : P2 e m a v k u evs) (hk : k < (fsl m a).length)
    (variableField : fieldVariable ((fsl m a)[k]'hk) = true)
    (big : 2 ^ 32 ≤ (vB m a v k).size) : ∃ f L, Refused e m a f L := by
  obtain ⟨u2, at2, pc2, mu2, _, ru2⟩ := p2_variable_start he A hb inv hk variableField
  have cur2 : u2.mem.read64 (Kc a + 0#64) = BitVec.ofNat 64 (out m a + (vB m a v k).size) := by
    rw [mu2]; exact rd_cur inv.cur
  have size_le := vB_le (k := k) he hb
  have fit : (vB m a v k).size < 2 ^ 64 := by have := out_fits he; omega
  have delta : BitVec.ofNat 64 (out m a + (vB m a v k).size) - u2.readReg64 (.gpr 27#5) =
      BitVec.ofNat 64 (vB m a v k).size := by
    rw [ru2 _ (by decide) (by decide), inv.x27, ← ofNat_add, BitVec.add_comm, BitVec.add_sub_cancel]
  obtain ⟨f, seg, ctx, pc, fm, status, regs⟩ :=
    offset_refusal (ret := ret e) containerOffsetSite at2.ctx pc2 at2.x21 (curS he A)
      cur2 (by rw [delta]; exact shr32_overflow big fit)
  refine ⟨f, _, ⟨at2.ext seg ctx (offset_events_good A he _) (fun j hj => regs j
    (by rcases hj with rfl | rfl | rfl <;> decide)
    (by rcases hj with rfl | rfl | rfl <;> decide)
    (by rcases hj with rfl | rfl | rfl <;> decide)),
    pc, status, ?_, ?_⟩⟩
  · rw [fm, mu2, ← sp_T0]; exact inv.saved
  · have bound := inv.len
    have all := Rs_le (fs := fsl m a) (k := k)
    have scale := Nat.mul_le_mul_left (256 * encMeasure m a) size_le
    simp only [offsetRefusalTrace, fieldOffsetTrace, List.length_append, List.length_cons, List.length_nil]
    unfold stepBound
    have eq : 128 * (2 * encMeasure m a * encodedLength m a + 1) =
        128 + 256 * encMeasure m a * encodedLength m a := by ring
    rw [eq]
    omega

end Ssz.ARM64.ssz_encode_value
