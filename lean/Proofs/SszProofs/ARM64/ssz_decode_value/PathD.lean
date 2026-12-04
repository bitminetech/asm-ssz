import SszProofs.ARM64.ssz_decode_value.SelfCall3
import SszProofs.ARM64.ssz_decode_value.PathG

/-!
Group (d), label 30 (5572 to 5652): a part. Not a container: to label 31 (`J31`). A
container (a variable-size container in place): the self call as a nested value at
`cursor.next` (`DE_CHILD` 5584 to 5620), a refusal to 280, else `WRITE_PARTREF` (the
`PartRef` `(next − b, 1)` at `r` in write mode) and label 288 (`J288`).

- `BaseLe`: finding D1 (contract), carried as a hypothesis: for a variable-size value in
  place in write mode the entry does not bound `slot.b ≤ cursor.next`; the assembly stores
  `next − b` modulo 2^64, the reference `next − b` cut at 0.
- `ctx_word`, `pr_region`, `wr_good`, `pr_stores`, `part_cont`: tools.
- `path_d_of`: `PathD stB` from `ErrNZ`, `CallStores` and `BaseLe`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.ARM64.ssz_verify_merkle_proof (subFlags)
open Ssz.Layout (u64At ctxWrite u64Bytes byteAt SlotRef)
open Ssz.Reference (DState decStep decFinish decPart partRefWrite DecChild)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Finding D1, carried as a hypothesis: `slot.b ≤ cursor.next` for a variable-size value in
place in write mode. -/
def BaseLe : Prop :=
  ∀ (m : Bytes) (a : Args), entry m a → writes m a = true → (slotRef m a).form = Ssz.Layout.formPlace →
    (nd m a).sszSize = 0 → (slotRef m a).b ≤ next m a

theorem part_cont (D : Ssz.Layout.Descriptor) (m : Bytes) (c : DecChild) (i : Nat) (n : Ssz.Layout.TypeNode)
    (r b sc en : Nat) (st : DState) (hk : n.kind = Ssz.Layout.kindContainer) :
    decPart D m c i n r b sc en st =
      match c i ⟨st.next, st.next, Ssz.Layout.formNested⟩ sc st with
      | .error code => .error code
      | .ok st1 => .ok (st1.store (partRefWrite r st.next b 1)) := by
  unfold decPart; rw [if_pos hk]; rfl

/-- The `PartRef` stores after two `write64`. -/
theorem pr_stores {mem : Arm64.Memory} {st : DState} {r c b cnt : Nat} (hr : r + 16 ≤ 2 ^ 64) (hcb : b ≤ c)
    (hc : c < 2 ^ 64) (hcnt : cnt < 2 ^ 64) (fit : ∀ x y, lastStore st.writes x = some y → x < 2 ^ 64)
    (old : HoldsStores (fun q => mem.read8 q) st.writes) :
    HoldsStores (fun q => ((mem.write64 (BitVec.ofNat 64 r + 0#64) (BitVec.ofNat 64 (c - b))).write64
      (BitVec.ofNat 64 r + 8#64) (BitVec.ofNat 64 cnt)).read8 q) (st.store (partRefWrite r c b cnt)).writes := by
  intro x y h
  simp only [DState.store, partRefWrite] at h
  rw [Ssz.Proofs.Reference.DecodeStores.lastStore_append, Ssz.Proofs.Reference.DecodeStores.lastStore_single,
    ByteArray.size_append, Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size,
    Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size] at h
  rw [BitVec.add_zero]
  by_cases hin : r ≤ x ∧ x < r + (8 + 8)
  · rw [if_pos hin] at h
    simp only [Option.some_or, Option.some.injEq] at h
    subst h
    rw [Ssz.Proofs.Reference.DecodeStores.ba_append, Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size]
    apply UInt8.toBitVec_inj.mp
    show ((mem.write64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 (c - b))).write64 (BitVec.ofNat 64 r + 8#64)
      (BitVec.ofNat 64 cnt)).read8 (BitVec.ofNat 64 x) = _
    by_cases h8 : x - r < 8
    · rw [if_pos h8]
      have ex : BitVec.ofNat 64 x = BitVec.ofNat 64 r + BitVec.ofNat 64 (x - r) := by
        rw [← BitVec.ofNat_add, Nat.add_sub_cancel' hin.1]
      rw [read8_write64_out _ _ _ _ (by
          unfold Within; rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          simp only [BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : x < 2 ^ 64), Nat.mod_eq_of_lt (by omega : r < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : r + 8 < 2 ^ 64)]
          omega),
        ex, read8_write64_at _ _ _ _ h8, g_extract_ofN _ _ (by omega), g_u64Bytes_get _ _ h8]
    · rw [if_neg h8]
      have ex : BitVec.ofNat 64 x = BitVec.ofNat 64 r + 8#64 + BitVec.ofNat 64 (x - r - 8) := by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        congr 1; omega
      rw [ex, read8_write64_at _ _ _ _ (by omega), g_extract_ofN _ _ hcnt, g_u64Bytes_get _ _ (by omega)]
  · rw [if_neg hin] at h
    simp only [Option.none_or] at h
    have hx64 := fit x y h
    have o := old x y h
    rw [← o]
    have hr64 : r < 2 ^ 64 := by omega
    have e1 : ((mem.write64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 (c - b))).write64 (BitVec.ofNat 64 r + 8#64)
        (BitVec.ofNat 64 cnt)).read8 (Ssz.Layout.addr x) = mem.read8 (Ssz.Layout.addr x) := by
      unfold Ssz.Layout.addr
      rw [read8_write64_out _ _ _ _ (by
          unfold Within; rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          simp only [BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt hx64, Nat.mod_eq_of_lt hr64, Nat.mod_eq_of_lt (by omega : r + 8 < 2 ^ 64)]
          omega),
        read8_write64_out _ _ _ _ (by
          unfold Within; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx64,
            Nat.mod_eq_of_lt hr64]
          omega)]
    unfold byteAt
    simp only [e1]

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The `ctx.write` word at a load at `o`. -/
theorem ctx_word (he : entry m a) (A : Adm e m a) (o : Nat) :
    RdOk (T0 e) (WS e m a) (BitVec.ofNat 64 a.ctx + 16#64) ∧
      (T0 e).mem.read64 (BitVec.ofNat 64 a.ctx + 16#64) = BitVec.ofNat 64 (ctxWrite m a.ctx) ∧
      (ctxWrite m a.ctx = 0 ∨ ctxWrite m a.ctx = 1) ∧
      Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
        [aev e.base o (T0 e).sp false (BitVec.ofNat 64 a.ctx + 16#64)] := by
  have cf : a.ctx + 64 ≤ 2 ^ 64 := he.1.2.2.1
  have hx : a.ctx + 16 + 8 ≤ 2 ^ 64 := by omega
  have hX : ∀ q, Ssz.Layout.Within (a.ctx + 16) 8 q → RdV m a q :=
    fun q hq => Or.inl (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hq ⊢; omega)))
  have ok := rdok he A hx hX
  have v := rd_val0 A hx hX
  have g := good_rd A hx hX o
  rw [← ofNat_add] at ok v g
  obtain ⟨_, _, _, _, _, _, h01⟩ := he.1.2
  exact ⟨ok, by rw [v]; rfl, h01, g⟩

/-- The 16 bytes of the `PartRef` of a variable-size value in place, in write mode. -/
theorem pr_region (he : entry m a) (hw : writes m a = true) (hpl : (slotRef m a).form = Ssz.Layout.formPlace)
    (hz : (nd m a).sszSize = 0) :
    (slotRef m a).p + 16 ≤ 2 ^ 64 ∧ ∀ k, k < 16 → valueRegion m a (BitVec.ofNat 64 ((slotRef m a).p + k)) := by
  have hip : inPlace m a = 16 := by
    unfold inPlace
    rw [Ssz.Proofs.Reference.DecodeEntry3.node_getD_eq m a (node_of he).1]
    exact if_neg (fun h => h hz)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, wr, _⟩ := he
  obtain ⟨hf, _, _⟩ := (writeRegion_iff m a).mp wr hw
  rw [if_pos hpl] at hf
  obtain ⟨hf1, _⟩ := hf
  unfold Ssz.Layout.Fits at hf1
  rw [hip] at hf1
  refine ⟨hf1, fun k hk => ?_⟩
  unfold valueRegion
  rw [if_pos hpl, hip]
  left
  unfold Ssz.Layout.Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- A store of 8 bytes of the value region. -/
theorem wr_good (A : Adm e m a) (hw : writes m a = true) {q : BitVec 64}
    (hv : ∀ p, Within q 8 p → valueRegion m a p) (o : Nat) :
    Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
      [aev e.base o (T0 e).sp true q] := by
  apply good_of_own
  rw [sp_T0]
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ownOk_aev (low0 A) fun p hp => ?_
  have wq : writable m a p := Or.inr ⟨hw, hv p hp⟩
  exact Or.inr (Or.inr ⟨fun _ => wq, fun _ => Or.inr wq⟩)

theorem d_rr (t : State) (r : Reg) : t.readReg .W64 r = t.readReg64 r := rfl

/-- The walk of a variable-size container in place: the self call, then the `PartRef`. -/
theorem d_step (he : entry m a) (hpl : (slotRef m a).form = Ssz.Layout.formPlace) (hs0 : (nd m a).sszSize = 0)
    (hk : (nd m a).kind = Ssz.Layout.kindContainer) :
    decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a)
        (match kid m a (nodeIndex m a) ⟨next m a, next m a, Ssz.Layout.formNested⟩ (scope m a) (st0 m a) with
          | .error code => .error code
          | .ok st1 => .ok (st1.store (partRefWrite (slotRef m a).p (next m a) (slotRef m a).b 1))) := by
  rw [Ssz.Proofs.Reference.CallSite.DecodeRel.step_part (Or.inr ⟨hpl, hs0, rfl, rfl, rfl⟩) (kid m a),
    part_cont _ _ _ _ _ _ _ _ _ _ hk]
  rfl

end

end Ssz.ARM64.ssz_decode_value
