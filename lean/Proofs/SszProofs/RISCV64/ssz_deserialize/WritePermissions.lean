import SszProofs.RISCV64.ssz_deserialize.WriteControls

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64 Ssz.Contract.Deserialize Ssz.Layout
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.ssz_child_level (toNat_of)
open Ssz.Proofs.Reference.Frame (AgreeOn sameBytes_of_agree u64At_same)

local notation "ofN" => BitVec.ofNat 64
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}
variable (g : Good base e m a P) (C : CallFacts e m a P)
variable {anchor : Memory}
include g C

theorem writeFramePerm (auth : Ssz.RISCV64.Bytes.Auth e.cpu.mem anchor) {k : Nat}
    (hk : k + 8 ≤ 48) (ha : k % 8 = 0) :
    (spc P + ofN k).toNat % 8 = 0 ∧ anchor.canWrite (spc P + ofN k) 8 = true ∧
      Q e m a (.write (spc P + ofN k) .double) := by
  have hsp : (spc P).toNat = slN P := by
    rw [← spc_nat P, toNat_of (by unfold slN; exact BitVec.isLt _)]
  have sl := slN_eq g C
  have hb := C.spR
  have aligned := C.spA
  have hadd : (spc P + ofN k).toNat = slN P + k := by
    rw [← spc_nat P, ← BitVec.ofNat_add, toNat_of (by omega)]
  have hs : ∀ i < 8, Machine.stack bound e (spc P + ofN k + ofN i) := by
    intro i hi
    apply writeFrameWord g C hk
    rw [Ssz.RISCV64.ssz_decode_value.sub_add_cancel', toNat_of (by omega)]
    exact hi
  refine ⟨by rw [hadd]; omega, ?_, ?_⟩
  · apply Ssz.RISCV64.Bytes.canWrite_of_bytes
    intro i hi
    rw [Ssz.RISCV64.Bytes.canWrite_of_auth auth]
    exact (g.adm.stackPerm _ (hs i hi)).2
  · apply Footprint.ok_write
    intro i hi hs'
    exact absurd (hs i hi) hs'

theorem writeCtxPerm (auth : Ssz.RISCV64.Bytes.Auth e.cpu.mem anchor) {k : Nat}
    (hk : k = 16 ∨ k = 24) :
    (ofN (a.scratch + 96) + ofN k).toNat % 8 = 0 ∧
      anchor.canWrite (ofN (a.scratch + 96) + ofN k) 8 = true ∧
      Q e m a (.write (ofN (a.scratch + 96) + ofN k) .double) := by
  have sc := scF C
  have big : 256 ≤ scratchSize m a.scratch := C.big
  have align := C.sA
  have hmem : ∀ i < 8, writable m a (ofN (a.scratch + (96 + k)) + ofN i) := by
    intro i hi
    right
    unfold Ssz.Contract.L2.scratchBytes Within
    rw [← BitVec.ofNat_add, toNat_of (by omega)]
    omega
  rw [← BitVec.ofNat_add, Nat.add_assoc]
  refine ⟨by rw [toNat_of (by omega)]; omega, ?_, ?_⟩
  · apply Ssz.RISCV64.Bytes.canWrite_of_bytes
    intro i hi
    rw [Ssz.RISCV64.Bytes.canWrite_of_auth auth]
    exact (g.adm.writePerm _ (hmem i hi)).2
  · exact Footprint.ok_write _ _ fun i hi _ _ => hmem i hi

omit C in
theorem writeReadPerm (auth : Ssz.RISCV64.Bytes.Auth e.cpu.mem anchor) {ad : Addr}
    {init : Memory} {W : List (Addr × Addr)} {x : Nat} (haddr : ad = ofN x) (rx : ReadOk m a x)
    (hm : AgreeOn (Within x 8) m (writeMemory init W)) :
    ad.toNat % 8 = 0 ∧ anchor.canRead ad 8 = true ∧
      (writes init W).read64 ad = ofN (u64At m x) ∧ Q e m a (.read ad .double) := by
  subst ad
  have hfit := rx.fit
  have hread : ∀ i < 8, readable m a (ofN x + ofN i) := by
    intro i hi
    rw [← BitVec.ofNat_add]
    exact rx.rd i hi
  refine ⟨by rw [toNat_of (by omega)]; exact rx.al, ?_, ?_, ?_⟩
  · apply Ssz.RISCV64.Mem.canRead_from
    intro i hi
    exact auth.read _ _ (g.adm.readPerm _ (hread i hi))
  · apply BitVec.eq_of_toNat_eq
    have u := u64At_same (sameBytes_of_agree hm hfit)
    rw [ContractBridge.u64At_read64 _ (writes init W) (fun _ => rfl)] at u
    rw [toNat_of (ssz_child_level.u64_lt m x)]
    exact u
  · exact Footprint.ok_read _ _ fun i hi _ _ => Or.inl (hread i hi)

end

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}
variable {xn : List (Addr × Addr)} {J : Nat} {out : CPU} {ectx : Env} {trace : List Ssz.RISCV64.Event}
variable {init : Memory} {size : Nat}
variable (g : Good base e m a P) (C : CallFacts e m a P)
variable (hx : XN P xn) (O : Out base e m a P xn J out trace ectx)
variable (hzero : ZeroPrefix out.mem (zeroStart a P) (a.value + size) init)
variable (hsize : writtenExtent m a = size)
include g C hx O hzero hsize

theorem readHeaderWord {W : List (Addr × Addr)} (hW : WritePlaces a P W) {k : Nat} (hk : k ≤ 16)
    (hal : k % 8 = 0) :
    (ofN a.serialized + ofN k).toNat % 8 = 0 ∧ out.mem.canRead (ofN a.serialized + ofN k) 8 = true ∧
    (writes init W).read64 (ofN a.serialized + ofN k) = ofN (u64At m (a.serialized + k)) ∧
    Q e m a (.read (ofN a.serialized + ofN k) .double) := by
  apply writeReadPerm g O.auth (by rw [BitVec.ofNat_add]) (rd_bl g.ent hk hal)
  intro p hp
  exact writeHeader_bytes g C hx O hW hzero hsize p (within_sub (by omega) (by omega) hp)

theorem readNodeWord {W : List (Addr × Addr)} (hW : WritePlaces a P W) {k : Nat} (hk : k ≤ 64)
    (hal : k % 8 = 0) :
    (ofN (ndP a P) + ofN k).toNat % 8 = 0 ∧ out.mem.canRead (ofN (ndP a P) + ofN k) 8 = true ∧
    (writes init W).read64 (ofN (ndP a P) + ofN k) = ofN (u64At m (nd m a + k)) ∧
    Q e m a (.read (ofN (ndP a P) + ofN k) .double) := by
  have eq : nd m a = ndP a P := by
    unfold nd ndP
    rw [(pubv g).2.1, (pubv g).2.2.1]
  apply writeReadPerm g O.auth (by rw [eq, BitVec.ofNat_add]) (rd_node g.ent hk hal)
  intro p hp
  apply (writeInput_bytes g C hx O hW hzero hsize).1
  obtain ⟨_, tF, no, _, hr, hnc, _⟩ := desc_facts g.ent
  have nsize : 72 * rootI m a + 72 ≤ 72 * u64At m (a.type + 16) := by omega
  unfold descriptorBytes
  unfold Within at hp ⊢
  unfold nd at hp
  simp only [descriptorAt]
  omega

theorem writePrefixData : WritePrefixData a P out.mem init (Q e m a) := by
  have hs : WritePlaces a P (ctxW a) := by
    intro w hw
    obtain rfl := List.mem_singleton.mp hw
    exact Or.inl ⟨16, by simp, rfl⟩
  have o := readHeaderWord g C hx O hzero hsize hs (k := 8) (by decide) (by decide)
  have c := readHeaderWord g C hx O hzero hsize hs (k := 16) (by decide) (by decide)
  have k := readNodeWord g C hx O hzero hsize (startWritePlaces a P) (k := 0) (by decide) (by decide)
  have s := readNodeWord g C hx O hzero hsize (startWritePlaces a P) (k := 24) (by decide) (by decide)
  have v := pubv g
  have v₂ := pubv2 g
  have ho : u64At m (a.serialized + 8) = P.bOff := v₂.2.2.1
  have hc : u64At m (a.serialized + 16) = P.bCnt := v₂.2.2.2
  have hk : u64At m (nd m a + 0) = P.nKind := v₂.1
  have hz : u64At m (nd m a + 24) = P.nSsz := v.2.2.2.2.2.2
  rw [ho] at o
  rw [hc] at c
  rw [hk] at k
  rw [hz] at s
  refine ⟨o, c, k, s, writeCtxPerm g C O.auth (Or.inr rfl), ?_⟩
  intro j hj
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl
  · exact writeFramePerm g C O.auth (k := 32) (by decide) (by decide)
  · exact writeFramePerm g C O.auth (k := 0) (by decide) (by decide)
  · exact writeFramePerm g C O.auth (k := 8) (by decide) (by decide)
  · exact writeFramePerm g C O.auth (k := 24) (by decide) (by decide)

end

end Ssz.RISCV64.ssz_deserialize
