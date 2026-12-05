import SszProofs.RISCV64.ssz_deserialize.WritePass

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64 Ssz.Contract.Deserialize Ssz.Layout
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.ssz_child_level (toNat_of)
open Ssz.Proofs.Reference.CallSite.DecodeTop (TopSetup)
open Ssz.Proofs.Reference.Frame (AgreeOn sameBytes_of_agree u64At_same)

local notation "ofN" => BitVec.ofNat 64
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {base : Addr} {e : Env} {m before : Bytes} {a : Args} {P : Pub} {size nx : Nat}
variable {out : CPU} (g : Good base e m a P) (C : CallFacts e m a P)
variable (O : WriteReturned base e m a P size before out)
include g C O

theorem returnedCursor {k x : Nat} (hk : k = 32 ∨ k = 40)
    (h : HoldsU64 (fun p => out.mem.read8 p) (slN P + k) x) :
    (spc P + ofN k).toNat % 8 = 0 ∧ out.mem.canRead (spc P + ofN k) 8 = true ∧
      out.mem.read64 (spc P + ofN k) = ofN x ∧ Q e m a (.read (spc P + ofN k) .double) := by
  have sl := slN_eq g C
  have even := C.spA
  have road := C.spR
  have hn : spc P + ofN k = ofN (slN P + k) := frameWord_nat (by omega)
  have stk : ∀ i < 8, Machine.stack bound e (spc P + ofN k + ofN i) := by
    intro i hi
    apply writeFrameWord g C (k := k) (by omega)
    rw [Ssz.RISCV64.ssz_decode_value.sub_add_cancel', toNat_of (by omega)]
    exact hi
  refine ⟨by rw [hn, toNat_of (by omega), sl]; omega, ?_, ?_, ?_⟩
  · exact Ssz.RISCV64.Mem.canRead_from _ _ _ fun i hi => O.auth.read _ 1 (g.adm.stackPerm _ (stk i hi)).1
  · apply BitVec.eq_of_toNat_eq
    rw [hn, ← ContractBridge.u64At_read64 (fun p => out.mem.read8 p) out.mem (fun _ => rfl),
      h.2, toNat_of h.1]
  · apply Footprint.ok_read
    intro i hi hs
    exact absurd (stk i hi) hs

theorem returnedCtxEnd
    (setup : TopSetup m before a.type (a.scratch + 96) (slN P) (slN P + 32) (startOf m a) (countOf m a)
      a.value nx) (hsize : writtenExtent m a = size) :
    (ofN (a.scratch + 96) + 0x18).toNat % 8 = 0 ∧
      out.mem.canRead (ofN (a.scratch + 96) + 0x18) 8 = true ∧
      out.mem.read64 (ofN (a.scratch + 96) + 0x18) = ofN (startOf m a + countOf m a) ∧
      Q e m a (.read (ofN (a.scratch + 96) + 0x18) .double) := by
  have sc := scF C
  have hBig : 256 ≤ scratchSize m a.scratch := C.big
  have align := C.sA
  have hend : startOf m a + countOf m a < 2 ^ 64 := by have := setup.end56; omega
  have addr : ofN (a.scratch + 96) + 0x18 = ofN (a.scratch + 120) := by
    rw [show (0x18 : Addr) = ofN 24 from rfl, ← BitVec.ofNat_add]
  have hw : ∀ i < 8, writable m a (ofN (a.scratch + 120) + ofN i) := by
    intro i hi
    apply scr_w g C
    unfold Within
    rw [← BitVec.ofNat_add, toNat_of (by omega)]
    omega
  have same : AgreeOn (Within (a.scratch + 120) 8) before (fun p => out.mem.read8 p) := by
    intro p h
    have hs : Within a.scratch (scratchSize m a.scratch) p := within_sub (by omega) (by omega) h
    exact O.shared p (fun hv => (valueSeparate g (hsize.symm ▸ hv)).2 hs)
      (fun ht => (g.adm.stackApart p ht).2.2 (scr_w g C hs))
  have val := u64At_same (sameBytes_of_agree same (by omega))
  rw [addr]
  refine ⟨by rw [toNat_of (by omega)]; omega, ?_, ?_, ?_⟩
  · exact Ssz.RISCV64.Mem.canRead_from _ _ _ fun i hi => O.auth.read _ 1 (g.adm.writePerm _ (hw i hi)).1
  · apply BitVec.eq_of_toNat_eq
    have hctx : u64At before (a.scratch + 120) = startOf m a + countOf m a := setup.ctxEnd
    rw [← ContractBridge.u64At_read64 (fun p => out.mem.read8 p) out.mem (fun _ => rfl),
      val, hctx, toNat_of hend]
  · exact Footprint.ok_read _ _ fun i hi _ _ => Or.inr (hw i hi)

theorem returnedNodeWord
    (setup : TopSetup m before a.type (a.scratch + 96) (slN P) (slN P + 32) (startOf m a) (countOf m a)
      a.value nx) (hsize : writtenExtent m a = size) {k : Nat} (hk : k ≤ 64) (hal : k % 8 = 0) :
    (ofN (ndP a P) + ofN k).toNat % 8 = 0 ∧ out.mem.canRead (ofN (ndP a P) + ofN k) 8 = true ∧
      out.mem.read64 (ofN (ndP a P) + ofN k) = ofN (u64At m (nd m a + k)) ∧
      Q e m a (.read (ofN (ndP a P) + ofN k) .double) := by
  have eq : nd m a = ndP a P := by unfold nd ndP; rw [(pubv g).2.1, (pubv g).2.2.1]
  have Had : ofN (ndP a P) + ofN k = ofN (nd m a + k) := by rw [eq, BitVec.ofNat_add]
  have hr := rd_node g.ent hk hal
  have hfit := hr.fit
  have hrd : ∀ i < 8, readable m a (ofN (nd m a + k) + ofN i) := by
    intro i hi
    rw [← BitVec.ofNat_add]
    exact hr.rd i hi
  have desc : ∀ p, Within (nd m a + k) 8 p → descriptorBytes m a.type p := by
    intro p hp
    obtain ⟨_, tF, no, _, root, count, _⟩ := desc_facts g.ent
    have nsize : 72 * rootI m a + 72 ≤ 72 * u64At m (a.type + 16) := by omega
    unfold descriptorBytes
    unfold Within at hp ⊢
    unfold nd at hp
    simp only [descriptorAt]
    omega
  have same : AgreeOn (Within (nd m a + k) 8) m (fun p => out.mem.read8 p) := by
    intro p hp
    have hd := desc p hp
    have hs := notStack g.adm (Or.inl hd)
    have hv : ¬Within a.value size p := by
      intro h
      rw [← hsize] at h
      have hap := g.ent.2.2.2.2.2.2.2.1
      have hE : writtenExtent m a ≤ valueExtent m a := by
        unfold writtenExtent valueExtent
        split
        · cases reference m a <;> simp
        · exact le_rfl
      unfold descriptorBytes Within at hd
      unfold Within at h
      unfold Apart D at hap
      omega
    exact (O.shared p hv hs).trans (setup.desc p hd)
  have val := u64At_same (sameBytes_of_agree same hfit)
  rw [Had]
  refine ⟨by rw [toNat_of (by omega)]; exact hr.al, ?_, ?_, ?_⟩
  · exact Ssz.RISCV64.Mem.canRead_from _ _ _ fun i hi => O.auth.read _ 1 (g.adm.readPerm _ (hrd i hi))
  · apply BitVec.eq_of_toNat_eq
    rw [← ContractBridge.u64At_read64 (fun p => out.mem.read8 p) out.mem (fun _ => rfl),
      val, toNat_of (ssz_child_level.u64_lt m _)]
  · exact Footprint.ok_read _ _ fun i hi _ _ => Or.inl (hrd i hi)


end

end Ssz.RISCV64.ssz_deserialize
