import SszProofs.RISCV64.ssz_deserialize.WriteReference
import SszProofs.RISCV64.ssz_deserialize.OutRead
import SszProofs.RISCV64.ssz_deserialize.ZeroGate

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64
open Ssz.Contract.Deserialize
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (Event)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)
open Ssz.RISCV64.Bytes (Auth)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}

/-- The measured write extent is outside the stack and disjoint from scratch. -/
theorem valueSeparate (g : Good base e m a P) {p : Addr} (h : Within a.value (writtenExtent m a) p) :
    ¬Machine.stack bound e p ∧ ¬Within a.scratch (scratchSize m a.scratch) p := by
  have hw : writable m a p := Or.inl h
  have hv := g.ent.2.2.2.2.2.2.1
  have hsz : writtenExtent m a ≤ valueExtent m a := by
    unfold writtenExtent valueExtent
    split
    · cases reference m a <;> simp
    · exact le_rfl
  refine ⟨fun hs => (g.adm.stackApart p hs).2.2 hw, fun hs => ?_⟩
  unfold Apart at hv
  unfold Within at h hs
  omega

theorem measuredIsWritable {st : DState} {size : Nat}
    (g : Good base e m a P) (h : measureWalk m a = .ok (st, size))
    (room : (root m a).sszSize = 0 → size ≤ u64At m a.value) :
    (∀ p : Addr, a.value ≤ p.toNat → p.toNat < a.value + size → writable m a p) ∧
      a.value + size < 2 ^ 64 := by
  obtain ⟨hz, hz'⟩ := measuredSize_fits g.ent h room
  have ht := g.ent.2.2.2.2.2.1
  exact ⟨fun p hp ht => Or.inl (by unfold Within; rw [hz]; exact ⟨hp, ht⟩), by omega⟩

/-- The measure pass leaves the capacity word unchanged for a variable-size root. -/
theorem outCapacity (g : Good base e m a P) (hp : P.nScr ≤ P.scr) (h0 : P.nSsz = 0)
    {xn : List (Addr × Addr)} {J : Nat} {ca : Env} {out : CPU} {tr : List Event}
    (hx : XN P xn) (O : Out base e m a P xn J out tr ca) :
    (ofN a.value + 0x0).toNat % 8 = 0 ∧ out.mem.canRead (ofN a.value + 0x0) 8 = true ∧
    out.mem.read64 (ofN a.value + 0x0) = ofN (u64At m a.value) ∧ Q e m a (.read (ofN a.value + 0x0) .double) := by
  have C := callFacts g hp
  have hr : (root m a).sszSize = 0 := by rw [rootRec g.ent, nrZ g]; exact h0
  have hv : 8 ≤ u64At m a.value := g.ent.2.2.2.2.1 hr
  have hfit := g.ent.2.2.2.2.2.1
  have hsz : valueExtent m a = u64At m a.value := by unfold valueExtent; rw [if_pos hr]
  have ap := g.ent.2.2.2.2.2.2.1
  have zA := g.ent.2.2.2.1
  have hByte : ∀ i < 8, readable m a (ofN a.value + ofN i) := by
    intro i hi
    refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    rw [← BitVec.ofNat_add]
    unfold Within
    rw [toNat_of (by omega)]
    omega
  have hs : ∀ i < 8, ¬Machine.stack bound e (ofN a.value + ofN i) :=
    fun i hi => notStack g.adm (hByte i hi)
  rw [show (ofN a.value + 0x0) = ofN a.value from BitVec.add_zero _]
  refine ⟨by rw [toNat_of (by omega)]; exact zA, ?_, ?_, ?_⟩
  · exact Ssz.RISCV64.Mem.canRead_from _ _ _ fun i hi => O.auth.read _ 1 (g.adm.readPerm _ (hByte i hi))
  · have H : out.mem.read64 (ofN a.value) = e.cpu.mem.read64 (ofN a.value) := by
      apply Ssz.RISCV64.Bytes.read64_eq
      intro i hi
      rw [Out.agree g C hx O _ (hs i hi)]
      rw [mc_eq g C hx _ (hs i hi) ?_]
      · exact (g.adm.memory _).symm
      · intro bad
        rw [← BitVec.ofNat_add, toNat_of (by omega)] at bad
        unfold Apart at ap
        have hscratch : 256 ≤ scratchSize m a.scratch := C.big
        omega
    rw [H]
    exact Ssz.RISCV64.ssz_child_level.read64_u64 g.adm.memory a.value
  · exact Footprint.ok_read _ _ fun i hi _ _ => Or.inl (hByte i hi)

end

end Ssz.RISCV64.ssz_deserialize
