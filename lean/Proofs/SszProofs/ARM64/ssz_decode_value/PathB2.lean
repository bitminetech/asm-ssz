import SszProofs.ARM64.ssz_decode_value.PathB1
import SszProofs.ARM64.ssz_decode_value.LeafA4
import SszProofs.Reference.DecodeRequests

/-!
Group (b), the facts of a part for labels 31 to 36:

- `BaseLe`: in write mode a variable-size value in place has `slot.b ≤ cursor.next`
  (contract finding B1 in the handoff note: the entry does not state it, and `WRITE_PARTREF`
  stores `cursor.next − slot.b` as a u64 while the walk subtracts natural numbers).
- `part_facts`: what `PartAt` gives (no stores yet, `pos` as at entry, `b ≤ next` in write mode).
- `walk_ok_facts`: an accepted walk state before `decFinish`: its `next` is below 2^64, and in
  write mode its stores lie in the value region and below 2^64 (`walk_bounds_entry`,
  `DecodeRequests.stores_in_region`, `stores_fit`).
- `scope_lt`: the scope of a part is below 2^32.
- `cur_next_val`, `node_len`: the cursor word `next` and the node's `length`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.Layout (u64At ctxWrite u64Bytes partRefBytes)
open Ssz.Reference (DState DecChild decStep decFinish decPart nodeRec)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Contract finding B1, carried as a hypothesis: a variable-size value in place, in write
mode, has its offset base at or below `cursor.next`. -/
def BaseLe : Prop :=
  ∀ m a, entry m a → writes m a = true → (slotRef m a).form = Ssz.Layout.formPlace →
    (nd m a).sszSize = 0 → (slotRef m a).b ≤ next m a

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

theorem part_facts (he : entry m a) (bl : BaseLe) {r b : Nat} {stp : DState}
    (hp : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp) :
    stp.writes = [] ∧ stp.pos = pos m a ∧ (nd m a).sszSize = 0 ∧ (writes m a = true → b ≤ stp.next) := by
  have hf := he.2.2.2.2.2.2.2.2.1
  rcases hp with ⟨hpl, _, _, rfl, rfl⟩ | ⟨hpl, hs, _, rfl, rfl⟩
  · refine ⟨rfl, rfl, ?_, fun _ => Nat.le_add_right _ _⟩
    rcases hf with h | ⟨h, _⟩
    · exact absurd h hpl
    · rw [Ssz.Proofs.Reference.DecodeEntry3.node_getD_eq m a (node_of he).1] at h; exact h
  · exact ⟨rfl, rfl, hs, fun hw => bl m a he hw hpl hs⟩

theorem scope_lt (he : entry m a) (hs : (nd m a).sszSize = 0) : scope m a < 2 ^ 32 := by
  have hn := Ssz.Proofs.Reference.DecodeEntry3.node_getD_eq m a (node_of he).1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h, _⟩ := he
  rcases h with h | h
  · exact h
  · simp only [hn] at h
    have hs' : (nodeRec (D m a) (nodeIndex m a)).sszSize = 0 := hs
    omega

/-- An accepted walk state before `decFinish`. -/
theorem walk_ok_facts (he : entry m a) {st : DState}
    (h : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok st)) :
    st.next < 2 ^ 64 ∧ (writes m a = true → ∀ w ∈ st.writes, (0 < w.2.size → w.1 + w.2.size ≤ 2 ^ 64) ∧
      ∀ p : Address, Ssz.Layout.Within w.1 w.2.size p → valueRegion m a p) := by
  have hw : wv m a = decFinish (slotRef m a) (.ok st) := by rw [wv_eq, h]
  rw [Ssz.Proofs.Reference.DecodeWalk.finish_ok] at hw
  unfold wv at hw
  generalize hW : (if (slotRef m a).form = Ssz.Layout.formNested then
    st.store ((slotRef m a).p, u64Bytes (st.next - (slotRef m a).p)) else st) = stW at hw
  have hn : stW.next = st.next := by rw [← hW]; split <;> rfl
  have hm : ∀ w ∈ st.writes, w ∈ stW.writes := by
    intro w hw'; rw [← hW]; split
    · exact List.mem_append_left _ hw'
    · exact hw'
  refine ⟨by rw [← hn]; exact (Ssz.Proofs.Reference.DecodeEntry3.walk_bounds_entry m a he stW hw).2,
    fun hw1 w hw' => ⟨Ssz.Proofs.Reference.DecodeRequests.stores_fit m a he hw1 stW hw w (hm w hw'),
      Ssz.Proofs.Reference.DecodeRequests.stores_in_region m a he hw1 stW hw w (hm w hw')⟩⟩

/-- The region facts of one store `(x, B)` of an accepted walk, in the form the macros take. -/
theorem store_region (he : entry m a) {st : DState}
    (h : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok st)) {x : Nat} {B : ByteArray} (hx : (x, B) ∈ st.writes)
    (h0x : B.size = 0 → x ≤ 2 ^ 64) :
    writes m a = true → x + B.size ≤ 2 ^ 64 ∧ ∀ j, j < B.size → valueRegion m a (BitVec.ofNat 64 (x + j)) := by
  intro hw1
  obtain ⟨hf, hr⟩ := (walk_ok_facts he h).2 hw1 _ hx
  by_cases h0 : B.size = 0
  · exact ⟨by have := h0x h0; omega, fun j hj => absurd hj (by omega)⟩
  · have hfit := hf (show 0 < B.size by omega)
    simp only at hfit hr
    refine ⟨hfit, fun j hj => hr _ ?_⟩
    unfold Ssz.Layout.Within
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

theorem cur_next_val {u : State} {st : DState} (cur : CurAt m a u st) :
    u.mem.read64 (BitVec.ofNat 64 a.cursor + 8#64) = BitVec.ofNat 64 st.next := by
  have h := u64At_read64 _ u.mem (fun _ => rfl) (a.cursor + 8)
  rw [cur.next] at h
  rw [ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, h, Nat.mod_eq_of_lt (BitVec.isLt _)]

theorem node_len (he : entry m a) (A : Adm e m a) (o : Nat) :
    RdOk (T0 e) (WS e m a) (BitVec.ofNat 64 a.node + BitVec.ofNat 64 8) ∧
      (T0 e).mem.read64 (BitVec.ofNat 64 a.node + BitVec.ofNat 64 8) = BitVec.ofNat 64 (nd m a).length ∧
      Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
        [aev e.base o (T0 e).sp false (BitVec.ofNat 64 a.node + BitVec.ofNat 64 8)] ∧
      (nd m a).length < 2 ^ 64 := by
  obtain ⟨ok, val, g⟩ := node_word he A (c := 8) (by omega) o
  refine ⟨ok, by rw [val, nd, (node_of he).2.2]; rfl, g, by rw [nd, (node_of he).2.2]; exact u64_lt m _⟩

theorem cur_wr8 (he : entry m a) (A : Adm e m a) {u : State} (c : Ctx e.base e.sha (T0 e) F18 (WS e m a) u)
    (off : Nat) (ho : off + 8 ≤ 16) :
    u.mem.canWrite (BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 off) 8 = true :=
  canWrite_range _ _ 16 off 8 ho (fun k hk => cur_wr_u A he.2.2.2.2.2.1 c hk)

theorem cur_ws (he : entry m a) (off : Nat) (ho : off + 8 ≤ 16) :
    ∀ p, Within (BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 off) 8 p → WS e m a p := by
  have hc : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  intro p hp; refine Or.inl (Or.inl ?_)
  rw [ofNat_add, within_nat_iff (by omega)] at hp; unfold Ssz.Layout.Within at hp ⊢; omega

theorem cur_fr (he : entry m a) (A : Adm e m a) (off : Nat) (ho : off + 8 ≤ 16) :
    ∀ p, Within (S0 e.state + 128#64) 32 p → ¬Within (BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 off) 8 p := by
  have hc : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  intro p hp hw
  apply cur_not_fr A (p := p) _ (by rw [sp_T0]; exact hp)
  rw [ofNat_add, within_nat_iff (by omega)] at hw; unfold Ssz.Layout.Within at hw ⊢; omega

end

end Ssz.ARM64.ssz_decode_value
