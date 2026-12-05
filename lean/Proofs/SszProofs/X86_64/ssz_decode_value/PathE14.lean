import SszProofs.X86_64.ssz_decode_value.PathE13

/-! Group (e) on x86-64: the fixed size elements, from label 50's check (1390) to `Fin`.

- `el_55`, `el_209`, `el_205`, `hW_fixed`: the walk of the part by cases, and the `PartRef` store is a
  store of the walk.
- `Setup.loop52`: loop 52 by induction on the entries left.
- `Setup.e_fixed`: from the state at 1390 (element size not 0). -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall elemStart)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall childFuel)

section
variable {m : Bytes} {a : Args} {r b : Nat} {stp : DState}

theorem el_55 (hes : (el m a).sszSize ≠ 0) (h0 : scope m a = 0) :
    decElems (D m a) m (kid m a) (nd m a) r b (scope m a) (endAddr m a) stp =
      .ok (stp.store (partRefWrite r stp.next b 0)) := by
  unfold decElems; dsimp only
  rw [if_pos (show (nodeRec (D m a) (nd m a).element).sszSize ≠ 0 from hes), if_pos h0]

theorem el_209 (hes : (el m a).sszSize ≠ 0) (h0 : scope m a ≠ 0) (hdiv : scope m a % (el m a).sszSize ≠ 0) :
    decElems (D m a) m (kid m a) (nd m a) r b (scope m a) (endAddr m a) stp = .error Ssz.Status.SCOPE_UNDIVIDED := by
  unfold decElems; dsimp only
  rw [if_pos (show (nodeRec (D m a) (nd m a).element).sszSize ≠ 0 from hes), if_neg h0,
    if_pos (show scope m a % (nodeRec (D m a) (nd m a).element).sszSize ≠ 0 from hdiv)]

theorem el_205 (hes : (el m a).sszSize ≠ 0) (h0 : scope m a ≠ 0) (hdiv : scope m a % (el m a).sszSize = 0)
    (hlen : (nd m a).length < cnt m a) :
    decElems (D m a) m (kid m a) (nd m a) r b (scope m a) (endAddr m a) stp = .error Ssz.Status.LIMIT := by
  unfold decElems; dsimp only
  rw [if_pos (show (nodeRec (D m a) (nd m a).element).sszSize ≠ 0 from hes), if_neg h0,
    if_neg (show ¬(scope m a % (nodeRec (D m a) (nd m a).element).sszSize ≠ 0) from fun h => h hdiv),
    if_pos (show (nd m a).length < scope m a / (nodeRec (D m a) (nd m a).element).sszSize from hlen)]

theorem walk_err_of_el {c : Nat} (hpw : peWalk m a r b stp)
    (h : decElems (D m a) m (kid m a) (nd m a) r b (scope m a) (endAddr m a) stp = .error c) :
    walk m a = .error c := by
  rw [walk_step, hpw, h]; rfl

set_option maxHeartbeats 8000000 in
theorem hW_fixed (he : entry m a) (hw : writes m a = true) (hs : (nd m a).kind = kindVector ∨ (nd m a).kind = kindList)
    (hes : (el m a).sszSize ≠ 0) (h0 : scope m a ≠ 0) (hdiv : scope m a % (el m a).sszSize = 0)
    (hlen : cnt m a ≤ (nd m a).length) (hpw : peWalk m a r b stp) :
    ∀ fin, walk m a = .ok fin → partRefWrite r stp.next b (cnt m a) ∈ fin.writes := by
  intro fin hfin
  have hfin' := hfin
  rw [walk_step, hpw, pe_elems_fixed hes h0 hdiv hlen] at hfin'
  obtain ⟨stf, hstf, _, _⟩ := Ssz.Proofs.Reference.DecodeEntry2.finish_inv _ _ _ hfin'
  have hd : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok stf) := by
    rw [hpw, pe_elems_fixed hes h0 hdiv hlen]; exact congrArg _ hstf
  have hg : ∀ s x s', (fun (st : DState) (k : Nat) => kid m a (nd m a).element
      ⟨stp.next + k * (el m a).memSize, b, formPlace⟩ (el m a).sszSize st) s x = .ok s' →
      ∃ ws, s'.writes = s.writes ++ ws := fun s x s' h' => kid_prefix h'
  have hk0 : (List.range 0).foldlM (fun (st : DState) (k : Nat) => kid m a (nd m a).element
      ⟨stp.next + k * (el m a).memSize, b, formPlace⟩ (el m a).sszSize st) (stF m a r b stp) = .ok (stF m a r b stp) := rfl
  obtain ⟨ws, hws⟩ := fold_tail hg (cnt m a) 0 (stF m a r b stp) hk0 (by rw [Nat.zero_add]; exact hstf)
  apply walk_mem hd hfin
  rw [hws]
  apply List.mem_append_left
  show partRefWrite r stp.next b (cnt m a) ∈ stp.writes ++ [partRefWrite r stp.next b (cnt m a)]
  exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

end

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 8000000 in
theorem loop52 (K : Nat) (hK : ∀ m' a', rank m' a' < rank m a → stepBound m' a' ≤ K)
    (rs : RegionOffStack e m a) (ih : IH stepBound m a) (j1967 : J1967 stepBound e m a) {r b : Nat}
    {stp : DState} (hP : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp)
    (hs : (nd m a).kind = kindVector ∨ (nd m a).kind = kindList) (hel : (nd m a).element < (D m a).nodesCount)
    (hes : (el m a).sszSize ≠ 0) (h0 : scope m a ≠ 0) (hdiv : scope m a % (el m a).sszSize = 0)
    (hlen : cnt m a ≤ (nd m a).length) (hpw : peWalk m a r b stp) :
    ∀ d u n k st, k + d = cnt m a → L52 e m a u n r b stp k st →
      n + d * (K + 21) + 2 + 32 + 14 ≤ stepBound m a → Fin stepBound e m a
  | 0, u, n, k, st, hkd, L, hb => by
    have hk : k = cnt m a := by omega
    subst hk
    exact h.l52_exit j1967 L (by omega) hpw hes h0 hdiv hlen
  | d + 1, u, n, k, st, hkd, L, hb => by
    rw [Nat.add_mul, Nat.one_mul] at hb
    have hk : k < cnt m a := by omega
    obtain ⟨k1, k2, k3⟩ := pe_kinds hs
    have top : TopCall m a (nd m a).element (tE m a b stp k) (el m a).sszSize st :=
      DecCall.elemFixed r b stp hP k1 k2 k3 hes h0 hdiv hlen k hk st L.pre
    have ci := childIn52 h.entry hP hs hes h0 hdiv hlen hpw k hk st L.pre
    exact h.l52_iter (K := K) hK rs ih L hk hel top ci
      (part_b_lt hP) (by omega)
      (fun v n' st'' hn' L' => loop52 K hK rs ih j1967 hP hs hel hes h0 hdiv hlen hpw d v n' (k + 1) st'' (by omega) L'
        (by omega))

end Setup

end Ssz.X86_64.ssz_decode_value
