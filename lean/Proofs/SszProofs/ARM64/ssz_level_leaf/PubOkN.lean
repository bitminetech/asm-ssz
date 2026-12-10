import SszProofs.ARM64.ssz_value_level.OkR24
import SszProofs.ARM64.ssz_value_level.OkOf

/-!
`okRN`: the loads of `ssz_value_level` read the descriptor, the `Ctx`, the first 24
bytes of the `Slot` or the value's bytes (`PN`): `okR24` with the shared bytes narrowed
to the descriptor and the `Ctx`, for the two-run proof of `ssz_level_leaf`.
-/

namespace Ssz.ARM64.ssz_value_level

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.ValueLevel Ssz.Contract.L0
open Ssz.Layout (u64At Fits Descriptor DescriptorValid descriptorAt CtxFor TypeNode slotAt SlotRef nodeAt
  formPlace kindContainer kindVector kindList kindByteList kindBitList readPart)
open Ssz.Proofs.Reference

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The descriptor, the `Ctx`, the slot's first 24 bytes, the value's bytes. -/
def PN (m : Crypto.Baseline.Memory) (a : Args) (p : Crypto.Baseline.Address) : Prop :=
  (Ssz.Layout.descriptorBytes m a.desc p ∨ (Ssz.Layout.Within a.ctx 48 p ∧ ¬Ssz.Layout.Within (a.ctx + 24) 8 p)) ∨ Ssz.Layout.Within a.slot 24 p ∨
    slotSpan (D m a) m (nodeIndex m a) (slotRef m a) p

section

variable {e : Env} {m : Crypto.Baseline.Memory} {a : Args}

theorem rdN (A c : Nat) (hA : A + c + 8 ≤ 2 ^ 64) (hr : ∀ p, Ssz.Layout.Within (A + c) 8 p → PN m a p) :
    Rd8 (PN m a) (BitVec.ofNat 64 A + BitVec.ofNat 64 c) := by
  rw [off_ofNat]
  intro p hp
  rw [within_nat_iff hA] at hp
  exact hr p hp

theorem rdN_at (A : Nat) (hA : A + 8 ≤ 2 ^ 64) (hr : ∀ p, Ssz.Layout.Within A 8 p → PN m a p) :
    Rd8 (PN m a) (BitVec.ofNat 64 A) := by
  intro p hp
  rw [within_nat_iff hA] at hp
  exact hr p hp

theorem node_sharedN (he : entry m a) (j : Nat) (hj : j < (D m a).nodesCount) (c : Nat) (hc : c + 8 ≤ 72)
    (p : Crypto.Baseline.Address) (hp : Ssz.Layout.Within ((D m a).nodeAddr j + c) 8 p) : PN m a p := by
  have := node_rec he.1.1 j hj
  rw [show D m a = descriptorAt m a.desc from rfl] at hp
  left; left
  unfold Ssz.Layout.descriptorBytes Ssz.Layout.Within at *
  show a.desc ≤ p.toNat ∧ p.toNat < a.desc + (descriptorAt m a.desc).size
  exact ⟨by omega, by omega⟩

theorem r30_N (he : entry m a) (adm : Adm e m a) (hlt : (nd m a).element < (D m a).nodesCount) :
    R30 (PN m a) (EA e.state) (vEsz e.state) (vEkd e.state) := by
  rw [v_ea he adm]
  have r := fun c (hc : c + 8 ≤ 72) =>
    rdN _ c (node_fits he rfl _ hlt c hc) (node_sharedN he _ hlt c hc)
  exact ⟨r 24 (by decide), fun _ => r 0 (by decide), fun _ _ => r 32 (by decide)⟩

theorem okRN (he : entry m a) (adm : Adm e m a) : OkR (PN m a) e.state := by
  have hN : Reader.AllValid (D m a) := by
    obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := he.1.1; exact hN
  obtain ⟨n, hn, hpl, hpp⟩ := slot_cases (D m a) m hN _ _ he.2.2.2.2.1
  rw [nd_some he] at hn
  cases hn
  have hsf : a.slot + 32 ≤ 2 ^ 64 := he.2.2.2.1
  have sl := fun c (hc : c + 8 ≤ 24) => rdN (m := m) (a := a) a.slot c (by omega) (fun p hp => Or.inr (Or.inl (by
    unfold Ssz.Layout.Within at *; omega)))
  have e0 : a.node = (D m a).nodeAddr (nodeIndex m a) := (node_of he).2.1
  have no := fun c (hc : c + 8 ≤ 72) => rdN (m := m) (a := a) a.node c (node_fits' he c hc)
    (fun p hp => node_sharedN he _ (node_of he).1 c hc p (by rw [← e0]; exact hp))
  have hcf : a.ctx + 64 ≤ 2 ^ 64 := he.1.2.2.1
  have c0 := rdN (m := m) (a := a) a.ctx 0 (by omega) (fun p hp => Or.inl (Or.inr ⟨by
    unfold Ssz.Layout.Within at *; omega, by unfold Ssz.Layout.Within at *; omega⟩))
  have c8 := rdN (m := m) (a := a) a.ctx 8 (by omega) (fun p hp => Or.inl (Or.inr ⟨by
    unfold Ssz.Layout.Within at *; omega, by unfold Ssz.Layout.Within at *; omega⟩))
  rw [← reg2 adm] at sl
  rw [← reg1 adm] at no
  rw [← reg0 adm] at c0
  rw [← reg0 adm] at c8
  have fl := u64_lt (m := m) (a.slot + 16)
  have kl := u64_lt (m := m) a.node
  have pform : vForm e.state ≠ 0#64 ↔ (slotRef m a).form ≠ formPlace := by rw [v_form adm]; exact form_ne fl
  have pkind : ∀ c : Nat, c < 2 ^ 64 → (vKind e.state = BitVec.ofNat 64 c ↔ (nd m a).kind = c) := by
    intro c hc; rw [v_kind adm]; exact ofNat_eq_lit kl hc
  refine ⟨sl 0 (by decide), sl 8 (by decide), sl 16 (by decide), no 0 (by decide), no 8 (by decide),
    no 16 (by decide), no 24 (by decide), no 56 (by decide), c0, ?_, ?_, ?_, ?_⟩
  · intro hk9
    have hk := (pkind 9 (by decide)).mp hk9
    refine ⟨no 56 (by decide), no 8 (by decide), fun _ => ⟨no 16 (by decide), c8, ?_⟩⟩
    have h := fa_eq he adm hk
    simp only [vFA, aC, aN]
    rw [h]
    obtain ⟨-, hfit, -, -⟩ := fa_facts he hk
    exact rdN_at _ hfit (fun p hp => Or.inl (Or.inl (fl_read he hk p hp)))
  · intro hf hk
    have hf' := pform.mp hf
    have hk' : (nd m a).kind ≠ kindContainer := fun h => hk ((pkind 9 (by decide)).mpr h)
    obtain ⟨_, hfit, h24⟩ := hpl hf'
    have h24' := (h24 hk').1
    rw [v_p adm, off_ofNat]
    have rd := fun c (hc : c + 8 ≤ 16) => rdN (m := m) (a := a) ((slotRef m a).p + 8) c (by omega)
      (fun p hp => Or.inr (Or.inr (by unfold slotSpan; rw [if_neg hf']; unfold Ssz.Layout.Within at *; omega)))
    exact ⟨rd 0 (by decide), rd 8 (by decide)⟩
  · intro hf hz
    have hf' : (slotRef m a).form = formPlace := by
      by_contra h; exact (pform.mpr h) hf
    have hz' : (nd m a).sszSize = 0 := by
      rw [v_ssz adm] at hz; exact (ofNat_eq_zero (u64_lt _)).mp hz
    obtain ⟨hfit, -⟩ := hpp hf' hz'
    rw [v_p adm]
    have rd := fun c (hc : c + 8 ≤ 16) => rdN (m := m) (a := a) ((slotRef m a).p) c (by omega)
      (fun p hp => Or.inr (Or.inr (by
        unfold slotSpan; rw [nd_get he, if_pos hf', if_neg (by omega)]; left; unfold Ssz.Layout.Within at *; omega)))
    exact ⟨rd 0 (by decide), rd 8 (by decide)⟩
  · refine ⟨fun _ _ hk => r30_N he adm (elem_lt he (Or.inl ((pkind 7 (by decide)).mp hk))), fun hpart h9 h4 h6 => ?_⟩
    have k9 : (nd m a).kind ≠ kindContainer := fun h => h9 ((pkind 9 (by decide)).mpr h)
    have k4 : (nd m a).kind ≠ kindByteList := fun h => h4 ((pkind 4 (by decide)).mpr h)
    have k6 : (nd m a).kind ≠ kindBitList := fun h => h6 ((pkind 6 (by decide)).mpr h)
    have hrp : ∃ r A cap cnt y, readPart (D m a) m r (nodeIndex m a) A cap cnt = some y := by
      by_cases hf : (slotRef m a).form = formPlace
      · have hz : (nd m a).sszSize = 0 := by
          have := hpart (by rw [v_form adm, hf]; rfl)
          rw [v_ssz adm] at this; exact (ofNat_eq_zero (u64_lt _)).mp this
        obtain ⟨-, r, cap, y, h⟩ := hpp hf hz
        exact ⟨r, _, cap, _, y, h⟩
      · obtain ⟨-, r, cap, y, h⟩ := (hpl hf).2.2 k9
        exact ⟨r, _, cap, _, y, h⟩
    obtain ⟨r, A, cap, cnt, y, h⟩ := hrp
    obtain ⟨hk, -⟩ := part_kind _ _ _ _ _ _ _ _ _ (nd_some he) h
    apply r30_N he adm
    apply elem_lt he
    rcases hk with h | h | h | h | h
    · exact absurd h k4
    · exact absurd h k6
    · exact Or.inr h
    · exact Or.inl h
    · exact absurd h k9

end

end Ssz.ARM64.ssz_value_level
