import SszProofs.ARM64.ssz_decode_value.LeafA1
import SszProofs.ARM64.ssz_decode_value.Leaf

/-!
`COPY_IN` inside the body of `ssz_decode_value`, from `Core`:

- `good_cin`: the guarantees of the macro's events (source bytes of the encoding, destination
  bytes writable).
- `ctxw`: the `ctx.write` word at any label (readable, its value, 0 or 1).
- `vr_facts`: a byte of the value region in write mode: in `WS`, writable after ENTER, not
  the stack, not the cursor, not the encoding.
- `copy_dec`: the macro from `Core` at `c` to `Core` at `c + 40`; in write mode the
  destination bytes are the encoding bytes, every other byte is kept.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.Layout (u64At)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem mem_addrs {w : Bool} {X p : BitVec 64} {n : Nat} (hp : p ∈ DataAccess.addresses ⟨w, X, n⟩) :
    ∃ i, i < n ∧ p = X + BitVec.ofNat 64 i := by
  simp only [DataAccess.addresses, List.mem_map, List.mem_range] at hp
  obtain ⟨i, hi, rfl⟩ := hp
  exact ⟨i, hi, rfl⟩

theorem own_bev {R W : Address → Prop} {B o n : Nat} {base S X : BitVec 64} {w : Bool}
    (hl : (e.state.sp - S).toNat ≤ B)
    (hp : ∀ i, i < n → (w = true → W (X + BitVec.ofNat 64 i)) ∧
      (w = false → R (X + BitVec.ofNat 64 i) ∨ W (X + BitVec.ofNat 64 i))) :
    OwnOk e R W B (bev base o S w X n) :=
  ⟨rfl, hl, fun acc h p hpa => by
    simp only [bev, List.mem_singleton] at h
    subst h
    obtain ⟨i, hi, rfl⟩ := mem_addrs hpa
    exact Or.inr (Or.inr (hp i hi))⟩

theorem cbyteTr_own {R W : Address → Prop} {B c : Nat} {base S src dst : BitVec 64}
    (hl : (e.state.sp - S).toNat ≤ B) :
    ∀ k i, (∀ j, i ≤ j → j < i + k → R (src + BitVec.ofNat 64 j) ∧ W (dst + BitVec.ofNat 64 j)) →
    ∀ ev ∈ cbyteTr base c S src dst k i, OwnOk e R W B ev
  | 0, _, _ => by
    intro ev hev
    simp only [cbyteTr, List.mem_singleton] at hev
    subst hev; exact ownOk_plainEvent hl
  | k + 1, i, h => by
    intro ev hev
    simp only [cbyteTr, List.cons_append, List.nil_append, List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | hev
    · exact ownOk_plainEvent hl
    · exact own_bev hl fun j hj => ⟨fun c => absurd c (by decide), fun _ => by
        have := (h i (Nat.le_refl _) (by omega)).1
        have e0 : j = 0 := by omega
        subst e0; left; simpa using this⟩
    · exact own_bev hl fun j hj => ⟨fun _ => by
        have := (h i (Nat.le_refl _) (by omega)).2
        have e0 : j = 0 := by omega
        subst e0; simpa using this, fun c => absurd c (by decide)⟩
    · exact ownOk_plainEvent hl
    · exact ownOk_plainEvent hl
    · exact cbyteTr_own hl k (i + 1) (fun j h1 h2 => h j (by omega) (by omega)) ev hev

/-- The events of `COPY_IN`. -/
theorem good_cin (A : Adm e m a) {c k : Nat} {src dst : BitVec 64} {w : Bool}
    (hX : ∀ q, Ssz.Layout.Within (a.ctx + 16) 8 q → RdV m a q) (hx : a.ctx + 16 + 8 ≤ 2 ^ 64)
    (hsd : w = true → ∀ j, j < k → RdV m a (src + BitVec.ofNat 64 j) ∧ writable m a (dst + BitVec.ofNat 64 j)) :
    Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
      (cinTr e.base c (T0 e).sp (BitVec.ofNat 64 a.ctx) src dst k w) := by
  have hl : (e.state.sp - (T0 e).sp).toNat ≤ levelStack m a := by rw [sp_T0]; exact low0 A
  have g0 : OwnOk e (readable m a) (writable m a) (levelStack m a)
      (aev e.base c (T0 e).sp false (BitVec.ofNat 64 a.ctx + 16#64)) := by
    rw [ofNat_add]
    exact ownOk_aev hl fun p hp => Or.inr (Or.inr ⟨fun c => absurd c (by decide), fun _ => by
      rw [within_nat_iff hx] at hp; exact Or.inl (rdv_readable (hX p hp))⟩)
  apply good_of_own
  intro ev hev
  unfold cinTr at hev
  cases w
  · simp only [Bool.false_eq_true, if_false, List.mem_cons, List.mem_nil_iff, or_false] at hev
    rcases hev with rfl | rfl
    · exact g0
    · exact ownOk_plainEvent hl
  · simp only [if_true, List.cons_append, List.nil_append, List.mem_cons] at hev
    rcases hev with rfl | rfl | rfl | rfl | rfl | hev
    · exact g0
    · exact ownOk_plainEvent hl
    · exact ownOk_plainEvent hl
    · exact ownOk_plainEvent hl
    · exact ownOk_plainEvent hl
    · exact cbyteTr_own hl k 0 (fun j _ h2 => by
        obtain ⟨r1, w1⟩ := hsd rfl j (by omega); exact ⟨rdv_readable r1, w1⟩) ev hev

end

end Ssz.ARM64.ssz_decode_value
