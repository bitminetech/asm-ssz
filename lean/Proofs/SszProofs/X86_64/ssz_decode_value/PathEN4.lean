import SszProofs.X86_64.ssz_decode_value.PathEN3

/-! Group (e) on x86-64, label 67 and the nested loop at label 68: one entry, the loop.

- `Setup.n_iter`: one entry (head, setup, `call`, next) or the refusal.
- `nest_budget`: the step budget of the loop.
- `Setup.n_loop`: the loop by induction on the entries left. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall varTable nestedStep nestedStart nestedStop)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall childFuel)

set_option maxRecDepth 100000

/-- The step budget of the nested loop: fewer than `2^62` entries of at most `X + 30` steps each. -/
theorem nest_budget (m : Bytes) (a : Args) {c d n : Nat} (hc : c < 2 ^ 62) (hd : d ≤ c) (hn : n ≤ 256 + 16 * c + 11) :
    n + d * (2 ^ (72 * rank m a) + 30) + 3 + 32 + 14 ≤ stepBound m a := by
  have hSB := stepBound_ge m a
  have hK1 : 1 ≤ 2 ^ (72 * rank m a) := Nat.one_le_two_pow
  have h1 : d * (2 ^ (72 * rank m a) + 30) ≤ 2 ^ 62 * (2 ^ (72 * rank m a) + 30) :=
    Nat.mul_le_mul_right _ (by omega)
  rw [Nat.mul_add] at h1 ⊢
  generalize 2 ^ (72 * rank m a) = X at *
  have e62 : (2 : Nat) ^ 62 = 4611686018427387904 := by decide
  have e72 : (2 : Nat) ^ 72 = 4722366482869645213696 := by decide
  rw [e62] at h1 hc
  rw [e72] at hSB
  omega

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 8000000 in
theorem n_iter {SB : Bytes → Args → Nat} {K : Nat} (hK : ∀ m' a', rank m' a' < rank m a → SB m' a' ≤ K)
    (rs : RegionOffStack e m a) (ih : IH SB m a) {r b : Nat} {stp : DState} {count : Nat}
    (F : NestF m a r b stp count) {u : Cpu} {n k : Nat} {stk : DState}
    (I : NestI e m a u n r b stp count k stk) (hk : k < count) (hb : n + K + 30 + 14 ≤ SB m a)
    (go : ∀ v n' stk', n' ≤ n + K + 30 → NestI e m a v n' r b stp count (k + 1) stk' → Fin SB e m a) :
    Fin SB e m a := by
  have hpp : stp.pos = pos m a := pe_pos F.part
  obtain ⟨k1, k2, k3⟩ := pe_kinds F.hs
  have hel := pe_elem h.entry F.hs
  obtain ⟨s, k', hk', g, hrax, hr9, hrsi, hbp, hmem⟩ := h.n_head F I hk
  have top : TopCall m a (nd m a).element ⟨stk.next, stk.next, formNested⟩
      (nestedStop m (pos m a) (scope m a) count k - u32At m (pos m a + 4 * k)) stk := by
    have hd := DecCall.elemNested r b stp F.part k1 k2 k3 F.hes F.hne count (by rw [hpp]; exact F.htab)
      (by rw [hpp]; exact F.hchk) k hk stk (by rw [hpp]; exact I.walk)
    rw [hpp] at hd
    exact hd
  have ci := childInN h.entry F.part F.walk F.hes F.hne F.htab F.hchk hk I.walk
  have lm : ∀ c, lw e s c = lw e u c := by
    intro c; show s.mem.readSize .q _ = u.mem.readSize .q _; rw [hmem]
  obtain ⟨v, R1, CA, w48, w50, w58, w60, wbp⟩ := h.n_setup rs F hk hel top g hrax hr9 hbp
    (by rw [lm]; exact I.l48) (by rw [lm]; exact I.l50) (by rw [lm]; exact I.l58) (by rw [lm]; exact I.l60)
  obtain ⟨tr2, f, k2', P2, hk2, AC⟩ := h.self_call rs ih (K := K) hK (J := 1973) (by unfold CallSite; omega) CA ci
  have R2 := R1.append P2
  have fc := AC.core
  have res := AC.res
  cases hkid : kid m a (nd m a).element ⟨stk.next, stk.next, formNested⟩
      (nestedStop m (pos m a) (scope m a) count k - u32At m (pos m a + 4 * k)) stk with
  | error c =>
    rw [hkid] at res
    obtain ⟨hrax', hc64, hkeep⟩ := res
    have hc0 : c ≠ 0 :=
      (Ssz.Proofs.Reference.DecodeRequests2.child_err m a _ _ _ _ c h.entry top hkid).1
    exact h.call_err (SB := SB) R2 fc AC.rip hrax' hc0 hc64 hkeep (walk_err_of_kid top hkid) (by omega)
      i1978_l i1981_l (by rw [offset_eq]; rfl)
  | ok r' =>
    rw [hkid] at res
    obtain ⟨hrax', curf⟩ := res
    have pre' : (List.range (k + 1)).foldlM (nestedStep m (kid m a) (nd m a).element (pos m a) (scope m a) count)
        (nestedStart r b stp count) = .ok r' := by
      exact en_nest_ok_step _ _ _ _ _ I.walk hkid
    have gf : Gd e m a f (n + k' + 11 + k2') 1978 r' := ⟨R2, fc, curf, AC.rip⟩
    have lwf : ∀ c, c + 8 ≤ 176 → lw e f c = lw e v c := fun c hc => h.lw_after AC c hc
    obtain ⟨v2, I2⟩ := h.n_next rs gf hrax' hk
      (by rw [AC.regs .rbp (by simp [calleeSaved])]; exact wbp)
      (by rw [lwf 0x48 (by omega)]; exact w48) (by rw [lwf 0x50 (by omega)]; exact w50)
      (by rw [lwf 0x58 (by omega)]; exact w58) (by rw [lwf 0x60 (by omega)]; exact w60) pre'
    exact go v2 _ r' (by omega) I2

set_option maxHeartbeats 8000000 in
theorem n_loop (K : Nat) (hK : ∀ m' a', rank m' a' < rank m a → stepBound m' a' ≤ K)
    (rs : RegionOffStack e m a) (ih : IH stepBound m a) (j1967 : J1967 stepBound e m a) {r b : Nat}
    {stp : DState} {count : Nat} (F : NestF m a r b stp count) :
    ∀ d u n k stk, k + d = count → NestI e m a u n r b stp count k stk →
      n + d * (K + 30) + 3 + 32 + 14 ≤ stepBound m a → Fin stepBound e m a
  | 0, u, n, k, stk, hkd, I, hb => by
    have hk : k = count := by omega
    subst hk
    exact h.n_exit j1967 F I (by omega)
  | d + 1, u, n, k, stk, hkd, I, hb => by
    rw [Nat.add_mul, Nat.one_mul] at hb
    have hk : k < count := by omega
    exact h.n_iter (SB := stepBound) (K := K) hK rs ih F I hk (by omega)
      (fun v n' stk' hn' I' => n_loop K hK rs ih j1967 F d v n' (k + 1) stk' (by omega) I' (by omega))

end Setup

end Ssz.X86_64.ssz_decode_value
