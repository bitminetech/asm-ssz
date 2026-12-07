import SszProofs.X86_64.ssz_decode_value.PathF15

/-! **Group (f)** on x86-64: the container passes of label 40 (offsets 842 to 1359).
`path_f : PathF stepBound`.

- `PF.budget`: the step budget of the three loops is below `stepBound`.
- `Setup.pf_bodies_loop`: the bodies of the variable fields, by the fields left.
- `Setup.pf_l49`: 1190 `mov 0x60(%rsp), %rax`, 1195 `mov %rax, 0x48(%rsp)`: the first body.
- `path_f`: `pf_head`, pass 1, label 44, label 46, the spans loop, label 49, the bodies loop. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_decode_value.PF
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt DecCall fields_err step_fields fields_eq)
open Crypto.ARM64.Imported (DataAccess)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem PF.budget {L K S R : Nat} (hL : L < 2 ^ 59) (hK : 2 ^ 72 ≤ K) (hS : 2 ^ 72 * K ≤ S) (hR : R ≤ L) :
    L * (K + 64) + R * (5 * L + 32) + R * (K + 5 * L + 64) + 1000 ≤ S := by
  have h1 : L * (K + 64) ≤ 2 ^ 59 * (K + 64) := Nat.mul_le_mul_right _ hL.le
  have h2 : R * (5 * L + 32) ≤ 2 ^ 59 * (5 * 2 ^ 59 + 32) := Nat.mul_le_mul (le_trans hR hL.le) (by omega)
  have h3 : R * (K + 5 * L + 64) ≤ 2 ^ 59 * (K + 5 * 2 ^ 59 + 64) := Nat.mul_le_mul (le_trans hR hL.le) (by omega)
  have e59 : (2 : Nat) ^ 59 = 576460752303423488 := by decide
  have e72 : (2 : Nat) ^ 72 = 4722366482869645213696 := by decide
  rw [e59] at h1 h2 h3 hL
  rw [e72] at hK hS
  omega

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 16000000 in
/-- The bodies loop, by the variable fields left. -/
theorem pf_bodies_loop (rs : RegionOffStack e m a) (ih : IH stepBound m a) (hk : (nd m a).kind = kindContainer)
    (j1967 : J1967 stepBound e m a) {v : Nat} {stf st1 : DState} {f0 : TypeField} {rest : List TypeField} (C : Nat)
    (hC : 2 ^ (72 * rank m a) + 5 * (nd m a).length + 64 ≤ C) :
    ∀ r (u : Cpu) (V : Nat → Val) (n i bq : Nat) (st' : DState), (f0 :: rest).length - bq = r + 1 →
      P491 e m a u V v stf st1 f0 rest i bq st' → Reach e m a u n → n + (r + 1) * C + 128 ≤ stepBound m a →
      Fin stepBound e m a
  | 0, u, V, n, i, bq, st', hr0, P, R, hb => by
    rw [Nat.zero_add, Nat.one_mul] at hb
    exact h.pf_body_iter rs ih hk P j1967 R (by omega)
      (fun u' V' n' j st'' P' R' hn' => absurd (posF_lt P'.hP) (by omega))
  | r + 1, u, V, n, i, bq, st', hr0, P, R, hb => by
    rw [Nat.succ_mul] at hb
    exact h.pf_body_iter rs ih hk P j1967 R (by omega)
      (fun u' V' n' j st'' P' R' hn' =>
        pf_bodies_loop rs ih hk j1967 C hC r u' V' n' j (bq + 1) st'' (by omega) P' R' (by omega))

/-- Label 49: the first body. -/
theorem pf_l49 (rs : RegionOffStack e m a) {u : Cpu} {V : Nat → Val} {v : Nat} {stf st1 : DState} {f0 : TypeField}
    {rest : List TypeField} {i0 : Nat} (P : P49 e m a u V v stf st1 f0 rest i0) {n : Nat} (hr : Reach e m a u n)
    (go : ∀ u' V' n', P491 e m a u' V' v stf st1 f0 rest i0 0 st1 → Reach e m a u' n' → n' ≤ n + 2 →
      Fin stepBound e m a) : Fin stepBound e m a := by
  obtain ⟨tr1, s1, p1, F1, rp1, x1, o1, fl1, mm1⟩ := h.pf_ldL P.fs (j := 1190) (len := 5) (d := 0x60) (by decide)
    (dst := .rax) (by decide) i1190_l P.rip
  rw [P.l60] at x1
  obtain ⟨tr2, s2, p2, F2, rp2, rg2, fl2, mm2⟩ := h.pf_stR rs F1 (j := 1195) (len := 5) (d := 0x48) (by decide)
    i1195_l rp1
  have rr : ∀ g, g ≠ .rax → s2.regs.get g = u.regs.get g := fun g hg => by rw [rg2, o1 g hg]
  refine go s2 _ _ ⟨F2, rp2, P.hF, P.pass, P.hfl, P.hfirst, P.hchk, ?_, ?_, P.hoff, ?_, ?_, ?_, ?_, ?_⟩
    (hr.append p1 |>.append p2) (by omega)
  · exact P.hP0
  · simp [decBodies, pure, Except.pure]
  · rw [rr .r14 (by decide)]; exact P.r14
  · rw [rr .rbp (by decide)]; exact P.rbp
  · simpa only [upd_same] using x1
  · simp [upd, P.l58]
  · simp [upd, P.l68]

end Setup

set_option maxHeartbeats 32000000 in
/-- **Group (f)**: the container passes. -/
theorem path_f : PathF stepBound := by
  intro e m a h ih j1967 u n v stf hr hn hc pc hF r14 rbp cur
  have rs := h.regionOffStack
  have he := h.entry
  have hk : (nd m a).kind = kindContainer := hF.1
  have hrk : 1 ≤ rank m a := by
    have := boundW_ge m a; rw [boundW_eq] at this; omega
  have hKb : 2 ^ 72 ≤ 2 ^ (72 * rank m a) := Nat.pow_le_pow_right (by decide) (by omega)
  have hSB := stepBound_ge m a
  have hL := PF.fl_lt he hk
  have hbud : ∀ R, R ≤ (nd m a).length → (nd m a).length * (2 ^ (72 * rank m a) + 64) +
      R * (5 * (nd m a).length + 32) + R * (2 ^ (72 * rank m a) + 5 * (nd m a).length + 64) + 1000 ≤ stepBound m a :=
    fun R hR => PF.budget hL hKb hSB hR
  obtain ⟨tr, s, V, p, F, rp, a48, a68, a58, a60, o⟩ := h.pf_head rs hk hc cur pc
  have hpos := PF.stf_pos hF
  have hpe : stf.pos ≤ endAddr m a := by
    rw [hpos]; obtain ⟨_, _, _, _, _, _, h7, _⟩ := he; exact h7
  have hr0 : Reach e m a s (n + 11) := hr.append p
  have P0 : P41 e m a s V v stf 0 stf := ⟨F, rp, hF, Nat.zero_le _, by simp [decFixedPass, pure, Except.pure], by simp, hpe,
    by rw [o .r14 (by decide) (by decide), r14], by rw [o .rbp (by decide) (by decide), rbp], a48, a58,
    by rw [a60]; rfl, a68⟩
  have b0 := hbud 0 (Nat.zero_le _)
  refine h.pf_pass1 rs ih hk (nd m a).length s V (n + 11) 0 stf (by omega) P0 hr0 (by omega) ?_
  intro u1 V1 n1 st1 P1 R1 hn1
  refine h.pf_l44 rs hk j1967 P1 R1 (by omega) ?_
  intro u2 V2 n2 i0 P2 R2 hn2
  refine h.pf_l46 rs hk P2 R2 (by omega) ?_
  intro u3 V3 n3 f0 rest P3 R3 hn3
  have hlen : rest.length + 1 ≤ (nd m a).length := by
    have := List.length_filter_le fieldVariable (fsl m a)
    rw [P3.hfl, PF.fsl_len] at this
    simpa using this
  have b1 := hbud (rest.length + 1) hlen
  refine h.pf_spans_loop rs hk (5 * (nd m a).length + 32) (le_refl _) rest.length u3 V3 n3 i0 0 (by simp) P3 R3
    (by omega) ?_
  intro u4 V4 n4 P4 R4 hn4
  refine h.pf_l49 rs P4 R4 ?_
  intro u5 V5 n5 P5 R5 hn5
  exact h.pf_bodies_loop rs ih hk j1967 (2 ^ (72 * rank m a) + 5 * (nd m a).length + 64) (le_refl _) rest.length
    u5 V5 n5 i0 0 st1 (by simp) P5 R5 (by omega)

end Ssz.X86_64.ssz_decode_value
