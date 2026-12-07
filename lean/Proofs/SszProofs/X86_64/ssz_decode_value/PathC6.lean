import SszProofs.X86_64.ssz_decode_value.PathC5

/-! **Group (c)** on x86-64: label 20, a fixed-size vector in place (offsets 244 to 380).
`path_cv : PathCV stepBound` (PathsP.lean): from `Setup`, `RegionOffStack`, the induction
hypothesis and the continuation `J1967`, the continuation `J244`.

- `Setup.c_exit`: 285 with no entry left: `je 1967` to label 288.
- `Setup.c_loop`: the loop, by induction on the entries left.
- `path_cv`: `Setup.c_head`, then the loop; the step bound covers `length < 2^62` entries
  of at most `2^(72·rank) + 21` steps each. -/
set_option maxHeartbeats 4000000
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (finish_ok)
open Ssz.X86_64.ssz_get_generalized_index (e_sub)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- 285 with no entry left: to label 288. -/
theorem c_exit (j1967 : J1967 stepBound e m a) (F : CFacts m a) (hsc : scope m a = (nd m a).sszSize) {u : Cpu}
    {n : Nat} {st : DState} (L : LoopC e m a u (nd m a).length st) (hr : Reach e m a u n)
    (hb : n + 2 + 32 ≤ stepBound m a) : Fin stepBound e m a := by
  have ds := h.dsp
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have hc := L.core
  have st1 := Ssz.X86_64.ssz_get_generalized_index.cmpMI_step u hc.fr.live .rsp 0x50#64 0x0#64 6
  have p1 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 291 i291 i291_l u L.rip
    hc.fr.live hc.fr.text rfl rfl (by
      rw [show accessOf i291 u = _ from Ssz.X86_64.ssz_decode_value.accessOf_cmpMI .rsp 0x50#64 0x0#64 6 u]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left; rw [hc.fr.rsp]; exact h.stack_local 0x50 (by omega) j hj)
    (by rw [hc.fr.rsp]; exact ds)
  generalize hs1 : X86.step i291 u = s1 at p1 st1
  have l1 : s1.ms = none := by rw [st1]; exact hc.fr.live
  have rp1 : s1.rip = pcOf dv e.link 297 := by rw [st1]; show u.rip + _ = _; rw [L.rip, pcOf_next]
  have hold : Cc.e.eval s1.flags = true := by
    rw [st1]
    show Cc.e.eval (Flags.sub .q (u.mem.readSize .q (u.regs.get .rsp + 0x50#64)) 0x0#64 u.flags) = _
    rw [e_sub, hc.fr.rsp, h.sp_add, L.l50, Nat.sub_self]
    rfl
  have pj := jcc_taken_piece (m := m) (a := a) 297 .e 0x69b#64 6 i297_l 1994 (by decide) (by rw [offset_eq]; rfl)
    s1 rp1 l1 (by rw [st1]; exact hc.fr.text) hold
    (by rw [st1]; show (_ + 8 - u.regs.get .rsp).toNat ≤ _; rw [hc.fr.rsp]; exact ds) h.adm.valid
  have R := (hr.append p1).append pj
  have hm : ({s1 with rip := pcOf dv e.link 1994} : Cpu).mem = u.mem := by show s1.mem = _; rw [st1]
  have hg : ∀ g, ({s1 with rip := pcOf dv e.link 1994} : Cpu).regs.get g = u.regs.get g := by
    intro g; show s1.regs.get g = _; rw [st1]
  have hstep : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok st) := by
    rw [c_step _ _ _ _ _ _ _ _ F.hpl F.hs F.hk9 F.hk7, if_neg (fun c => c hsc), L.pre]
  exact j1967 _ _ st R (by omega) (Core.same hc hm l1 (h.reach_df R) (hg _) (hg _) (hg _) (hg _)) rfl hstep
    (CurAt.same L.cur hm)

/-- The loop, by induction on the entries left. -/
theorem c_loop (rs : RegionOffStack e m a) (ih : IH stepBound m a) (j1967 : J1967 stepBound e m a)
    (F : CFacts m a) (hsc : scope m a = (nd m a).sszSize) (d : Nat) :
    ∀ u n k st, k + d = (nd m a).length → LoopC e m a u k st → Reach e m a u n →
      n + d * (2 ^ (72 * rank m a) + 21) + 2 + 32 ≤ stepBound m a → Fin stepBound e m a := by
  induction d with
  | zero =>
    intro u n k st hkd L hr hb
    have hk : k = (nd m a).length := by omega
    subst hk
    exact h.c_exit j1967 F hsc L hr (by omega)
  | succ d ihd =>
    intro u n k st hkd L hr hb
    rw [Nat.add_mul, Nat.one_mul] at hb
    exact h.c_iter rs ih F hsc L (by omega) hr (by omega) (fun v n' st'' R hn' L' =>
      ihd v n' (k + 1) st'' (by omega) L' R (by omega))

end Setup

/-- **Group (c)**, with `RegionOffStack` (PathsP.lean). -/
theorem path_cv : PathCV stepBound := by
  intro e m a h rs ih j1967 u n hr hn hc pc hpl hs hk7 r14 r15 rbp rdx cur
  have F := c_facts h.entry hpl hs hk7
  have hb : n + 9 + (nd m a).length * (2 ^ (72 * rank m a) + 21) + 2 + 32 ≤ stepBound m a := by
    have hSB := stepBound_ge m a
    have hK1 : 1 ≤ 2 ^ (72 * rank m a) := Nat.one_le_two_pow
    have h1 : (nd m a).length * (2 ^ (72 * rank m a) + 21) ≤ 2 ^ 64 * (2 ^ (72 * rank m a) + 21) :=
      Nat.mul_le_mul_right _ (Nat.le_of_lt F.lenlt)
    rw [Nat.mul_add] at h1 ⊢
    generalize 2 ^ (72 * rank m a) = X at *
    have e62 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
    have e72 : (2 : Nat) ^ 72 = 4722366482869645213696 := by decide
    rw [e62] at h1
    rw [e72] at hSB
    omega
  refine h.c_head hr (by have := stepBound_big m a; omega) hc pc F r14 r15 rbp rdx cur rs (fun hsc v R L => ?_)
  exact h.c_loop rs ih j1967 F hsc (nd m a).length v (n + 9) 0 (st0 m a) (by omega) L R hb

/-- **Group (c)** for `stepBound`; -/
theorem path_c : PathC stepBound :=
  fun e m a h ih j1967 => path_cv e m a h h.regionOffStack ih j1967

end Ssz.X86_64.ssz_decode_value
