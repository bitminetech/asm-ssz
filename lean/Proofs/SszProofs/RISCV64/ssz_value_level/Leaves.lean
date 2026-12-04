import SszProofs.RISCV64.ssz_value_level.Back

/-! Every path of `ssz_value_level` gives a `Res`: a run whose accesses depend only
on `P`, and the `level` it leaves is `asmLevel`. -/

namespace Ssz.RISCV64.ssz_value_level

open Crypto.RISCV64
open Ssz.Contract.ValueLevel
open Ssz.Layout
open Ssz.Reference (levelDepth vlPrologue)
open Ssz.RISCV64.VL
open Ssz.RISCV64.Machine (Env)

local notation "ofN" => BitVec.ofNat 64

section
variable {base : Addr} {a : Args} {P : Pub}

theorem lvF' {e : Env} {m : Bytes} (g : Good base e m a P) : a.level + 96 ≤ 2 ^ 64 := by
  have := g.safe.lvF; unfold levelSize at this; omega

theorem node_lt {e : Env} {m : Bytes} (g : Good base e m a P) : a.node < 2 ^ 64 := by
  have := g.safe.node0.fit; omega

theorem resF (Wp0 : Bytes → List (Addr × Addr)) (Lp : Bytes → Level)
    (hpre : ∀ e m, Good base e m a P → PreW a.level (Wp0 m) (Lp m)) (hin : ∀ m, InLevel a.level (Wp0 m))
    (st : Bytes → Addr) {c0 : Nat}
    (h : RunB base a P 0x90 (fun _ => []) (fun _ => regsOf (fixL a)) 0x1a6 Wp0
      (fun m => regsOf ((5, st m) :: fixL a)) c0) (hc : c0 + 23 ≤ 320) (hk : P.kind = 9)
    (hA : ∀ e m, Good base e m a P → asmLevel m a P = flx m a P (Lp m) (st m).toNat) :
    Res base a P := by
  by_cases hs : P.chunks = spineChunks
  · refine ⟨fun m => Ws a m P (Wp0 m) (st m), fun m => by unfold Ws; exact inLevel_app (hin m) (by inlv),
      (close (h.trans (spineBlk hs hk Wp0 hin st))).mono (by omega), fun e m g => ?_⟩
    rw [hA e m g]; simp only [flx, hs, if_true]
    exact back_s (lvF' g) (hpre e m g) m P (node_lt g) (st m)
  · refine ⟨fun m => Wp0 m ++ [(lv a 0x0, 0x3), (lv a 0x8, ofN (u64At m (a.node + 8))), (lv a 0x10, ofN a.node),
        (lv a 0x18, st m)], fun m => inLevel_app (hin m) (by inlv),
      (close ((h.trans (test40_no hs Wp0 hin st)).trans (fields Wp0 hin st))).mono (by omega), fun e m g => ?_⟩
    rw [hA e m g]; simp only [flx, hs, if_false]
    exact back_f (lvF' g) (hpre e m g) (u64_lt _ _) (node_lt g) (st m)

theorem resP (Wp0 : Bytes → List (Addr × Addr)) (Lp : Bytes → Level)
    (hpre : ∀ e m, Good base e m a P → PreW a.level (Wp0 m) (Lp m)) (hin : ∀ m, InLevel a.level (Wp0 m))
    (ad ln : Bytes → Addr) {c0 : Nat}
    (h : RunB base a P 0x90 (fun _ => []) (fun _ => regsOf (fixL a)) 0x1fc Wp0
      (fun m => regsOf ((29, ln m) :: (5, ad m) :: fixL a)) c0) (hc : c0 + 9 ≤ 320)
    (hA : ∀ e m, Good base e m a P → asmLevel m a P = pk (Lp m) (ad m).toNat (ln m).toNat) :
    Res base a P :=
  ⟨fun m => Wp0 m ++ [(lv a 0x0, 0x0), (lv a 0x10, ad m), (lv a 0x18, ln m),
      (lv a 0x8, (ln m + 0x1f) >>> (5 : BitVec 6).toNat)], fun m => inLevel_app (hin m) (by inlv),
    (close (h.trans (packed Wp0 ad ln))).mono hc, fun e m g => by
      rw [hA e m g]; exact back_p (lvF' g) (hpre e m g) (ad m) (ln m)⟩

theorem mulv_toNat {e : Env} {m : Bytes} (g : Good base e m a P) (hu : usesElem P.form P.kind P.ssz) (cnt : Nat)
    (hc : cnt < 2 ^ 64) : (mulv P cnt m).toNat = cnt * P.eSsz % 2 ^ 64 := by
  unfold mulv
  rw [BitVec.toNat_ofNat, toNat_of hc, toNat_of (u64_lt _ _), (eSsz_eq g hu).1]

theorem res30 (Wp0 : Bytes → List (Addr × Addr)) (Lp : Bytes → Level)
    (hpre : ∀ e m, Good base e m a P → PreW a.level (Wp0 m) (Lp m)) (hin : ∀ m, InLevel a.level (Wp0 m))
    (cnt : Bytes → Nat) (hcnt : ∀ m, cnt m < 2 ^ 64) (st : Bytes → Addr) {c0 : Nat}
    (h : RunB base a P 0x90 (fun _ => []) (fun _ => regsOf (fixL a)) 0x162 Wp0 (view30 a P cnt st) c0)
    (hc : c0 + 16 ≤ 320) (hu : usesElem P.form P.kind P.ssz)
    (hA : ∀ e m, Good base e m a P → asmLevel m a P = el m P (Lp m) (eAddr P.nodes P.elem) (st m).toNat (cnt m)) :
    Res base a P := by
  have hea : ∀ e m, Good base e m a P → eAddr P.nodes P.elem < 2 ^ 64 := fun e m g => by
    have := (g.safe.elem hu).2.1.fit; omega
  by_cases h0 : P.eSsz = 0
  · refine ⟨fun m => W35 a P (Wp0 m) (cnt m) (st m), fun m => inLevel_app (hin m) (by inlv),
      (close (h.trans (elems35 Wp0 hin cnt st hu h0))).mono (by omega), fun e m g => ?_⟩
    rw [hA e m g]; simp only [el, h0, if_true]
    exact back_35 (lvF' g) (hpre e m g) (hcnt m) (hea e m g) (st m)
  by_cases hk : 2 < P.eKind
  · refine ⟨fun m => W32 a P (Wp0 m) (cnt m) (st m) m, fun m => inLevel_app (hin m) (by inlv),
      (close (h.trans (elems32 Wp0 hin cnt st hu h0 hk))).mono (by omega), fun e m g => ?_⟩
    rw [hA e m g]; simp only [el, h0, if_false, show ¬P.eKind ≤ 2 by omega]
    exact back_32 (lvF' g) (hpre e m g) (hcnt m) (hea e m g) (u64_lt _ _) (st m)
  · refine ⟨fun m => Wp a (Wp0 m) (st m) (mulv P (cnt m) m), fun m => inLevel_app (hin m) (by inlv),
      (close ((h.trans (elemsB Wp0 hin cnt st hu h0 (by omega))).trans (packed Wp0 st (fun m => mulv P (cnt m) m)))).mono
        (by omega), fun e m g => ?_⟩
    rw [hA e m g]; simp only [el, h0, if_false, show P.eKind ≤ 2 by omega, if_true]
    have := back_p (M := e.cpu.mem) (lvF' g) (hpre e m g) (st m) (mulv P (cnt m) m)
    rwa [mulv_toNat g hu _ (hcnt m)] at this

theorem toNat_addv (x : Nat) (y : Addr) (hx : x < 2 ^ 64) : (ofN x + y).toNat = (y.toNat + x) % 2 ^ 64 := by
  rw [BitVec.toNat_add, toNat_of hx, Nat.add_comm]

theorem shr3 (c : Nat) (hc : c < 2 ^ 64) : ((ofN c + 0x7) >>> (3 : BitVec 6).toNat).toNat = (c + 7) % 2 ^ 64 / 8 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, Nat.shiftRight_eq_div_pow, toNat_of hc]
  rfl

/-- Label 20 to label 90, from a prefix that reaches label 20. -/
theorem resPart (r : Nat) (t0v : Addr) (ht : t0v = ofN r) (t1 : Bytes → Addr)
    (hr : ∀ e m, Good base e m a P → ReadSafe m a r ∧ ReadSafe m a (r + 8)) {c0 : Nat}
    (h : RunB base a P 0x90 (fun _ => []) (fun _ => regsOf (fixL a)) 0x10a (fun _ => Wpro a P)
      (view20 a P t0v t1) c0) (hc : c0 ≤ 277)
    (hu : P.kind ≠ 9 → P.kind ≠ 4 → P.kind ≠ 6 → usesElem P.form P.kind P.ssz)
    (hA : ∀ e m, Good base e m a P → asmLevel m a P = pt m a P (vlPrologue (levelDepth P.chunks)) r (t1 m).toNat) :
    Res base a P := by
  have hp := h.trans (pre20 r t0v ht t1 hr)
  have pre : ∀ e m, Good base e m a P → PreW a.level (Wpro a P) (vlPrologue (levelDepth P.chunks)) :=
    fun e m g => preW_pro a P (pub_lt g).2.2.2.2.1
  have preL : ∀ e m, Good base e m a P →
      PreW a.level (Wlen a P r m) { vlPrologue (levelDepth P.chunks) with length := u64At m (r + 8), mixin := 1 } :=
    fun e m g => preW_len a P r m (pub_lt g).2.2.2.2.1
  have st_eq : ∀ m, (ofN (u64At m r) + t1 m).toNat = ((t1 m).toNat + u64At m r) % 2 ^ 64 :=
    fun m => toNat_addv _ _ (u64_lt _ _)
  by_cases k9 : P.kind = 9
  · refine resF (fun _ => Wpro a P) (fun _ => _) pre (fun _ => inlv_pro a P) _ (hp.trans (part9 r t1 k9))
      (by omega) k9 fun e m g => ?_
    rw [hA e m g, st_eq]; simp (config := { decide := true }) only [pt, k9, if_true]
  by_cases k4 : P.kind = 4
  · refine resP (Wlen a P r) _ preL (inlv_len a P r) _ _ (hp.trans (part4 r t1 k4)) (by omega)
      fun e m g => ?_
    rw [hA e m g, st_eq, toNat_of (u64_lt _ _)]; simp (config := { decide := true }) only [pt, k4, k9, if_true, if_false]
  by_cases k6 : P.kind = 6
  · refine resP (Wlen a P r) _ preL (inlv_len a P r) _ _ (hp.trans (part6 r t1 k6)) (by omega)
      fun e m g => ?_
    rw [hA e m g, st_eq, shr3 _ (u64_lt _ _)]; simp (config := { decide := true }) only [pt, k6, k4, k9, if_true, if_false]
  have hu' := hu k9 k4 k6
  by_cases k8 : P.kind = 8
  · refine res30 (Wlen a P r) _ preL (inlv_len a P r) (fun m => u64At m (r + 8)) (fun _ => u64_lt _ _) _
      ((hp.trans (part8 r t1 k8)).trans (node23 _ (inlv_len a P r) _ _)) (by omega) hu' fun e m g => ?_
    rw [hA e m g, st_eq]; simp (config := { decide := true }) only [pt, k8, k6, k4, k9, if_true, if_false]
  · refine res30 (fun _ => Wpro a P) _ pre (fun _ => inlv_pro a P) (fun m => u64At m (r + 8))
      (fun _ => u64_lt _ _) _
      ((hp.trans (partO r t1 k9 k4 k6 k8)).trans (node23 _ (fun _ => inlv_pro a P) _ _)) (by omega) hu'
      fun e m g => ?_
    rw [hA e m g, st_eq]; simp (config := { decide := true }) only [pt, k8, k6, k4, k9, if_false]

end

/-! ## Every path -/

theorem res (base : Addr) (a : Args) (P : Pub) : Res base a P := by
  have pre : ∀ e m, Good base e m a P → PreW a.level (Wpro a P) (vlPrologue (levelDepth P.chunks)) :=
    fun e m g => preW_pro a P (pub_lt g).2.2.2.2.1
  have hpp : ∀ e m, Good base e m a P → (ofN P.p).toNat = P.p := fun e m g => toNat_of (pub_lt g).1
  by_cases hf : P.form = 0
  · by_cases hs : P.ssz = 0
    · refine resPart P.p (ofN P.p) rfl (fun m => ofN (slotB m a.slot)) (fun e m g => g.safe.partP hf hs)
        ((pro base a P).trans (place0 base a P hf hs)) (by omega)
        (fun k9 k4 k6 => by unfold usesElem; simp [hf, hs, k9, k4, k6]) fun e m g => ?_
      beta_reduce
      rw [show (ofN (slotB m a.slot)).toNat = slotB m a.slot from toNat_of (u64_lt _ _)]
      simp (config := { decide := true }) only [asmLevel, hf, hs, ne_eq, not_true_eq_false, if_false, if_true]
    by_cases k9 : P.kind = 9
    · refine resF (fun _ => Wpro a P) _ pre (fun _ => inlv_pro a P) (fun _ => ofN P.p)
        ((pro base a P).trans (place9 base a P hf hs k9)) (by omega) k9 fun e m g => ?_
      rw [hpp e m g]; simp (config := { decide := true }) only [asmLevel, hf, hs, k9, ne_eq, not_true_eq_false, if_false, if_true]
    by_cases k7 : P.kind = 7
    · refine res30 (fun _ => Wpro a P) _ pre (fun _ => inlv_pro a P) (fun m => u64At m (a.node + 8))
        (fun _ => u64_lt _ _) (fun _ => ofN P.p) ((pro base a P).trans (placeV base a P hf hs k7)) (by omega)
        (by unfold usesElem; simp [hf, hs, k7]) fun e m g => ?_
      rw [hpp e m g]; simp (config := { decide := true }) only [asmLevel, hf, hs, k9, k7, ne_eq, not_true_eq_false, if_false, if_true]
    · refine resP (fun _ => Wpro a P) _ pre (fun _ => inlv_pro a P) (fun _ => ofN P.p) (fun _ => ofN P.ssz)
        ((pro base a P).trans (placeB base a P hf hs k9 k7)) (by omega) fun e m g => ?_
      rw [hpp e m g, toNat_of (pub_lt g).2.2.2.1]
      simp (config := { decide := true }) only [asmLevel, hf, hs, k9, k7, ne_eq, not_true_eq_false, if_false, if_true]
  · by_cases k9 : P.kind = 9
    · refine resF (fun _ => Wpro a P) _ pre (fun _ => inlv_pro a P) (fun _ => ofN P.p)
        ((pro base a P).trans (nest9 base a P hf k9)) (by omega) k9 fun e m g => ?_
      rw [hpp e m g]; simp (config := { decide := true }) only [asmLevel, hf, k9, ne_eq, not_false_eq_true, if_true]
    · refine resPart (P.p + 8) (ofN P.p + 0x8) (ofN_add _ _) (fun _ => ofN P.p)
        (fun e m g => ⟨(g.safe.partN hf k9).2.1, (g.safe.partN hf k9).2.2⟩)
        ((pro base a P).trans (nestP base a P hf k9)) (by omega)
        (fun _ k4 k6 => by unfold usesElem; simp [hf, k9, k4, k6]) fun e m g => ?_
      rw [hpp e m g]; simp (config := { decide := true }) only [asmLevel, hf, k9, ne_eq, not_false_eq_true, if_true, if_false]

end Ssz.RISCV64.ssz_value_level
