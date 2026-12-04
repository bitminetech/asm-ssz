import SszProofs.RISCV64.ssz_value_level.Paths

/-! The `level` that each end block leaves, read back from its stores after a prefix
of stores (`PreW`: the prologue's, or the prologue's and a list's `length` and `mixin`). -/

namespace Ssz.RISCV64.ssz_value_level

open Crypto.RISCV64
open Ssz.Contract.ValueLevel
open Ssz.Layout
open Ssz.Reference (levelDepth vlPrologue)
open Ssz.RISCV64.VL
open Ssz.RISCV64.Mem (writes)

local notation "ofN" => BitVec.ofNat 64

theorem ofN_toNat (v : Addr) : ofN v.toNat = v := by
  apply BitVec.eq_of_toNat_eq; rw [toNat_of v.isLt]

/-- The prefix stores give `c`, `depth`, `mixin`, `length`, `walk_i`, `walk_v` of `Lp`. -/
structure PreW (L : Nat) (W : List (Addr × Addr)) (Lp : Level) : Prop where
  inl : InLevel L W
  c : lastW (ofN L + ofN 32) W = some (ofN Lp.c)
  d : lastW (ofN L + ofN 40) W = some (ofN Lp.depth)
  mx : lastW (ofN L + ofN 48) W = some (ofN Lp.mixin)
  ln : lastW (ofN L + ofN 56) W = some (ofN Lp.length)
  wi : lastW (ofN L + ofN 64) W = some (ofN Lp.walkI)
  wv : lastW (ofN L + ofN 72) W = some (ofN Lp.walkV)
  lt : Lp.c < 2 ^ 64 ∧ Lp.depth < 2 ^ 64 ∧ Lp.mixin < 2 ^ 64 ∧ Lp.length < 2 ^ 64 ∧ Lp.walkI < 2 ^ 64 ∧
    Lp.walkV < 2 ^ 64

macro "lw" : tactic => `(tactic| (simp only [lastW_append, lastW_cons, lastW_nil, lv, BitVec.add_right_inj, Option.or, List.cons_append, List.nil_append, vlPrologue, fl, pk]; simp (config := { decide := true })))

theorem depth_lt (c : Nat) (hc : c < 2 ^ 64) : levelDepth c < 2 ^ 64 := by
  have := bitLength_le (c - 1) (by omega)
  unfold levelDepth; omega

theorem preW_pro (a : Args) (P : Pub) (hc : P.chunks < 2 ^ 64) :
    PreW a.level (Wpro a P) (vlPrologue (levelDepth P.chunks)) :=
  ⟨inlv_pro a P, by unfold Wpro; lw, by unfold Wpro; lw, by unfold Wpro; lw, by unfold Wpro; lw,
    by unfold Wpro; lw, by unfold Wpro; lw,
    by simp only [vlPrologue]; exact ⟨by decide, depth_lt _ hc, by decide, by decide, by decide, by decide⟩⟩

theorem preW_len (a : Args) (P : Pub) (r : Nat) (m : Bytes) (hc : P.chunks < 2 ^ 64) :
    PreW a.level (Wlen a P r m) { vlPrologue (levelDepth P.chunks) with length := u64At m (r + 8), mixin := 1 } :=
  ⟨inlv_len a P r m, by unfold Wlen Wpro; lw, by unfold Wlen Wpro; lw, by unfold Wlen Wpro; lw,
    by unfold Wlen Wpro; lw, by unfold Wlen Wpro; lw, by unfold Wlen Wpro; lw,
    by simp only [vlPrologue]; exact ⟨by decide, depth_lt _ hc, by decide, u64_lt _ _, by decide, by decide⟩⟩

/-- Read a prefix field after end stores that do not touch it. -/
macro "lwp" h:term : tactic => `(tactic| (rw [lastW_append]; simp only [lastW_cons, lastW_nil, lv, BitVec.add_right_inj, Option.or, vlPrologue, fl, pk]; simp (config := { decide := true }) [$h:term]))

section
variable {M : Memory} {a : Args} {W : List (Addr × Addr)} {Lp : Level}

theorem back_f (hL : a.level + 96 ≤ 2 ^ 64) (h : PreW a.level W Lp) {cnt : Nat} (hc : cnt < 2 ^ 64)
    (hn : a.node < 2 ^ 64) (st : Addr) :
    HoldsLevel (fun p => (writes M (W ++ [(lv a 0x0, 0x3), (lv a 0x8, ofN cnt), (lv a 0x10, ofN a.node),
      (lv a 0x18, st)])).read8 p) a.level (fl Lp a.node cnt st.toNat) := by
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := h.lt
  refine holds_of hL (inLevel_app h.inl (by inlv)) _ (by lw) (by lw) (by lw) (by simp only [fl, ofN_toNat]; lw)
    (by lwp h.c) (by lwp h.d) (by lwp h.mx) (by lwp h.ln) (by lwp h.wi) (by lwp h.wv)
    ⟨by dsimp only [fl, pk]; omega, hc, hn, st.isLt, l1, l2, l3, l4, l5, l6⟩

theorem shr8 (f : Nat) (hf : f < 2 ^ 64) : (ofN f >>> (8 : BitVec 6).toNat) + 0x1 = ofN (f / 256 + 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ushiftRight, toNat_of hf, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rfl

/-- Read the stored field of a progressive container's stores. -/
macro "lws" : tactic => `(tactic| (simp only [Ws, lastW_append, lastW_cons, lastW_nil, lv, BitVec.add_right_inj, Option.or, List.cons_append, List.nil_append, vlPrologue, sp, fl, pk]; simp (config := { decide := true })))

macro "lwps" h:term : tactic => `(tactic| ((try simp only [Ws]); rw [lastW_append]; simp only [lastW_cons, lastW_nil, lv, BitVec.add_right_inj, Option.or, vlPrologue, sp, fl, pk]; simp (config := { decide := true }) [$h:term]))

theorem shr5 (ln : Addr) : (ln + 0x1f) >>> (5 : BitVec 6).toNat = ofN ((ln.toNat + 31) % 2 ^ 64 / 32) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_add, Nat.shiftRight_eq_div_pow]
  rw [toNat_of (by have := ln.isLt; omega)]
  rfl

theorem back_p (hL : a.level + 96 ≤ 2 ^ 64) (h : PreW a.level W Lp) (ad ln : Addr) :
    HoldsLevel (fun p => (writes M (W ++ [(lv a 0x0, 0x0), (lv a 0x10, ad), (lv a 0x18, ln),
      (lv a 0x8, (ln + 0x1f) >>> (5 : BitVec 6).toNat)])).read8 p) a.level (pk Lp ad.toNat ln.toNat) := by
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := h.lt
  refine holds_of hL (inLevel_app h.inl (by inlv)) _ (by lw) (by simp only [pk, shr5]; lw)
    (by simp only [pk, ofN_toNat]; lw) (by simp only [pk, ofN_toNat]; lw)
    (by lwp h.c) (by lwp h.d) (by lwp h.mx) (by lwp h.ln) (by lwp h.wi) (by lwp h.wv)
    ⟨by dsimp only [fl, pk]; omega, by simp only [pk]; omega, ad.isLt, ln.isLt, l1, l2, l3, l4, l5, l6⟩

theorem back_s (hL : a.level + 96 ≤ 2 ^ 64) (h : PreW a.level W Lp) (m : Bytes) (P : Pub)
    (hn : a.node < 2 ^ 64) (st : Addr) :
    HoldsLevel (fun p => (writes M (Ws a m P W st)).read8 p) a.level (sp m a P Lp st.toNat) := by
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := h.lt
  have hc : u64At m (lastFlag P) / 256 + 1 < 2 ^ 64 := by have := u64_lt m (lastFlag P); omega
  refine holds_of hL (inLevel_app h.inl (by inlv)) _ (by lws) (by simp only [sp]; rw [← shr8 _ (u64_lt _ _)]; lws)
    (by simp only [sp, ofN_toNat]; lws) (by simp only [sp, ofN_toNat]; lws)
    (by lwps h.c) (by lwps h.d) (by lws) (by lwps h.ln) (by lwps h.wi) (by lwps h.wv)
    ⟨by dsimp only [sp]; omega, hc, hn, st.isLt, l1, l2, by dsimp only [sp]; omega, l4, l5, l6⟩

theorem back_35 (hL : a.level + 96 ≤ 2 ^ 64) (h : PreW a.level W Lp) {cnt ea : Nat} (hc : cnt < 2 ^ 64)
    (he : ea < 2 ^ 64) (st : Addr) :
    HoldsLevel (fun p => (writes M (W ++ [(lv a 0x0, 0x2), (lv a 0x8, ofN cnt), (lv a 0x10, ofN ea),
      (lv a 0x18, st), (lv a 0x48, st)])).read8 p) a.level
      { Lp with mode := 2, count := cnt, a := ea, b := st.toNat, walkV := st.toNat } := by
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := h.lt
  refine holds_of hL (inLevel_app h.inl (by inlv)) _ (by lw) (by lw) (by lw) (by simp only [ofN_toNat]; lw)
    (by lwp h.c) (by lwp h.d) (by lwp h.mx) (by lwp h.ln) (by lwp h.wi) (by simp only [ofN_toNat]; lw)
    ⟨by dsimp only [fl, pk]; omega, hc, he, st.isLt, l1, l2, l3, l4, l5, st.isLt⟩

theorem back_32 (hL : a.level + 96 ≤ 2 ^ 64) (h : PreW a.level W Lp) {cnt ea ms : Nat} (hc : cnt < 2 ^ 64)
    (he : ea < 2 ^ 64) (hm : ms < 2 ^ 64) (st : Addr) :
    HoldsLevel (fun p => (writes M (W ++ [(lv a 0x0, 0x1), (lv a 0x8, ofN cnt), (lv a 0x10, ofN ea),
      (lv a 0x18, st), (lv a 0x20, ofN ms)])).read8 p) a.level
      { Lp with mode := 1, count := cnt, a := ea, b := st.toNat, c := ms } := by
  obtain ⟨l1, l2, l3, l4, l5, l6⟩ := h.lt
  refine holds_of hL (inLevel_app h.inl (by inlv)) _ (by lw) (by lw) (by lw) (by simp only [ofN_toNat]; lw)
    (by lw) (by lwp h.d) (by lwp h.mx) (by lwp h.ln) (by lwp h.wi) (by lwp h.wv)
    ⟨by dsimp only [fl, pk]; omega, hc, he, st.isLt, hm, l2, l3, l4, l5, l6⟩

end

end Ssz.RISCV64.ssz_value_level
