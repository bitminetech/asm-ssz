import SszProofs.RISCV64.ssz_value_level.Pro

/-! The labelled ends of `ssz_value_level`: label 40 (fields), label 50 (packed) and
label 30 (elements, with labels 32 and 35), each up to label 90. -/

namespace Ssz.RISCV64.ssz_value_level

open Crypto.RISCV64
open Ssz.Contract.ValueLevel
open Ssz.Layout
open Ssz.RISCV64.VL
open Ssz.RISCV64.ssz_value_level.Listed
open Ssz.RISCV64.Machine (Env)

local notation "ofN" => BitVec.ofNat 64

/-- The stores of field `k` of `level`. -/
abbrev lv (a : Args) (k : Addr) : Addr := ofN a.level + k

theorem inLevel_app {L : Nat} {W W' : List (Addr × Addr)} (h : InLevel L W) (h' : InLevel L W') :
    InLevel L (W ++ W') := by
  intro w hw
  rcases List.mem_append.mp hw with h1 | h1
  · exact h w h1
  · exact h' w h1

/-- `InLevel` of a list of stores at literal offsets. -/
macro "inlv" : tactic => `(tactic| (unfold Ssz.RISCV64.ssz_value_level.InLevel; simp only [List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]; and_intros <;> (refine ⟨_, ?_, ?_, rfl⟩ <;> decide)))

/-! ## Label 40: fields -/

theorem fields {base : Addr} {a : Args} {P : Pub} (W : Bytes → List (Addr × Addr))
    (hW : ∀ m, InLevel a.level (W m)) (st : Bytes → Addr) :
    RunB base a P 0x1e6 W (fun m => regsOf ((5, st m) :: fixL a)) 0x216
      (fun m => W m ++ [(lv a 0x0, 0x3), (lv a 0x8, ofN (u64At m (a.node + 8))), (lv a 0x10, ofN a.node),
        (lv a 0x18, st m)]) (fun _ => regsOf (fixL a)) 7 := by
  refine RunB.congrW (RunB.ofQ (fun e m g => by
    have S := g.safe
    obtain ⟨l1, c1, q1'⟩ := stOk g (k := 0) (by decide) (by decide) rfl
    obtain ⟨l2, c2, v2, q2'⟩ := ldOk g S.node8 (InLevel.snoc (hW m) (k := 0) (by decide) (by decide) 0x3 rfl) (ofN_add _ _)
    obtain ⟨l3, c3, q3'⟩ := stOk g (k := 8) (by decide) (by decide) rfl
    obtain ⟨l4, c4, q4'⟩ := stOk g (k := 16) (by decide) (by decide) rfl
    obtain ⟨l5, c5, q5'⟩ := stOk g (k := 24) (by decide) (by decide) rfl
    refine RQ.weaken ((((((q1 (liR at_156 (by img) (by decide) rfl (by decide))).trans
      (q2 (store at_158 (by img) (by decide) rfl rfl l1 c1) q1')).trans
      (q2 (load at_15c (by img) (by decide) rfl (by decide) rfl l2 c2 v2) q2')).trans
      (q2 (store at_160 (by img) (by decide) rfl rfl l3 c3) q3')).trans
      (q2 (store at_164 (by img) (by decide) rfl rfl l4 c4) q4')).trans
      ((q2 (store at_166 (by img) (by decide) rfl rfl l5 c5) q5').trans
      (q1 (jumpR (T := 0x216) at_16a (by img) (by decide) (by decide))))) ?_
    unfold fixL; wk) (le_refl _)) (by funext m; simp)

/-! ## Label 50: packed bytes -/

theorem packed {base : Addr} {a : Args} {P : Pub} (W : Bytes → List (Addr × Addr))
    (ad ln : Bytes → Addr) :
    RunB base a P 0x1fc W (fun m => regsOf ((29, ln m) :: (5, ad m) :: fixL a)) 0x216
      (fun m => W m ++ [(lv a 0x0, 0x0), (lv a 0x10, ad m), (lv a 0x18, ln m),
        (lv a 0x8, (ln m + 0x1f) >>> (5 : BitVec 6).toNat)]) (fun _ => regsOf (fixL a)) 7 := by
  refine RunB.congrW (RunB.ofQ (fun e m g => by
    obtain ⟨l1, c1, q1'⟩ := stOk g (k := 0) (by decide) (by decide) rfl
    obtain ⟨l2, c2, q2'⟩ := stOk g (k := 16) (by decide) (by decide) rfl
    obtain ⟨l3, c3, q3'⟩ := stOk g (k := 24) (by decide) (by decide) rfl
    obtain ⟨l4, c4, q4'⟩ := stOk g (k := 8) (by decide) (by decide) rfl
    refine RQ.weaken ((((((q1 (liR at_16c (by img) (by decide) rfl (by decide))).trans
      (q2 (store at_16e (by img) (by decide) rfl rfl l1 c1) q1')).trans
      (q2 (store at_172 (by img) (by decide) rfl rfl l2 c2) q2')).trans
      (q2 (store at_176 (by img) (by decide) rfl rfl l3 c3) q3')).trans
      (q1 (addiR at_17a (by img) (by decide) rfl (by decide) rfl))).trans
      ((q1 (srliR at_17e (by img) (by decide) rfl (by decide) rfl)).trans
      (q2 (store at_182 (by img) (by decide) rfl rfl l4 c4) q4'))) ?_
    unfold fixL; wk) (le_refl _)) (by funext m; simp)


/-! ## Label 30: elements -/

/-- The view at label 30: `a5` the element node, `a4` the count, `t0` the start. -/
def view30 (a : Args) (P : Pub) (cnt : Bytes → Nat) (st : Bytes → Addr) (m : Bytes) : Regs :=
  regsOf ((15, ofN (eAddr P.nodes P.elem)) :: (14, ofN (cnt m)) :: (5, st m) :: fixL a)

theorem eSsz_eq {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    (hu : usesElem P.form P.kind P.ssz) :
    u64At m (eAddr P.nodes P.elem + 24) = P.eSsz ∧ u64At m (eAddr P.nodes P.elem) = P.eKind := by
  have hp := g.pub
  subst hp
  unfold pubOf at hu ⊢
  dsimp only at hu ⊢
  rw [if_pos hu, if_pos hu]
  exact ⟨rfl, rfl⟩

theorem pubOf_lt (m : Bytes) (a : Args) :
    (pubOf m a).p < 2 ^ 64 ∧ (pubOf m a).form < 2 ^ 64 ∧ (pubOf m a).kind < 2 ^ 64 ∧ (pubOf m a).ssz < 2 ^ 64 ∧
      (pubOf m a).chunks < 2 ^ 64 ∧ (pubOf m a).elem < 2 ^ 64 ∧ (pubOf m a).nodes < 2 ^ 64 ∧
      (pubOf m a).eSsz < 2 ^ 64 ∧ (pubOf m a).eKind < 2 ^ 64 := by
  have h1 : (pubOf m a).p < 2 ^ 64 := by unfold pubOf; exact u64_lt _ _
  have h2 : (pubOf m a).form < 2 ^ 64 := by unfold pubOf; exact u64_lt _ _
  have h3 : (pubOf m a).kind < 2 ^ 64 := by unfold pubOf; exact u64_lt _ _
  have h4 : (pubOf m a).ssz < 2 ^ 64 := by unfold pubOf; exact u64_lt _ _
  have h5 : (pubOf m a).chunks < 2 ^ 64 := by unfold pubOf; exact u64_lt _ _
  have h6 : (pubOf m a).elem < 2 ^ 64 := by unfold pubOf; exact u64_lt _ _
  have h7 : (pubOf m a).nodes < 2 ^ 64 := by unfold pubOf; exact u64_lt _ _
  have h8 : (pubOf m a).eSsz < 2 ^ 64 := by
    unfold pubOf; dsimp only
    split
    · exact u64_lt _ _
    · exact Nat.two_pow_pos 64
  have h9 : (pubOf m a).eKind < 2 ^ 64 := by
    unfold pubOf; dsimp only
    split
    · exact u64_lt _ _
    · exact Nat.two_pow_pos 64
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem pub_lt {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) :
    P.p < 2 ^ 64 ∧ P.form < 2 ^ 64 ∧ P.kind < 2 ^ 64 ∧ P.ssz < 2 ^ 64 ∧ P.chunks < 2 ^ 64 ∧
      P.elem < 2 ^ 64 ∧ P.nodes < 2 ^ 64 ∧ P.eSsz < 2 ^ 64 ∧ P.eKind < 2 ^ 64 := by
  have := pubOf_lt m a
  rw [g.pub] at this
  exact this


/-- Label 35: variable-size elements. -/
theorem elems35 {base : Addr} {a : Args} {P : Pub} (W : Bytes → List (Addr × Addr))
    (hW : ∀ m, InLevel a.level (W m)) (cnt : Bytes → Nat) (st : Bytes → Addr)
    (hu : usesElem P.form P.kind P.ssz) (h0 : P.eSsz = 0) :
    RunB base a P 0x162 W (view30 a P cnt st) 0x216
      (fun m => W m ++ [(lv a 0x0, 0x2), (lv a 0x8, ofN (cnt m)), (lv a 0x10, ofN (eAddr P.nodes P.elem)),
        (lv a 0x18, st m), (lv a 0x48, st m)]) (fun _ => regsOf (fixL a)) 9 := by
  refine RunB.congrW (RunB.ofQ (fun e m g => by
    have S := g.safe
    obtain ⟨-, -, F1, -⟩ := S.elem hu
    obtain ⟨hE, -⟩ := eSsz_eq g hu
    obtain ⟨l0, c0', v0, q0'⟩ := ldOk g F1 (hW m) (ofN_add _ _)
    obtain ⟨l1, c1, q1'⟩ := stOk g (k := 0) (by decide) (by decide) rfl
    obtain ⟨l2, c2, q2'⟩ := stOk g (k := 8) (by decide) (by decide) rfl
    obtain ⟨l3, c3, q3'⟩ := stOk g (k := 16) (by decide) (by decide) rfl
    obtain ⟨l4, c4, q4'⟩ := stOk g (k := 24) (by decide) (by decide) rfl
    obtain ⟨l5, c5, q5'⟩ := stOk g (k := 72) (by decide) (by decide) rfl
    refine RQ.weaken (((((((q2 (load at_d2 (by img) (by decide) rfl (by decide) rfl l0 c0' v0) q0').trans
      (q1 (brT (T := 0x192) at_d6 (by img) (by decide) rfl rfl
        (by rw [tk_eq' (u64_lt _ _), hE, h0]; simp) (by decide)))).trans
      (q1 (liR at_102 (by img) (by decide) rfl (by decide)))).trans
      (q2 (store at_104 (by img) (by decide) rfl rfl l1 c1) q1')).trans
      (q2 (store at_108 (by img) (by decide) rfl rfl l2 c2) q2')).trans
      (q2 (store at_10a (by img) (by decide) rfl rfl l3 c3) q3')).trans
      ((q2 (store at_10c (by img) (by decide) rfl rfl l4 c4) q4').trans
      ((q2 (store at_110 (by img) (by decide) rfl rfl l5 c5) q5').trans
      (q1 (jumpR (T := 0x216) at_114 (by img) (by decide) (by decide)))))) ?_
    unfold fixL; wk) (le_refl _)) (by funext m; simp)

/-- Label 32: fixed-size composite elements. -/
theorem elems32 {base : Addr} {a : Args} {P : Pub} (W : Bytes → List (Addr × Addr))
    (hW : ∀ m, InLevel a.level (W m)) (cnt : Bytes → Nat) (st : Bytes → Addr)
    (hu : usesElem P.form P.kind P.ssz) (h0 : P.eSsz ≠ 0) (hk : 2 < P.eKind) :
    RunB base a P 0x162 W (view30 a P cnt st) 0x216
      (fun m => W m ++ [(lv a 0x0, 0x1), (lv a 0x8, ofN (cnt m)), (lv a 0x10, ofN (eAddr P.nodes P.elem)),
        (lv a 0x18, st m), (lv a 0x20, ofN (u64At m (eAddr P.nodes P.elem + 32)))])
      (fun _ => regsOf (fixL a)) 13 := by
  refine RunB.congrW (RunB.ofQ (fun e m g => by
    have S := g.safe
    obtain ⟨-, F0, F1, F2⟩ := S.elem hu
    obtain ⟨hE, hK⟩ := eSsz_eq g hu
    have L := pub_lt g
    obtain ⟨l0, c0', v0, q0'⟩ := ldOk g F1 (hW m) (ofN_add _ _)
    obtain ⟨la, ca, va, qa'⟩ := ldOk g F0 (hW m) (add0 _)
    obtain ⟨l1, c1, q1'⟩ := stOk g (k := 0) (by decide) (by decide) rfl
    have hW1 := ((((hW m).snoc (k := 0) (by decide) (by decide) 0x1 rfl).snoc (k := 8) (by decide) (by decide)
      (ofN (cnt m)) rfl).snoc (k := 16) (by decide) (by decide) (ofN (eAddr P.nodes P.elem)) rfl).snoc
      (k := 24) (by decide) (by decide) (st m) rfl
    obtain ⟨lb, cb, vb, qb'⟩ := ldOk g F2 hW1 (ofN_add _ _)
    obtain ⟨l2, c2, q2'⟩ := stOk g (k := 8) (by decide) (by decide) rfl
    obtain ⟨l3, c3, q3'⟩ := stOk g (k := 16) (by decide) (by decide) rfl
    obtain ⟨l4, c4, q4'⟩ := stOk g (k := 24) (by decide) (by decide) rfl
    obtain ⟨l5, c5, q5'⟩ := stOk g (k := 32) (by decide) (by decide) rfl
    refine RQ.weaken ((((((((q2 (load at_d2 (by img) (by decide) rfl (by decide) rfl l0 c0' v0) q0').trans
      (q1 (brF at_d6 (by img) (by decide) rfl rfl
        (by rw [tk_eq' (u64_lt _ _), hE]; simpa using h0)))).trans
      (q2 (load at_da (by img) (by decide) rfl (by decide) rfl la ca va) qa')).trans
      (q1 (liR at_de (by img) (by decide) rfl (by decide)))).trans
      (q1 (brT (T := 0x17a) at_e0 (by img) (by decide) rfl rfl
        (by rw [tk_ltu' (u64_lt _ _), hK]; simpa using hk) (by decide)))).trans
      (q1 (liR at_ea (by img) (by decide) rfl (by decide)))).trans
      (q2 (store at_ec (by img) (by decide) rfl rfl l1 c1) q1')).trans
      ((q2 (store at_f0 (by img) (by decide) rfl rfl l2 c2) q2').trans
      ((q2 (store at_f2 (by img) (by decide) rfl rfl l3 c3) q3').trans
      ((q2 (store at_f4 (by img) (by decide) rfl rfl l4 c4) q4').trans
      ((q2 (load at_f8 (by img) (by decide) rfl (by decide) rfl lb cb vb) qb').trans
      ((q2 (store at_fc (by img) (by decide) rfl rfl l5 c5) q5').trans
      (q1 (jumpR (T := 0x216) at_100 (by img) (by decide) (by decide))))))))) ?_
    unfold fixL; wk) (le_refl _)) (by funext m; simp)

/-- Label 30 to label 50: basic elements, `count × ssz_size` packed bytes. -/
theorem elemsB {base : Addr} {a : Args} {P : Pub} (W : Bytes → List (Addr × Addr))
    (hW : ∀ m, InLevel a.level (W m)) (cnt : Bytes → Nat) (st : Bytes → Addr)
    (hu : usesElem P.form P.kind P.ssz) (h0 : P.eSsz ≠ 0) (hk : P.eKind ≤ 2) :
    RunB base a P 0x162 W (view30 a P cnt st) 0x1fc W
      (fun m => regsOf ((29, ofN ((ofN (cnt m)).toNat * (ofN (u64At m (eAddr P.nodes P.elem + 24))).toNat)) ::
        (5, st m) :: fixL a)) 7 := by
  exact RunB.ofQ (fun e m g => by
    have S := g.safe
    obtain ⟨-, F0, F1, -⟩ := S.elem hu
    obtain ⟨hE, hK⟩ := eSsz_eq g hu
    obtain ⟨l0, c0', v0, q0'⟩ := ldOk g F1 (hW m) (ofN_add _ _)
    obtain ⟨la, ca, va, qa'⟩ := ldOk g F0 (hW m) (add0 _)
    refine RQ.weaken ((((((q2 (load at_d2 (by img) (by decide) rfl (by decide) rfl l0 c0' v0) q0').trans
      (q1 (brF at_d6 (by img) (by decide) rfl rfl
        (by rw [tk_eq' (u64_lt _ _), hE]; simpa using h0)))).trans
      (q2 (load at_da (by img) (by decide) rfl (by decide) rfl la ca va) qa')).trans
      (q1 (liR at_de (by img) (by decide) rfl (by decide)))).trans
      (q1 (brF at_e0 (by img) (by decide) rfl rfl
        (by rw [tk_ltu' (u64_lt _ _), hK]; simpa using hk)))).trans
      ((q1 (mulR at_e4 (by img) (by decide) rfl (by decide) rfl rfl)).trans
      (q1 (jumpR (T := 0x1fc) at_e8 (by img) (by decide) (by decide))))) ?_
    unfold fixL; wk) (le_refl _)

/-! ## Label 40: the test, then a progressive container or the fields -/

theorem dec_ofN' {x : Nat} (hx : x < 2 ^ 64) (h0 : x ≠ 0) : ofN x + 0xffffffffffffffff = ofN (x - 1) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_of hx, toNat_of (by omega)]
  show (x + 18446744073709551615) % 2 ^ 64 = _
  omega

theorem shl5' (x : Nat) : ofN x <<< (5 : BitVec 6).toNat = ofN (32 * x) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq, Nat.mod_mul_mod]
  show _ = (32 * x) % 2 ^ 64
  rw [Nat.mul_comm]; rfl

theorem tkNeT {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x ≠ y) :
    Branch.taken .ne (ofN x) (ofN y) = true := by rw [tk_ne hx hy]; simpa using h

theorem tkNeF {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : x = y) :
    Branch.taken .ne (ofN x) (ofN y) = false := by rw [tk_ne hx hy]; simpa using h

/-- The address of the last field's `flags`, as the code computes it. -/
theorem addr_lf {elem len flds : Nat} (h1 : 1 ≤ elem + len) (hfit : flds + 32 * (elem + len - 1) + 24 + 8 ≤ 2 ^ 64) :
    (ofN elem + ofN len + 0xffffffffffffffff) <<< (5 : BitVec 6).toNat + ofN flds + 0x18 =
      ofN (flds + 32 * (elem + len - 1) + 24) := by
  rw [ofN_add, dec_ofN' (by omega) (by omega), shl5', ofN_add]
  show ofN (32 * (elem + len - 1) + flds) + ofN 24 = _
  rw [ofN_add]; congr 1; omega

/-- The stores of a progressive container at label 40. -/
def Ws (a : Args) (m : Bytes) (P : Pub) (W : List (Addr × Addr)) (st : Addr) : List (Addr × Addr) :=
  W ++ [(lv a 0x0, 0x4), (lv a 0x8, (ofN (u64At m (lastFlag P)) >>> (8 : BitVec 6).toNat) + 0x1), (lv a 0x30, 0x2),
    (lv a 0x10, ofN a.node), (lv a 0x18, st)]

/-- The test of label 40 passes: not a progressive container, on to label 41. -/
theorem test40_no {base : Addr} {a : Args} {P : Pub} (hn : P.chunks ≠ spineChunks)
    (W : Bytes → List (Addr × Addr)) (hW : ∀ m, InLevel a.level (W m)) (st : Bytes → Addr) :
    RunB base a P 0x1a6 W (fun m => regsOf ((5, st m) :: fixL a)) 0x1e6 W
      (fun m => regsOf ((5, st m) :: fixL a)) 3 := by
  refine RunB.ofQ (fun e m g => by
    have S := g.safe
    have V := pubv g
    have L := pub_lt g
    obtain ⟨l0, c0, v0, q0'⟩ := ldOk g S.node56 (hW m) (ofN_add _ _)
    refine RQ.weaken (((q2 (load at_116 (by img) (by decide) rfl (by decide) rfl l0 c0
        (v0.trans (by rw [V.2.2.2.2.1]))) q0').trans
      (q1 (liR at_11a (by img) (by decide) rfl (by decide)))).trans
      (q1 (brT at_11c (by img) (by decide) rfl rfl
        (tkNeT (y := spineChunks) L.2.2.2.2.1 (by unfold spineChunks; omega) hn) (by decide)))) ?_
    unfold fixL; wk) (le_refl _)

/-- A progressive container: the positions mode, up to label 90. -/
theorem spineBlk {base : Addr} {a : Args} {P : Pub} (hs : P.chunks = spineChunks) (hk : P.kind = 9)
    (W : Bytes → List (Addr × Addr)) (hW : ∀ m, InLevel a.level (W m)) (st : Bytes → Addr) :
    RunB base a P 0x1a6 W (fun m => regsOf ((5, st m) :: fixL a)) 0x216 (fun m => Ws a m P (W m) (st m))
      (fun _ => regsOf (fixL a)) 21 := by
  refine RunB.congrW (RunB.ofQ (fun e m g => by
    have S := g.safe
    have V := pubv g
    have V2 := pubv2 g
    have L := pub_lt g
    obtain ⟨hge, hfit, hlf⟩ := S.spine hk hs
    have W1 := InLevel.snoc (hW m) (k := 0) (by decide) (by decide) 0x4 rfl
    obtain ⟨l0, c0, v0, q0'⟩ := ldOk g S.node56 (hW m) (ofN_add _ _)
    obtain ⟨l1, c1, q1'⟩ := stOk g (k := 0) (by decide) (by decide) rfl
    obtain ⟨l2, c2, v2, q2'⟩ := ldOk g S.node8 W1 (ofN_add _ _)
    obtain ⟨l3, c3, v3, q3'⟩ := ldOk g S.node16 W1 (ofN_add _ _)
    obtain ⟨l4, c4, v4, q4'⟩ := ldOk g S.ctx8 W1 (ofN_add _ _)
    obtain ⟨l5, c5, v5, q5'⟩ := ldOk g hlf W1 (addr_lf hge (by unfold lastFlag at hfit; omega))
    obtain ⟨l6, c6, q6'⟩ := stOk g (k := 8) (by decide) (by decide) rfl
    obtain ⟨l7, c7, q7'⟩ := stOk g (k := 48) (by decide) (by decide) rfl
    obtain ⟨l8, c8, q8'⟩ := stOk g (k := 16) (by decide) (by decide) rfl
    obtain ⟨l9, c9, q9'⟩ := stOk g (k := 24) (by decide) (by decide) rfl
    refine RQ.weaken (((((((((((((((((
      q2 (load at_116 (by img) (by decide) rfl (by decide) rfl l0 c0
        (v0.trans (by rw [V.2.2.2.2.1]))) q0').trans
      (q1 (liR at_11a (by img) (by decide) rfl (by decide)))).trans
      (q1 (brF at_11c (by img) (by decide) rfl rfl
        (tkNeF (y := spineChunks) L.2.2.2.2.1 (by unfold spineChunks; omega) hs)))).trans
      (q1 (liR at_120 (by img) (by decide) rfl (by decide)))).trans
      (q2 (store at_122 (by img) (by decide) rfl rfl l1 c1) q1')).trans
      (q2 (load at_126 (by img) (by decide) rfl (by decide) rfl l2 c2
        (v2.trans (by rw [V2.1]))) q2')).trans
      (q2 (load at_12a (by img) (by decide) rfl (by decide) rfl l3 c3
        (v3.trans (by rw [V.2.2.2.2.2.1]))) q3')).trans
      (q1 (addR at_12e (by img) (by decide) rfl (by decide) rfl rfl))).trans
      (q1 (addiR at_130 (by img) (by decide) rfl (by decide) rfl))).trans
      (q1 (slliR at_132 (by img) (by decide) rfl (by decide) rfl))).trans
      (q2 (load at_134 (by img) (by decide) rfl (by decide) rfl l4 c4
        (v4.trans (by rw [V2.2]))) q4')).trans
      (q1 (addR at_138 (by img) (by decide) rfl (by decide) rfl rfl))).trans
      (q2 (load at_13a (by img) (by decide) rfl (by decide) rfl l5 c5 v5) q5')).trans
      (q1 (srliR at_13e (by img) (by decide) rfl (by decide) rfl))).trans
      (q1 (addiR at_142 (by img) (by decide) rfl (by decide) rfl))).trans
      (q2 (store at_144 (by img) (by decide) rfl rfl l6 c6) q6')).trans
      ((((q1 (liR at_148 (by img) (by decide) rfl (by decide))).trans
      (q2 (store at_14a (by img) (by decide) rfl rfl l7 c7) q7')).trans
      (q2 (store at_14e (by img) (by decide) rfl rfl l8 c8) q8')).trans
      ((q2 (store at_150 (by img) (by decide) rfl rfl l9 c9) q9').trans
      (q1 (jumpR (T := 0x216) at_154 (by img) (by decide) (by decide)))))) ?_
    unfold fixL; wk) (by decide)) (by funext m; simp [Ws])

end Ssz.RISCV64.ssz_value_level
