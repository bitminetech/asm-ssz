import SszProofs.RISCV64.ssz_encode_value.Leave

/-! The `BitList` delimiter (0x1128 to 0x1162): a new byte 1 when `count mod 8 = 0`, else bit
`count mod 8` set in the last data byte (`markDelimiter`). -/

namespace Ssz.RISCV64.ssz_encode_value

open Crypto.RISCV64
open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_child_level (regsOf regsOf_weaken)
open Ssz.RISCV64.ssz_encode_value.G (V Mp upd)
open Ssz.RISCV64.ssz_encode_value.Listed

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

local macro "lk" : tactic => `(tactic| ((try simp (config := {decide := true}) [upd, Function.update_apply]) <;> (try rfl)))

theorem setb_size (W : ByteArray) (j : Nat) (b : UInt8) : (W.set! j b).size = W.size := by
  rcases W with ⟨d⟩
  change (d.set! j b).size = d.size
  simp

theorem setb_get (W : ByteArray) (j : Nat) (b : UInt8) (i : Nat) (hi : i < (W.set! j b).size) :
    (W.set! j b)[i] = if i = j then b else W[i]'(by rw [setb_size] at hi; exact hi) := by
  have hi' : i < W.size := by rw [setb_size] at hi; exact hi
  rcases W with ⟨d⟩
  have hd : i < d.size := hi'
  change (d.set! j b)[i]'(by simpa using hd) = if i = j then b else d[i]'hd
  have := Array.getElem_setIfInBounds (xs := d) (i := j) (a := b) hd
  by_cases h : i = j
  · subst h; simpa using this
  · rw [if_neg (Ne.symm h)] at this; rw [if_neg h]; exact this

section
variable {C : Call} {e : Env} {m' : Bytes} (g : Good C e m') {W : ByteArray} {H : Nat → Prop} {mem : Memory}
include g

/-- A byte of the walk state already in memory changes. -/
theorem Inv.stSet (I : Inv C e m' W H mem) (hw : writes C.m C.a = true) {j : Nat} (hj : j < W.size) (b : UInt8) :
    Inv C e m' (W.set! j b) (fun i => H i ∧ i ≠ j) (mem.write8 (ofN (out C.m C.a + j)) b.toBitVec) := by
  have hs := setb_size W j b
  have ob := g.outByte hj I.le
  have nsO : ¬Machine.stack C.B e (ofN (out C.m C.a + j)) := g.notStack (Or.inr (g.outW hw ob))
  have ncO := g.outCur hw ob
  refine ⟨⟨fun k hk => ?_, by rw [hs]; exact I.le, ?_, ?_, fun p h1 h2 h3 => ?_⟩, ?_⟩
  · rw [← I.fr k hk]
    apply Ssz.RISCV64.Bytes.read64_eq
    intro i hi
    rw [Crypto.ARM64.Imported.read8_write8, if_neg (fun h => nsO (by rw [← h]; exact g.stackSlot hk hi))]
  · rw [hs, ← I.cur]
    unfold u64At
    apply Ssz.Proofs.Reference.Frame.readLE_same
    intro i hi
    show (mem.write8 _ _).read8 _ = _
    rw [Crypto.ARM64.Imported.read8_write8, if_neg]
    intro h
    apply ncO; show Within C.a.cursor 8 (ofN (out C.m C.a + j)); rw [← h]; unfold Within addr; have := g.curFit
    rw [toNat_of (by omega)]; omega
  · intro hw' i hi hh
    show (⟨(mem.write8 _ _).read8 _⟩ : UInt8) = _
    rw [Crypto.ARM64.Imported.read8_write8, setb_get]
    by_cases e1 : i = j
    · subst e1; rw [if_pos rfl, if_pos rfl]
    · rw [if_neg, if_neg e1, ← I.ob hw i (by rw [hs] at hi; exact hi) (fun h => hh ⟨h, e1⟩)]; rfl
      intro h
      have h1 := congrArg BitVec.toNat h
      have h2 := g.outLen; have h3 := I.le
      rw [hs] at hi
      unfold addr at h1; rw [toNat_of (by omega), toNat_of (by omega)] at h1; omega
  · rw [Crypto.ARM64.Imported.read8_write8, if_neg (fun h => h3 ⟨hw, by rw [h]; exact ob⟩)]
    exact I.rest p h1 h2 h3
  · rw [← I.loc]
    apply Ssz.RISCV64.Bytes.read64_eq
    intro i hi
    rw [Crypto.ARM64.Imported.read8_write8, if_neg (fun h => nsO (by rw [← h]; exact g.stackLoc hi))]

/-- In measure mode only the size of the walk state counts. -/
theorem Inv.resize (I : Inv C e m' W H mem) (hw : writes C.m C.a = false) {W' : ByteArray} (hs : W'.size = W.size)
    (H' : Nat → Prop) : Inv C e m' W' H' mem :=
  { fr := I.fr, le := (by rw [hs]; exact I.le), cur := (by rw [hs]; exact I.cur),
    ob := (fun hw' => by rw [hw] at hw'; cases hw'), rest := I.rest, loc := I.loc }

end

theorem delim_byte (b : UInt8) (n : Nat) (hn : n < 8) :
    ((b.toBitVec.setWidth 64 ||| (1#64 <<< n)).setWidth 8) = (b ||| ((1 : UInt8) <<< UInt8.ofNat n)).toBitVec := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hn' : (UInt8.ofNat n).toBitVec % 8 = BitVec.ofNat 8 n := by
    apply BitVec.eq_of_toNat_eq; simp; omega
  simp only [UInt8.toBitVec_or, UInt8.toBitVec_shiftLeft, hn', BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
    BitVec.getLsbD_shiftLeft]
  simp [hi, show i < 64 by omega, Nat.mod_eq_of_lt (show n < 256 by omega)]
theorem andi7 (x : Nat) (hx : x < 2 ^ 64) : (BitVec.ofNat 64 x &&& 0x7) = BitVec.ofNat 64 (x % 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_and, toNat_of hx, toNat_of (by omega)]
  show x &&& 7 = x % 8
  rw [show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

theorem push_get (W : ByteArray) (b : UInt8) (i : Nat) (hi : i < W.size) (h' : i < (W.push b).size) :
    (W.push b)[i] = W[i] := by
  simp only [ByteArray.getElem_eq_getElem_data, ByteArray.data_push]
  rw [Array.getElem_push_lt]

theorem push_last (W : ByteArray) (b : UInt8) (h' : W.size < (W.push b).size) : (W.push b)[W.size] = b := by
  simp only [ByteArray.getElem_eq_getElem_data, ByteArray.data_push]
  exact Array.getElem_push_eq

/-- The registers the delimiter needs: s8 = the bit count. -/
def viewD (C : Call) (cnt : Nat) : V := fun e _ => regsOf (coreL C e ++ [(24, ofN cnt)])

def delimSteps (w : Bool) (cnt : Nat) : Nat :=
  if cnt % 8 = 0 then (if w then 10 else 7) else (if w then 11 else 5)

section
variable {C : Call} (href : entry C.m C.a) {W : ByteArray} {cnt : Nat}
include href

theorem delimG (hc : cnt + 7 < 2 ^ 64) (hW : W.size = (cnt + 7) / 8)
    (hle : (markDelimiter W cnt).size ≤ encodedLength C.m C.a) :
    RunG C 0x1128 (viewD C cnt) (fun e m' => Inv C e m' W (fun _ => False)) 0x1340 (viewEnd C)
      (fun e m' => Inv C e m' (markDelimiter W cnt) (fun _ => False)) (delimSteps (writes C.m C.a) cnt) := by
  have sp := span_ge
  have hfit : out C.m C.a + encodedLength C.m C.a < 2 ^ 64 := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := id href; exact h
  have hwv := wr_val href
  have hmd := Ssz.Proofs.Reference.CallSite.EncodeChild.delim_size W cnt
  have L1 := ((G.ldp at_118 (by omega) (by decide) (by decide) (C := C) (R := viewD C cnt)
      (M := fun e m' => Inv C e m' W (fun _ => False)) (vb := ofN C.a.ctx) (x := C.a.ctx + 16)
      (fun _ _ _ => rfl) (by addrEq) (by have := ctx_facts href; omega) (by have := ctx_facts href; omega)
      (ctx_pub href (k := 16) (by omega)) Inv.any).trans
    (G.ld at_11c (by omega) (by decide) (by decide) (vb := ofN C.a.cursor)
      (val := fun _ _ => ofN (out C.m C.a + W.size))
      (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
      (fun _ _ _ => cur_al href) (fun e m' g => by rw [add0]; exact g.canRCur)
      (fun e m' g mem I => by rw [add0]; exact I.cur64 g) (fun e m' g => by rw [add0]; exact g.qCurR))).trans
    (G.andi at_120 (by omega) (by decide) (by decide) (vx := fun _ _ => ofN cnt) (val := fun _ _ => ofN (cnt % 8))
      (N' := 0x1134) (fun _ _ _ => by simp (config := {decide := true}) [upd, Function.update_apply]; rfl)
      (fun _ _ _ => andi7 cnt (by omega)))
  by_cases hz : cnt % 8 = 0
  · have hm : markDelimiter W cnt = W.push 1 := by unfold markDelimiter; rw [if_pos hz]
    have hps : (W.push 1).size = W.size + 1 := ByteArray.size_push
    rw [hm] at hle ⊢
    have L2 := ((L1.trans (G.brF at_124 (by omega) (by decide) (vx := fun _ _ => ofN (cnt % 8)) (vy := fun _ _ => 0)
        (fun _ _ _ => by lk) (fun _ _ _ => by lk) (fun _ _ _ => by simp [Branch.taken, hz]))).trans
      (G.addi at_128 (by omega) (by decide) (by decide) (v := fun _ _ => ofN (out C.m C.a + W.size))
        (val := fun _ _ => ofN (out C.m C.a + (W.push 1).size)) (fun _ _ _ => by lk)
        (fun _ _ _ => by rw [hps]; addrEq))).trans
      (G.sd at_12c (by omega) (by decide) (vb := ofN C.a.cursor) (N' := 0x1140)
        (vr := fun _ _ => ofN (out C.m C.a + (W.push 1).size))
        (M' := fun e m' => Inv C e m' (W.push 1) (fun i => i = W.size))
        (fun _ _ _ => by lk) (fun _ _ _ => by lk)
        (fun _ _ _ => cur_al href) (fun e m' g => by rw [add0]; exact g.canWCur)
        (fun e m' g mem I => by
          rw [add0]
          refine I.stCur g hle fun i hi hh => ?_
          have hi' : i < W.size := by rw [hps] at hi; omega
          exact ⟨hi', id, push_get W 1 i hi' hi⟩)
        (fun e m' g => by rw [add0]; exact g.qCurW))
    cases hw : writes C.m C.a
    · rw [hw] at hwv
      have S := L2.trans (G.brT at_130 (by omega) (by decide) (T := 0x1340)
        (vx := fun _ _ => ofN (ctxWrite C.m C.a.ctx)) (vy := fun _ _ => 0) (fun _ _ _ => by lk) (fun _ _ _ => by lk)
        (fun _ _ _ => by simp [hwv, Branch.taken]) (by decide))
      refine (RunG.mono S (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) ?_ ?_).le ?_
      · intro e m' _; unfold viewEnd viewD coreL; wk
      · intro e m' g mem I; exact I.measure hw _
      · unfold delimSteps; rw [if_pos hz]; simp
    · rw [hw] at hwv
      have S := (((L2.trans (G.brF at_130 (by omega) (by decide)
          (vx := fun _ _ => ofN (ctxWrite C.m C.a.ctx)) (vy := fun _ _ => 0) (fun _ _ _ => by lk) (fun _ _ _ => by lk)
          (fun _ _ _ => by simp [hwv, Branch.taken]))).trans
        (G.li at_134 (by omega) (by decide) (by decide))).trans
        (G.sb at_136 (by omega) (by decide) (vb := ofN (out C.m C.a + W.size)) (N' := 0x114a)
          (vr := fun _ _ => 0x1)
          (M' := fun e m' => Inv C e m' (W.push 1) (fun i => i = W.size ∧ i ≠ W.size))
          (fun _ _ _ => by lk) (fun _ _ _ => by lk)
          (fun e m' g => by rw [add0]; exact g.canWOut hw (by omega))
          (fun e m' g mem I => by
            rw [add0]
            have h1 : W.size < (W.push 1).size := by omega
            have := I.stOut g hw (i := W.size) h1
            rw [push_last W 1 h1] at this
            exact this)
          (fun e m' g => by rw [add0]; exact g.qOut hw (by omega)))).trans
        (G.jump at_13a (by omega) (by decide) (T := 0x1340) (by decide))
      refine (RunG.mono S (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) ?_ ?_).le ?_
      · intro e m' _; unfold viewEnd viewD coreL; wk
      · intro e m' g mem I; exact I.holes fun i h => h.2 h.1
      · unfold delimSteps; rw [if_pos hz]; simp
  · have hpos : 0 < W.size := by omega
    have hlt : W.size - 1 < W.size := by omega
    have hm : markDelimiter W cnt =
        W.set! (W.size - 1) (W[W.size - 1] ||| ((1 : UInt8) <<< UInt8.ofNat (cnt % 8))) := by
      unfold markDelimiter; rw [if_neg hz, getElem!_pos W (W.size - 1) hlt]
    have hss := setb_size W (W.size - 1) (W[W.size - 1] ||| ((1 : UInt8) <<< UInt8.ofNat (cnt % 8)))
    rw [hm] at hle ⊢
    have L2 := L1.trans (G.brT at_124 (by omega) (by decide) (T := 0x114c)
        (vx := fun _ _ => ofN (cnt % 8)) (vy := fun _ _ => 0)
        (fun _ _ _ => by lk) (fun _ _ _ => by lk)
        (fun _ _ _ => by simp only [Branch.taken, bne_iff_ne, ne_eq]; exact ofN_ne0 (by omega) (by omega))
        (by decide))
    cases hw : writes C.m C.a
    · rw [hw] at hwv
      have S := L2.trans (G.brT at_13c (by omega) (by decide) (T := 0x1340)
        (vx := fun _ _ => ofN (ctxWrite C.m C.a.ctx)) (vy := fun _ _ => 0) (fun _ _ _ => by lk) (fun _ _ _ => by lk)
        (fun _ _ _ => by simp [hwv, Branch.taken]) (by decide))
      refine (RunG.mono S (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) ?_ ?_).le ?_
      · intro e m' _; unfold viewEnd viewD coreL; wk
      · intro e m' g mem I; exact I.resize g hw hss _
      · unfold delimSteps; rw [if_neg hz]; simp
    · rw [hw] at hwv
      have ha : ofN (out C.m C.a + W.size) + 0xffffffffffffffff = ofN (out C.m C.a + (W.size - 1)) :=
        back' (k := 1) (by decide) (by omega)
      have S1 := ((L2.trans (G.brF at_13c (by omega) (by decide)
          (vx := fun _ _ => ofN (ctxWrite C.m C.a.ctx)) (vy := fun _ _ => 0) (fun _ _ _ => by lk) (fun _ _ _ => by lk)
          (fun _ _ _ => by simp [hwv, Branch.taken]))).trans
        (G.lbu at_140 (by omega) (by decide) (by decide) (vb := ofN (out C.m C.a + W.size))
          (val := fun _ _ => (W[W.size - 1]).toBitVec.zeroExtend 64)
          (fun _ _ _ => by lk)
          (fun e m' g => by rw [ha]; exact g.canROut hw (by omega))
          (fun e m' g mem I => by
            rw [ha]
            have := congrArg UInt8.toBitVec (I.ob hw (W.size - 1) hlt id)
            exact congrArg (BitVec.zeroExtend 64) this)
          (fun e m' g => by rw [ha]; exact g.qOutR hw (by omega)))).trans
        (G.li at_144 (by omega) (by decide) (by decide) (N' := 0x1156))
      have S2 := (((G.sll at_146 (by omega) (by decide) (by decide) (C := C)
          (R := upd (upd (upd (upd (upd (viewD C cnt) 7 fun _ _ => ofN (ctxWrite C.m C.a.ctx)) 5
            fun _ _ => ofN (out C.m C.a + W.size)) 6 fun _ _ => ofN (cnt % 8)) 28
            fun _ _ => (W[W.size - 1]).toBitVec.zeroExtend 64) 29 fun _ _ => 0x1)
          (M := fun e m' => Inv C e m' W (fun _ => False))
          (vx := fun _ _ => 0x1) (vy := fun _ _ => ofN (cnt % 8)) (val := fun _ _ => 1#64 <<< (cnt % 8))
          (fun _ _ _ => by lk) (fun _ _ _ => by lk)
          (fun _ _ _ => by
            have : ((ofN (cnt % 8)).setWidth 6).toNat = cnt % 8 := by simp; omega
            rw [this]; rfl)).trans
        (G.orR at_14a (by omega) (by decide) (by decide)
          (vx := fun _ _ => (W[W.size - 1]).toBitVec.zeroExtend 64) (vy := fun _ _ => 1#64 <<< (cnt % 8))
          (val := fun _ _ => (W[W.size - 1]).toBitVec.setWidth 64 ||| 1#64 <<< (cnt % 8))
          (fun _ _ _ => by lk) (fun _ _ _ => by lk) (fun _ _ _ => rfl))).trans
        (G.sb at_14e (by omega) (by decide) (vb := ofN (out C.m C.a + W.size)) (N' := 0x1162)
          (vr := fun _ _ => (W[W.size - 1]).toBitVec.setWidth 64 ||| 1#64 <<< (cnt % 8))
          (M' := fun e m' => Inv C e m'
            (W.set! (W.size - 1) (W[W.size - 1] ||| ((1 : UInt8) <<< UInt8.ofNat (cnt % 8))))
            (fun i => False ∧ i ≠ W.size - 1))
          (fun _ _ _ => by lk) (fun _ _ _ => by lk)
          (fun e m' g => by rw [ha]; exact g.canWOut hw (by omega))
          (fun e m' g mem I => by
            rw [ha, delim_byte _ _ (by omega)]
            exact I.stSet g hw hlt _)
          (fun e m' g => by rw [ha]; exact g.qOut hw (by omega)))).trans
        (G.jump at_152 (by omega) (by decide) (T := 0x1340) (by decide))
      have S := S1.trans S2
      refine (RunG.mono S (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) ?_ ?_).le ?_
      · intro e m' _; unfold viewEnd viewD coreL; wk
      · intro e m' g mem I; exact I.holes fun i h => h.1
      · unfold delimSteps; rw [if_neg hz]; simp

end

end Ssz.RISCV64.ssz_encode_value
