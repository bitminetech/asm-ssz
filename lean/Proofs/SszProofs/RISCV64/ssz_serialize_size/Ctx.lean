import SszProofs.RISCV64.ssz_serialize_size.Head
import SszProofs.RISCV64.ssz_serialize_size.Ops2

/-! The size check passed (linked offsets 0x13ae to 0x1412): SETUP_CTX fills the `Ctx` at
`scratch + 96` and the `sha` header at `scratch + 8`, TOP_SLOT writes the slot at the
call's `sp`, a zero cursor at `sp + 32`, and the arguments of the call. -/

namespace Ssz.RISCV64.ssz_serialize_size

open Crypto.RISCV64
open Ssz.Contract.SerializeSize
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.VL2
open Ssz.RISCV64.ssz_serialize_size.Listed
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites)
open Ssz.RISCV64.ssz_child_level (regsOf regsOf_weaken Away toNat_of u64_lt)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-! ## Entry facts of this path -/

/-- The root node's `scratch` is at least 256 (`scratchWork` plus its work area). -/
theorem nscr_ge {m : Bytes} {a : Args} (ent : entry m a) : 256 ≤ nScr m a := by
  obtain ⟨⟨hv, -⟩, -⟩ := ent
  have hr := hv.2.2.2.2.2.2.2.1
  obtain ⟨n, info, hn, -, -, -, -, -, -, hs, -⟩ := hv.2.2.2.2.2.2.2.2.1 _ hr
  simp only [Descriptor.node?, if_pos hr, Option.some.injEq] at hn
  have : nScr m a = n.scratch := by rw [← hn]; rfl
  rw [this, hs]; unfold Builder.scratchWork; omega

/-- The scratch is apart from the descriptor. -/
theorem scr_apart {m : Bytes} {a : Args} (ent : entry m a) :
    a.scratch + scr m a ≤ a.type ∨ a.type + u64At m a.type ≤ a.scratch := by
  obtain ⟨-, -, -, -, -, -, ⟨h, -⟩, -⟩ := ent
  exact h

/-- On the path: the scratch holds at least 256 bytes. -/
structure OnPath (m : Bytes) (a : Args) : Prop where
  big : nScr m a ≤ scr m a

/-! ## Stores -/

/-- Scratch stores: at `scratch + j` for `8 ≤ j ≤ 136`. -/
def InScr (sc : Nat) (W : List (Addr × Addr)) : Prop :=
  ∀ w ∈ W, ∃ j, 8 ≤ j ∧ j ≤ 136 ∧ w.1 = ofN (sc + j)

/-- A descriptor word is away from the scratch stores. -/
theorem away_scr {m : Bytes} {a : Args} (ent : entry m a) (op : OnPath m a) {x : Nat}
    (hx1 : a.type ≤ x) (hx2 : x + 8 ≤ a.type + u64At m a.type) {W : List (Addr × Addr)}
    (hW : InScr a.scratch W) : Away W (ofN x) := by
  have F := ent.2.1
  obtain ⟨-, -, sF⟩ := F
  have hap := scr_apart ent
  have g256 := nscr_ge ent
  have hb := op.big
  have tF := (desc_facts ent).2.1
  unfold Fits scratchSize at sF
  unfold scr at hap hb
  intro w hw i hi
  obtain ⟨j, hj8, hj, hwj⟩ := hW w hw
  rw [hwj, ← BitVec.ofNat_add]
  rw [BitVec.toNat_sub, toNat_of (by omega), toNat_of (by omega)]
  rcases hap with h | h <;> omega

/-- The side conditions of a scratch store. -/
theorem st_scr {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    (op : OnPath m a) {j : Nat} (hj8 : 8 ≤ j) (hj : j ≤ 136) (hjA : j % 8 = 0) {ad : Addr}
    (had : ad = ofN (a.scratch + j)) :
    ad.toNat % 8 = 0 ∧ e.cpu.mem.canWrite ad 8 = true ∧ Q e m a (.write ad .double) := by
  subst had
  have F := facts g.ent g.adm
  have g256 := nscr_ge g.ent
  have hb := op.big
  unfold scr at hb
  have sF := F.sF
  unfold scratchSize at sF
  have wr : ∀ i < 8, writable m a (ofN (a.scratch + j) + ofN i) := by
    intro i hi
    right
    unfold Ssz.Contract.L2.scratchBytes Within scratchSize
    rw [← BitVec.ofNat_add, toNat_of (by omega)]; omega
  refine ⟨by rw [toNat_of (by omega)]; have := F.sA; omega, ?_, ?_⟩
  · exact Ssz.RISCV64.Mem.canWrite_from _ _ _ fun i hi => (g.adm.writePerm _ (wr i hi)).2
  · exact Footprint.ok_write _ _ fun i hi _ _ => wr i hi

/-- The side conditions of a store into the locals of the frame (`sp − 144 + k`). -/
theorem st_loc {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    {k : Nat} (hk : k ≤ 40) (hkA : k % 8 = 0) {ad : Addr} (had : ad = P.sp + -(ofN 144) + ofN k) :
    ad.toNat % 8 = 0 ∧ e.cpu.mem.canWrite ad 8 = true ∧ Q e m a (.write ad .double) := by
  subst had
  have F := facts g.ent g.adm
  have V := pubv g
  rw [V.1]
  have big := F.sp
  have spA := F.spA
  unfold bound at big
  have stk : ∀ i < 8, Machine.stack bound e (e.cpu.reg 2 + -(ofN 144) + ofN k + ofN i) := by
    intro i hi
    unfold Machine.stack bound
    generalize e.cpu.reg 2 = sp at big
    bv_omega
  refine ⟨by generalize e.cpu.reg 2 = sp at big spA; bv_omega, ?_, ?_⟩
  · exact Ssz.RISCV64.Mem.canWrite_from _ _ _ fun i hi => (g.adm.stackPerm _ (stk i hi)).2
  · exact Footprint.ok_write _ _ fun i hi hs _ => absurd (stk i hi) hs

/-! ## The block -/

/-- The zero table address as `lla` computes it. -/
def zv (base : Addr) : Addr := base + ofN 0x13ec + 0x1000 + 0xfffffffffffffc6c

/-- The `form` word of the top slot as the code computes it. -/
def fv (P : Pub) : Addr := (if (ofN P.nSsz).toNat < (1 : Addr).toNat then (1 : Addr) else 0) <<< (1 : BitVec 6).toNat

/-- The `sp` of the call. -/
def spc (P : Pub) : Addr := P.sp + -(ofN 144)

/-- The scratch stores of SETUP_CTX, in order. -/
def scrW (base : Addr) (a : Args) (P : Pub) : List (Addr × Addr) :=
  [(ofN (a.scratch + 96) + 0x0, ofN (a.type + P.nOff)), (ofN (a.scratch + 96) + 0x8, ofN (a.type + P.fOff)),
   (ofN (a.scratch + 96) + 0x10, 0), (ofN (a.scratch + 96) + 0x18, 0),
   (ofN (a.scratch + 96) + 0x20, ofN (a.scratch + 8)),
   (ofN (a.scratch + 8) + 0x0, 0x58), (ofN (a.scratch + 8) + 0x8, 0x18), (ofN (a.scratch + 8) + 0x10, 0x40),
   (ofN (a.scratch + 96) + 0x28, zv base)]

/-- The stores of the slot and the cursor. -/
def slotW (a : Args) (P : Pub) : List (Addr × Addr) :=
  [(spc P + 0x0, ofN a.value), (spc P + 0x8, ofN a.value), (spc P + 0x10, fv P), (spc P + 0x20, 0)]

def Wc (base : Addr) (a : Args) (P : Pub) : Env → Bytes → List (Addr × Addr) :=
  fun e _ => enterWrites e.cpu ++ scrW base a P ++ slotW a P

/-- At the call. -/
def callL (a : Args) (P : Pub) : List (Nat × Addr) :=
  [(0, 0), (2, spc P), (9, ofN (a.scratch + 96)), (18, ofN (ndP a P)), (19, ofN a.value), (20, ofN a.size),
   (21, ofN a.scratch), (10, ofN (a.scratch + 96)), (11, ofN (ndP a P)), (12, spc P), (13, spc P + 0x20)]

def viewJ (a : Args) (P : Pub) : Regs := regsOf (callL a P)

theorem inScr_scrW (base : Addr) (a : Args) (P : Pub) : InScr a.scratch (scrW base a P) := by
  intro w hw
  simp only [scrW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨96, by omega, by omega, by rw [add0]⟩
  · exact ⟨104, by omega, by omega, by addrEqS⟩
  · exact ⟨112, by omega, by omega, by addrEqS⟩
  · exact ⟨120, by omega, by omega, by addrEqS⟩
  · exact ⟨128, by omega, by omega, by addrEqS⟩
  · exact ⟨8, by omega, by omega, by rw [add0]⟩
  · exact ⟨16, by omega, by omega, by addrEqS⟩
  · exact ⟨24, by omega, by omega, by addrEqS⟩
  · exact ⟨136, by omega, by omega, by addrEqS⟩

theorem inFrame_slotW (a : Args) (P : Pub) : InFrame P.sp (slotW a P) := by
  intro w hw
  simp only [slotW, spc, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact ⟨144, by omega, by omega, by bv_omega⟩
  · exact ⟨136, by omega, by omega, by bv_omega⟩
  · exact ⟨128, by omega, by omega, by bv_omega⟩
  · exact ⟨112, by omega, by omega, by bv_omega⟩

/-- The view after the comparison: t0 and t1 are no longer needed. -/
def viewS (a : Args) (P : Pub) : Regs := regsOf ([(18, ofN (ndP a P))] ++ coreL a P)

theorem ctx (base : Addr) (a : Args) (P : Pub) (hp : P.nScr ≤ P.scr) :
    RunG base a P 0x13ae W0 (fun _ _ => viewS a P) 0x1412 (Wc base a P) (fun _ _ => viewJ a P) 40 := by
  exact RunG.ofQ (fun e m g => by
    have F := facts g.ent g.adm
    have V := pubv g
    have op : OnPath m a := ⟨by rw [V.2.2.2.2.2.1, V.2.2.2.2.1]; exact hp⟩
    have tF := desc_facts g.ent
    have IF := inFrame_enter e.cpu
    rw [← V.1] at IF
    have r8 := rd_desc g.ent (k := 8) (by decide) (by decide)
    have r24 := rd_desc g.ent (k := 24) (by decide) (by decide)
    have rn := rd_node g.ent (k := 24) (by decide) (by decide)
    have sA := F.sA
    have sF := F.sF
    have g256 := nscr_ge g.ent
    have hb := op.big
    unfold scr scratchSize at *
    -- the loads
    obtain ⟨l1, c1, v1, q1'⟩ := ldOk g.adm r8 (by rw [V.1] at IF; exact away_frame g.adm r8 IF)
      (ad := ofN a.type + 0x8) (by addrEqS)
    have W1 : Away (enterWrites e.cpu ++ [(ofN (a.scratch + 96) + 0x0, ofN (a.type + P.nOff))]) (ofN (a.type + 24)) := by
      rw [V.1] at IF
      refine Ssz.RISCV64.ssz_child_level.Away.append (away_frame g.adm r24 IF) ?_
      exact away_scr g.ent op (by omega) (by omega) (fun w hw => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw
        exact ⟨96, by omega, by omega, by rw [add0]⟩)
    obtain ⟨l2, c2, v2, q2'⟩ := ldOk g.adm r24 W1 (ad := ofN a.type + 0x18) (by addrEqS)
    have W2 : Away (enterWrites e.cpu ++ scrW base a P ++ [(spc P + 0x0, ofN a.value)] ++ [(spc P + 0x8, ofN a.value)])
        (ofN (nd m a + 24)) := by
      rw [V.1] at IF
      have hl : ∀ k v, k ≤ 40 → InFrame (e.cpu.reg 2) [(spc P + ofN k, v)] := by
        intro k v hk w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw; subst hw
        refine ⟨144 - k, by omega, by omega, ?_⟩
        unfold spc; rw [V.1]; bv_omega
      have := tF.2.2.2.2.2.1
      have hr := tF.2.2.2.2.1
      have : 72 * rootI m a + 72 ≤ 72 * u64At m (a.type + 16) := by omega
      refine Ssz.RISCV64.ssz_child_level.Away.append (Ssz.RISCV64.ssz_child_level.Away.append
        (Ssz.RISCV64.ssz_child_level.Away.append (away_frame g.adm rn IF) ?_) (away_frame g.adm rn (hl 0 _ (by omega))))
        (away_frame g.adm rn (hl 8 _ (by omega)))
      exact away_scr g.ent op (by unfold nd; omega) (by unfold nd; omega) (inScr_scrW base a P)
    obtain ⟨l3, c3, v3, q3'⟩ := ldOk g.adm rn W2 (ad := ofN (ndP a P) + 0x18)
      (by rw [← nd_eq g]; addrEqS)
    have nO : a.type + P.nOff < 2 ^ 64 := by
      rw [← V.2.1]; have := tF.2.1; have := tF.2.2.2.2.2.1; omega
    have fO : a.type + P.fOff < 2 ^ 64 := by
      have hd : descriptorBytes m a.type (ofN (a.type + u64At m a.type - 1)) := by
        unfold descriptorBytes Within; simp only [descriptorAt]
        have := tF.2.1; have := tF.2.2.2.2.2.2
        rw [toNat_of (by omega)]; omega
      have hlow := read_low g.adm (Or.inl hd)
      have := tF.2.1; have := tF.2.2.2.2.2.2
      rw [toNat_of (by omega)] at hlow
      have hv := g.ent.1.1
      obtain ⟨-, -, -, -, -, -, hff, -⟩ := hv
      simp only [descriptorAt, fieldStride] at hff
      rw [← (pubv g).2.2.2.1]; unfold fOff; omega
    -- C1: 0x13ae to 0x13bc
    obtain ⟨s1a, s1c, s1q⟩ := st_scr g op (j := 96) (by omega) (by omega) (by omega)
      (ad := ofN (a.scratch + 96) + 0x0) (add0 _)
    have C1 := (((q1 (base := base) (e := e) (m := m) (a := a) (addiRv (W := enterWrites e.cpu) (R := viewS a P) at_3e (by imgS)
        (by decide) rfl (by decide) (v := ofN a.scratch) rfl (val := ofN (a.scratch + 96)) (by addrEqS))).trans
      (q2 (load at_42 (by imgS) (by decide) rfl (by decide) rfl l1 c1 (v1.trans (congrArg (BitVec.ofNat 64) V.2.1))) q1')).trans
      (q1 (addRv at_46 (by imgS) (by decide) rfl (by decide) rfl rfl (val := ofN (a.type + P.nOff)) (by addrEqS)))).trans
      (q2 (store at_48 (by imgS) (by decide) rfl rfl s1a s1c) s1q)
    have C1w := C1.weaken (R2 := regsOf ([(9, ofN (a.scratch + 96)), (5, ofN (a.type + P.nOff)), (18, ofN (ndP a P))]
      ++ coreL a P)) (by unfold coreL; wk)
    -- C2: 0x13bc to 0x13d6
    obtain ⟨s2a, s2c, s2q⟩ := st_scr g op (j := 104) (by omega) (by omega) (by omega)
      (ad := ofN (a.scratch + 96) + 0x8) (by addrEqS)
    obtain ⟨s3a, s3c, s3q⟩ := st_scr g op (j := 112) (by omega) (by omega) (by omega)
      (ad := ofN (a.scratch + 96) + 0x10) (by addrEqS)
    obtain ⟨s4a, s4c, s4q⟩ := st_scr g op (j := 120) (by omega) (by omega) (by omega)
      (ad := ofN (a.scratch + 96) + 0x18) (by addrEqS)
    obtain ⟨s5a, s5c, s5q⟩ := st_scr g op (j := 128) (by omega) (by omega) (by omega)
      (ad := ofN (a.scratch + 96) + 0x20) (by addrEqS)
    have C2 := ((((((C1w.trans (q2 (load at_4c (by imgS) (by decide) rfl (by decide) rfl l2 c2
        (v2.trans (congrArg (BitVec.ofNat 64) V.2.2.2.1))) q2')).trans
      (q1 (addRv at_50 (by imgS) (by decide) rfl (by decide) rfl rfl (val := ofN (a.type + P.fOff)) (by addrEqS)))).trans
      (q2 (store at_52 (by imgS) (by decide) rfl rfl s2a s2c) s2q)).trans
      (q2 (storeZ at_56 (by imgS) (by decide) rfl s3a s3c) s3q)).trans
      (q2 (storeZ at_5a (by imgS) (by decide) rfl s4a s4c) s4q)).trans
      (q1 (addiRv at_5e (by imgS) (by decide) rfl (by decide) rfl (val := ofN (a.scratch + 8)) (by addrEqS)))).trans
      (q2 (store at_62 (by imgS) (by decide) rfl rfl s5a s5c) s5q)
    have C2w := C2.weaken (R2 := regsOf ([(9, ofN (a.scratch + 96)), (5, ofN (a.scratch + 8)), (18, ofN (ndP a P))]
      ++ coreL a P)) (by unfold coreL; wk)
    -- C3: 0x13d6 to 0x13f8
    obtain ⟨s6a, s6c, s6q⟩ := st_scr g op (j := 8) (by omega) (by omega) (by omega)
      (ad := ofN (a.scratch + 8) + 0x0) (add0 _)
    obtain ⟨s7a, s7c, s7q⟩ := st_scr g op (j := 16) (by omega) (by omega) (by omega)
      (ad := ofN (a.scratch + 8) + 0x8) (by addrEqS)
    obtain ⟨s8a, s8c, s8q⟩ := st_scr g op (j := 24) (by omega) (by omega) (by omega)
      (ad := ofN (a.scratch + 8) + 0x10) (by addrEqS)
    obtain ⟨s9a, s9c, s9q⟩ := st_scr g op (j := 136) (by omega) (by omega) (by omega)
      (ad := ofN (a.scratch + 96) + 0x28) (by addrEqS)
    have C3 := ((((((((C2w.trans (q1 (liR at_66 (by imgS) (by decide) rfl (by decide)))).trans
      (q2 (store at_6a (by imgS) (by decide) rfl rfl s6a s6c) s6q)).trans
      (q1 (liR at_6e (by imgS) (by decide) rfl (by decide)))).trans
      (q2 (store at_70 (by imgS) (by decide) rfl rfl s7a s7c) s7q)).trans
      (q1 (liR at_74 (by imgS) (by decide) rfl (by decide)))).trans
      (q2 (store at_78 (by imgS) (by decide) rfl rfl s8a s8c) s8q)).trans
      (q1 (auipcR at_7c (by imgS) (by decide) rfl (by decide)))).trans
      (q1 (addiR at_80 (by imgS) (by decide) rfl (by decide) rfl))).trans
      (q2 (store at_84 (by imgS) (by decide) rfl rfl s9a s9c) s9q)
    have C3w := (C3.weaken (R2 := regsOf ([(9, ofN (a.scratch + 96)), (18, ofN (ndP a P))] ++ coreL a P))
      (by unfold coreL; wk))
    have C123 := C3w.congrW (W2 := enterWrites e.cpu ++ scrW base a P)
      (by simp only [scrW, zv, List.append_assoc, List.cons_append, List.nil_append])
    -- C4: 0x13f8 to 0x1412
    obtain ⟨t0a, t0c, t0q⟩ := st_loc g (k := 0) (by omega) (by omega) (ad := P.sp + -(ofN 144) + 0x0) rfl
    obtain ⟨t1a, t1c, t1q⟩ := st_loc g (k := 8) (by omega) (by omega) (ad := P.sp + -(ofN 144) + 0x8) rfl
    obtain ⟨t2a, t2c, t2q⟩ := st_loc g (k := 16) (by omega) (by omega) (ad := P.sp + -(ofN 144) + 0x10) rfl
    obtain ⟨t3a, t3c, t3q⟩ := st_loc g (k := 32) (by omega) (by omega) (ad := P.sp + -(ofN 144) + 0x20) rfl
    have C4a := (((C123.trans (q2 (store at_88 (by imgS) (by decide) rfl rfl t0a t0c) t0q)).trans
      (q2 (store at_8a (by imgS) (by decide) rfl rfl t1a t1c) t1q)).trans
      (q2 (load at_8c (by imgS) (by decide) rfl (by decide) rfl l3 c3
        (v3.trans (congrArg (BitVec.ofNat 64) V.2.2.2.2.2.2))) q3')).trans
      (q1 (sltiuR at_90 (by imgS) (by decide) rfl (by decide) rfl))
    have C4b := ((((((C4a.trans (q1 (slliR at_94 (by imgS) (by decide) rfl (by decide) rfl))).trans
      (q2 (store at_96 (by imgS) (by decide) rfl rfl t2a t2c) t2q)).trans
      (q2 (storeZ at_98 (by imgS) (by decide) rfl t3a t3c) t3q)).trans
      (q1 (mvR at_9a (by imgS) (by decide) rfl (by decide) rfl))).trans
      (q1 (mvR at_9c (by imgS) (by decide) rfl (by decide) rfl))).trans
      (q1 (mvR at_9e (by imgS) (by decide) rfl (by decide) rfl))).trans
      (q1 (addiR at_a0 (by imgS) (by decide) rfl (by decide) rfl))
    have C4w := (C4b.weaken (R2 := viewJ a P) (by unfold viewJ callL spc coreL; wk)).congrW
      (W2 := enterWrites e.cpu ++ scrW base a P ++ slotW a P)
      (by simp only [slotW, fv, spc, List.append_assoc, List.cons_append, List.nil_append])
    exact C4w) (by decide)

end Ssz.RISCV64.ssz_serialize_size
