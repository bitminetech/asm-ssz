import SszProofs.RISCV64.ssz_deserialize_size.Ctx

/-! The head of `DE_TOP` (linked offsets 0x1d7a to 0x1d9c): the encoding's start and count
from the `ByteList` header, `ctx.end`, the cursor's `pos`, the slot's `p`, `b` (the value
start 0) and `scope`, and the root node's `kind` and `ssz_size`. -/

namespace Ssz.RISCV64.ssz_deserialize_size

open Crypto.RISCV64
open Ssz.Contract.DeserializeSize
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.ssz_deserialize_size.Listed
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites)
open Ssz.RISCV64.ssz_child_level (regsOf regsOf_weaken Away toNat_of u64_lt)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

/-- The encoding's start and count. -/
def stP (a : Args) (P : Pub) : Nat := a.serialized + P.bOff
def cntP (P : Pub) : Nat := P.bCnt

/-- A header word of the serialized `ByteList` is away from the scratch stores. -/
theorem away_scr_bl {m : Bytes} {a : Args} (ent : entry m a) (op : OnPath m a) {k : Nat} (hk : k ≤ 16)
    {W : List (Addr × Addr)} (hW : InScr a.scratch W) : Away W (ofN (a.serialized + k)) := by
  have g256 := nscr_ge ent
  have F := ent.2.2.1
  obtain ⟨-, -, sF⟩ := F
  obtain ⟨-, ⟨bA, b24, -, bS, bF⟩, -, -, -, -, -, -, -, hap, -⟩ := ent
  have hb := op.big
  unfold Fits scratchSize at sF
  unfold Fits at bF
  unfold scr at hb
  unfold Apart scratchSize at hap
  unfold byteListOffset byteListSize at *
  intro w hw i hi
  obtain ⟨j, hj8, hj, hwj⟩ := hW w hw
  rw [hwj, ← BitVec.ofNat_add]
  rw [BitVec.toNat_sub, toNat_of (by omega), toNat_of (by omega)]
  rcases hap with h | h <;> omega

/-- The ctx.end store and the scratch stores. -/
def ctxE (a : Args) (P : Pub) : List (Addr × Addr) :=
  [(ofN (a.scratch + 96) + 0x18, ofN (stP a P + cntP P))]

/-- The cursor and slot stores of `DE_TOP`'s head. -/
def topW (a : Args) (P : Pub) : List (Addr × Addr) :=
  [(P.sp + -(ofN 160) + 0x20, ofN (stP a P)), (P.sp + -(ofN 160) + 0x0, 0), (P.sp + -(ofN 160) + 0x8, 0),
   (P.sp + -(ofN 160) + 0x18, ofN (cntP P))]

def Wt (base : Addr) (a : Args) (P : Pub) : Env → Bytes → List (Addr × Addr) :=
  fun e _ => enterWrites e.cpu ++ scrW base a P ++ ctxE a P ++ topW a P

/-- At the `beqz` on `ssz_size`. -/
def viewK (a : Args) (P : Pub) : Regs :=
  regsOf ([(29, ofN P.nSsz), (28, ofN P.nKind), (6, ofN (cntP P)), (5, ofN (stP a P)), (22, 0),
    (9, ofN (a.scratch + 96)), (18, ofN (ndP a P))] ++ coreL a P)

theorem inScr_ctx (base : Addr) (a : Args) (P : Pub) : InScr a.scratch (scrW base a P ++ ctxE a P) := by
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · exact inScr_scrW base a P w h
  · simp only [ctxE, List.mem_cons, List.not_mem_nil, or_false] at h; subst h
    exact ⟨120, by omega, by omega, by addrEqS⟩

theorem inFrame_topW (a : Args) (P : Pub) : InFrame P.sp (topW a P) := by
  intro w hw
  simp only [topW, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl | rfl
  · exact ⟨128, by omega, by omega, by bv_omega⟩
  · exact ⟨160, by omega, by omega, by bv_omega⟩
  · exact ⟨152, by omega, by omega, by bv_omega⟩
  · exact ⟨136, by omega, by omega, by bv_omega⟩

theorem topHead (base : Addr) (a : Args) (P : Pub) (hp : P.nScr ≤ P.scr) :
    RunG base a P 0x1d7a (Ws base a P) (fun _ _ => viewT a P) 0x1d9c (Wt base a P) (fun _ _ => viewK a P) 13 := by
  exact RunG.ofQ (fun e m g => by
    have F := facts g.ent g.adm
    have V := pubv g
    have V2 := pubv2 g
    have op : OnPath m a := ⟨by rw [V.2.2.2.2.2.1, V.2.2.2.2.1]; exact hp⟩
    have tF := desc_facts g.ent
    have IF := inFrame_enter e.cpu
    have IS := inScr_scrW base a P
    have r8 := rd_bl g.ent (k := 8) (by decide) (by decide)
    have r16 := rd_bl g.ent (k := 16) (by decide) (by decide)
    have rk : ReadOk m a (nd m a) := by simpa using rd_node g.ent (k := 0) (by decide) (by decide)
    have rs := rd_node g.ent (k := 24) (by decide) (by decide)
    have hr := tF.2.2.2.2.1
    have hnc := tF.2.2.2.2.2.1
    have : 72 * rootI m a + 72 ≤ 72 * u64At m (a.type + 16) := by omega
    have st64 : stP a P + cntP P < 2 ^ 64 := by
      obtain ⟨-, -, -, -, -, -, -, -, -, -, enc, -⟩ := g.ent
      unfold stP cntP; rw [← V2.2.2.1, ← V2.2.2.2]; unfold bOff bCnt
      unfold byteListOffset byteListCount at enc; omega
    obtain ⟨l1, c1, v1, q1'⟩ := ldOk g.adm r8 (Away.append (away_frame g.adm r8 IF) (away_scr_bl g.ent op (by omega) IS))
      (ad := ofN a.serialized + 0x8) (by addrEqS)
    obtain ⟨l2, c2, v2, q2'⟩ := ldOk g.adm r16 (Away.append (away_frame g.adm r16 IF) (away_scr_bl g.ent op (by omega) IS))
      (ad := ofN a.serialized + 0x10) (by addrEqS)
    have IF2 := InFrame.append IF (by rw [← V.1]; exact inFrame_topW a P)
    have AW : ∀ x, ReadOk m a x → a.type ≤ x → x + 8 ≤ a.type + u64At m a.type →
        Away (enterWrites e.cpu ++ scrW base a P ++ ctxE a P ++ topW a P) (ofN x) := by
      intro x hx h1 h2
      have h := Away.append (away_frame g.adm hx IF2) (away_scr g.ent op h1 h2 (inScr_ctx base a P))
      intro w hw
      simp only [List.mem_append] at hw
      apply h w
      rcases hw with ((h1 | h1) | h1) | h1
      · exact List.mem_append_left _ (List.mem_append_left _ h1)
      · exact List.mem_append_right _ (List.mem_append_left _ h1)
      · exact List.mem_append_right _ (List.mem_append_right _ h1)
      · exact List.mem_append_left _ (List.mem_append_right _ h1)
    obtain ⟨l3, c3, v3, q3'⟩ := ldOk g.adm rk (AW _ rk (by unfold nd; omega) (by unfold nd; omega))
      (ad := ofN (ndP a P) + 0x0) (by rw [← nd_eq g]; addrEqS)
    obtain ⟨l4, c4, v4, q4'⟩ := ldOk g.adm rs (AW _ rs (by unfold nd; omega) (by unfold nd; omega))
      (ad := ofN (ndP a P) + 0x18) (by rw [← nd_eq g]; addrEqS)
    obtain ⟨s1a, s1c, s1q⟩ := st_scr g op (j := 120) (by omega) (by omega) (by omega)
      (ad := ofN (a.scratch + 96) + 0x18) (by addrEqS)
    obtain ⟨t0a, t0c, t0q⟩ := st_loc g (k := 32) (by omega) (by omega) (ad := P.sp + -(ofN 160) + 0x20) rfl
    obtain ⟨t1a, t1c, t1q⟩ := st_loc g (k := 0) (by omega) (by omega) (ad := P.sp + -(ofN 160) + 0x0) rfl
    obtain ⟨t2a, t2c, t2q⟩ := st_loc g (k := 8) (by omega) (by omega) (ad := P.sp + -(ofN 160) + 0x8) rfl
    obtain ⟨t3a, t3c, t3q⟩ := st_loc g (k := 24) (by omega) (by omega) (ad := P.sp + -(ofN 160) + 0x18) rfl
    have A1 := ((((q2 (base := base) (e := e) (m := m) (a := a) (load (W := enterWrites e.cpu ++ scrW base a P)
        (R := viewT a P) at_8a (by imgS) (by decide) rfl (by decide) rfl l1 c1
        (v1.trans (congrArg (BitVec.ofNat 64) (show u64At m (a.serialized + 8) = P.bOff from V2.2.2.1)))) q1').trans
      (q1 (addRv at_8e (by imgS) (by decide) rfl (by decide) rfl rfl (val := ofN (stP a P))
        (by unfold stP; addrEqS)))).trans
      (q2 (load at_90 (by imgS) (by decide) rfl (by decide) rfl l2 c2
        (v2.trans (congrArg (BitVec.ofNat 64) (show u64At m (a.serialized + 16) = P.bCnt from V2.2.2.2)))) q2')).trans
      (q1 (addRv at_94 (by imgS) (by decide) rfl (by decide) rfl rfl (val := ofN (stP a P + cntP P))
        (by unfold cntP; addrEqS)))).trans
      (q2 (store at_98 (by imgS) (by decide) rfl rfl s1a s1c) s1q)
    have A1w := A1.weaken (R2 := regsOf ([(6, ofN (cntP P)), (5, ofN (stP a P)), (22, 0), (9, ofN (a.scratch + 96)),
      (18, ofN (ndP a P))] ++ coreL a P)) (by unfold coreL; wk)
    have A2a := ((((A1w.trans (q2 (store at_9c (by imgS) (by decide) rfl rfl t0a t0c) t0q)).trans
      (q2 (store at_9e (by imgS) (by decide) rfl rfl t1a t1c) t1q)).trans
      (q2 (store at_a0 (by imgS) (by decide) rfl rfl t2a t2c) t2q)).trans
      (q2 (store at_a2 (by imgS) (by decide) rfl rfl t3a t3c) t3q)).congrW
      (W2 := enterWrites e.cpu ++ scrW base a P ++ ctxE a P ++ topW a P)
      (by simp only [ctxE, topW, List.append_assoc, List.cons_append, List.nil_append])
    have A2 := (A2a.trans
      (q2 (load at_a4 (by imgS) (by decide) rfl (by decide) rfl l3 c3
        (v3.trans (congrArg (BitVec.ofNat 64) V2.1))) q3')).trans
      (q2 (load at_a8 (by imgS) (by decide) rfl (by decide) rfl l4 c4
        (v4.trans (congrArg (BitVec.ofNat 64) V.2.2.2.2.2.2))) q4')
    exact A2.weaken (R2 := viewK a P) (by unfold viewK coreL; wk)) (by decide)

end Ssz.RISCV64.ssz_deserialize_size
