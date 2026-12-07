import SszProofs.RISCV64.ssz_serialize.Ok1

/-! From the state after the first call when `serialized` is too small: the loads and the
size check (uniform data `HM`, from `midHead` and `midSmall`), `li a0, 1` and LEAVE. -/

namespace Ssz.RISCV64.ssz_serialize

open Crypto.RISCV64
open Ssz.Contract.Serialize
open Ssz.Layout
open Ssz.RISCV64 (Op localAt Event runCall routineBase)
open Ssz.RISCV64.VL
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites leaveAcc)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

/-- The end when `serialized` is too small. -/
theorem afterSmall {base : Addr} {a : Args} {P : Pub} {len osz : Nat} {AM : List Access} {nM : Nat} {RS : Regs}
    (hRS : RS 2 = some (spc P))
    (HM : ∀ e m c0, Good base e m a P → P.nScr ≤ P.scr → MidPre e m a P len osz c0 →
      RQ2 base e m a c0 0x1128 [] (viewM a P) 0x115c [] RS AM nM)
    {e : Env} {m : Bytes} (g : Good base e m a P) (hp : P.nScr ≤ P.scr) (hosz : outSize m a = osz)
    {c0 : CPU} (O : AfterOne base e m a P len c0) :
    ∃ t, Done base c0 t (AM ++ ([.fetch (base + ofN 0x115c) 2] ++ leaveAcc base 0x115e P.sp)) (nM + 14) ([] ++ []) ∧
      (∀ x ∈ AM, Q e m a x) ∧ Ends e t ∧ t.reg 10 = 1 ∧ t.mem = c0.mem := by
  have W := wordFacts g hp
  have F := facts g.ent g.adm
  have V := pubv g
  have adm := g.adm
  have placed : Placed base e.cpu.mem := g.base ▸ adm.placed
  have big := spBig W
  have spA : P.sp.toNat % 16 = 0 := W.C.spA
  have M : MidPre e m a P len osz c0 := by
    obtain ⟨au, cu, sz, oe⟩ := O.mid
    exact ⟨au, cu, by rw [sz, oe, hosz], hosz⟩
  obtain ⟨RM, QM⟩ := HM e m c0 g hp M
  obtain ⟨s, segM, stM⟩ := RM O.placed c0 ⟨O.pc, rfl, Ssz.RISCV64.Bytes.Auth.refl _, fun _ _ => rfl, O.known⟩
  have segM' := ssz_serialize_size.Seg.reauth segM O.mid.auth
  have stkN : ∀ q : Addr, 0 < (P.sp - q).toNat → (P.sp - q).toNat ≤ 1872 → Machine.stack bound e q := by
    intro q h1 h2; rw [stk_iff g W]; exact ⟨h1, h2⟩
  have canR : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canRead (P.sp - BitVec.ofNat 64 j) 1 = true := by
    intro j h0 hj
    exact (adm.stackPerm _ (stkN _ (by generalize P.sp = sp at *; bv_omega) (by generalize P.sp = sp at *; bv_omega))).1
  have smem : s.mem = c0.mem := stM.mem
  obtain ⟨t, dT, tpc, t2, tk, t10, tx, tm⟩ := finSmall placed (Ssz.RISCV64.LocalCallL.Auth.trans O.mid.auth stM.auth)
    stM.pc P.sp (stM.known 2 _ hRS) (by omega) spA canR
  refine ⟨t, segM'.done dT, QM, ⟨?_, by rw [t2, V.1], ?_⟩, t10, by rw [tm, smem]⟩
  · rw [tpc, smem, O.slots 0 (by omega)]; exact aligned_ret _ adm.raEven
  · refine saved_regs (by have := F.sp; unfold bound at this; omega) (fun k hk => by rw [tk k hk, V.1, smem])
      (fun k hk => by rw [← V.1]; exact O.slots k hk) ?_ ?_
    · rw [tx 8 (by decide) (by decide) (by decide), stM.frame 8 rfl, O.s0]
    · rw [tx 27 (by decide) (by decide) (by decide), stM.frame 27 rfl, O.s11]

end Ssz.RISCV64.ssz_serialize
