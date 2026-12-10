import SszProofs.RISCV64.ssz_level_root.Tail
import SszProofs.RISCV64.ssz_level_root.Mid

/-! `ssz_level_root` after its first call (offset 0x456): the words of `level` it reads, the
register view, the frame slots, and the `mixin` test. -/

namespace Ssz.RISCV64.ssz_level_root

open Crypto.RISCV64
open Ssz.Contract.LevelRoot
open Ssz.Layout
open Ssz.Reference (dataRoot)
open Ssz.Contract.L0 (WalkOf)
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)
open Ssz.Proofs.Reference.CallSite.LevelRootCall (RangeSetup stArgs)
open Ssz.Reference (valueLevel)

local notation "ofN" => BitVec.ofNat 64

/-- The state at 0x456, after the first call (of `ssz_subtree_root` below the spine, of
`ssz_progressive_root` on it), and the facts the rest of the function needs. -/
structure After1 (b : Nat) (e : Env) (m : Bytes) (a : Args) (u : CPU) : Prop where
  pc : u.pc = e.base + ofN 0x456
  sp : u.reg 2 = sp1 e
  r8 : u.reg 8 = e.cpu.reg 8
  r27 : u.reg 27 = e.cpu.reg 27
  r9 : u.reg 9 = ofN a.ctx
  r18 : u.reg 18 = ofN a.level
  r19 : u.reg 19 = ofN a.work
  r20 : u.reg 20 = ofN a.out
  auth : Auth e.cpu.mem u.mem
  placed : Placed e.base u.mem
  chg : Chg b e (writable m a) m u.mem
  keep : ∀ p, readable m a p → ¬writable m a p → u.mem.read8 p = m p
  slots : ∀ k, k < 11 → u.mem.read64 (slot (e.cpu.reg 2) k) = e.cpu.reg (savedReg k)
  root : rootAt (fun p => u.mem.read8 p) a.out = dataRoot (D m a) m (valueFuel (D m a)) (L m a)
  walk : WalkOf m (valueLevel (D m a) m a.node a.slot) (levelAt (fun p => u.mem.read8 p) a.level)
  zero : (L m a).mixin = 0 → result m a Status.OK (fun p => u.mem.read8 p)
  wsz : workSize (fun p => u.mem.read8 p) a.work = workSize m a.work

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {u : CPU}

/-- The view after the first call. -/
def view1 (a : Args) (sp : Addr) : Regs :=
  regsOf [(0, 0), (2, sp), (9, ofN a.ctx), (18, ofN a.level), (19, ofN a.work), (20, ofN a.out)]

theorem st1 (h : After1 b e m a u) : St Tr e.base u 0x456 [] (view1 a (sp1 e)) u := by
  refine ⟨h.pc, rfl, Ssz.RISCV64.Bytes.Auth.refl _, fun _ _ => rfl, ?_⟩
  intro x v hx
  have := regsOf_weaken (R := fun x => some (u.reg x)) (l := [(0, 0), (2, sp1 e), (9, ofN a.ctx),
      (18, ofN a.level), (19, ofN a.work), (20, ofN a.out)]) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨⟨by decide, by simp [CPU.reg]⟩, ⟨by decide, congrArg some h.sp⟩, ⟨by decide, congrArg some h.r9⟩,
      ⟨by decide, congrArg some h.r18⟩, ⟨by decide, congrArg some h.r19⟩, ⟨by decide, congrArg some h.r20⟩⟩)
    x v hx
  simpa using this

/-- A word of the first 64 bytes of `level` after the first call. -/
theorem wk1 (ent : entry m a) (adm : Adm b e m a) (h : After1 b e m a u) {k : Nat}
    (hk : k + 8 ≤ 64) : u.mem.read64 (ofN a.level + ofN k) = ofN (u64At m (a.level + k)) := by
  have lF := ent.2.2.2.1
  unfold Fits levelSize at lF
  rw [Ssz.RISCV64.Bytes.read64_eq e.cpu.mem u.mem _ (fun i hi => ?_), ← BitVec.ofNat_add, read64_u64 adm.memory]
  have hw : Within a.level 64 (ofN a.level + ofN k + ofN i) := by
    unfold Within; rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, toNat_of (by omega)]; omega
  rw [h.keep _ (Or.inr (Or.inl (by unfold Within at hw; unfold Within levelSize; omega)))
    (fun hc => level_notW ent hw hc), adm.memory]

theorem slot_away0 (S : Addr) (big : 144 ≤ S.toNat) {k i : Nat} (hk : k < 11) (hi : i < 8) :
    8 ≤ (slot S k + ofN i - (S + -(ofN 144) + 0x0)).toNat := by
  unfold slot; bv_omega

theorem slot_away8 (S : Addr) (big : 144 ≤ S.toNat) {k i : Nat} (hk : k < 11) (hi : i < 8) :
    8 ≤ (slot S k + ofN i - (S + -(ofN 144) + 0x8)).toNat := by
  unfold slot; bv_omega

/-- The frame slots at the first call. -/
theorem slots0 (adm : Adm b e m a) (hb : 144 ≤ b) {pc : Nat} {d : Nat} {s : CPU}
    (h : St Tr e.base e.cpu pc (W1 e.cpu d) (viewJ a (sp1 e)) s)
    {k : Nat} (hk : k < 11) : s.mem.read64 (slot (e.cpu.reg 2) k) = e.cpu.reg (savedReg k) := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  rw [h.mem]
  unfold W1
  rw [Ssz.RISCV64.Mem.writes_append, Ssz.RISCV64.Mem.writes_append,
    Ssz.RISCV64.Mem.writes_read64_outside _ [_] _ (fun w hw i hi => by
      rw [List.mem_singleton] at hw; subst hw; exact slot_away8 _ (by omega) hk hi),
    Ssz.RISCV64.Mem.writes_read64_outside _ [_] _ (fun w hw i hi => by
      rw [List.mem_singleton] at hw; subst hw; exact slot_away0 _ (by omega) hk hi),
    Ssz.RISCV64.FrameMacros.enter_read64 _ _ (by omega) hk]

/-- The bytes of a frame slot are frame bytes. -/
theorem slot_frame (adm : Adm b e m a) (hb : 144 ≤ b) {k i : Nat} (hk : k < 11) (hi : i < 8) :
    Frame e 144 (slot (e.cpu.reg 2) k + ofN i) := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  unfold Frame slot
  generalize e.cpu.reg 2 = S at big
  constructor <;> bv_omega

end

end Ssz.RISCV64.ssz_level_root
