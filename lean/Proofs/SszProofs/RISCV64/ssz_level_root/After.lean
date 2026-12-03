import SszProofs.RISCV64.ssz_level_root.Tail

/-! `ssz_level_root` after its first call (offset 0x13c6): the words of `level` it reads, the
register view, the frame slots, and the `mixin` test. -/

namespace Ssz.RISCV64.ssz_level_root

open Crypto.RISCV64
open Ssz.Contract.LevelRoot
open Ssz.Layout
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

local notation "ofN" => BitVec.ofNat 64

/-- The state right after the first call. -/
structure After1 (b : Nat) (e : Env) (m : Bytes) (a : Args) (s out : CPU) : Prop where
  st : St Tr e.base e.cpu 0x13c2 (W1 e.cpu (L m a).depth) (viewJ a (sp1 e)) s
  post : Post Ssz.Contract.SubtreeRoot.spec b e (writable m a) m 144 (b - 144) (mcOf s) (subArgs e a) s out
  rs : RangeSetup m (mcOf s) a (sp1 e).toNat

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {s out : CPU}

/-- The view after the first call. -/
def view1 (a : Args) (sp : Addr) : Regs :=
  regsOf [(0, 0), (2, sp), (9, ofN a.ctx), (18, ofN a.level), (19, ofN a.work), (20, ofN a.out)]

theorem st1 (h : After1 b e m a s out) : St Tr e.base out 0x13c6 [] (view1 a (sp1 e)) out := by
  have P := h.post
  have K := viewJ_known h.st.known
  refine ⟨?_, rfl, Ssz.RISCV64.Bytes.Auth.refl _, fun _ _ => rfl, ?_⟩
  · rw [P.pc, h.st.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  · intro x v hx
    have := regsOf_weaken (R := fun x => some (out.reg x)) (l := [(0, 0), (2, sp1 e), (9, ofN a.ctx),
        (18, ofN a.level), (19, ofN a.work), (20, ofN a.out)]) (by
      simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      refine ⟨⟨by decide, by simp [CPU.reg]⟩, ⟨by decide, congrArg some (P.sp.trans K.2.2.2.2.1)⟩,
        ⟨by decide, congrArg some ((P.saved 9 (by decide)).trans K.1)⟩,
        ⟨by decide, congrArg some ((P.saved 18 (by decide)).trans K.2.1)⟩,
        ⟨by decide, congrArg some ((P.saved 19 (by decide)).trans K.2.2.1)⟩,
        ⟨by decide, congrArg some ((P.saved 20 (by decide)).trans K.2.2.2.1)⟩⟩)
      x v hx
    simpa using this

/-- A word of the first 64 bytes of `level` after the first call. -/
theorem wk1 (ent : entry m a) (adm : Adm b e m a) (hb : 144 + 576 ≤ b) (h : After1 b e m a s out) {k : Nat}
    (hk : k + 8 ≤ 64) : out.mem.read64 (ofN a.level + ofN k) = ofN (u64At m (a.level + k)) := by
  have lF := ent.2.2.2.1
  unfold Fits levelSize at lF
  rw [Ssz.RISCV64.Bytes.read64_eq e.cpu.mem out.mem _ (fun i hi => ?_), ← BitVec.ofNat_add, read64_u64 adm.memory]
  have hw : Within a.level 64 (ofN a.level + ofN k + ofN i) := by
    unfold Within; rw [← BitVec.ofNat_add, ← BitVec.ofNat_add, toNat_of (by omega)]; omega
  rw [keep1 adm hb h.st h.post (Or.inr (Or.inl (by unfold Within at hw; unfold Within levelSize; omega)))
    (fun hc => level_notW ent hw (subW h.rs ent hc)), adm.memory]

theorem slot_away0 (S : Addr) (big : 144 ≤ S.toNat) {k i : Nat} (hk : k < 11) (hi : i < 8) :
    8 ≤ (slot S k + ofN i - (S + -(ofN 144) + 0x0)).toNat := by
  unfold slot; bv_omega

theorem slot_away8 (S : Addr) (big : 144 ≤ S.toNat) {k i : Nat} (hk : k < 11) (hi : i < 8) :
    8 ≤ (slot S k + ofN i - (S + -(ofN 144) + 0x8)).toNat := by
  unfold slot; bv_omega

/-- The frame slots at the first call. -/
theorem slots0 (adm : Adm b e m a) (hb : 144 ≤ b) (h : St Tr e.base e.cpu 0x13c2 (W1 e.cpu (L m a).depth) (viewJ a (sp1 e)) s)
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

/-- The frame slots after the first call. -/
theorem slots1 (adm : Adm b e m a) (hb : 144 + 576 ≤ b) (h : After1 b e m a s out) {k : Nat} (hk : k < 11) :
    out.mem.read64 (slot (e.cpu.reg 2) k) = e.cpu.reg (savedReg k) := by
  rw [← slots0 adm (by omega) h.st hk]
  exact Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => h.post.fkeep _ (slot_frame adm (by omega) hk hi))

end

end Ssz.RISCV64.ssz_level_root
