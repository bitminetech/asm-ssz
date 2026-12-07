import SszProofs.X86_64.ssz_decode_value.Spec
import SszProofs.X86_64.ssz_level_root.Entry

/-! What an admissible entry of the induction machine gives: the argument registers, the
stack region `[R + 8 - boundW, R + 8)` (R the entry RSP, `boundW ≥ 176`: at least the own
176-byte frame), and the frame facts. The frame pointer after ENTER 112 is
`SP = R - 168`. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.DecodeBounds

/-- The frame pointer after ENTER: `R - 168`. -/
def SP (e : Env) : Val := nv ((e.cpu.regs.get .rsp).toNat - 168)

/-- A piece of a run of `ssz_decode_value`. -/
abbrev DPiece (e : Env) (m : Bytes) (a : Args) := Piece e e.bound (Allowed m a) CallOk

theorem frames_pos (l x : Nat) : 1 ≤ frames l x := by unfold frames; omega

theorem boundW_ge (m : Bytes) (a : Args) : 176 ≤ boundW m a := by
  have := frames_pos (Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D m a) (nodeIndex m a))
    (extra (D m a) (nodeIndex m a) (slotRef m a))
  show 176 ≤ frames _ _ * 176
  omega

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem rdi : e.cpu.regs.get .rdi = nv a.ctx := h.adm.argValues 0 (by simp [args])
theorem rsi : e.cpu.regs.get .rsi = nv a.node := h.adm.argValues 1 (by simp [args])
theorem rdx : e.cpu.regs.get .rdx = nv a.slot := h.adm.argValues 2 (by simp [args])
theorem rcx : e.cpu.regs.get .rcx = nv a.cursor := h.adm.argValues 3 (by simp [args])

theorem big : 176 ≤ e.bound := by rw [h.bound]; exact boundW_ge m a

theorem room : e.bound ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 :=
  h.adm.stackFits

theorem stack_iff (p : Address) :
    stack e p ↔ (e.cpu.regs.get .rsp).toNat + 8 - e.bound ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat + 8 :=
  stack_iff_gen e h.room.1 h.room.2 p

theorem rsp_sub (k : Nat) (hk : k ≤ 168) :
    e.cpu.regs.get .rsp - BitVec.ofNat 64 k = nv ((e.cpu.regs.get .rsp).toNat - k) := by
  have := h.room
  have := h.big
  have := (e.cpu.regs.get .rsp).isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show (e.cpu.regs.get .rsp).toNat - k < 2 ^ 64 by omega)]
  omega

theorem readable_not_stack {p : Val} (hp : readable m a p) : ¬stack e p :=
  fun st => (h.adm.stackApart p st).2.1 (Or.inl hp)

/-- In write mode the value region lies off the stack region (the read footprint of the
induction contains it). -/
theorem region_not_stack (hw : writes m a = true) {p : Val} (hp : InRegion m a p) : ¬stack e p :=
  fun st => (h.adm.stackApart p st).2.1 (Or.inr ⟨hw, hp⟩)

theorem writable_not_stack {p : Val} (hp : writableW m a p) : ¬stack e p :=
  fun st => (h.adm.stackApart p st).2.2 hp

/-- The frame bytes `[R - 168, R + 8)` are stack bytes. -/
theorem stack_frame (p : Val) (lo : (e.cpu.regs.get .rsp).toNat - 168 ≤ p.toNat)
    (hi : p.toNat < (e.cpu.regs.get .rsp).toNat + 8) : stack e p := by
  have := h.room; have := h.big
  rw [h.stack_iff]; omega

theorem stack_not_code (p : Val) (lo : (e.cpu.regs.get .rsp).toNat - 168 ≤ p.toNat)
    (hi : p.toNat < (e.cpu.regs.get .rsp).toNat + 8) : ¬code e.link p :=
  (h.adm.stackApart p (h.stack_frame p lo hi)).1

theorem keep0_M1 : Keep0 e (M1 e) := by
  intro p hp
  have r := h.room
  have := h.big
  rw [h.stack_iff] at hp
  exact pushMem_outside _ _ _ (by omega) _ (by omega)

theorem keep0_text {M : Mem} (hk : Keep0 e M) : TextLoaded e.link M :=
  h.adm.loaded.text.frame (fun p hp => by
    have c : code e.link p := Or.inl hp
    exact hk p (fun st => (h.adm.stackApart p st).1 c))

theorem depth_le (x : Val) (k : Nat) (hk : k ≤ 168) (hx : x = e.cpu.regs.get .rsp - BitVec.ofNat 64 k) :
    (e.cpu.regs.get .rsp + 8 - x).toNat ≤ e.bound := by
  have := h.room; have := h.big
  rw [hx, h.rsp_sub k (by omega), show e.cpu.regs.get .rsp + 8 - nv ((e.cpu.regs.get .rsp).toNat - k) =
    BitVec.ofNat 64 (k + 8) by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_add, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
        show (8 : Val).toNat = 8 from rfl]
      have := (e.cpu.regs.get .rsp).isLt
      omega, toNat_ofNat_lt (by omega)]
  omega

theorem depth_sp : (e.cpu.regs.get .rsp + 8 - SP e).toNat = 176 := by
  have := h.room; have := h.big
  unfold SP
  rw [BitVec.toNat_sub, BitVec.toNat_add, toNat_ofNat_lt (by omega), show (8 : Val).toNat = 8 from rfl]
  have := (e.cpu.regs.get .rsp).isLt
  omega

end Setup

end Ssz.X86_64.ssz_decode_value
