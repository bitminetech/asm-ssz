import SszProofs.X86_64.ssz_child_level.Blocks
import SszProofs.X86_64.ssz_value_level.NoWrap
import SszProofs.X86_64.ssz_hash_pair.Post
import SszProofs.Reference.FrameContractLevel
import SszProofs.Reference.ValueLevelWalk

/-! Memory of a run of `ssz_child_level`: the bytes ENTER leaves (`M1`), memories equal to
the entry memory off the stack (`Keep0`) or off the stack and the walk fields (`Keep`),
the saved registers and the return slot (`Saved`), loads of contract bytes, stack
addresses and stack depth. -/
namespace Ssz.X86_64.ssz_child_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ChildLevel Ssz.Contract.L0
open Crypto.ARM64.Imported (DataAccess)

def M1 (e : Env) : Mem := pushMem e.cpu.mem (e.cpu.regs.get .rsp) e.cpu

/-- The frame pointer after ENTER: `R - 88`. -/
def SP (e : Env) : Val := nv ((e.cpu.regs.get .rsp).toNat - 88)

def Keep0 (e : Env) (M : Mem) : Prop := ∀ p, ¬stack e p → M.read p = e.cpu.mem.read p
def Keep (e : Env) (a : Args) (M : Mem) : Prop :=
  ∀ p, ¬stack e p → ¬walkBytes a.level p → M.read p = e.cpu.mem.read p
def Saved (e : Env) (M : Mem) : Prop :=
  ∀ p : Val, (e.cpu.regs.get .rsp).toNat - 48 ≤ p.toNat → p.toNat < (e.cpu.regs.get .rsp).toNat + 8 →
    M.read p = (M1 e).read p

theorem keep_of0 {e : Env} {a : Args} {M : Mem} (h : Keep0 e M) : Keep e a M := fun p s _ => h p s

theorem ae_sub (x y : Val) (f : Flags) : Cc.ae.eval (Flags.sub .q x y f) = !decide (x.toNat < y.toNat) := by
  simp [Cc.eval, ssz_value_level.sub_cf]

theorem ne_sub (x y : Val) (f : Flags) : Cc.ne.eval (Flags.sub .q x y f) = !decide (x = y) :=
  ssz_value_level.ne_sub x y f

theorem nv_add (x : Nat) (d : Val) : nv x + d = nv (x + d.toNat) := ssz_value_level.ofNat_add_val x d

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem levelFits : a.level + 96 ≤ 2 ^ 64 := h.entry.2.2.2.1
theorem indexFits : a.index + 8 ≤ 2 ^ 64 := h.entry.2.2.2.2.2.1
theorem childFits : a.child + 96 ≤ 2 ^ 64 := h.entry.2.2.2.2.2.2.2.2.2.1

theorem keep0_M1 : Keep0 e (M1 e) := by
  intro p hp
  have r := h.room
  rw [h.stack_iff] at hp
  exact pushMem_outside _ _ _ (by omega) _ (by omega)

theorem saved_M1 : Saved e (M1 e) := fun _ _ _ => rfl

/-- An 8-byte stack store at `A` below the saved registers. -/
theorem keep0_store {M : Mem} (hk : Keep0 e M) (A : Nat) (lo : (e.cpu.regs.get .rsp).toNat - 96 ≤ A)
    (hi : A + 8 ≤ (e.cpu.regs.get .rsp).toNat + 8) (v : Val) : Keep0 e (M.writeSize .q (nv A) v) := by
  intro p hp
  have r := h.room
  have hp' := hp
  rw [h.stack_iff] at hp'
  rw [store_nat_outside _ _ (by omega) _ _ (by omega)]
  exact hk p hp

theorem keep_store {M : Mem} (hk : Keep e a M) (A : Nat) (lo : (e.cpu.regs.get .rsp).toNat - 96 ≤ A)
    (hi : A + 8 ≤ (e.cpu.regs.get .rsp).toNat + 8) (v : Val) : Keep e a (M.writeSize .q (nv A) v) := by
  intro p hp hw
  have r := h.room
  have hp' := hp
  rw [h.stack_iff] at hp'
  rw [store_nat_outside _ _ (by omega) _ _ (by omega)]
  exact hk p hp hw

theorem saved_store {M : Mem} (hs : Saved e M) (A : Nat) (hi : A + 8 ≤ (e.cpu.regs.get .rsp).toNat - 48 ∨
    (e.cpu.regs.get .rsp).toNat + 8 ≤ A) (fit : A + 8 ≤ 2 ^ 64) (v : Val) : Saved e (M.writeSize .q (nv A) v) := by
  intro p lo hi'
  rw [store_nat_outside _ _ fit _ _ (by omega)]
  exact hs p lo hi'

/-- A walk field store keeps `Keep`. -/
theorem keep_walk {M : Mem} (hk : Keep e a M) (d : Nat) (hd : d = 64 ∨ d = 72) (v : Val) :
    Keep e a (M.writeSize .q (nv (a.level + d)) v) := by
  intro p hp hw
  have lf := h.levelFits
  rw [store_nat_outside _ _ (by omega) _ _ ?_]
  · exact hk p hp hw
  · unfold walkBytes Within at hw; omega

theorem level_not_stack (p : Val) (hp : Within a.level 96 p) : ¬stack e p :=
  h.readable_not_stack (Or.inr (Or.inl hp))

theorem saved_walk {M : Mem} (hs : Saved e M) (d : Nat) (hd : d = 64 ∨ d = 72) (v : Val) :
    Saved e (M.writeSize .q (nv (a.level + d)) v) := by
  intro p lo hi
  have lf := h.levelFits
  have r := h.room
  rw [store_nat_outside _ _ (by omega) _ _ ?_]
  · exact hs p lo hi
  · by_cases c : p.toNat < a.level + d
    · exact Or.inl c
    · by_cases c2 : a.level + d + 8 ≤ p.toNat
      · exact Or.inr c2
      · exfalso
        apply h.level_not_stack p ⟨by omega, by omega⟩
        rw [h.stack_iff]; omega

theorem keep_data {M : Mem} (hk : Keep e a M) (p : Val) (ns : ¬stack e p) (nw : ¬walkBytes a.level p) :
    M.read p = m p := by
  rw [hk p ns nw, h.adm.memory]

theorem keep_text {M : Mem} (hk : Keep e a M) : TextLoaded e.link M :=
  h.adm.loaded.text.frame (fun p hp => by
    have c : code e.link p := Or.inl hp
    have ns : ¬stack e p := fun st => (h.adm.stackApart p st).1 c
    have nw : ¬walkBytes a.level p := fun w => h.adm.dataApart p (Or.inr w) c
    exact hk p ns nw)

/-- A load of 8 readable bytes off the walk fields. -/
theorem keep_u64 {M : Mem} (hk : Keep e a M) (x : Nat) (d : Val) (fit : x + d.toNat + 8 ≤ 2 ^ 64)
    (r : ∀ j < 8, readable m a (nv (x + d.toNat + j)) ∧ ¬walkBytes a.level (nv (x + d.toNat + j))) :
    M.readSize .q (nv x + d) = nv (u64At m (x + d.toNat)) := by
  rw [nv_add]
  exact u64_read_local m M _ (fun j hj => h.keep_data hk _ (h.readable_not_stack (r j hj).1) (r j hj).2)

theorem keep0_u64 {M : Mem} (hk : Keep0 e M) (x : Nat) (d : Val) (fit : x + d.toNat + 8 ≤ 2 ^ 64)
    (r : ∀ j < 8, readable m a (nv (x + d.toNat + j))) :
    M.readSize .q (nv x + d) = nv (u64At m (x + d.toNat)) := by
  rw [nv_add]
  exact u64_read_local m M _ (fun j hj => by rw [hk _ (h.readable_not_stack (r j hj)), h.adm.memory])

theorem within_level (k : Nat) (hk : k < 96) : Within a.level levelSize (nv (a.level + k)) := by
  have lf := h.levelFits
  show a.level ≤ (nv (a.level + k)).toNat ∧ (nv (a.level + k)).toNat < a.level + 96
  rw [toNat_ofNat_lt (by omega)]; omega

/-- A field of `level` at offset `d` below 96. -/
theorem level_u64 {M : Mem} (hk : Keep0 e M) (d : Val) (hd : d.toNat + 8 ≤ 96) :
    M.readSize .q (nv a.level + d) = nv (u64At m (a.level + d.toNat)) := by
  have lf := h.levelFits
  exact h.keep0_u64 hk _ d (by omega) (fun j hj => Or.inr (Or.inl (by
    rw [Nat.add_assoc]; exact h.within_level _ (by omega))))

theorem level_u64' {M : Mem} (hk : Keep e a M) (d : Val) (hd : d.toNat + 8 ≤ 64) :
    M.readSize .q (nv a.level + d) = nv (u64At m (a.level + d.toNat)) := by
  have lf := h.levelFits
  refine h.keep_u64 hk _ d (by omega) (fun j hj => ⟨Or.inr (Or.inl (by
    rw [Nat.add_assoc]; exact h.within_level _ (by omega))), ?_⟩)
  unfold walkBytes Within; rw [toNat_ofNat_lt (by omega)]; omega

/-! ## Stack addresses -/

theorem rsp_eq : e.cpu.regs.get .rsp = nv (e.cpu.regs.get .rsp).toNat := by simp

theorem stack_sub (d : Val) (hd : d.toNat ≤ 96) (j : Nat) (hj : j < 8) :
    stack e (e.cpu.regs.get .rsp - d + BitVec.ofNat 64 j) := by
  have r := h.room
  rw [h.stack_iff]
  have : (e.cpu.regs.get .rsp - d + BitVec.ofNat 64 j).toNat = (e.cpu.regs.get .rsp).toNat - d.toNat + j := by
    rw [BitVec.toNat_add, BitVec.toNat_sub, toNat_ofNat_lt (by omega)]
    have := (e.cpu.regs.get .rsp).isLt
    have := d.isLt
    rw [show 2 ^ 64 - d.toNat + (e.cpu.regs.get .rsp).toNat = ((e.cpu.regs.get .rsp).toNat - d.toNat) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [this]; omega

theorem sp_add (d : Val) (hd : d.toNat ≤ 88) : SP e + d = nv ((e.cpu.regs.get .rsp).toNat - 88 + d.toNat) := by
  unfold SP; rw [nv_add]

theorem stack_sp (d : Val) (hd : d.toNat ≤ 88) (j : Nat) (hj : j < 8) : stack e (SP e + d + BitVec.ofNat 64 j) := by
  have r := h.room
  rw [h.sp_add d hd, ← BitVec.ofNat_add, h.stack_iff, toNat_ofNat_lt (by omega)]; omega

theorem text_sp (d : Val) (hd : d.toNat ≤ 88) : TextApart e.link (SP e + d) := by
  have r := h.room
  rw [h.sp_add d hd]; exact h.textApart_stack _ (by omega) (by omega)

theorem depth_sp : (e.cpu.regs.get .rsp + 8 - SP e).toNat = 96 := by
  have r := h.room
  unfold SP
  rw [← h.rsp_sub 88 (by omega),
    show e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - BitVec.ofNat 64 88) = BitVec.ofNat 64 96 by bv_omega]
  rfl

theorem depth_le (x : Val) (k : Nat) (hk : k ≤ 96) (hx : x = e.cpu.regs.get .rsp - BitVec.ofNat 64 k) :
    (e.cpu.regs.get .rsp + 8 - x).toNat ≤ 104 := by
  subst hx
  have r := h.room
  rw [show e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - BitVec.ofNat 64 k) = BitVec.ofNat 64 (8 + k) by
    rw [BitVec.ofNat_add]; bv_omega, toNat_ofNat_lt (by omega)]
  omega

end Setup

end Ssz.X86_64.ssz_child_level
