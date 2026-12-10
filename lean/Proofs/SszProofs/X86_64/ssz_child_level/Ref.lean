import SszProofs.X86_64.ssz_child_level.Head
import SszProofs.Reference.MerkleWalkBounds2
import SszProofs.Reference.ChildPositions
import SszProofs.Reference.LevelBelow

/-! The reference facts of `ssz_child_level` under its entry, and `Ready`: the state at
label 9 with the child slot stored at `SP` and the walk fields of `level` as the
reference leaves them. -/
namespace Ssz.X86_64.ssz_child_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ChildLevel Ssz.Contract.L0 Ssz.Reference
  Ssz.Proofs.Reference

/-- The child node and slot. -/
abbrev cs (m : Bytes) (a : Args) : Nat × SlotRef := ChildSlot.childSlot (D m a) m (L m a) (idx m a)
/-- The walk fields after the call. -/
abbrev cw (m : Bytes) (a : Args) : Nat × Nat := (childLevel (D m a) m (L m a) (idx m a)).2

/-- The state at label 9 (offset 0x113). -/
structure Ready (e : Env) (m : Bytes) (a : Args) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rip : u.rip = pcAt e.link 0x113
  gap : childGap (D m a) (L m a) (idx m a) = false
  rsp : u.regs.get .rsp = SP e
  rbx : u.regs.get .rbx = nv a.ctx
  r14 : u.regs.get .r14 = nv a.child
  rbp : u.regs.get .rbp = e.cpu.regs.get .rbp
  r15 : u.regs.get .r15 = e.cpu.regs.get .r15
  rsi : u.regs.get .rsi = nv ((D m a).nodeAddr (cs m a).1)
  keep : Keep e a u.mem
  saved : Saved e u.mem
  slotP : u64At u.mem.read ((e.cpu.regs.get .rsp).toNat - 88) = (cs m a).2.p
  slotB : u64At u.mem.read ((e.cpu.regs.get .rsp).toNat - 88 + 8) = (cs m a).2.b
  slotF : u64At u.mem.read ((e.cpu.regs.get .rsp).toNat - 88 + 16) = (cs m a).2.form
  walkI : u64At u.mem.read (a.level + 64) = (cw m a).1
  walkV : u64At u.mem.read (a.level + 72) = (cw m a).2

theorem u64_lt (m : Bytes) (x : Nat) : u64At m x < 2 ^ 64 := MerkleWalkBounds.u64At_lt m x

theorem nv_inj {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (h : nv x = nv y) : x = y := by
  have := congrArg BitVec.toNat h
  rwa [toNat_ofNat_lt hx, toNat_ofNat_lt hy] at this

/-- The u64 an 8-byte store leaves at its own address. -/
theorem u64_store_same (M : Mem) (A : Nat) (hA : A + 8 ≤ 2 ^ 64) (v : Val) :
    u64At (M.writeSize .q (nv A) v).read A = v.toNat := by
  have h := u64_read (fun p => (M.writeSize .q (nv A) v).read p) (M.writeSize .q (nv A) v) (fun _ => rfl) A
  rw [load_store] at h
  conv_rhs => rw [h]
  rw [toNat_ofNat_lt (u64_lt _ _)]

/-- An 8-byte store leaves the u64 of a range apart from it. -/
theorem u64_store_other (M : Mem) (A B : Nat) (hA : A + 8 ≤ 2 ^ 64) (hB : B + 8 ≤ 2 ^ 64)
    (ap : B + 8 ≤ A ∨ A + 8 ≤ B) (v : Val) :
    u64At (M.writeSize .q (nv A) v).read B = u64At M.read B := by
  apply Frame.u64At_same
  intro i hi
  show (M.writeSize .q (nv A) v).read (nv (B + i)) = M.read (nv (B + i))
  rw [store_nat_outside _ _ hA _ _ (by rw [toNat_ofNat_lt (by omega)]; omega)]

/-- The u64 of a memory equal to another on its 8 bytes. -/
theorem u64_congr (M M' : Mem) (B : Nat) (h : ∀ i < 8, M'.read (nv (B + i)) = M.read (nv (B + i))) :
    u64At M'.read B = u64At M.read B :=
  Frame.u64At_same (fun i hi => h i hi)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem gap_of_ne (hm : (L m a).mode ≠ modePositions) : childGap (D m a) (L m a) (idx m a) = false :=
  MerkleBase.childGap_of_ne _ _ _ hm

theorem hv : DescriptorValid m a.desc := h.entry.1.1
theorem hL : LevelOf (D m a) m a.node a.slot (L m a) := h.entry.2.1
theorem hmode : (L m a).mode ≠ modePacked := h.entry.2.2.2.2.2.2.1
theorem hk : idx m a < (L m a).count := h.entry.2.2.2.2.2.2.2.1

omit h in
/-- The walk fields as `levelAt` reads them. -/
theorem walk_entry_I : u64At m (a.level + 64) = (L m a).walkI := rfl
omit h in
theorem walk_entry_V : u64At m (a.level + 72) = (L m a).walkV := rfl

theorem mode_eq (v : Nat) (hv : v < 2 ^ 64) : nv (L m a).mode = nv v ↔ (L m a).mode = v :=
  ⟨nv_inj (MerkleWalkBounds.levelAt_lt m a.level).1 hv, fun e => by rw [e]⟩

/-- The u64 at a byte of `M` equal to the entry byte. -/
theorem u64_entry {M : Mem} (B : Nat) (hm : ∀ i < 8, M.read (nv (B + i)) = m (nv (B + i))) :
    u64At M.read B = u64At m B :=
  Frame.u64At_same (fun i hi => hm i hi)

/-- The walk fields of `M` when only stack bytes changed. -/
theorem walk_keep0 {M : Mem} (hk : Keep0 e M) (d : Nat) (hd : d + 8 ≤ 96) :
    u64At M.read (a.level + d) = u64At m (a.level + d) := by
  have lf := h.levelFits
  apply h.u64_entry
  intro i hi
  rw [hk _ (h.level_not_stack _ (by rw [Nat.add_assoc]; exact h.within_level _ (by omega))), h.adm.memory]

end Setup

end Ssz.X86_64.ssz_child_level
