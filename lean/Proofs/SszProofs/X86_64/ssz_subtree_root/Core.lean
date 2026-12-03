import SszProofs.X86_64.ssz_subtree_root.ZeroPath

/-! The state the three loops of `ssz_subtree_root` keep (`Core`): RSP and the callee-saved
registers of the loops, the five frame slots lo, depth, `out`, the leaf count `mm` and the leaf
work `lw`, the entry memory off the stack and off the writable bytes, the level a level of
its value, the leaf work's size field (levels that are not packed), the saved registers.
`FrOK M F`: frontier slot `j ≤ depth` holds `F j`. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

structure Core (e : Env) (m : Bytes) (a : Args) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rsp : u.regs.get .rsp = SP e
  rbx : u.regs.get .rbx = nv a.ctx
  r12 : u.regs.get .r12 = nv a.level
  r13 : u.regs.get .r13 = nv a.work
  r14 : u.regs.get .r14 = nv (a.work + 8)
  r15 : u.regs.get .r15 = nv (hN m a)
  sLo : u.mem.readSize .q (fs e 0) = nv (lo0 m a)
  sDp : u.mem.readSize .q (fs e 8) = nv (dp m a)
  sOut : u.mem.readSize .q (fs e 16) = nv a.out
  sM : u.mem.readSize .q (fs e 0x18) = nv (mm m a)
  sLw : u.mem.readSize .q (fs e 0x30) = nv (lw m a)
  keep : ∀ p, ¬stack e p → ¬writable m a p → u.mem.read p = m p
  walk : WalkOf m (valueLevel (D m a) m a.node a.slot) (levelAt u.mem.read a.level)
  lwsz : (L m a).mode ≠ modePacked → HoldsU64 u.mem.read (lw m a) (lws m a)
  saved : Saved e u.mem
  lt : lo0 m a < cnt m a

/-- Frontier slot `j ≤ depth` holds `F j`. -/
def FrOK (m : Bytes) (a : Args) (M : Mem) (F : Frontier) : Prop :=
  ∀ j, j ≤ dp m a → rootAt M.read (subtreeSlotAt a.work j) = F j

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

/-- A level that is not packed has a leaf work of at least 8 bytes (with a leaf below `count`). -/
theorem lws_ge (hm : (L m a).mode ≠ modePacked) (hk : lo0 m a < cnt m a) : 104 ≤ lws m a := by
  have w7 := (Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot.subtree_work m a h.entry).2.2.2.2.2.2
  have cw := Ssz.Proofs.Reference.ChildShape.child_work m a.desc a.node a.slot (L m a) (lo0 m a) h.entry.1.1
    h.entry.2.1 hm hk
  have : leafWorkNeed (D m a) a.node ≤ lws m a := w7
  unfold levelSize at cw
  exact Nat.le_trans (by omega) (Nat.le_trans cw this)

theorem text_core {u : Cpu} (c : Core e m a u) : TextLoaded e.link u.mem :=
  h.adm.loaded.text.frame (fun p hp => by
    have cd : code e.link p := Or.inl hp
    rw [c.keep p (fun st' => (h.adm.stackApart p st').1 cd) (fun w => h.adm.dataApart p w cd), h.adm.memory])

/-- `Core` moves to a state with the same memory and the same loop registers. -/
theorem core_transfer {u v : Cpu} (c : Core e m a u) (live : v.ms = none) (df : v.flags.df = false)
    (regs : ∀ g, g = .rsp ∨ g = .rbx ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 → v.regs.get g = u.regs.get g)
    (mem : v.mem = u.mem) : Core e m a v := by
  refine ⟨live, df, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, c.lt⟩
  · rw [regs _ (by simp)]; exact c.rsp
  · rw [regs _ (by simp)]; exact c.rbx
  · rw [regs _ (by simp)]; exact c.r12
  · rw [regs _ (by simp)]; exact c.r13
  · rw [regs _ (by simp)]; exact c.r14
  · rw [regs _ (by simp)]; exact c.r15
  all_goals rw [mem]
  · exact c.sLo
  · exact c.sDp
  · exact c.sOut
  · exact c.sM
  · exact c.sLw
  · exact c.keep
  · exact c.walk
  · exact c.lwsz
  · exact c.saved

/-- A store into frame slot `k ∈ {0x20, 0x28, 0x38}` keeps `Core`. -/
theorem core_fs {u : Cpu} (c : Core e m a u) (k : Nat) (hk : k = 0x20 ∨ k = 0x28 ∨ k = 0x38) (v : Val) (w : Cpu)
    (live : w.ms = none) (df : w.flags.df = false)
    (regs : ∀ g, g = .rsp ∨ g = .rbx ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 → w.regs.get g = u.regs.get g)
    (mem : w.mem = u.mem.writeSize .q (fs e k) v) : Core e m a w := by
  have off : ∀ p, ¬stack e p → w.mem.read p = u.mem.read p := fun p ns => by
    rw [mem]; exact h.store_fs_off _ k (by omega) v p ns
  have lvl : levelAt w.mem.read a.level = levelAt u.mem.read a.level := by
    apply Ssz.Proofs.Reference.Frame.levelAt_same
    intro i hi
    have lf := h.levelFits
    exact off _ (h.readable_not_stack (h.within_level i (by omega)))
  obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := h.work_split
  have wf := h.workFits
  refine ⟨live, df, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, c.lt⟩
  · rw [regs _ (by simp)]; exact c.rsp
  · rw [regs _ (by simp)]; exact c.rbx
  · rw [regs _ (by simp)]; exact c.r12
  · rw [regs _ (by simp)]; exact c.r13
  · rw [regs _ (by simp)]; exact c.r14
  · rw [regs _ (by simp)]; exact c.r15
  · rw [mem, h.slot_other _ 0 k (by omega) (by omega) (by omega)]; exact c.sLo
  · rw [mem, h.slot_other _ 8 k (by omega) (by omega) (by omega)]; exact c.sDp
  · rw [mem, h.slot_other _ 16 k (by omega) (by omega) (by omega)]; exact c.sOut
  · rw [mem, h.slot_other _ 0x18 k (by omega) (by omega) (by omega)]; exact c.sM
  · rw [mem, h.slot_other _ 0x30 k (by omega) (by omega) (by omega)]; exact c.sLw
  · intro p ns nw; rw [off p ns]; exact c.keep p ns nw
  · rw [lvl]; exact c.walk
  · intro hm
    have l8 := h.lws_ge hm c.lt
    obtain ⟨h1, h2⟩ := c.lwsz hm
    refine ⟨h1, ?_⟩
    rw [← h2]
    apply Ssz.Proofs.Reference.Frame.u64At_same
    intro i hi
    exact off _ (h.writable_not_stack (h.within_work (lw m a - a.work + i) (by omega)) |> fun ns => by
      rw [show a.work + (lw m a - a.work + i) = lw m a + i by omega] at ns; exact ns)
  · rw [mem]; exact h.saved_fs c.saved k (by omega) v

end Setup

end Ssz.X86_64.ssz_subtree_root
