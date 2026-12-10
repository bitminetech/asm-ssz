import SszProofs.RISCV64.ssz_progressive_root.Pre

/-! `ssz_progressive_root`: the memory state `MemOk` after ENTER (`memOk_enter`) and after stores into
the frame's local words (`memOk_writes`), and the facts of the frame bytes it uses. -/

namespace Ssz.RISCV64.ssz_progressive_root

open Crypto.RISCV64
open Ssz.Contract.ProgressiveRoot
open Ssz.Layout
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)
open Ssz.Proofs.Reference.Frame (within_addr)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- A byte of a slot is not a byte of a local word. -/
theorem slot_ne_loc (big : 144 ≤ (e.cpu.reg 2).toNat) (o : Addr) (ho : o.toNat + 8 ≤ 48) {k i j : Nat} (hk : k < 11)
    (hi : i < 8) (hj : j < 8) : slot (e.cpu.reg 2) k + ofN i ≠ sp1 e + o + ofN j := by
  unfold slot sp1
  generalize e.cpu.reg 2 = S at big
  intro h
  have := congrArg BitVec.toNat h
  bv_omega

/-- The memory state after stores into stack bytes outside the slots. -/
theorem memOk_writes (adm : Adm b e m a) {M : Memory} (h : MemOk b e m a M) {W : List (Addr × Addr)}
    (hW : ∀ w ∈ W, ∀ i < 8, Machine.stack b e (w.1 + ofN i))
    (hS : ∀ w ∈ W, ∀ j < 8, ∀ k < 11, ∀ i < 8, slot (e.cpu.reg 2) k + ofN i ≠ w.1 + ofN j)
    (au : Auth e.cpu.mem (writes M W)) (ent : entry m a) : MemOk b e m a (writes M W) := by
  have keepNS : ∀ p, ¬Machine.stack b e p → (writes M W).read8 p = M.read8 p :=
    fun p hp => writes_keep_stack hW hp
  refine ⟨au, Chg.writes h.chg hW, ?_, ?_, ?_⟩
  · intro k hk
    rw [← h.slots k hk]
    exact Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => writes_read8_keep (fun w hw j hj => hS w hw j hj k hk i hi))
  · rw [Ssz.Proofs.Reference.Frame.levelAt_same (m := fun p => M.read8 p) (fun i hi => ?_)]
    · exact h.walk
    · have hw : Within a.level 96 (addr (a.level + i)) := within_addr _ _ _ (by omega) (by have := (facts ent adm).lF; omega)
      exact keepNS _ (rd_notStack adm (Or.inr (Or.inl hw)))
  · have F := facts ent adm
    have n8 : ∀ i < 8, ¬Machine.stack b e (ofN a.work + ofN i) := by
      intro i hi
      apply wr_notStack adm
      right; left
      unfold Within
      rw [← BitVec.ofNat_add, toNat_of (by have := F.wend; have := F.szGe; unfold sz at *; omega)]; have := F.szGe; unfold sz at *; omega
    rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ (writes M W) (fun _ => rfl),
      Ssz.RISCV64.Bytes.read64_eq M _ _ (fun i hi => keepNS _ (n8 i hi)),
      ← Ssz.RISCV64.ContractBridge.u64At_read64 _ M (fun _ => rfl)]
    exact h.wsize

/-- The memory state after ENTER. -/
theorem memOk_enter (ent : entry m a) (adm : Adm b e m a) (hb : 144 ≤ b) (au : Auth e.cpu.mem (writes e.cpu.mem (enterWrites e.cpu))) :
    MemOk b e m a (writes e.cpu.mem (enterWrites e.cpu)) := by
  have big : 144 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hW := enter_stack adm hb
  have F := facts ent adm
  have keepNS : ∀ p, ¬Machine.stack b e p → (writes e.cpu.mem (enterWrites e.cpu)).read8 p = m p := by
    intro p hp; rw [writes_keep_stack hW hp, adm.memory]
  refine ⟨au, Chg.writes (Chg.entry adm) hW, ?_, ?_, ?_⟩
  · intro k hk
    exact Ssz.RISCV64.FrameMacros.enter_read64 _ _ (by omega) hk
  · rw [Ssz.Proofs.Reference.Frame.levelAt_same (m := m) (fun i hi => ?_)]
    · exact ent.2.1.2
    · have hw : Within a.level 96 (addr (a.level + i)) := within_addr _ _ _ (by omega) (by have := F.lF; omega)
      exact keepNS _ (rd_notStack adm (Or.inr (Or.inl hw)))
  · have n8 : ∀ i < 8, ¬Machine.stack b e (ofN a.work + ofN i) := by
      intro i hi
      apply wr_notStack adm
      right; left
      unfold Within
      rw [← BitVec.ofNat_add, toNat_of (by have := F.wend; have := F.szGe; unfold sz at *; omega)]; have := F.szGe; unfold sz at *; omega
    rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ _ (fun _ => rfl),
      Ssz.RISCV64.Bytes.read64_eq e.cpu.mem _ _ (fun i hi => writes_keep_stack hW (n8 i hi)),
      read64_u64 adm.memory, toNat_of (u64_lt m _)]

end

end Ssz.RISCV64.ssz_progressive_root
