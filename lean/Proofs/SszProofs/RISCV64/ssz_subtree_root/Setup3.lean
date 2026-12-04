import SszProofs.RISCV64.ssz_subtree_root.Setup2

/-! `ssz_subtree_root`: from the test `lo < count` (0x143c) to the loop head with `k = 0`
(`pathSetup`). -/

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.Reference (subtreeLeaves leafLoop)
open Ssz.RISCV64 (localAt Alu)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)
open Ssz.Proofs.Reference.Frame (within_addr)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

theorem slot_ne_loc (big : 128 ≤ (e.cpu.reg 2).toNat) {k i j : Nat} (hk : k < 11) (hi : i < 8) (hj : j < 8) :
    slot (e.cpu.reg 2) k + ofN i ≠ sp1 e + 0x10 + ofN j := by
  unfold slot sp1
  generalize e.cpu.reg 2 = S at big
  intro h
  have := congrArg BitVec.toNat h
  bv_omega

/-- The memory state at the loop head. -/
theorem memOk0 (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (hlt : lo m a < cnt m a)
    {W2 : List (Addr × Addr)} (hW2 : ((L m a).mode = modePacked ∧ W2 = []) ∨ ((L m a).mode ≠ modePacked ∧ W2 = lwW m a)) {M : Memory}
    (hM : M = writes e.cpu.mem (W1 e m a ++ W2)) (au : Auth e.cpu.mem M) : MemOk b e m a M := by
  have F := facts ent adm
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  obtain ⟨e1, e2, e3, e4, e5⟩ := lay ent
  have eS : sz m a = workSize m a.work := rfl
  have hL := rawL_eq ent
  have eL0 : (rawL a (dp m a) + 0x0 : Addr) = ofN (lw m a) := by rw [addZ, hL]
  -- the bytes `W2` writes are writable, never stack
  have w2W : ∀ w ∈ W2, ∀ i < 8, (L m a).mode ≠ modePacked ∧ writable m a (w.1 + ofN i) ∧
      (w.1 + ofN i).toNat = lw m a + i := by
    intro w hw i hi
    rcases hW2 with ⟨_, h⟩ | ⟨hm, h⟩
    · subst h; exact absurd hw List.not_mem_nil
    · subst h
      rw [List.mem_singleton] at hw; subst hw
      show (L m a).mode ≠ modePacked ∧ writable m a (rawL a (dp m a) + 0x0 + ofN i) ∧ _
      rw [eL0]
      exact ⟨hm, lw_writable ent hlt hm hi⟩
  have keep2 : ∀ p, ¬writable m a p → M.read8 p = (writes e.cpu.mem (W1 e m a)).read8 p := by
    intro p hp
    rw [hM, Ssz.RISCV64.Mem.writes_append]
    exact writes_read8_keep (fun w hw i hi he => hp (he ▸ (w2W w hw i hi).2.1))
  have keepS : ∀ p, Machine.stack b e p → M.read8 p = (writes e.cpu.mem (W1 e m a)).read8 p :=
    fun p hs => keep2 p (fun hw => wr_notStack adm hw hs)
  refine ⟨au, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hM]
    apply Chg.writesW (Chg.entry adm)
    intro w hw i hi
    rcases List.mem_append.mp hw with hw | hw
    · exact Or.inl (w1_stack adm hb w hw i hi)
    · exact Or.inr (w2W w hw i hi).2.1
  · intro k hk
    rw [Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => keepS _ (frame_stack hb (slot_frame big hk hi)))]
    show (writes e.cpu.mem (enterWrites e.cpu ++ [(sp1 e + 0x10, rawL a (dp m a))])).read64 _ = _
    rw [Ssz.RISCV64.Mem.writes_append,
      Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => writes_read8_keep (fun w hw j hj he => by
        rw [List.mem_singleton] at hw; subst hw; exact slot_ne_loc big hk hi hj he))]
    exact Ssz.RISCV64.FrameMacros.enter_read64 _ _ (by omega) hk
  · rw [Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => keepS _ (loc_stack hb big 0x10 (by decide) hi)), ← hL]
    exact Ssz.RISCV64.Mem.writes_read64_at _ _ [] _ _ (fun w hw => absurd hw List.not_mem_nil)
  · rw [Ssz.Proofs.Reference.Frame.levelAt_same (m := m) (fun i hi => ?_)]
    · exact ent.2.1.2
    · have lF := F.lF
      have hw : Within a.level 96 (addr (a.level + i)) := within_addr _ _ _ (by omega) (by omega)
      have ns := rd_notStack adm (Or.inr (Or.inl hw))
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12, h13, -, -, -, -, h18, -⟩ := id ent
      have s2 := h18.2.2.1
      show M.read8 _ = m _
      have hpn : (addr (a.level + i)).toNat = a.level + i := toNat_of (by omega)
      rw [hM, Ssz.RISCV64.Mem.writes_append]
      rw [writes_read8_keep (fun w hw j hj he => by
        have h1 := (w2W w hw j hj).2.2
        have h2 := (w2W w hw j hj).1
        have h104 := lws_big ent hlt h2
        rw [← he, hpn] at h1
        unfold Apart levelSize at h12
        omega), writes_keep_stack (w1_stack adm hb) ns, adm.memory]
  · intro hm
    have h104 := lws_big ent hlt hm
    rcases hW2 with ⟨hp, _⟩ | ⟨_, h⟩
    · exact absurd hp hm
    · refine ⟨by omega, ?_⟩
      have hv0 : (writes e.cpu.mem (W1 e m a ++ lwW m a)).read64 (rawL a (dp m a) + 0x0) =
          ofN (sz m a) - (rawL a (dp m a) - ofN a.work) := by
        rw [Ssz.RISCV64.Mem.writes_append]
        exact Ssz.RISCV64.Mem.writes_read64_at _ [] [] _ _ (fun w hw => absurd hw List.not_mem_nil)
      have hv1 : ofN (sz m a) - (rawL a (dp m a) - ofN a.work) = ofN (lws m a) := by
        rw [hL, sub_ofN (by omega) (by omega), sub_ofN (by omega) (by omega)]; rfl
      rw [eL0, hv1] at hv0
      rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ M (fun _ => rfl), hM, h, hv0, toNat_of (by omega)]
  · apply Ssz.Proofs.Reference.Frame.u64At_same (m := m)
    intro i hi
    obtain ⟨hw, ht⟩ := ws_byte ent hi
    show M.read8 _ = m _
    rw [hM, Ssz.RISCV64.Mem.writes_append]
    rw [writes_read8_keep (fun w hw' j hj he => by
      have h1 := (w2W w hw' j hj).2.2
      rw [← he, ht] at h1
      omega), writes_keep_stack (w1_stack adm hb) (wr_notStack adm hw), adm.memory]

theorem atL0 (ent : entry m a) {W : List (Addr × Addr)} {u : CPU}
    (stu : St Tr e.base e.cpu 0x14b0 W (viewL e m a) u) (M : MemOk b e m a u.mem) :
    AtL b e m a (leafLoop (leafF m a) (lo m a) (mm m a) 0 (Fm m a u.mem) (Hm m a u.mem)) 0 u := by
  have e25 : (ofN a.work + 0x8 : Addr) = ofN (a.work + 8) := by rw [BitVec.ofNat_add]; rfl
  refine ⟨stu.pc, ⟨stu.known 2 _ rfl, stu.frame 8 rfl, stu.frame 27 rfl, stu.known 9 _ rfl, stu.known 18 _ rfl,
    stu.known 19 _ rfl, stu.known 20 _ rfl, stu.known 21 _ rfl, stu.known 22 _ rfl, stu.known 23 _ rfl,
    (stu.known 25 _ rfl).trans e25, (stu.known 26 _ rfl).trans (rawH_eq ent)⟩, stu.known 24 _ rfl, M,
    Nat.zero_le _, rfl⟩

/-- **The setup path**: from the test to the loop head. -/
theorem pathSetup (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (hlt : lo m a < cnt m a) {s : CPU}
    (st : St Tr e.base e.cpu 0x143c (enterWrites e.cpu) (viewB e m a) s) :
    ∃ u A n, Seg e.base e.cpu.mem s 0 u 0 A n [] ∧ (∀ x ∈ A, Q b e m a x) ∧ n ≤ 21 ∧
      AtL b e m a (leafLoop (leafF m a) (lo m a) (mm m a) 0 (Fm m a u.mem) (Hm m a u.mem)) 0 u := by
  obtain ⟨A1, n1, hn1, R1⟩ := capRun ent adm hlt
  obtain ⟨A2, R2⟩ := layA ent adm hb
  by_cases hp : (L m a).mode = modePacked
  · obtain ⟨A3, R3⟩ := layP ent adm hp
    have R := (R1.trans R2).trans R3
    obtain ⟨u, g, stu⟩ := R.1 adm.placed s st
    have M := memOk0 ent adm hb hlt (W2 := []) (Or.inl ⟨hp, rfl⟩) (by rw [stu.mem, List.append_nil]) stu.auth
    exact ⟨u, _, _, g, R.2, by omega, atL0 ent stu M⟩
  · obtain ⟨A3, R3⟩ := layN ent adm hb hlt hp
    have R := (R1.trans R2).trans R3
    obtain ⟨u, g, stu⟩ := R.1 adm.placed s st
    have M := memOk0 ent adm hb hlt (W2 := lwW m a) (Or.inr ⟨hp, rfl⟩) stu.mem stu.auth
    exact ⟨u, _, _, g, R.2, by omega, atL0 ent stu M⟩

end

end Ssz.RISCV64.ssz_subtree_root
