import SszProofs.RISCV64.ssz_level_root.Pre
import SszProofs.Reference.CallSiteLevelRoot2
import SszProofs.Reference.SubtreeContract

/-! `ssz_level_root` at its call of `ssz_subtree_root` (offset 0x13c2): the state of the
call, the call memory as a `RangeSetup` of the call-site lemma, and the callee's arguments
in the argument registers. -/

namespace Ssz.RISCV64.ssz_level_root

open Crypto.RISCV64
open Ssz.Contract.LevelRoot
open Ssz.Layout
open Ssz.Reference (subtreeOwnBytes)
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites)
open Ssz.Proofs.Reference.CallSite.LevelRootCall (RangeSetup stArgs)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The frame's new `sp`. -/
abbrev sp1 (e : Env) : Addr := e.cpu.reg 2 + -(ofN 144)

theorem sp1_toNat (big : 144 ≤ (e.cpu.reg 2).toNat) : (sp1 e).toNat = (e.cpu.reg 2).toNat - 144 := by
  unfold sp1; generalize e.cpu.reg 2 = S at big; bv_omega

theorem sp1_eq : sp1 e = e.cpu.reg 2 - ofN 144 := by unfold sp1; bv_omega

/-- The entry state is the start of `pre`. -/
theorem st0 (ent : entry m a) (adm : Adm b e m a) : St Tr e.base e.cpu 0x1390 [] (view0 a e.cpu) e.cpu := by
  have F := facts ent adm
  refine ⟨adm.pc, rfl, Ssz.RISCV64.Bytes.Auth.refl _, fun _ _ => rfl, ?_⟩
  intro x v hx
  have := regsOf_weaken (R := fun x => some (e.cpu.reg x)) (l := [(0, 0), (2, e.cpu.reg 2), (9, e.cpu.reg 9),
      (18, e.cpu.reg 18), (19, e.cpu.reg 19), (20, e.cpu.reg 20),
      (10, ofN a.ctx), (11, ofN a.level), (12, ofN a.work), (13, ofN a.out)]) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨⟨by decide, by simp [CPU.reg]⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
      ⟨by decide, rfl⟩, ⟨by decide, by rw [← F.r10]; rfl⟩, ⟨by decide, by rw [← F.r11]; rfl⟩,
      ⟨by decide, by rw [← F.r12]; rfl⟩, ⟨by decide, by rw [← F.r13]; rfl⟩⟩) x v hx
  simpa using this

/-- The run to the call. -/
theorem toCall (ent : entry m a) (adm : Adm b e m a) (hb : 144 ≤ b) :
    ∃ s A, Seg e.base e.cpu.mem e.cpu 0 s 0 A 24 [] ∧ (∀ x ∈ A, Q b e m a x) ∧
      St Tr e.base e.cpu 0x13c2 (W1 e.cpu (L m a).depth) (viewJ a (sp1 e)) s := by
  obtain ⟨A, n, hn, R, hq⟩ := pre ent adm hb
  obtain ⟨s, g, st⟩ := R adm.placed e.cpu (st0 ent adm)
  subst hn
  exact ⟨s, A, g, hq, st⟩

/-- A readable byte keeps its entry value at the call. -/
theorem keep_readable (adm : Adm b e m a) (hb : 144 ≤ b) {d : Nat} {s : CPU}
    (hs : s.mem = writes e.cpu.mem (W1 e.cpu d)) {p : Address} (hp : readable m a p) : s.mem.read8 p = m p := by
  rw [hs, writes_keep_stack (w1_stack adm hb d) (fun h => (adm.stackApart p h).2.1 hp), adm.memory]

theorem keep_writable (adm : Adm b e m a) (hb : 144 ≤ b) {d : Nat} {s : CPU}
    (hs : s.mem = writes e.cpu.mem (W1 e.cpu d)) {p : Address} (hp : writable m a p) : s.mem.read8 p = m p := by
  rw [hs, writes_keep_stack (w1_stack adm hb d) (fun h => (adm.stackApart p h).2.2 hp), adm.memory]

/-- The work area holds at least its size field. -/
theorem work_ge (ent : entry m a) : 72 ≤ workSize m a.work := by
  obtain ⟨⟨hv, _⟩, hL, _, _, ⟨_, hneed, _⟩, _⟩ := ent
  have h := Ssz.Proofs.Reference.SubtreeContract.own_le_need m a.desc a.node hv hL.1.1
  have hneed' : Ssz.Contract.L0.workNeed (descriptorAt m a.desc) a.node ≤ workSize m a.work := hneed
  unfold subtreeOwnBytes at h
  omega

theorem stack_frame_bytes (adm : Adm b e m a) (hb : 144 ≤ b) {j : Nat} (hj : j + 16 ≤ 48) {p : Address}
    (hp : Within ((sp1 e).toNat + j) 16 p) : Machine.stack b e p := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have h1 := sp1_toNat (e := e) (by omega)
  unfold Within at hp
  unfold Machine.stack
  rw [h1] at hp
  generalize e.cpu.reg 2 = S at big hp h1
  constructor <;> bv_omega

theorem frame_of_range (adm : Adm b e m a) (hb : 144 ≤ b) {p : Address}
    (hp : Within (sp1 e).toNat 16 p) : Frame e 144 p := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have h1 := sp1_toNat (e := e) (by omega)
  unfold Within at hp
  unfold Frame
  rw [h1] at hp
  generalize e.cpu.reg 2 = S at big hp h1
  constructor <;> bv_omega

theorem rd_last (M : Memory) (l : List (Addr × Addr)) (a v : Addr) : (writes M (l ++ (a, v) :: [])).read64 a = v :=
  Ssz.RISCV64.Mem.writes_read64_at M l [] a v (fun w hw => absurd hw List.not_mem_nil)

theorem rd_prev (M : Memory) (l : List (Addr × Addr)) (S v v2 : Addr) :
    (writes M (l ++ (S + 0x0, v) :: [(S + 0x8, v2)])).read64 (S + 0x0) = v :=
  Ssz.RISCV64.Mem.writes_read64_at M l _ _ v (by
    intro w hw i hi
    rw [List.mem_singleton] at hw
    subst hw
    show 8 ≤ (S + 0x0 + ofN i - (S + 0x8)).toNat
    have : S + 0x0 + ofN i - (S + 0x8) = ofN i - 8 := by bv_omega
    rw [this]; bv_omega)

/-- The two words of the `Range`. -/
theorem w1_read (c : CPU) (d : Nat) :
    (writes c.mem (W1 c d)).read64 (c.reg 2 + -(ofN 144) + 0x0) = 0 ∧
      (writes c.mem (W1 c d)).read64 (c.reg 2 + -(ofN 144) + 0x8) = ofN d := by
  have hW : W1 c d = enterWrites c ++ (c.reg 2 + -(ofN 144) + 0x0, 0) :: [(c.reg 2 + -(ofN 144) + 0x8, ofN d)] := by
    unfold W1; simp only [List.append_assoc, List.singleton_append]
  have hW2 : W1 c d = (enterWrites c ++ [(c.reg 2 + -(ofN 144) + 0x0, 0)]) ++ (c.reg 2 + -(ofN 144) + 0x8, ofN d) :: [] := by
    unfold W1; rfl
  constructor
  · rw [hW]; exact rd_prev _ _ _ _ _
  · rw [hW2]; exact rd_last _ _ _ _

/-- The call memory is a `RangeSetup`. -/
theorem rangeSetup (ent : entry m a) (adm : Adm b e m a) (hb : 144 ≤ b) {s : CPU}
    (st : St Tr e.base e.cpu 0x13c2 (W1 e.cpu (L m a).depth) (viewJ a (sp1 e)) s) :
    RangeSetup m (fun p => s.mem.read8 p) a (sp1 e).toNat := by
  have F := facts ent adm
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have h1 := sp1_toNat (e := e) (by omega)
  have hw := work_ge ent
  obtain ⟨_, _, _, _, ⟨w8, _, wF⟩, ⟨o8, oF⟩, _⟩ := ent
  unfold Fits at wF oF
  have spA := F.spA
  refine ⟨fun p hp => keep_readable adm hb st.mem hp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    exact keep_writable adm hb st.mem (Or.inr (Or.inl (by unfold Within addr; rw [toNat_of (by omega)]; omega)))
  · rw [h1]; omega
  · show (sp1 e).toNat + 16 ≤ 2 ^ 64
    have := (sp1 e).isLt; rw [h1] at this ⊢; omega
  · apply apart_of_disj (by omega) (by omega) wF (by have := (e.cpu.reg 2).isLt; rw [h1]; omega)
    intro p h1' h2'
    exact (adm.stackApart p (stack_frame_bytes adm hb (j := 0) (by omega) (by rw [Nat.add_zero]; exact h2'))).2.2
      (Or.inr (Or.inl h1'))
  · apply apart_of_disj (by omega) (by omega) oF (by have := (e.cpu.reg 2).isLt; rw [h1]; omega)
    intro p h1' h2'
    exact (adm.stackApart p (stack_frame_bytes adm hb (j := 0) (by omega) (by rw [Nat.add_zero]; exact h2'))).2.2 (Or.inl h1')
  · have h0 : (sp1 e).toNat < 2 ^ 64 := (sp1 e).isLt
    refine ⟨by omega, ?_⟩
    rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ s.mem (fun _ => rfl), BitVec.ofNat_toNat, BitVec.setWidth_eq,
      st.mem, ← add0 (sp1 e), (w1_read e.cpu (L m a).depth).1]
    rfl
  · have hd : (L m a).depth < 2 ^ 64 := u64_lt m _
    refine ⟨hd, ?_⟩
    rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ s.mem (fun _ => rfl), st.mem]
    have e8 : ofN ((sp1 e).toNat + 8) = sp1 e + 8 := by
      rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
    rw [e8, (w1_read e.cpu (L m a).depth).2, toNat_of hd]

end

end Ssz.RISCV64.ssz_level_root
