import SszProofs.RISCV64.ssz_subtree_root.CallH
import SszProofs.RISCV64.MerkleRec

/-! `ssz_subtree_root`: the call of `ssz_level_leaf` at offset 0x14c4 (`leafCall`), from the
leaf's `EqualAt` (the hypothesis of the joint induction) through `callStep`. Leaf `lo + k` lands in
`h`; the loops keep their memory state, the frame and the frontier. -/

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.Reference (subtreeOwnBytes subtreeSlotAt subtreeNodeAt subtreeLeafWorkAt subtreeLeafWorkSize subtreeLeaves
  valueLevel leafRoot)
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg)
open Ssz.Proofs.Reference.Frame (AgreeOn sameBytes_of_agree within_addr)
open Ssz.Proofs.Reference.CallSite (L0Agree)
open Ssz.Proofs.Reference.CallSite.SubtreeCall (LeafSetup leafArgs levelLeaf_call)
open Ssz.Proofs.Reference.CallSite.Bounds (leafSteps)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The leaf's `EqualAt` at every call memory that keeps the descriptor (the joint induction). -/
def LeafEq (b : Nat) (m : Bytes) (a : Args) : Prop :=
  ∀ mc (ac : Ssz.Contract.LevelLeaf.Args), Ssz.Contract.LevelLeaf.entry mc ac → ac.desc = a.desc →
    ac.node = a.node → AgreeOn (descriptorBytes m a.desc) m mc →
    EqualAt Ssz.Contract.LevelLeaf.spec .riscv64 sbLeaf (Leaf.machine (b - 128)) mc ac

/-- The bytes a leaf call writes, bounded. -/
def Lw (m : Bytes) (a : Args) (p : Address) : Prop :=
  Within (hN m a) 32 p ∨ Within (lw m a) (lws m a) p ∨ walkBytes a.level p ∨ shaInput m a.ctx p

theorem x_frame (big : 128 ≤ (e.cpu.reg 2).toNat) {p : Address} (h : Within (sp1 e).toNat 8 p) : Frame e 128 p := by
  have h1 := sp1_toNat (e := e) big
  unfold Within at h
  unfold Frame
  rw [h1] at h
  generalize e.cpu.reg 2 = S at big h h1
  constructor <;> bv_omega

theorem lw_level (ent : entry m a) {p : Address} (h : Within a.level 64 p) : ¬Lw m a p := by
  have LY := lay ent
  have eS : sz m a = workSize m a.work := rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12, -, -, -, -, -, h18, -⟩ := ent
  have s2 := h18.2.2.1
  unfold Lw shaInput walkBytes
  unfold Apart Within levelSize at *
  intro hw
  rcases hw with hw | hw | hw | hw <;> omega

theorem lw_fr (ent : entry m a) {i : Nat} (hi : i ≤ dp m a) {p : Address} (h : Within (fr a i) 32 p) : ¬Lw m a p := by
  have LY := lay ent
  have eS : sz m a = workSize m a.work := rfl
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12, -, -, -, h16, -⟩ := ent
  have s1 := h16.2.2.1
  have e1 : fr a i = a.work + 8 + 32 * i := rfl
  unfold Lw shaInput walkBytes
  unfold Apart Within levelSize at *
  intro hw
  rcases hw with hw | hw | hw | hw <;> omega

/-- **The leaf call.** -/
theorem leafCall (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (eqL : LeafEq b m a) {s : CPU} {k : Nat}
    (pc : s.pc = e.base + ofN 0x14c4) (R9 : Regs9 e m a s) (M : MemOk b e m a s.mem) (hk : k < mm m a)
    (r10 : s.reg 10 = ofN a.ctx) (r11 : s.reg 11 = ofN a.level) (r12 : s.reg 12 = sp1 e)
    (r13 : s.reg 13 = ofN (lw m a)) (r14 : s.reg 14 = ofN (hN m a))
    (idx : s.mem.read64 (sp1 e + 0x0) = ofN (lo m a + k)) :
    ∃ out A n cs, Seg e.base e.cpu.mem s 0 out 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      n ≤ 1 + leafSteps consts KK (lvS m a) ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧ HPost b e m a s out ∧
      rootAt (fun p => out.mem.read8 p) (hN m a) = leafRoot (D m a) m (valueFuel (D m a)) (L m a) (lo m a + k) := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have LY := lay ent
  have F := facts ent adm
  have eS : sz m a = workSize m a.work := rfl
  have hx1 := sp1_toNat (e := e) big
  have hag := l0agree ent adm M.chg
  have hl64 := level64 ent adm M.chg
  have hkk : lo m a + k < cnt m a := Ssz.Proofs.Reference.CallSite.subtreeLeaves_lt hk
  have hcL := F.cntLt
  have hS : LeafSetup m (fun p => s.mem.read8 p) a (sp1 e).toNat k := by
    refine ⟨fun p hr hw => keepR adm M.chg hr hw, M.walk, by rw [hx1]; have := F.spA; omega,
      by unfold Fits; rw [hx1]; have := F.sp; omega, ?_, ?_, hk, M.lwSize⟩
    · apply apart_of_disj (by omega) (by omega) (by rw [hx1]; have := F.sp; omega) (by omega)
      intro p h1 h2
      exact wr_notStack adm (Or.inr (Or.inl h2)) (frame_stack (by omega) (x_frame big h1))
    · refine ⟨by omega, ?_⟩
      rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ s.mem (fun _ => rfl), BitVec.ofNat_toNat, BitVec.setWidth_eq,
        ← addZ (sp1 e), idx, toNat_of (by omega)]
  obtain ⟨hE, hres, hRd, hWr⟩ := levelLeaf_call ent hS
  have hD : AgreeOn (descriptorBytes m a.desc) m (fun p => s.mem.read8 p) := hag.desc
  have eq := eqL _ _ hE rfl rfl hD
  have hsp : (sp1 e) = ofN (sp1 e).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨out, A, n, cs, seg, ok, hn, hc, P⟩ := callStep (bc := b - 128) eq adm M.auth pc Listed.at_b4 (by imgS)
    (by decide) (by decide) (fun _ => rfl) M.chg (R9.sp.trans sp1_eq) (by omega) (by decide)
    (Ssz.RISCV64.ssz_level_root.argRegs5 r10 r11 (by rw [r12]; exact hsp) r13 r14)
    (by
      intro y hy
      simp only [Leaf.args, leafArgs, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with h' | h' | h' | h' | h' <;> rw [h']
      · have := F.cF; omega
      · have := F.lF; omega
      · exact (sp1 e).isLt
      · show lw m a < 2 ^ 64; omega
      · show hN m a < 2 ^ 64; omega)
    (by simp only [Leaf.args, List.length_cons, List.length_nil]; omega)
    (fun p hp => by
      rcases hRd p hp with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr (x_frame big h')))
    hWr
  -- the leaf's writable bytes are bounded
  have hmode : (Ssz.Contract.LevelLeaf.L (fun p => s.mem.read8 p) (leafArgs m a (sp1 e).toNat)).mode = (L m a).mode := by
    show u64At (fun p => s.mem.read8 p) a.level = u64At m a.level
    exact Ssz.Proofs.Reference.Frame.u64At_same (Ssz.Proofs.Reference.Frame.sb_sub hl64 (Nat.le_refl _) (by omega))
  have wsub : ∀ p, Ssz.Contract.LevelLeaf.writable (fun p => s.mem.read8 p) (leafArgs m a (sp1 e).toNat) p → Lw m a p := by
    intro p hp
    rcases hp with hp | ⟨hm, hp⟩ | hp | hp
    · exact Or.inl hp
    · rw [hmode] at hm
      have hws : workSize (fun p => s.mem.read8 p) (lw m a) = lws m a := (M.lwSize hm).2
      have hp' : Within (lw m a) (workSize (fun p => s.mem.read8 p) (lw m a)) p := hp
      rw [hws] at hp'
      exact Or.inr (Or.inl hp')
    · exact Or.inr (Or.inr (Or.inl hp))
    · have hp' : shaInput (fun p => s.mem.read8 p) a.ctx p := hp
      rw [Ssz.Proofs.Reference.CallSite.shaInput_agree hag] at hp'
      exact Or.inr (Or.inr (Or.inr hp'))
  have keep : ∀ p, ¬Lw m a p → ¬Machine.stack b e p → out.mem.read8 p = s.mem.read8 p := by
    intro p hw hs
    exact P.keep p (fun h => hw (wsub p h)) (fun hcs => hs (cstack_stack (by omega) hcs))
  have fk : ∀ p, Frame e 128 p → out.mem.read8 p = s.mem.read8 p := fun p hp => P.fkeep p hp
  obtain ⟨-, rroot, rwalk, r5⟩ := hres _ _ P.res
  have hsteps : sbLeaf (fun p => s.mem.read8 p) (leafArgs m a (sp1 e).toNat) = leafSteps consts KK (lvS m a) := by
    show leafSteps consts KK (Ssz.Proofs.Reference.CallSite.Measure.levelsOf (descriptorAt (fun p => s.mem.read8 p) a.desc)
      a.node) = leafSteps consts KK (Ssz.Proofs.Reference.CallSite.Measure.levelsOf (descriptorAt m a.desc) a.node)
    rw [levelsOf_agree ent.1.1 hD]
  refine ⟨out, A, n, cs, seg, ok, by rw [← hsteps]; exact hn, ?_, ⟨P.pc, P.saved, R9.post P.sp P.saved,
    ⟨P.auth, P.chg, ?_, ?_, ?_, ?_, ?_⟩, fk, ?_⟩, rroot⟩
  · intro c hcs
    rcases hc c hcs with h' | h'
    · rw [h', name_leaf]; exact (by decide : "ssz_level_leaf" ∈ spec.callees)
    · exact (by decide : ∀ c ∈ Ssz.Contract.LevelLeaf.spec.callees, c ∈ spec.callees) c h'
  · intro k hk
    rw [← M.slots k hk]
    exact Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => fk _ (slot_frame big hk hi))
  · rw [← M.lwSlot]
    exact Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => fk _ (loc_frame big 0x10 (by decide) hi))
  · apply rwalk
    intro i hi
    have lF := F.lF
    have hw : Within a.level 64 (addr (a.level + i)) := within_addr _ _ _ hi (by omega)
    exact keep _ (lw_level ent hw) (rd_notStack adm (Or.inr (Or.inl (by unfold Within levelSize at *; omega))))
  · intro hm
    have hlw := M.lwSize hm
    refine ⟨hlw.1, ?_⟩
    exact (r5 hm).trans hlw.2
  · refine Eq.trans (Ssz.Proofs.Reference.Frame.u64At_same (m := fun p => s.mem.read8 p) (fun i hi => ?_)) M.wsize
    obtain ⟨hw, ht⟩ := ws_byte ent hi
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12, -, -, -, h16, -⟩ := id ent
    have s1 := h16.2.2.1
    refine keep _ (fun hh => ?_) (wr_notStack adm hw)
    unfold Lw shaInput walkBytes Within at hh; rw [ht] at hh
    unfold Apart at s1 h12; unfold levelSize at h12
    rcases hh with hh | hh | hh | hh <;> omega
  · intro i hi
    apply Ssz.Proofs.Reference.Frame.rootAt_same (m := fun p => s.mem.read8 p)
    intro j hj
    have e1 : fr a i = a.work + 8 + 32 * i := rfl
    have hw : Within (fr a i) 32 (addr (fr a i + j)) := within_addr _ _ _ hj (by omega)
    exact keep _ (lw_fr ent hi hw) (wr_notStack adm (inWork ent (by omega) (by omega) hw))

end

end Ssz.RISCV64.ssz_subtree_root
