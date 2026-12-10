import SszProofs.RISCV64.ssz_level_leaf.ChildB
import SszProofs.RISCV64.ssz_level_leaf.PackedE
import SszProofs.RISCV64.ssz_level_leaf.ChildE
open Crypto.RISCV64
open Ssz.Contract.LevelLeaf
open Ssz.Layout
open Ssz.Reference (leafChildLevelAt leafChildWorkAt leafChildWorkSize)
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_level_leaf.Listed
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.LeafCall (clArgs lrArgs childOf childLevel_call levelRoot_call RootSetup work_facts)

/-! `ssz_level_leaf`, not packed, at a gap: `ssz_child_level` returned `SSZ_PATH_INTO_GAP`, the test
at 0x3be falls through, four zero stores to `out` (0x3c0 to 0x3cc) and the jump to 0x3ee. -/

namespace Ssz.RISCV64.ssz_level_leaf

set_option maxHeartbeats 1600000

local notation "ofN" => BitVec.ofNat 64

theorem zl_read (M : Memory) (o : Nat) {t : Nat} (ht : t < 32) : (writes M (zl o)).read8 (ofN o + ofN t) = 0 := by
  unfold zl
  simp only [Ssz.RISCV64.Mem.writes_cons, Ssz.RISCV64.Mem.writes_nil]
  exact zero_byte M (ofN o) ht

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {s out : CPU}

/-- From the first call's return at a gap, over the four zero stores, to 0x3ee. -/
theorem toGap (ent : entry m a) (adm : Adm b e m a) (hm : (L m a).mode ≠ Ssz.Layout.modePacked)
    (h : AfterC b e m a s out) :
    ∃ A, RQ Tr e.base out (Q b e m a) 0x3be [] (view1s a (sp1 e) 27) 0x3ee (zl a.out)
      (view1s a (sp1 e) 27) A 6 := by
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun _ _ => Footprint.ok_fetch _ _
  have P := h.post
  have oF : a.out + 32 ≤ 2 ^ 64 := ent.2.2.2.2.2.2.2.2.1.2
  have oA : a.out % 8 = 0 := ent.2.2.2.2.2.2.2.2.1.1
  have zo : ∀ k, k + 8 ≤ 32 → k % 8 = 0 → (ofN a.out + ofN k).toNat % 8 = 0 ∧
      out.mem.canWrite (ofN a.out + ofN k) 8 = true ∧ Q b e m a (.write (ofN a.out + ofN k) .double) := by
    intro k hk hk8
    have wr : ∀ i, i < 8 → writable m a (ofN a.out + ofN k + ofN i) := fun i hi =>
      Or.inl (by unfold Within; rw [word_toNat hk hi oF]; omega)
    refine ⟨by rw [← BitVec.ofNat_add, toNat_of (by omega)]; omega, ?_,
      Footprint.ok_write _ _ (fun i hi _ _ => wr i hi)⟩
    rw [Ssz.RISCV64.Bytes.canWrite_of_auth P.auth]
    exact Ssz.RISCV64.Bytes.canWrite_of_bytes _ _ _ (fun i hi => (adm.writePerm _ (wr i hi)).2)
  obtain ⟨z01, z02, z03⟩ := zo 0 (by omega) rfl
  obtain ⟨z81, z82, z83⟩ := zo 8 (by omega) rfl
  obtain ⟨z161, z162, z163⟩ := zo 16 (by omega) rfl
  obtain ⟨z241, z242, z243⟩ := zo 24 (by omega) rfl
  have q0 : ofN a.out + ofN 0 = ofN a.out + 0x0 := rfl
  have q8 : ofN a.out + ofN 8 = ofN a.out + 0x8 := rfl
  have q16 : ofN a.out + ofN 16 = ofN a.out + 0x10 := rfl
  have q24 : ofN a.out + ofN 24 = ofN a.out + 0x18 := rfl
  rw [q0] at z01 z02 z03; rw [q8] at z81 z82 z83; rw [q16] at z161 z162 z163; rw [q24] at z241 z242 z243
  have B : RQ Tr e.base out (Q b e m a) 0x3be [] (view1s a (sp1 e) 27) 0x3c0 [] (view1s a (sp1 e) 27)
      [.fetch (e.base + ofN 0x3be) 2] 1 :=
    q1 hf (brF (c := .eq) (vx := ofN 27) (vy := 0) at_7e (by imgL) (by decide) rfl rfl (by decide))
  have C := (((((B.trans
    (q2 hf (storeZ at_80 (by imgL) (by decide) rfl z01 z02) z03)).trans
    (q2 hf (storeZ at_84 (by imgL) (by decide) rfl z81 z82) z83)).trans
    (q2 hf (storeZ at_88 (by imgL) (by decide) rfl z161 z162) z163)).trans
    (q2 hf (storeZ at_8c (by imgL) (by decide) rfl z241 z242) z243)).trans
    (q1 hf (jumpR at_90 (by imgL) (by decide) (T := 0x3ee) (by decide))))
  exact ⟨_, RQ.congrW C rfl⟩

/-- The path that is not packed and ends at a gap, from the mode test. -/
theorem pathGap (ent : entry m a) (adm : Adm b e m a) (hb : 128 + 96 ≤ b) (hm : (L m a).mode ≠ Ssz.Layout.modePacked)
    (hg : Ssz.Reference.childGap (D m a) (L m a) (idx m a) = true)
    {s0 : CPU} (st0 : St Tr e.base e.cpu 0x366 (enterWrites e.cpu) (viewM a (sp1 e) (L m a).mode) s0) :
    ∃ u A n cs, Seg e.base e.cpu.mem s0 0 u 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      n ≤ 13 + ssz_child_level.stepBound (fun p => s0.mem.read8 p) (clArgs a) ∧
      (∀ c ∈ cs, c ∈ spec.callees) ∧ AtFin b e m a u := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  obtain ⟨w8, hsz, wF⟩ := work_ge2 ent hm
  have oF : a.out + 32 ≤ 2 ^ 64 := ent.2.2.2.2.2.2.2.2.1.2
  obtain ⟨_, _, _, _, _, _, _, hWk, _, hOL, _, _, lS, _, _, _⟩ := id ent
  obtain ⟨_, hWO, wL, _, _, _⟩ := hWk hm
  obtain ⟨A1, R1⟩ := toChild (b := b) (e := e) ent hm
  obtain ⟨s, g1, st⟩ := R1.1 adm.placed s0 st0
  obtain ⟨out, A2, n2, cs2, g2, q2, hn2, hc2, P, hag⟩ := callChild ent adm hb hm st
  have h : AfterC b e m a s out := ⟨st, P⟩
  have hres := ((childLevel_call ent hm hag).2.1 _ _ P.res).1 hg
  have hst : out.reg 10 = ofN 27 := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_of (by decide)]; exact hres.1
  obtain ⟨A3, R3⟩ := toGap ent adm hm h
  obtain ⟨u, g3, st3⟩ := R3.1 P.placed out (stC h hst)
  have hmc : ssz_child_level.stepBound (mcOf s) (clArgs a) = ssz_child_level.stepBound (fun p => s0.mem.read8 p) (clArgs a) := by
    have : s.mem = s0.mem := by rw [st.mem, st0.mem]
    unfold mcOf; rw [this]
  have au := LocalCallL.Auth.trans P.auth st3.auth
  have mem3 : u.mem = writes out.mem (zl a.out) := st3.mem
  have kz : ∀ p, ¬Within a.out 32 p → u.mem.read8 p = out.mem.read8 p := by
    intro p hp
    rw [mem3]
    apply writes_read8_keep
    intro w hw i hi he
    exact hp (by rw [he]; exact zl_out oF hw hi)
  have chgU : Chg b e (writable m a) m u.mem := by
    rw [mem3]
    exact Chg.writesW P.chg (fun w hw i hi => Or.inr (Or.inl (zl_out oF hw hi)))
  have lF : a.level + 96 ≤ 2 ^ 64 := ent.2.2.2.1
  have wk : ∀ o, o = 64 ∨ o = 72 → ∀ i, i < 8 → u.mem.read8 (addr (a.level + o + i)) = out.mem.read8 (addr (a.level + o + i)) := by
    intro o ho i hi
    have hp : Within a.level 96 (addr (a.level + o + i)) := by
      unfold Within addr; rw [toNat_of (by omega)]; omega
    refine kz _ (fun hw => ?_)
    unfold Apart levelSize at hOL
    unfold Within at hw hp; omega
  have hold : ∀ o v, (o = 64 ∨ o = 72) → HoldsU64 (fun p => out.mem.read8 p) (a.level + o) v →
      HoldsU64 (fun p => u.mem.read8 p) (a.level + o) v := fun o v ho hv =>
    ⟨hv.1, (Ssz.Proofs.Reference.Frame.u64At_same (m := fun p => out.mem.read8 p) (fun i hi => wk o ho i hi)).trans hv.2⟩
  refine ⟨u, A1 ++ A2 ++ A3, 6 + n2 + 6, [] ++ cs2 ++ [], (g1.trans g2).trans (Seg.lift P.auth g3), ?_, ?_, ?_,
    ⟨st3.pc, st3.known 2 _ rfl, ?_, ?_, ?_, ?_, ?_, chgU, ?_⟩⟩
  · intro x hx
    simp only [List.mem_append] at hx
    rcases hx with (hx | hx) | hx
    · exact R1.2 x hx
    · exact q2 x hx
    · exact R3.2 x hx
  · have := hmc; omega
  · intro c hc
    simp only [List.mem_append, List.nil_append] at hc
    rcases hc with hc | hc
    · exact hc2 c hc
    · exact absurd hc List.not_mem_nil
  · rw [st3.frame 8 rfl, P.saved 8 (by decide), st.frame 8 rfl]
  · rw [st3.frame 27 rfl, P.saved 27 (by decide), st.frame 27 rfl]
  · intro k hk
    rw [← slotsS adm (by omega) st.mem hk]
    refine Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => ?_)
    have hfr := frame_slot adm (by omega) hk hi
    rw [kz _ ?_, P.fkeep _ hfr]
    intro hw
    exact (adm.stackApart _ (frame_stack (show 96 ≤ b by omega) hfr)).2.2 (Or.inl hw)
  · exact au
  · exact placed_of_chg adm au chgU
  · refine ⟨rfl, ?_, ?_, ?_, fun _ => ?_⟩
    · rw [Ssz.Reference.leafRoot_of_gap _ _ _ _ _ hm hg]
      rw [rootAt_eq_of (f := fun _ => 0) (fun t ht => ?_)]
      · rfl
      · unfold byteAt
        beta_reduce
        rw [show addr (a.out + t) = ofN a.out + ofN t from BitVec.ofNat_add _ _, mem3]
        rw [zl_read _ _ ht]; rfl
    · have := hold 64 _ (Or.inl rfl) hres.2.2.1
      simp only [if_neg hm]; exact this
    · have := hold 72 _ (Or.inr rfl) hres.2.2.2
      simp only [if_neg hm]; exact this
    · apply Ssz.Proofs.Reference.Frame.u64At_same (m := m)
      intro i hi
      have hw8 : Within a.work (workSize m a.work) (addr (a.work + i)) :=
        Ssz.Proofs.Reference.Frame.within_addr _ _ _ (by omega) (by omega)
      have hs8 : Within a.work 8 (addr (a.work + i)) :=
        Ssz.Proofs.Reference.Frame.within_addr _ _ _ hi (by omega)
      have ns : ¬Machine.stack b e (addr (a.work + i)) := fun hst => (adm.stackApart _ hst).2.2
        (Or.inr (Or.inl ⟨hm, hw8⟩))
      show u.mem.read8 _ = m _
      rw [kz _ (fun hw => by unfold Apart at hWO; unfold Within at hw hs8; omega)]
      have hs8' := hs8
      unfold Apart levelSize at wL
      unfold Within at hs8'
      refine keepC adm hb h ns ?_
      intro hc
      rcases hc with hc | hc
      · unfold Within at hc; omega
      · unfold Ssz.Contract.L0.walkBytes Within at hc; omega

end

end Ssz.RISCV64.ssz_level_leaf
