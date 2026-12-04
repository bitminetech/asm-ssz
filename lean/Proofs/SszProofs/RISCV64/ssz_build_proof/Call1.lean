import SszProofs.RISCV64.ssz_build_proof.Call
import SszProofs.RISCV64.ssz_value_level.Main
import SszProofs.Reference.CallSiteBuildProof2

/-! `ssz_build_proof`: the call of `ssz_value_level` at 0x1946 (each pass), from the state that
`slotRun` reaches, as one segment (`call1`). -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt routineBase Routine)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeName)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (Setup ctxOf vlArgs valueLevel_call)

open Ssz.Reference (topSlotRef valueLevel)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

theorem nSsz_eq (hv : DescriptorValid m a.type) :
    (((descriptorAt m a.type).node? (descriptorAt m a.type).root).getD default).sszSize = nSsz m a := by
  have hr := hv.2.2.2.2.2.2.2.1
  simp only [Descriptor.node?, if_pos hr, Option.getD_some]; rfl

theorem fvB_toNat (m : Bytes) (a : Args) :
    (fvB m a).toNat = if nSsz m a ≠ 0 then formPlace else formTop := by
  have hl : nSsz m a < 2 ^ 64 := u64_lt _ _
  unfold fvB
  by_cases h0 : nSsz m a = 0
  · rw [if_pos (by rw [h0]; decide), if_neg (by rw [h0]; decide)]; rfl
  · rw [if_neg (by rw [toNat_of hl]; show ¬nSsz m a < 1; omega), if_pos h0]; rfl

theorem nodeAddr_eq : (descriptorAt m a.type).nodeAddr (descriptorAt m a.type).root = nd m a := by
  unfold Descriptor.nodeAddr nd nOff rootI; simp only [descriptorAt, nodeStride]

theorem big_root (hv : DescriptorValid m a.type) (hbig : ¬scr m a < nScr m a) :
    ¬scratchSize m a.scratch < (rootNode m a.type).scratch := by
  have := need_eq hv
  unfold scratchNeed at this
  rw [this]; exact hbig

theorem nd_lt (hv : DescriptorValid m a.type) : nd m a < 2 ^ 64 := by
  obtain ⟨tA, tF, no, -, hr, hnc, s48⟩ := desc_facts hv
  have : 72 * rootI m a + 72 ≤ 72 * u64At m (a.type + 16) := by omega
  unfold nd; omega

/-- The slot that TOP_SLOT wrote at `sp`. -/
theorem slotTop (ent : entry m a) (adm : Adm b e m a) (hb : 192 ≤ b) (M : Memory) :
    slotAt (fun p => (writes M (slotWB e m a)).read8 p) (sp1 e).toNat = topSlotRef m a.type a.value := by
  have F := facts ent adm
  have hv := ent.1.1
  have big : b ≤ (e.cpu.reg 2).toNat := by have := F.sp; omega
  have h1 := sp1_toNat (e := e) (by omega)
  have hw := ssz_hash_tree_root.slot_words M [] (sp1 e) (ofN a.value) (ofN a.value) (fvB m a)
    (by rw [h1]; have := F.sp; omega)
  simp only [List.nil_append] at hw
  have hvl : a.value < 2 ^ 64 := F.vF
  unfold slotAt slotP slotB slotForm topSlotRef
  rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ (writes M (slotWB e m a)) (fun _ => rfl) (sp1 e).toNat,
    Ssz.RISCV64.ContractBridge.u64At_read64 _ (writes M (slotWB e m a)) (fun _ => rfl) ((sp1 e).toNat + 8),
    Ssz.RISCV64.ContractBridge.u64At_read64 _ (writes M (slotWB e m a)) (fun _ => rfl) ((sp1 e).toNat + 16)]
  unfold slotWB
  rw [hw.1, hw.2.1, hw.2.2, toNat_of hvl, fvB_toNat, ← nSsz_eq hv]

/-- A byte of the scratch at or after `scratch + 160` is a `CallW` byte. -/
theorem callW_scr (ent : entry m a) {x n : Nat} (h1 : a.scratch + 160 ≤ x)
    (h2 : x + n ≤ a.scratch + scratchSize m a.scratch) {p : Address} (hp : Within x n p) : CallW m a p := by
  obtain ⟨-, -, ⟨-, s8, sF⟩, ⟨-, b24, bF⟩, hBS, -⟩ := ent
  unfold Within at hp
  refine ⟨Or.inr (by unfold scratchBytes Within; omega), ?_, ?_, ?_⟩
  · unfold InCtx Within; omega
  · unfold Within; omega
  · unfold Within; unfold Apart at hBS; omega

/-- A byte of a branch node is a `CallW` byte. -/
theorem callW_br (ent : entry m a) (hs : 144 ≤ scr m a) {o : Nat} (h1 : a.branch + 24 ≤ o)
    (h2 : o + 32 ≤ a.branch + branchSize m a.branch) {p : Address} (hp : Within o 32 p) : CallW m a p := by
  obtain ⟨-, -, ⟨-, s8, sF⟩, ⟨-, b24, bF⟩, hBS, -⟩ := ent
  unfold Within at hp
  unfold Apart at hBS
  unfold scratchSize at s8 hBS
  unfold scr at hs
  refine ⟨Or.inl (by unfold Within; omega), ?_, ?_, ?_⟩
  · unfold InCtx Within; omega
  · unfold Within; omega
  · unfold Within; omega

/-- A byte of the `sha` data (64 bytes at `scratch + 32`) is a `CallW` byte. -/
theorem callW_sha (ent : entry m a) (hs : 144 ≤ scr m a) {p : Address} (hp : Within (a.scratch + 32) 64 p) :
    CallW m a p := by
  obtain ⟨-, -, ⟨-, s8, sF⟩, ⟨-, b24, bF⟩, hBS, -⟩ := ent
  unfold Within at hp
  unfold scr at hs
  refine ⟨Or.inr (by unfold scratchBytes Within scratchSize; omega), ?_, ?_, ?_⟩
  · unfold InCtx Within; omega
  · unfold Within; omega
  · unfold Within; unfold Apart scratchSize at hBS; omega

/-- The zero roots that a call memory with `Inv` names are image bytes. -/
theorem zero_image (adm : Adm b e m a) {M : Memory} (inv : Inv b e m a M) {p : Address}
    (h : Within (ctxZero (fun p => M.read8 p) (ctxOf a)) (65 * 32) p) : Machine.image e p := by
  have hz : ctxZero (fun p => M.read8 p) (ctxOf a) = (ssz_hash_tree_root.zv e.base).toNat := by
    unfold ctxZero ctxOf scrCtx
    rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega, inv.ctx.zero, zvB_eq]
  rw [hz] at h
  exact ssz_hash_tree_root.zt_image adm h

/-- The call of `ssz_value_level`, as one segment. -/
theorem call1 (ent : entry m a) (adm : Adm b e m a) (hb : 192 ≤ b) (hbig : ¬scr m a < nScr m a) {P : Nat}
    {u s : CPU} (h : At30 b e m a P u) (st : St Tr e.base u 0x1946 (slotWB e m a) (viewV m a e) s) :
    ∃ out A n cs, Seg e.base e.cpu.mem s 0 out 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      n ≤ 1 + 320 ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧
      Post Ssz.Contract.ValueLevel.spec b e (writable m a) m 192 0 (fun p => s.mem.read8 p)
        (vlArgs m a (sp1 e).toNat) s out ∧ Inv b e m a out.mem ∧
      (∀ p, out.mem.read8 p ≠ s.mem.read8 p → Within (a.scratch + 160) 96 p) ∧
      HoldsLevel (fun p => out.mem.read8 p) (a.scratch + scrLevel)
        (valueLevel (descriptorAt m a.type) m (descriptorAt m a.type).root
          (Ssz.Proofs.Reference.MerkleLinks.topSlot m a.type a.value)) := by
  have F := facts ent adm
  have hv := ent.1.1
  have hs := big_scr hv hbig
  have sF := F.sF
  have big : b ≤ (e.cpu.reg 2).toNat := by have := F.sp; omega
  have h1 := sp1_toNat (e := e) (by omega)
  have hsm : s.mem = writes u.mem (slotWB e m a) := st.mem
  have inv : Inv b e m a s.mem := by
    rw [hsm]
    refine h.inv.frame ent adm hb (by omega) fun w hw => ?_
    simp only [slotWB, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨0, by omega, rfl⟩
    · exact ⟨8, by omega, rfl⟩
    · exact ⟨16, by omega, rfl⟩
  have chg : Chg b e (writable m a) m s.mem := by
    rw [hsm]; exact Chg.writesW h.chg fun w hw i hi => Or.inl (slotWB_stack adm hb w hw i hi)
  have auth : Auth e.cpu.mem s.mem := LocalCallL.Auth.trans h.auth st.auth
  have hSet := inv.setup ent adm hbig
  have hslot : slotAt (fun p => s.mem.read8 p) (sp1 e).toNat = topSlotRef m a.type a.value := by
    rw [hsm]; exact slotTop ent adm hb u.mem
  have spA := F.spA
  have spR := F.sp
  have slotStk : ∀ p, Within (sp1 e).toNat 32 p → Machine.stack b e p := fun p hp =>
    frame_stack (by omega) (frame_in (by omega) (j := 0) (n := 32) (by omega) (by rw [Nat.add_zero]; exact hp))
  have sA := F.sA
  obtain ⟨hE, hres, hRd, hWr⟩ := valueLevel_call (slot := (sp1 e).toNat) ent hSet (big_root hv hbig) (by rw [h1]; omega)
    (by unfold Fits; rw [h1]; omega)
    (by
      apply apart_of_disj (by omega) (by omega) (by rw [h1]; omega) sF
      intro p h1' h2'
      exact (adm.stackApart p (slotStk p h1')).2.2 (Or.inr h2'))
    hslot
  have eqV : EqualAt Ssz.Contract.ValueLevel.spec .riscv64 ssz_value_level.stepBound
      (MachineL.machine Image.ssz_value_level ssz_value_level.args ssz_value_level.bound
        Ssz.Contract.ValueLevel.spec.readable Ssz.Contract.ValueLevel.spec.writable) (fun p => s.mem.read8 p)
      (vlArgs m a (sp1 e).toNat) :=
    (MachineL.equal_iff _ _ _ _).mp ssz_value_level.equal _ _ hE
  have ndF := nd_lt hv
  have hsp : sp1 e = ofN (sp1 e).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨out, A, n, cs, seg, ok, hn, hc, P, inv', hch⟩ := callB eqV ent adm hb (by omega) auth st.pc Listed.at_c6
    (by imgB) (by decide) (by decide) (fun _ => rfl) chg (st.known 2 _ rfl)
    (by unfold ssz_value_level.bound; omega)
    (ssz_hash_tree_root.argRegs4 (by rw [st.known 10 _ rfl]; rfl)
      (by rw [st.known 11 _ rfl]; show ofN (nd m a) = ofN ((descriptorAt m a.type).nodeAddr (descriptorAt m a.type).root)
          rw [nodeAddr_eq])
      (by rw [st.known 12 _ rfl]; exact hsp) (by rw [st.known 13 _ rfl]; rfl))
    (by
      intro x hx
      simp only [ssz_value_level.args, vlArgs, ctxOf, scrCtx, scrLevel, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with h | h | h | h <;> rw [h]
      · omega
      · rw [nodeAddr_eq]; exact ndF
      · exact (sp1 e).isLt
      · omega)
    (by simp only [ssz_value_level.args, List.length_cons, List.length_nil]; omega)
    (fun p hp => by
      rcases hRd p hp with h | h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl (frame_in (by omega) (j := 0) (n := 32) (by omega)
          (by rw [Nat.add_zero]; exact h))))
      · exact Or.inr (Or.inr (Or.inr (zero_image adm inv h))))
    (fun p hp => callW_scr ent (x := a.scratch + scrLevel) (n := levelSize) (by unfold scrLevel; omega)
      (by unfold scrLevel levelSize; unfold scr at hs; unfold scratchSize; omega) hp)
    inv
  refine ⟨out, A, n, cs, seg, ok, hn, ?_, P, inv', ?_, (hres _ _ P.res).2⟩
  · intro c hcs
    rcases hc c hcs with h | h
    · rw [h, ssz_hash_tree_root.name_value]; exact (by decide : "ssz_value_level" ∈ spec.callees)
    · exact absurd h (by simp [Ssz.Contract.ValueLevel.spec])
  · intro p hp
    rcases hch p hp with h | h
    · exact h
    · exfalso; unfold CStack at h; have : ssz_value_level.bound = 0 := rfl; omega

end

end Ssz.RISCV64.ssz_build_proof
