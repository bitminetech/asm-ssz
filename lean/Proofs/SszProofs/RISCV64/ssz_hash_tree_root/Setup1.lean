import SszProofs.RISCV64.ssz_hash_tree_root.Mem1

/-! `ssz_hash_tree_root`: the memory of the first call meets the call-site lemma's `Setup`, and
its slot holds `topSlotRef`. -/

namespace Ssz.RISCV64.ssz_hash_tree_root

open Crypto.RISCV64
open Ssz.Contract.HashTreeRoot
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.Reference (topSlotRef)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.HashTreeRootCall (Setup ctxOf)

local notation "ofN" => BitVec.ofNat 64

macro "scrAp" : tactic => `(tactic| (simp only [scrW, List.drop_succ_cons, List.drop_zero, List.getElem_cons_zero, List.getElem_cons_succ, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true, List.forall_mem_nil]; all_goals (try and_intros); all_goals (intro j hj; bv_omega)))

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The words of the call memory. -/
structure Words1 (e : Env) (m : Bytes) (a : Args) : Prop where
  nodes : u64At (mc1 e m a) (a.scratch + 96) = (ofN (a.type + nOff m a)).toNat
  fields : u64At (mc1 e m a) (a.scratch + 104) = (ofN (a.type + fOff m a)).toNat
  write : u64At (mc1 e m a) (a.scratch + 112) = 0
  sha : u64At (mc1 e m a) (a.scratch + 128) = a.scratch + 8
  zero : u64At (mc1 e m a) (a.scratch + 136) = (zv e.base).toNat
  sha0 : u64At (mc1 e m a) (a.scratch + 8) = 88
  sha1 : u64At (mc1 e m a) (a.scratch + 16) = 24
  sha2 : u64At (mc1 e m a) (a.scratch + 24) = 64

theorem words1 (adm : Adm b e m a) (hb : 128 ≤ b) (hs : 144 ≤ scr m a) (hF : a.scratch + 144 ≤ 2 ^ 64) :
    Words1 e m a := by
  have hin : ∀ j, 8 ≤ j → j + 8 ≤ 144 → ∀ i < 8, InScr a (ofN (a.scratch + j) + ofN i) :=
    fun j h1 h2 i hi => inScr_of hF h1 h2 rfl hi
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mc1_scr adm hb hs hF 0 (by simp only [scrW, List.length_cons, List.length_nil]; omega) (a.scratch + 96)
      (by simp only [scrW, List.getElem_cons_zero, List.getElem_cons_succ]; addrEqH) (hin 96 (by omega) (by omega))
      (by scrAp)]
    rfl
  · rw [mc1_scr adm hb hs hF 1 (by simp only [scrW, List.length_cons, List.length_nil]; omega) (a.scratch + 104)
      (by simp only [scrW, List.getElem_cons_zero, List.getElem_cons_succ]; addrEqH) (hin 104 (by omega) (by omega))
      (by scrAp)]
    rfl
  · rw [mc1_scr adm hb hs hF 2 (by simp only [scrW, List.length_cons, List.length_nil]; omega) (a.scratch + 112)
      (by simp only [scrW, List.getElem_cons_zero, List.getElem_cons_succ]; addrEqH) (hin 112 (by omega) (by omega))
      (by scrAp)]
    rfl
  · rw [mc1_scr adm hb hs hF 4 (by simp only [scrW, List.length_cons, List.length_nil]; omega) (a.scratch + 128)
      (by simp only [scrW, List.getElem_cons_zero, List.getElem_cons_succ]; addrEqH) (hin 128 (by omega) (by omega))
      (by scrAp)]
    show (ofN (a.scratch + 8)).toNat = _; exact toNat_of (by omega)
  · rw [mc1_scr adm hb hs hF 8 (by simp only [scrW, List.length_cons, List.length_nil]; omega) (a.scratch + 136)
      (by simp only [scrW, List.getElem_cons_zero, List.getElem_cons_succ]; addrEqH) (hin 136 (by omega) (by omega))
      (by scrAp)]
    rfl
  · rw [mc1_scr adm hb hs hF 5 (by simp only [scrW, List.length_cons, List.length_nil]; omega) (a.scratch + 8)
      (by simp only [scrW, List.getElem_cons_zero, List.getElem_cons_succ]; addrEqH) (hin 8 (by omega) (by omega))
      (by scrAp)]
    rfl
  · rw [mc1_scr adm hb hs hF 6 (by simp only [scrW, List.length_cons, List.length_nil]; omega) (a.scratch + 16)
      (by simp only [scrW, List.getElem_cons_zero, List.getElem_cons_succ]; addrEqH) (hin 16 (by omega) (by omega))
      (by scrAp)]
    rfl
  · rw [mc1_scr adm hb hs hF 7 (by simp only [scrW, List.length_cons, List.length_nil]; omega) (a.scratch + 24)
      (by simp only [scrW, List.getElem_cons_zero, List.getElem_cons_succ]; addrEqH) (hin 24 (by omega) (by omega))
      (by scrAp)]
    rfl

/-- A readable byte lies below 2^32 (readable bytes are mapped, and mapped bytes are in RAM). -/
theorem read_low (adm : Adm b e m a) {p : Address} (h : readable m a p) : p.toNat < 0x100000000 := by
  have c := adm.readPerm p h
  have r : e.cpu.mem.allPerm (·.r) p 1 = true := by
    simp only [Arm64.Memory.canRead, Bool.and_eq_true] at c; exact c.1
  have := (Crypto.ARM64.Imported.allPerm_true_iff _ _ p 1).mp r 0 (by omega)
  have hs : (e.cpu.mem.perm p).isSome := by
    rw [BitVec.add_zero] at this
    cases hp : e.cpu.mem.perm p <;> simp_all
  exact (adm.placed.ram p hs).2

/-- `type + fields_offset` stays below 2^64: the last descriptor byte is a readable RAM byte. -/
theorem fo_lt (ent : entry m a) (adm : Adm b e m a) : a.type + fOff m a < 2 ^ 64 := by
  have hv := ent.1.1
  obtain ⟨tA, tF, -, -, -, -, s48⟩ := desc_facts hv
  have hd : descriptorBytes m a.type (ofN (a.type + u64At m a.type - 1)) := by
    unfold descriptorBytes Within; simp only [descriptorAt]; rw [toNat_of (by omega)]; omega
  have hlow := read_low adm (Or.inl hd)
  rw [toNat_of (by omega)] at hlow
  obtain ⟨-, -, -, -, -, -, hff, -⟩ := hv
  simp only [descriptorAt, fieldStride] at hff
  unfold fOff; omega

theorem no_lt {m : Bytes} {a : Args} (hv : DescriptorValid m a.type) : a.type + nOff m a < 2 ^ 64 := by
  obtain ⟨tA, tF, no, -, hr, hnc, s48⟩ := desc_facts hv
  have : 72 * rootI m a + 72 ≤ 72 * u64At m (a.type + 16) := by omega
  omega

/-- A word of TOP_SLOT, read in the call memory. -/
theorem mc1_slot (adm : Adm b e m a) (hb : 128 ≤ b) (i : Nat) (hi : i < (slotW e m a).length) (x : Nat)
    (hx : ((slotW e m a)[i]'hi).1 = ofN x)
    (apart : ∀ w ∈ (slotW e m a).drop (i + 1), ∀ j < 8, 8 ≤ (((slotW e m a)[i]'hi).1 + ofN j - w.1).toNat) :
    u64At (mc1 e m a) x = ((slotW e m a)[i]'hi).2.toNat := by
  rw [Ssz.RISCV64.ContractBridge.u64At_read64 (mc1 e m a) (writes e.cpu.mem (W1 e m a)) (fun _ => rfl)]
  unfold W1
  rw [Ssz.RISCV64.Mem.writes_append, ← hx, ssz_serialize_size.read64_entry _ _ i hi apart]

theorem fv_toNat (m : Bytes) (a : Args) :
    (fv m a).toNat = if nSsz m a ≠ 0 then formPlace else formTop := by
  have hl : nSsz m a < 2 ^ 64 := u64_lt _ _
  unfold fv
  by_cases h0 : nSsz m a = 0
  · rw [if_pos (by rw [h0]; decide), if_neg (by rw [h0]; decide)]; rfl
  · rw [if_neg (by rw [toNat_of hl]; show ¬nSsz m a < 1; omega), if_pos h0]; rfl

theorem ctx1 (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (hbig : ¬scr m a < nScr m a) :
    CtxFor (mc1 e m a) (ctxOf a) a.type := by
  have F := facts ent adm
  have hv := ent.1.1
  have hs := big_scr hv hbig
  have sF := F.sF
  unfold scr at sF hs
  have hF : a.scratch + 144 ≤ 2 ^ 64 := by omega
  have big : b ≤ (e.cpu.reg 2).toNat := by have := F.sp; omega
  have W := words1 adm hb (by unfold scr; omega) hF
  have dAg : AgreeOn (descriptorBytes m a.type) m (mc1 e m a) :=
    fun p hp => mc1_readable ent adm hb (by unfold scr; omega) (Or.inl hp)
  have hS := Ssz.Proofs.Reference.Frame.descSame_of_agree hv dAg
  have nO := no_lt hv
  have fO := fo_lt ent adm
  have hz : ctxZero (mc1 e m a) (ctxOf a) = (zv e.base).toNat := by
    unfold ctxZero ctxOf scrCtx; rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega]; exact W.zero
  have hsha : ctxSha (mc1 e m a) (ctxOf a) = a.scratch + scrSha := by
    unfold ctxSha ctxOf scrCtx scrSha; rw [show a.scratch + 96 + 32 = a.scratch + 128 by omega]; exact W.sha
  have h1 := sp1_toNat (e := e) (by omega)
  have spA := F.spA
  have spR := F.sp
  have slotStk : ∀ p, Within (sp1 e).toNat 32 p → Machine.stack b e p := fun p hp =>
    frame_stack (by omega) (frame_bytes (b := b) (by omega) (j := 0) (n := 32) (by omega) (by rw [Nat.add_zero]; exact hp))
  have sA := F.sA
  refine ⟨by unfold ctxOf scrCtx; omega, by unfold Fits ctxOf scrCtx; omega, ?_, ?_, ?_, ?_, ?_⟩
  · show ctxNodes (mc1 e m a) (ctxOf a) = a.type + (descriptorAt (mc1 e m a) a.type).nodesOffset
    unfold ctxNodes ctxOf scrCtx; rw [W.nodes, toNat_of nO, hS.nodesOffset]; rfl
  · show ctxFields (mc1 e m a) (ctxOf a) = a.type + (descriptorAt (mc1 e m a) a.type).fieldsOffset
    unfold ctxFields ctxOf scrCtx
    rw [show a.scratch + 96 + 8 = a.scratch + 104 by omega, W.fields, toNat_of fO, hS.fieldsOffset]; rfl
  · rw [hsha]; unfold scrSha
    refine ⟨by omega, by unfold Fits; omega, W.sha0, ?_, ?_⟩
    · rw [show a.scratch + 8 + 8 = a.scratch + 16 by omega]; exact W.sha1
    · rw [show a.scratch + 8 + 16 = a.scratch + 24 by omega]; exact W.sha2
  · rw [hz]; exact zt_holds adm (fun p hp => mc1_image adm hb (by unfold scr; omega) hF hp)
  · left; unfold ctxWrite ctxOf scrCtx; rw [show a.scratch + 96 + 16 = a.scratch + 112 by omega]; exact W.write

theorem slot_words (M : Memory) (L : List (Addr × Addr)) (S v0 v1 v2 : Addr) (hS : S.toNat + 24 < 2 ^ 64) :
    (writes M (L ++ [(S + 0x0, v0), (S + 0x8, v1), (S + 0x10, v2)])).read64 (ofN S.toNat) = v0 ∧
    (writes M (L ++ [(S + 0x0, v0), (S + 0x8, v1), (S + 0x10, v2)])).read64 (ofN (S.toNat + 8)) = v1 ∧
    (writes M (L ++ [(S + 0x0, v0), (S + 0x8, v1), (S + 0x10, v2)])).read64 (ofN (S.toNat + 16)) = v2 := by
  have e0 : ofN S.toNat = S + 0x0 := by bv_omega
  have e8 : ofN (S.toNat + 8) = S + 0x8 := by bv_omega
  have e16 : ofN (S.toNat + 16) = S + 0x10 := by bv_omega
  rw [e0, e8, e16]
  refine ⟨?_, ?_, ?_⟩
  · apply Ssz.RISCV64.Mem.writes_read64_at
    intro w hw i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> bv_omega
  · rw [show L ++ [(S + 0x0, v0), (S + 0x8, v1), (S + 0x10, v2)] = (L ++ [(S + 0x0, v0)]) ++ (S + 0x8, v1) ::
      [(S + 0x10, v2)] by simp]
    apply Ssz.RISCV64.Mem.writes_read64_at
    intro w hw i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    subst hw; bv_omega
  · rw [show L ++ [(S + 0x0, v0), (S + 0x8, v1), (S + 0x10, v2)] = (L ++ [(S + 0x0, v0), (S + 0x8, v1)]) ++
      (S + 0x10, v2) :: [] by simp]
    exact Ssz.RISCV64.Mem.writes_read64_at _ _ _ _ _ (fun w hw => absurd hw List.not_mem_nil)

theorem slot1 (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) :
    slotAt (mc1 e m a) (sp1 e).toNat = topSlotRef m a.type a.value := by
  have F := facts ent adm
  have hv := ent.1.1
  have big : b ≤ (e.cpu.reg 2).toNat := by have := F.sp; omega
  have h1 := sp1_toNat (e := e) (by omega)
  have hw := slot_words e.cpu.mem (enterWrites e.cpu ++ scrW e.base m a) (sp1 e) (ofN a.value) (ofN a.value) (fv m a)
    (by rw [h1]; have := F.sp; omega)
  have hvl : a.value < 2 ^ 64 := F.vF
  unfold slotAt slotP slotB slotForm topSlotRef
  rw [Ssz.RISCV64.ContractBridge.u64At_read64 (mc1 e m a) (writes e.cpu.mem (W1 e m a)) (fun _ => rfl) (sp1 e).toNat,
    Ssz.RISCV64.ContractBridge.u64At_read64 (mc1 e m a) (writes e.cpu.mem (W1 e m a)) (fun _ => rfl) ((sp1 e).toNat + 8),
    Ssz.RISCV64.ContractBridge.u64At_read64 (mc1 e m a) (writes e.cpu.mem (W1 e m a)) (fun _ => rfl) ((sp1 e).toNat + 16)]
  unfold W1 slotW
  rw [hw.1, hw.2.1, hw.2.2, toNat_of hvl, fv_toNat, ← nSsz_eq hv]

/-- The call memory meets `Setup`, and its slot holds `topSlotRef`. -/
theorem setup1 (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) (hbig : ¬scr m a < nScr m a) :
    Setup m (mc1 e m a) a (sp1 e).toNat ∧ slotAt (mc1 e m a) (sp1 e).toNat = topSlotRef m a.type a.value := by
  have F := facts ent adm
  have hv := ent.1.1
  have hs := big_scr hv hbig
  have sF := F.sF
  unfold scr at sF hs
  have hF : a.scratch + 144 ≤ 2 ^ 64 := by omega
  have big : b ≤ (e.cpu.reg 2).toNat := by have := F.sp; omega
  have W := words1 adm hb (by unfold scr; omega) hF
  have dAg : AgreeOn (descriptorBytes m a.type) m (mc1 e m a) :=
    fun p hp => mc1_readable ent adm hb (by unfold scr; omega) (Or.inl hp)
  have hS := Ssz.Proofs.Reference.Frame.descSame_of_agree hv dAg
  have nO := no_lt hv
  have fO := fo_lt ent adm
  have hz : ctxZero (mc1 e m a) (ctxOf a) = (zv e.base).toNat := by
    unfold ctxZero ctxOf scrCtx; rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega]; exact W.zero
  have hsha : ctxSha (mc1 e m a) (ctxOf a) = a.scratch + scrSha := by
    unfold ctxSha ctxOf scrCtx scrSha; rw [show a.scratch + 96 + 32 = a.scratch + 128 by omega]; exact W.sha
  have h1 := sp1_toNat (e := e) (by omega)
  have spA := F.spA
  have spR := F.sp
  have slotStk : ∀ p, Within (sp1 e).toNat 32 p → Machine.stack b e p := fun p hp =>
    frame_stack (by omega) (frame_bytes (b := b) (by omega) (j := 0) (n := 32) (by omega) (by rw [Nat.add_zero]; exact hp))
  have sA := F.sA
  refine ⟨⟨fun p hp => mc1_readable ent adm hb (by unfold scr; omega) hp, ctx1 ent adm hb hbig, hsha, ?_, ?_, ?_, ?_, ?_⟩,
    slot1 ent adm hb⟩
  · rw [hz]; exact zt_apart adm (x := a.scratch) (n := scratchSize m a.scratch) (by unfold scratchSize; omega)
      (by unfold scratchSize; omega) (fun p hp => Or.inr hp)
  · rw [hz]; exact zt_apart adm (x := a.root) (n := 32) (by omega) F.rF (fun p hp => Or.inl hp)
  · rw [h1]; omega
  · unfold Fits; rw [h1]; omega
  · apply apart_of_disj (by omega) (by omega) (by rw [h1]; omega) sF
    intro p h1' h2'
    exact (adm.stackApart p (slotStk p h1')).2.2 (Or.inr h2')

end

end Ssz.RISCV64.ssz_hash_tree_root
