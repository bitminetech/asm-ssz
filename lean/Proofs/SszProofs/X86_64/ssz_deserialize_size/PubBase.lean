import SszProofs.X86_64.ssz_deserialize_size.Top
import SszProofs.Reference.FrameCodecWalk
import SszProofs.X86_64.ssz_child_level.Trace

/-! The readable bytes determine the descriptor, scratch capacity, serialized bounds, and
reference size calculation. -/
namespace Ssz.X86_64.DeSer
open X86 Ssz.X86_64 Machine MerkleRec Ssz.Layout Ssz.Contract.DeserializeSize Ssz.Contract.L2
open Ssz.Reference Ssz.Proofs.Reference.Frame

variable {m₁ m₂ : Bytes} {a : Args}

/-- Agreement on the fields used to pick the decode path and size reference. -/
structure InputsAgree (m₁ m₂ : Bytes) (a : Args) : Prop where
  descriptor : AgreeOn (descriptorBytes m₁ a.type) m₁ m₂
  scratch : scratchSize m₂ a.scratch = scratchSize m₁ a.scratch
  listSize : byteListSize m₂ a.serialized = byteListSize m₁ a.serialized
  start : startOf m₂ a = startOf m₁ a
  count : countOf m₂ a = countOf m₁ a
  serialized : SameBytes m₁ m₂ (startOf m₁ a) (countOf m₁ a)

/-- The input relations come from the contract's public bytes. -/
theorem inputs_agree (ent : entry m₁ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    InputsAgree m₁ m₂ a := by
  obtain ⟨_, off, _, withinList, listFits⟩ := ent.2.1
  have scratchFits := ent.2.2.1.2.2
  have scratchMin := ent.2.2.1.2.1
  unfold Fits at listFits scratchFits
  have hdr : SameBytes m₁ m₂ a.serialized 24 :=
    sameBytes_of_agree (fun p hp => (ag p (Or.inr (Or.inl hp))).symm) (by omega)
  have scr : SameBytes m₁ m₂ a.scratch 8 :=
    sameBytes_of_agree (fun p hp => (ag p (Or.inr (Or.inr (Or.inr hp)))).symm) (by omega)
  refine ⟨fun p hp => (ag p (Or.inl hp)).symm, u64At_same scr, ?_, ?_, ?_, ?_⟩
  · simpa only [byteListSize, Nat.add_zero] using u64_in hdr 0 (by decide)
  · unfold startOf byteListOffset
    rw [u64_in hdr 8 (by decide)]
  · exact u64_in hdr 16 (by decide)
  · exact sameBytes_of_agree (fun p hp => (ag p (Or.inr (Or.inr (Or.inl hp)))).symm)
      (by unfold startOf countOf; omega)

theorem InputsAgree.rootAddr (h : InputsAgree m₁ m₂ a) (hv : DescriptorValid m₁ a.type) :
    DeSer.rootAddr m₂ a = DeSer.rootAddr m₁ a := by
  have d := descSame_of_agree hv h.descriptor
  unfold DeSer.rootAddr
  rw [nodeAddr_same d, d.root]

theorem InputsAgree.rootNode (h : InputsAgree m₁ m₂ a) (hv : DescriptorValid m₁ a.type) :
    Ssz.Layout.rootNode m₂ a.type = Ssz.Layout.rootNode m₁ a.type :=
  rootNode_frame hv h.descriptor

theorem InputsAgree.big (h : InputsAgree m₁ m₂ a) (hv : DescriptorValid m₁ a.type) :
    Big m₂ a ↔ Big m₁ a := by
  unfold Big
  rw [h.scratch, h.rootNode hv]

theorem InputsAgree.sizeWalk (h : InputsAgree m₁ m₂ a) (ent : entry m₁ a) :
    deserializeSizeWalk (descriptorAt m₂ a.type) m₂ (startOf m₂ a) (countOf m₂ a) (scratchSize m₂ a.scratch) =
      deserializeSizeWalk (descriptorAt m₁ a.type) m₁ (startOf m₁ a) (countOf m₁ a) (scratchSize m₁ a.scratch) := by
  have hEnd := ent.2.2.2.2.2.2.2.2.2.2.1
  have fit : Fits (startOf m₁ a) (countOf m₁ a) := by
    unfold Fits startOf countOf
    omega
  rw [h.start, h.count, h.scratch]
  exact deserializeSizeWalk_frame ent.1 h.descriptor fit h.serialized _

/-- A listed straight block of routine `r` as a run. -/
theorem rebuild_block (r : Routine) (member : r ∈ routines) (link : Link) (j : Nat) (blk : List Instr)
    (ok : listed r j blk = true) (s : Cpu) (pc : s.rip = pcOf r link j) (str : Straight link blk s) :
    ∃ T, Ssz.X86_64.Run link s T (runBlock blk s) ∧ T.map Prod.snd = blk := by
  have small := routines_end r member
  have ts : textSize < 2 ^ 64 := by decide
  exact run_block_instrs link r member blk j s
    (blockOk_of_straight link r (fun j hj => routineAt_member member j hj) (by omega) blk j s ok pc str)

/-- A piece and a run of one length from one state have one trace. -/
theorem piece_trace_eq {e : Env} {N : Nat} {Al : Bool → Address → Prop} {C : String → Prop} {s t u : Cpu}
    {tr T : List (Val × Instr)} {n : Nat} (P : Piece e N Al C s t tr n) (R : Ssz.X86_64.Run e.link s T u)
    (hl : n = T.length) : tr = T :=
  (ssz_child_level.run_unique P.run R (by rw [P.len]; exact hl)).1

end Ssz.X86_64.DeSer
