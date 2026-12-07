import SszProofs.X86_64.ssz_encode_value.Tail
import SszProofs.Reference.MerkleNodes

/-! The value bytes copied by `COPY_OUT`, and the copy of a fixed-size value of a basic,
byte vector or bit vector type (offsets 0x5d to 0x78). -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- The walk of the call: one step whose recursive calls are the walk at `fuelW`. -/
abbrev W0 (m : Bytes) (a : Args) : ByteArray :=
  encStep (D m a) m (encWalk (D m a) m (fuelW m a)) (nodeIndex m a) (slotRef m a) ByteArray.empty

abbrev cw (m : Bytes) (a : Args) : EncChild := encWalk (D m a) m (fuelW m a)

/-- The checked recursive call of the walk. -/
abbrev cwC (m : Bytes) (a : Args) : EncChildC := encWalkC (D m a) m (fuelW m a)

/-- The state at label 90 with the bytes `o` written. -/
structure Done (e : Env) (m : Bytes) (a : Args) (t : Cpu) (o : ByteArray) : Prop where
  base : Base e m a t
  rip : t.rip = pcAt e.link 943
  out : Out m a t.mem o

/-- The end of a call: label 90 with the walk's bytes written, or a refusal in flight at label 280. -/
@[irreducible] def DoneC (e : Env) (m : Bytes) (a : Args) (t : Cpu) : Except Nat ByteArray → Prop
  | .ok _ => Done e m a t (W0 m a)
  | .error c => Refused e m a t c

theorem DoneC_ok {e : Env} {m : Bytes} {a : Args} {t : Cpu} {b : ByteArray} :
    DoneC e m a t (.ok b) = Done e m a t (W0 m a) := by unfold DoneC; rfl

theorem DoneC_err {e : Env} {m : Bytes} {a : Args} {t : Cpu} {c : Nat} :
    DoneC e m a t (.error c) = Refused e m a t c := by unfold DoneC; rfl

theorem leaf_mem (D : Descriptor) (hN : Ssz.Proofs.Reference.MerkleSeq.AllValid D) (i : Nat) (n : TypeNode)
    (hn : D.node? i = some n) (hs : n.sszSize ≠ 0) (hc : n.kind ≠ kindContainer) (hv : n.kind ≠ kindVector) :
    n.memSize = n.sszSize := by
  obtain ⟨n', x, hn', hx, hs', hm', _⟩ := hN i (Ssz.Proofs.Reference.MerkleReaders.node_lt hn)
  rw [hn] at hn'; cases hn'
  rw [hs', hm']
  have hx' : Builder.info D (D.nodesCount + 1) i = some x := hx
  rw [Ssz.Proofs.Reference.MerkleNodes.info_succ D _ i n hn] at hx'
  rw [hs'] at hs
  split at hx'
  · cases hx'; rfl
  split at hx'
  · split at hx'
    · cases hx'; rfl
    · cases hx'
  split at hx'
  · cases hx'; rfl
  split at hx'
  · cases hx'; exact absurd rfl hs
  split at hx'
  · cases hx'; rfl
  split at hx'
  · cases hx'; exact absurd rfl hs
  split at hx'
  · rename_i hk
    rcases hk with hk | hk
    · exact absurd hk hv
    · cases hen : D.node? n.element with
      | none => simp [hen, bind] at hx'
      | some en =>
      cases he : Builder.info D D.nodesCount n.element with
      | none => simp [hen, he, bind] at hx'
      | some y =>
      simp only [hen, he, bind, Option.bind_some, pure] at hx'
      split at hx'
      · rename_i hh; exact absurd hh.1 (by rw [hk]; decide)
      · cases hx'; exact absurd rfl hs
  first
    | cases hx'
    | (split at hx' <;> first | exact absurd ‹_› hc | cases hx')

end Ssz.X86_64.ssz_encode_value

namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem allValid : Ssz.Proofs.Reference.MerkleSeq.AllValid (D m a) := h.dv.2.2.2.2.2.2.2.2.1

theorem slotValid : SlotValid (D m a) m (nodeIndex m a) (slotRef m a) := h.entry.2.2.2.2.1

theorem node_some : (D m a).node? (nodeIndex m a) = some (nd m a) := by
  unfold Descriptor.node?; rw [if_pos h.node_idx.1]; rfl

set_option maxHeartbeats 4000000 in
/-- Bytes of the value are source bytes of `COPY_OUT`. -/
theorem span_src (S n : Nat) (hS : S + n ≤ 2 ^ 64)
    (sp : ∀ k < n, slotSpan (Ssz.Contract.EncodeValue.D m a) m (nodeIndex m a) (slotRef m a) (nv (S + k))) :
    ∀ k < n, readable m a (nv (S + k)) ∧ ¬Within a.cursor 8 (nv (S + k)) := by
  intro k hk
  have cV : ApartFromValue (Ssz.Contract.EncodeValue.D m a) m (nodeIndex m a) (slotRef m a) a.cursor 16 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, cV, _⟩ := h.entry; exact cV
  refine ⟨Or.inr (Or.inr (Or.inr (sp k hk))), fun w => cV _ (sp k hk) ?_⟩
  unfold Within at w ⊢; omega

set_option maxHeartbeats 4000000 in
/-- A fixed-size value in place: its `mem_size` bytes from `p`. -/
theorem place_span (hf : (sl m a).form = 0) (hs : (nd m a).sszSize ≠ 0) :
    (sl m a).p + (nd m a).memSize < 2 ^ 64 ∧
    ∀ k < (nd m a).memSize, slotSpan (Ssz.Contract.EncodeValue.D m a) m (nodeIndex m a) (slotRef m a)
      (nv ((sl m a).p + k)) := by
  have sv := h.slotValid
  have hn := h.node_some
  obtain ⟨_, _, _, fits⟩ := sv
  have hf' : (slotRef m a).form = formPlace := hf
  have e0 : (sl m a).p = (slotRef m a).p := rfl
  unfold SlotFits at fits
  rw [hn, Option.getD_some] at fits
  dsimp only at fits
  rw [if_pos hf', if_pos hs] at fits
  refine ⟨fits.2, fun k hk => ?_⟩
  unfold slotSpan
  rw [hn, Option.getD_some]
  dsimp only
  rw [if_pos hf', if_pos hs]
  show (sl m a).p ≤ (nv _).toNat ∧ (nv _).toNat < (sl m a).p + (nd m a).memSize
  rw [nv_toNat (by omega)]; omega

/-- The contract's walk is the walk of the call. -/
theorem walk_eq : encodeWalk (D m a) m (nodeIndex m a) (slotRef m a) = W0 m a := by
  unfold encodeWalk
  rw [Ssz.Proofs.Reference.CallSite.EncodeChild.valueFuel_eq]; rfl

theorem len_eq : encodedLength m a = (W0 m a).size := by
  unfold encodedLength; rw [h.walk_eq]

omit h in
theorem l_leaf : listed ev 101 [i101] = true ∧ listed ev 128 [⟨.jmp (.rel 0x32a#64), 5⟩] = true :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- The leaf path: offsets 0x5d to the jump to label 90. -/
theorem leaf_run (hf : (sl m a).form = 0) (hs : (nd m a).sszSize ≠ 0) (hk : (nd m a).kind ≠ kindContainer)
    (hv : (nd m a).kind ≠ kindVector) {u : Cpu} (at_ : AtLeaf e m a u (sl m a).p (nd m a).sszSize) :
    ∃ tr t, Piece e m a u t tr (2 + if writes m a then (nd m a).sszSize + 7 else 5) ∧ Done e m a t (W0 m a) := by
  have hb := at_.base
  have hw : W0 m a = ByteArray.empty ++ bytesAt m (sl m a).p (nd m a).sszSize :=
    Ssz.Proofs.Reference.EncodeWalk.step_place_bytes _ m _ _ _ _ hf hs hk hv
  have mem := leaf_mem _ h.allValid _ _ h.node_some hs hk hv
  obtain ⟨fit, sp⟩ := h.place_span hf hs
  rw [mem] at fit sp
  have p1 := one_piece (m := m) (a := a) 101 i101 l_leaf.1 u at_.rip hb.live (h.text_of hb.mem) rfl rfl
    (by simp [accessOf_movReg, safeAcc_nil]) (by rw [hb.rsp]; exact h.depth_sp)
  have st := movReg_step u hb.live .rsi .r14 3
  have hb1 : Base e m a (X86.step i101 u) := by
    have e1 : X86.step i101 u = {u with regs := u.regs.set .rsi (u.regs.get .r14), rip := u.rip + BitVec.ofNat 64 3} := st
    rw [e1]
    exact ⟨hb.live, hb.df, by simp [hb.rsp], by simp [hb.rbx], by simp [hb.r12], by simp [hb.r13], hb.mem, hb.kind, hb.saved⟩
  obtain ⟨tr2, t2, p2, hb2, pc2, out2, _⟩ := h.copy_out (c := 104) (Or.inl rfl) (X86.step i101 u) hb1
    (by rw [st]; show u.rip + _ = _; rw [at_.rip, pc_next]) (sl m a).p (nd m a).sszSize ByteArray.empty
    (by rw [st]; simp [at_.r14]) (by rw [st]; simp [at_.rdx]) (by rw [st]; exact at_.out0)
    (by rw [h.len_eq, hw]; simp [Ssz.Layout.bytesAt_size])
    (h.span_src _ _ (by omega) sp) (by omega)
  have p3 := h.jmp_base hb2 128 0x32a 5 l_leaf.2 943 (by decide) (by rw [ev_offset]; decide) pc2
  refine ⟨_, _, ((p1.append p2).append p3).congr rfl (by omega), ⟨hb2.rip _, rfl, ?_⟩⟩
  rw [hw]; exact out2

end Setup

end Ssz.X86_64.ssz_encode_value
