import SszProofs.X86_64.ssz_encode_value.Vec

/-! Label 30 (offsets 0x9d to 0xb9): the `PartRef` at `r` read, the part's address
`b + offset` and count stored in the frame, and the kind compared with `Container`. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody elemPre elemSlot elemStep InSpan PartAt partBody)
open Crypto.ARM64.Imported (DataAccess)

/-- The state at offset `j` of label 30 for the part at `r` with offsets from `b`. -/
structure AtP (e : Env) (m : Bytes) (a : Args) (u : Cpu) (j r b : Nat) : Prop where
  base : Base e m a u
  rip : u.rip = pcAt e.link j
  rax : u.regs.get .rax = nv (b + partOffset m r)
  rdx : u.regs.get .rdx = nv (partCount m r)
  rcx : u.regs.get .rcx = nv (nd m a).kind
  cnt : u64At u.mem.read (R e - 136 + 40) = partCount m r
  ptr : u64At u.mem.read (R e - 136 + 48) = (b + partOffset m r) % 2 ^ 64
  out0 : Out m a u.mem ByteArray.empty

def pPart : List (Nat × Instr) :=
  [(165, i165), (168, i168), (171, i171), (175, i175), (180, i180), (185, i185), (190, i190)]
theorem l_pPart : pathListed pPart = true := by decide +kernel

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The `PartRef` of the call lies in the value's span. -/
theorem part_span {r b : Nat} (hrb : PartAt (slotRef m a) (nd m a) r b) : InSpan (D m a) m (nodeIndex m a) (slotRef m a) r 16 := by
  rcases hrb with ⟨hf, hk, rfl, rfl⟩ | ⟨hf, hs, rfl, rfl⟩
  · exact Ssz.Proofs.Reference.CallSite.EncodeChild.ref_top h.allValid h.slotValid hf hk
  · exact Ssz.Proofs.Reference.CallSite.EncodeChild.ref_place h.slotValid hf hs

theorem ref_load {M : Mem} (ok : MemOK e m a M) {r : Nat} (hs : InSpan (D m a) m (nodeIndex m a) (slotRef m a) r 16)
    (k : Nat) (hk : k + 8 ≤ 16) : M.readSize .q (nv (r + k)) = nv (u64At m (r + k)) := by
  refine h.load_frozen ok _ (fun j hj => ?_)
  rw [Nat.add_assoc]; exact h.inspan_src hs (k + j) (by omega)

theorem ref_safe {r : Nat} (hs : InSpan (D m a) m (nodeIndex m a) (slotRef m a) r 16) (k : Nat) (hk : k + 8 ≤ 16) :
    SafeAcc e m a [⟨false, nv (r + k), 8⟩] := by
  have := hs.1
  refine h.safe_read _ _ (by omega) (fun j hj => ?_)
  rw [Nat.add_assoc]; exact (h.inspan_src hs (k + j) (by omega)).1

set_option maxHeartbeats 4000000 in
/-- Label 30 up to the test of `Container`. -/
theorem part_head_path {u : Cpu} {r b : Nat} (hrb : PartAt (slotRef m a) (nd m a) r b) (P : AtPart e m a u r b) :
    PathOk e m a pPart u ∧ AtP e m a (runPath pPart u) 194 r b ∧
      Cc.ne.eval (runPath pPart u).flags = !decide (nv (nd m a).kind = 9#64) := by
  have hb := P.base
  have r0 := h.rR
  have hs := h.part_span hrb
  have R0 := h.ref_load hb.mem hs 0 (by decide)
  have R8 := h.ref_load hb.mem hs 8 (by decide)
  rw [Nat.add_zero] at R0
  have K32 := h.local_read u.mem 32 (by decide)
  rw [hb.kind] at K32
  have pA : PathOk e m a pPart u := by
    simp only [pPart]
    ev_path [hb.live, P.rip, hb.rsp, P.r14, P.r15, h.text_of hb.mem, h.depth_sub 136 (by decide), SP, R0, R8, K32]
    have m1 := h.memOK_store hb.mem 48 (by decide) (nv (u64At m r + b % 18446744073709551616))
    have m2 := h.memOK_store m1 40 (by decide) (nv (u64At m (r + 8)))
    refine ⟨by simpa using h.ref_safe hs 0 (by decide), h.ref_safe hs 8 (by decide),
      h.safe_frame true 48 8 (by decide), h.text_of m1, h.safe_frame true 40 8 (by decide), h.text_of m2, ?_⟩
    exact ⟨h.safe_frame false 32 8 (by decide), h.text_of m2⟩
  set ua := runPath pPart u with hua
  set M := (u.mem.writeSize .q (nv (R e - 136 + 48)) (nv (u64At m r + b % 18446744073709551616))).writeSize .q (nv (R e - 136 + 40))
    (nv (u64At m (r + 8))) with hM
  have fa : ua.rip = pcAt e.link 194 ∧ ua.mem = M ∧ ua.ms = none ∧ ua.flags.df = false ∧
      ua.regs.get .rsp = SP e ∧ ua.regs.get .rbx = nv a.ctx ∧ ua.regs.get .r12 = nv a.node ∧
      ua.regs.get .r13 = nv a.cursor ∧ ua.regs.get .rax = nv (u64At m r + b % 18446744073709551616) ∧
      ua.regs.get .rdx = nv (u64At m (r + 8)) ∧ ua.regs.get .rcx = nv (nd m a).kind ∧
      Cc.ne.eval ua.flags = !decide (nv (nd m a).kind = 9#64) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pPart, hua, hb.live, P.rip, hb.rsp, hb.r12, hb.rbx, hb.r13, SP, R0, R8, hb.df, df_add, df_sub,
        P.r14, P.r15, ssz_get_generalized_index.ne_sub, h.local_read _ 32 (by decide),
        h.local_other _ 40 32 (by omega) (by omega) (by omega), h.local_other _ 48 32 (by omega) (by omega) (by omega),
        hb.kind]
    all_goals rfl
  have ab : nv (u64At m r + b % 18446744073709551616) = nv (b + partOffset m r) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    show (u64At m r + b % 18446744073709551616) % 2 ^ 64 = (b + u64At m r) % 2 ^ 64
    omega
  rw [ab] at fa hM
  have hba : Base e m a ua := ⟨fa.2.2.1, fa.2.2.2.1, fa.2.2.2.2.1, fa.2.2.2.2.2.1, fa.2.2.2.2.2.2.1,
    fa.2.2.2.2.2.2.2.1, by rw [fa.2.1]; exact h.memOK_store (h.memOK_store hb.mem 48 (by decide) _) 40 (by decide) _,
    by rw [fa.2.1, hM, h.local_other _ 40 32 (by omega) (by omega) (by omega),
      h.local_other _ 48 32 (by omega) (by omega) (by omega)]; exact hb.kind,
      by rw [fa.2.1, hM, h.local_other _ 40 72 (by omega) (by omega) (by omega),
      h.local_other _ 48 72 (by omega) (by omega) (by omega)]; exact hb.saved⟩
  have cl : partCount m r < 2 ^ 64 := u64_lt _ _
  refine ⟨pA, ⟨hba, fa.1, fa.2.2.2.2.2.2.2.2.1, fa.2.2.2.2.2.2.2.2.2.1, fa.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_⟩,
    fa.2.2.2.2.2.2.2.2.2.2.2⟩
  · rw [fa.2.1, hM, h.local_same _ 40 (by omega)]; exact nv_toNat cl
  · rw [fa.2.1, hM, h.local_other _ 40 48 (by omega) (by omega) (by omega), h.local_same _ 48 (by omega)]
    rfl
  · rw [fa.2.1, hM]
    exact h.out_frame (h.out_frame P.out0 (Nat.zero_le _) 48 (by omega) _) (Nat.zero_le _) 40 (by omega) _

theorem part_head {u : Cpu} {r b : Nat} (hrb : PartAt (slotRef m a) (nd m a) r b) (P : AtPart e m a u r b) :
    ∃ tr t, Piece e m a u t tr 7 ∧ AtP e m a t 194 r b ∧
      Cc.ne.eval t.flags = !decide (nv (nd m a).kind = 9#64) := by
  obtain ⟨path, mid, branch⟩ := h.part_head_path hrb P
  obtain ⟨tr, piece⟩ := path_piece pPart u l_pPart path
  exact ⟨tr, _, piece, mid, branch⟩

end Setup

end Ssz.X86_64.ssz_encode_value
