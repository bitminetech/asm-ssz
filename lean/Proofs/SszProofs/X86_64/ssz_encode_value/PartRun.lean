import SszProofs.X86_64.ssz_encode_value.PartHead

/-! Label 30 after the read of the `PartRef` (offsets 0xba to 0x162): a container goes to
label 40, a `ByteList` is copied as it is, a `BitList` goes to its copy at 0xf0, a vector
or list goes to label 60. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody elemPre elemSlot elemStep InSpan PartAt partBody)
open Crypto.ARM64.Imported (DataAccess)

theorem l_194 : listed ev 194 [i194] = true := by decide +kernel
theorem l_208 : listed ev 208 [i208] = true := by decide +kernel
theorem l_246 : listed ev 246 [i246] = true := by decide +kernel
theorem l_199 : listed ev 199 [i199] = true := by decide +kernel
theorem l_237 : listed ev 237 [i237] = true := by decide +kernel
theorem l_362 : listed ev 362 [i362] = true := by decide +kernel
theorem l_p196 : pathListed [(196, i196)] = true := by decide +kernel
theorem l_p204 : pathListed [(204, i204)] = true := by decide +kernel
theorem l_p210 : pathListed [(210, i210)] = true := by decide +kernel
theorem l_p242 : pathListed [(242, i242)] = true := by decide +kernel
theorem l_p350 : pathListed [(350, i350), (355, i355), (359, i359)] = true := by decide +kernel

/-- A byte-list part ready to execute `COPY_OUT`. -/
structure AtByteCopy (e : Env) (m : Bytes) (a : Args) (s : Cpu) (r b : Nat) : Prop where
  base : Base e m a s
  rip : s.rip = pcAt e.link 213
  src : s.regs.get .rsi = nv (b + partOffset m r)
  count : s.regs.get .rdx = nv (partCount m r)
  out0 : Out m a s.mem ByteArray.empty

/-- Instruction sequence of the selection before any copying. -/
def partSelectCode (kind : Nat) : List Instr :=
  if kind = kindContainer then [i194, i196, i199]
  else [i194, i204, i208] ++ (if kind = kindByteList then [i210]
    else [i242, i246] ++ (if kind = kindBitList then [] else [i350, i355, i359, i362]))

/-- Only the sequence dispatch reads memory before its next body. -/
def partSelectAccess (kind : Nat) (a : Args) : List DataAccess :=
  if kind = kindContainer ∨ kind = kindByteList ∨ kind = kindBitList then []
  else [⟨false, nv a.node + 16#64, 8⟩, ⟨false, nv a.ctx, 8⟩]

theorem Piece.access_append {e : Env} {m : Bytes} {a : Args} {s t : Cpu}
    {left right : List (Val × Instr)} {n : Nat} (piece : Piece e m a s t left n) :
    accessList (observe s ((left ++ right).map Prod.snd)) =
      accessList (observe s (left.map Prod.snd)) ++ accessList (observe t (right.map Prod.snd)) := by
  rw [List.map_append, observe_append, Machine.Run.final piece.run, accessList_append]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem w0_part {r b : Nat} (hrb : PartAt (slotRef m a) (nd m a) r b) :
    W0 m a = encPart (D m a) m (cw m a) (nd m a) r b ByteArray.empty ∧
      encBody (D m a) m (nodeIndex m a) (slotRef m a) = partBody m (nd m a) r b := by
  rcases hrb with ⟨hf, hk, rfl, rfl⟩ | ⟨hf, hs, rfl, rfl⟩
  · refine ⟨?_, ?_⟩
    · show encStep _ _ _ _ _ _ = _; unfold encStep; rw [if_pos hf, if_neg hk]
    · unfold encBody; rw [if_pos hf, if_neg hk]
  · have hf' : ¬(slotRef m a).form ≠ formPlace := fun c => c hf
    refine ⟨?_, ?_⟩
    · show encStep _ _ _ _ _ _ = _; unfold encStep; rw [if_neg hf', if_pos hs]
    · unfold encBody; rw [if_neg hf', if_pos hs]

/-- The register-only step after a `Base` state keeps `Base`. -/
theorem base_regs {u v : Cpu} (hb : Base e m a u) (l : v.ms = none) (d : v.flags.df = false) (mm : v.mem = u.mem)
    (r1 : v.regs.get .rsp = u.regs.get .rsp) (r2 : v.regs.get .rbx = u.regs.get .rbx)
    (r3 : v.regs.get .r12 = u.regs.get .r12) (r4 : v.regs.get .r13 = u.regs.get .r13) : Base e m a v :=
  ⟨l, d, by rw [r1]; exact hb.rsp, by rw [r2]; exact hb.rbx, by rw [r3]; exact hb.r12, by rw [r4]; exact hb.r13,
    by rw [mm]; exact hb.mem, by rw [mm]; exact hb.kind,
      by rw [mm]; exact hb.saved⟩

set_option maxHeartbeats 8000000 in
/-- Label 30 from offset 0xba: the four kinds. -/
theorem part_select {u : Cpu} {r b : Nat} (P : AtP e m a u 194 r b)
    (fne : Cc.ne.eval u.flags = !decide (nv (nd m a).kind = 9#64)) :
    ∃ tr t n, Piece e m a u t tr n ∧ tr.map Prod.snd = partSelectCode (nd m a).kind ∧
      accessList (observe u (tr.map Prod.snd)) = partSelectAccess (nd m a).kind a ∧
      ((nd m a).kind = kindContainer ∧ n = 3 ∧ AtFields e m a t (b + partOffset m r) ∨
       (nd m a).kind = kindByteList ∧ n = 4 ∧ AtByteCopy e m a t r b ∨
       (nd m a).kind = kindBitList ∧ n = 5 ∧ AtP e m a t 248 r b ∨
       (nd m a).kind ≠ kindContainer ∧ (nd m a).kind ≠ kindByteList ∧ (nd m a).kind ≠ kindBitList ∧ n = 9 ∧
         At60 e m a t (nd m a).element (partCount m r) ((b + partOffset m r) % 2 ^ 64)) := by
  have hb := P.base
  have kl := h.kind_lt
  have dsp := h.depth_sub 136 (by decide)
  have pj := h.jcc_base hb 194 .ne 0x8 2 l_194 204 (by decide) (by rw [ev_offset]; decide) P.rip
  rw [fne] at pj
  by_cases k9 : (nd m a).kind = kindContainer
  · have hz : (!decide (nv (nd m a).kind = 9#64)) = false := by
      simp only [Bool.not_eq_false', decide_eq_true_eq]; rw [k9]; rfl
    rw [hz] at pj
    simp only [Bool.false_eq_true, if_false] at pj
    set ub := {u with rip := pcAt e.link (194 + 2)} with hub
    have pB : PathOk e m a [(196, i196)] ub := by
      ev_path [hub, hb.live, hb.rsp, dsp, SP, h.text_of hb.mem]
    obtain ⟨trB, qB, codeB⟩ := path_piece_instrs _ ub l_p196 pB
    set uc := runPath [(196, i196)] ub with huc
    have fc : uc.rip = pcAt e.link 199 ∧ uc.ms = none ∧ uc.flags.df = false ∧ uc.mem = u.mem ∧
        uc.regs.get .rsp = u.regs.get .rsp ∧ uc.regs.get .rbx = u.regs.get .rbx ∧
        uc.regs.get .r12 = u.regs.get .r12 ∧ uc.regs.get .r13 = u.regs.get .r13 ∧
        uc.regs.get .r14 = nv (b + partOffset m r) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ev_path [huc, hub, hb.live, hb.df, P.rax]
    have hbc := h.base_regs hb fc.2.1 fc.2.2.1 fc.2.2.2.1 fc.2.2.2.2.1 fc.2.2.2.2.2.1 fc.2.2.2.2.2.2.1
      fc.2.2.2.2.2.2.2.1
    have pE := h.jmp_base hbc 199 0xa3 5 l_199 367 (by decide) (by rw [ev_offset]; decide) fc.1
    refine ⟨_, _, _, (pj.append qB).append pE, ?_, ?_, Or.inl ⟨k9, rfl, ⟨hbc.rip _, rfl, fc.2.2.2.2.2.2.2.2,
      by show Out m a uc.mem _; rw [fc.2.2.2.1]; exact P.out0⟩⟩⟩
    · simp only [List.map_append, codeB, partSelectCode, if_pos k9]
      all_goals rfl
    · simp only [List.map_append, codeB, partSelectAccess, k9, true_or, if_true]
      rfl
  have hz : (!decide (nv (nd m a).kind = 9#64)) = true := by
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro c; exact k9 ((nv_eq_iff kl (by decide)).mp c)
  rw [hz, if_pos rfl] at pj
  set u1 := {u with rip := pcAt e.link 204} with hu1
  have pB : PathOk e m a [(204, i204)] u1 := by
    ev_path [hu1, hb.live, hb.rsp, dsp, SP, h.text_of hb.mem]
  obtain ⟨trB, qB, codeB⟩ := path_piece_instrs _ u1 l_p204 pB
  set u2 := runPath [(204, i204)] u1 with hu2
  have f2 : u2.rip = pcAt e.link 208 ∧ u2.ms = none ∧ u2.flags.df = false ∧ u2.mem = u.mem ∧ u2.regs = u.regs ∧
      Cc.ne.eval u2.flags = !decide (nv (nd m a).kind = 4#64) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [hu2, hu1, hb.live, hb.df, df_sub, P.rcx, ssz_get_generalized_index.ne_sub]
  have hb2 := base_same hb f2.2.1 f2.2.2.1 f2.2.2.2.2.1 f2.2.2.2.1
  have pj2 := h.jcc_base hb2 208 .ne 0x20 2 l_208 242 (by decide) (by rw [ev_offset]; decide) f2.1
  rw [f2.2.2.2.2.2] at pj2
  by_cases k4 : (nd m a).kind = kindByteList
  · have hz : (!decide (nv (nd m a).kind = 4#64)) = false := by
      simp only [Bool.not_eq_false', decide_eq_true_eq]; rw [k4]; rfl
    rw [hz] at pj2
    simp only [Bool.false_eq_true, if_false] at pj2
    set u3 := {u2 with rip := pcAt e.link (208 + 2)} with hu3
    have pC : PathOk e m a [(210, i210)] u3 := by
      ev_path [hu3, f2.2.1, f2.2.2.2.2.1, hb.rsp, dsp, SP, f2.2.2.2.1, h.text_of hb.mem]
    obtain ⟨trC, qC, codeC⟩ := path_piece_instrs _ u3 l_p210 pC
    set u4 := runPath [(210, i210)] u3 with hu4
    have f4 : u4.rip = pcAt e.link 213 ∧ u4.ms = none ∧ u4.flags.df = false ∧ u4.mem = u.mem ∧
        u4.regs.get .rsp = u.regs.get .rsp ∧ u4.regs.get .rbx = u.regs.get .rbx ∧
        u4.regs.get .r12 = u.regs.get .r12 ∧ u4.regs.get .r13 = u.regs.get .r13 ∧
        u4.regs.get .rsi = nv (b + partOffset m r) ∧ u4.regs.get .rdx = nv (partCount m r) := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        ev_path [hu4, hu3, f2.2.1, f2.2.2.1, f2.2.2.2.1, f2.2.2.2.2.1, P.rax, P.rdx]
    have hb4 := h.base_regs hb f4.2.1 f4.2.2.1 f4.2.2.2.1 f4.2.2.2.2.1 f4.2.2.2.2.2.1 f4.2.2.2.2.2.2.1
      f4.2.2.2.2.2.2.2.1
    refine ⟨_, _, _, (((pj.append qB).append pj2).append qC), ?_, ?_, Or.inr (Or.inl ⟨k4, rfl,
      ⟨hb4, f4.1, f4.2.2.2.2.2.2.2.2.1, f4.2.2.2.2.2.2.2.2.2, by rw [f4.2.2.2.1]; exact P.out0⟩⟩)⟩
    · simp only [List.map_append, codeB, codeC, partSelectCode, if_neg k9, if_pos k4]
      all_goals rfl
    · simp only [List.map_append, codeB, codeC, partSelectAccess, k4, true_or, or_true, if_true]
      rfl
  have hz4 : (!decide (nv (nd m a).kind = 4#64)) = true := by
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro c; exact k4 ((nv_eq_iff kl (by decide)).mp c)
  rw [hz4, if_pos rfl] at pj2
  set u5 := {u2 with rip := pcAt e.link 242} with hu5
  have pD : PathOk e m a [(242, i242)] u5 := by
    ev_path [hu5, f2.2.1, f2.2.2.2.2.1, hb.rsp, dsp, SP, f2.2.2.2.1, h.text_of hb.mem]
  obtain ⟨trD, qD, codeD⟩ := path_piece_instrs _ u5 l_p242 pD
  set u6 := runPath [(242, i242)] u5 with hu6
  have f6 : u6.rip = pcAt e.link 246 ∧ u6.ms = none ∧ u6.flags.df = false ∧ u6.mem = u.mem ∧ u6.regs = u.regs ∧
      Cc.ne.eval u6.flags = !decide (nv (nd m a).kind = 6#64) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [hu6, hu5, f2.2.1, f2.2.2.1, f2.2.2.2.1, f2.2.2.2.2.1, df_sub, P.rcx, ssz_get_generalized_index.ne_sub]
  have hb6 := base_same hb f6.2.1 f6.2.2.1 f6.2.2.2.2.1 f6.2.2.2.1
  have pj3 := h.jcc_base hb6 246 .ne 0x66 2 l_246 350 (by decide) (by rw [ev_offset]; decide) f6.1
  rw [f6.2.2.2.2.2] at pj3
  by_cases k6 : (nd m a).kind = kindBitList
  · have hz : (!decide (nv (nd m a).kind = 6#64)) = false := by
      simp only [Bool.not_eq_false', decide_eq_true_eq]; rw [k6]; rfl
    rw [hz] at pj3
    simp only [Bool.false_eq_true, if_false] at pj3
    refine ⟨_, _, _, (((pj.append qB).append pj2).append qD).append pj3, ?_, ?_, Or.inr (Or.inr (Or.inl ⟨k6, rfl,
      ⟨hb6.rip _, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩))⟩
    · simp only [List.map_append, codeB, codeD, partSelectCode, if_neg k9, if_neg k4, if_pos k6]
      all_goals rfl
    · simp only [List.map_append, codeB, codeD, partSelectAccess, k6, or_true, if_true]
      rfl
    · show u6.regs.get _ = _; rw [f6.2.2.2.2.1]; exact P.rax
    · show u6.regs.get _ = _; rw [f6.2.2.2.2.1]; exact P.rdx
    · show u6.regs.get _ = _; rw [f6.2.2.2.2.1]; exact P.rcx
    · show u64At u6.mem.read _ = _; rw [f6.2.2.2.1]; exact P.cnt
    · show u64At u6.mem.read _ = _; rw [f6.2.2.2.1]; exact P.ptr
    · show Out m a u6.mem _; rw [f6.2.2.2.1]; exact P.out0
  have hz6 : (!decide (nv (nd m a).kind = 6#64)) = true := by
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro c; exact k6 ((nv_eq_iff kl (by decide)).mp c)
  rw [hz6, if_pos rfl] at pj3
  set u7 := {u6 with rip := pcAt e.link 350} with hu7
  have E16 := h.node_load hb.mem 16 (by decide)
  rw [h.element_eq] at E16
  have C0 := h.ctx_load0 hb.mem
  have pE : PathOk e m a [(350, i350), (355, i355), (359, i359)] u7 := by
    ev_path [hu7, f6.2.1, f6.2.2.2.2.1, f6.2.2.2.1, hb.rsp, hb.r12, hb.rbx, dsp, SP, h.text_of hb.mem, E16, C0, ex347]
    exact ⟨h.node_safe 16 (by decide), h.ctx_safe0⟩
  obtain ⟨trE, qE, codeE⟩ := path_piece_instrs _ u7 l_p350 pE
  set u8 := runPath [(350, i350), (355, i355), (359, i359)] u7 with hu8
  have f8 : u8.rip = pcAt e.link 362 ∧ u8.ms = none ∧ u8.flags.df = false ∧ u8.mem = u.mem ∧
      u8.regs.get .rsp = u.regs.get .rsp ∧ u8.regs.get .rbx = u.regs.get .rbx ∧
      u8.regs.get .r12 = u.regs.get .r12 ∧ u8.regs.get .r13 = u.regs.get .r13 ∧
      u8.regs.get .rbp = nv (nd m a).element * 0x48#64 + nv (u64At m a.ctx) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [hu8, hu7, f6.2.1, f6.2.2.1, f6.2.2.2.1, f6.2.2.2.2.1, df_mul, df_add, hb.r12, hb.rbx, E16, C0]
  rw [h.node_ptr] at f8
  have hb8 := h.base_regs hb f8.2.1 f8.2.2.1 f8.2.2.2.1 f8.2.2.2.2.1 f8.2.2.2.2.2.1 f8.2.2.2.2.2.2.1
    f8.2.2.2.2.2.2.2.1
  have pF := h.jmp_base hb8 362 0x130 5 l_362 671 (by decide) (by rw [ev_offset]; decide) f8.1
  have before := (((pj.append qB).append pj2).append qD).append pj3
  refine ⟨_, _, _, before.append (qE.append pF), ?_, ?_,
    Or.inr (Or.inr (Or.inr ⟨k9, k4, k6, rfl, ⟨hb8.rip _, rfl, f8.2.2.2.2.2.2.2.2, ?_, ?_, ?_⟩⟩))⟩
  · simp only [List.map_append, codeB, codeD, codeE, partSelectCode, if_neg k9, if_neg k4, if_neg k6]
    all_goals rfl
  · rw [before.access_append]
    simp only [List.map_append, codeB, codeD, codeE, partSelectAccess, k9, k4, k6, false_or, if_false]
    have empty : accessList (observe u [i194, i204, i208, i242, i246]) = [] := rfl
    have u7live : u7.ms = none := f6.2.1
    have u7node : u7.regs.get .r12 = nv a.node := by
      show u6.regs.get .r12 = _; rw [f6.2.2.2.2.1]; exact hb.r12
    have u7ctx : u7.regs.get .rbx = nv a.ctx := by
      show u6.regs.get .rbx = _; rw [f6.2.2.2.2.1]; exact hb.rbx
    simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, empty]
    ev_path [observe, accessList, List.flatMap_cons, List.flatMap_nil, u7live, u7node, u7ctx, accessOf_jmp]
    all_goals rfl
  · show u64At u8.mem.read _ = _; rw [f8.2.2.2.1]; exact P.cnt
  · show u64At u8.mem.read _ = _; rw [f8.2.2.2.1]; exact P.ptr
  · show Out m a u8.mem _; rw [f8.2.2.2.1]; exact P.out0

/-- Select a part, then complete a byte-list copy when selected. -/
theorem part_kinds {u : Cpu} {r b : Nat} (hrb : PartAt (slotRef m a) (nd m a) r b) (P : AtP e m a u 194 r b)
    (fne : Cc.ne.eval u.flags = !decide (nv (nd m a).kind = 9#64)) :
    ∃ tr t n, Piece e m a u t tr n ∧
      ((nd m a).kind = kindContainer ∧ n = 3 ∧ AtFields e m a t (b + partOffset m r) ∨
       (nd m a).kind = kindByteList ∧ n = 5 + (if writes m a then partCount m r + 7 else 5) ∧
         Done e m a t (W0 m a) ∨
       (nd m a).kind = kindBitList ∧ n = 5 ∧ AtP e m a t 248 r b ∨
       (nd m a).kind ≠ kindContainer ∧ (nd m a).kind ≠ kindByteList ∧ (nd m a).kind ≠ kindBitList ∧ n = 9 ∧
         At60 e m a t (nd m a).element (partCount m r) ((b + partOffset m r) % 2 ^ 64)) := by
  obtain ⟨tr, t, n, piece, _, _, exits⟩ := h.part_select P fne
  rcases exits with C | ⟨k4, rfl, B⟩ | I | E
  · exact ⟨tr, t, n, piece, Or.inl C⟩
  · obtain ⟨w0, _⟩ := h.w0_part hrb
    have hw : W0 m a = ByteArray.empty ++ bytesAt m (b + partOffset m r) (partCount m r) := by
      rw [w0]; unfold encPart; simp only [k4, show kindByteList ≠ kindContainer by decide, if_false, if_true]
    have sp := Ssz.Proofs.Reference.CallSite.EncodeChild.part_byteList h.allValid h.slotValid hrb k4
    obtain ⟨tr', u', copy, bu', pc', out', _⟩ := h.copy_out (c := 213) (Or.inr (Or.inl rfl)) t B.base B.rip
      (b + partOffset m r) (partCount m r) ByteArray.empty B.src B.count B.out0
      (by rw [h.len_eq, hw]; simp [Ssz.Layout.bytesAt_size]) (h.inspan_src sp) sp.1
    have jump := h.jmp_base bu' 237 0x2bd 5 l_237 943 (by decide) (by rw [ev_offset]; decide) pc'
    refine ⟨_, _, _, (piece.append copy).append jump, Or.inr (Or.inl ⟨k4, ?_,
      ⟨bu'.rip _, rfl, by rw [hw]; exact out'⟩⟩)⟩
    omega
  · exact ⟨tr, t, n, piece, Or.inr (Or.inr (Or.inl I))⟩
  · exact ⟨tr, t, n, piece, Or.inr (Or.inr (Or.inr E))⟩

end Setup

end Ssz.X86_64.ssz_encode_value
