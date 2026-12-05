import SszProofs.X86_64.ssz_encode_value.Head
import SszProofs.X86_64.ssz_get_generalized_index.Arith
import SszProofs.X86_64.ssz_encode_value.Out

/-! ENTER and the head of `ssz_encode_value`: offsets 0 to 0x2e. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

def pHead : List (Nat × Instr) :=
  [(14, i14), (17, i17), (20, i20), (23, i23), (26, i26), (31, i31), (34, i34), (38, i38), (42, i42), (46, i46), (51, i51)]

theorem l_enter : listed ev 0 (enterCode 0x58 4) = true := by decide +kernel
theorem l_head : pathListed pHead = true := by decide +kernel

theorem enter_df' (s : Cpu) (live : s.ms = none) (frame : Val) (len : Nat) :
    (runBlock (enterCode frame len) s).flags.df = s.flags.df := by
  simp only [runBlock, enterCode, List.foldl]
  simp only [push_step, subRsp_step, live]
  exact df_sub _ _ _ _

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem enter_piece_instrs : ∃ tr, Piece e m a e.cpu (runBlock (enterCode 0x58 4) e.cpu) tr 7 ∧
    tr.map Prod.snd = enterCode 0x58 4 := by
  have r := h.rR
  have live := h.adm.live
  have rsps := enter_rsp e.cpu live 0x58 4
  have safe : SafeAcc e m a (accessList (observe e.cpu (enterCode 0x58 4))) := by
    rw [enter_access e.cpu live]
    intro acc hacc j hj
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
    left
    rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl <;> exact h.stack_sub _ (by decide) j hj
  have dep : ∀ x ∈ observe e.cpu (enterCode 0x58 4), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ e.bound := by
    intro x hx
    have := List.mem_map_of_mem (f := fun x : Cpu × Instr => x.1.regs.get .rsp) hx
    rw [rsps] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with c | c | c | c | c | c | c <;> rw [c]
    · have := h.depth_sub 0 (by omega); rwa [Nat.sub_zero, ← h.rspR] at this
    · rw [show (8 : Val) = BitVec.ofNat 64 8 from rfl, h.rsp_sub 8 (by omega)]; exact h.depth_sub 8 (by omega)
    · rw [show (16 : Val) = BitVec.ofNat 64 16 from rfl, h.rsp_sub 16 (by omega)]; exact h.depth_sub 16 (by omega)
    · rw [show (24 : Val) = BitVec.ofNat 64 24 from rfl, h.rsp_sub 24 (by omega)]; exact h.depth_sub 24 (by omega)
    · rw [show (32 : Val) = BitVec.ofNat 64 32 from rfl, h.rsp_sub 32 (by omega)]; exact h.depth_sub 32 (by omega)
    · rw [show (40 : Val) = BitVec.ofNat 64 40 from rfl, h.rsp_sub 40 (by omega)]; exact h.depth_sub 40 (by omega)
    · rw [show (48 : Val) = BitVec.ofNat 64 48 from rfl, h.rsp_sub 48 (by omega)]; exact h.depth_sub 48 (by omega)
  exact block_piece_instrs 0 (enterCode 0x58 4) l_enter e.cpu (by rw [h.adm.pc]; rfl)
    (enter_straight e.cpu live 0x58 4 e.link h.adm.loaded.text (fun d d8 d48 => by
      have : e.cpu.regs.get .rsp - d = nv (R e - d.toNat) := by
        rw [← h.rsp_sub d.toNat (by omega)]; simp
      rw [this]
      apply textApart_nat _ _ (by omega)
      intro p plo phi
      have hs : stack e p := by
        have : p = nv (R e - 136 + (p.toNat - (R e - 136))) := by
          apply BitVec.eq_of_toNat_eq; rw [nv_toNat (by omega)]; omega
        rw [this]; exact h.frame_stack _ (by omega)
      exact (h.adm.stackApart p hs).1))
    (enter_plain _ _) safe dep

theorem enter_piece : ∃ tr, Piece e m a e.cpu (runBlock (enterCode 0x58 4) e.cpu) tr 7 := by
  obtain ⟨tr, piece, _⟩ := h.enter_piece_instrs
  exact ⟨tr, piece⟩

theorem head_ok (s : Cpu) (live : s.ms = none) (pc : s.rip = pcAt e.link 14) (ok : MemOK e m a s.mem)
    (hsp : s.regs.get .rsp = SP e) (hdi : s.regs.get .rdi = nv a.ctx) (hsi : s.regs.get .rsi = nv a.node)
    (hcx : s.regs.get .rcx = nv a.cursor) (hdx : s.regs.get .rdx = nv a.slot) : PathOk e m a pHead s := by
  have text := h.text_of ok
  simp only [pHead]
  ev_path [live, pc, text, hsp, hdi, hsi, hcx, hdx, h.depth_sub 136 (by decide), SP]
  have T72 := h.text_of (h.memOK_store ok 72 (by decide) (s.mem.readSize .q (nv a.cursor)))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.cursor_safe_r
  · exact h.safe_frame true 72 8 (by decide)
  · exact T72
  · exact h.slot_safe0
  · exact T72
  · exact h.slot_safe 8 (by decide)
  · exact T72
  · exact h.slot_safe 16 (by decide)
  · exact T72
  · exact h.node_safe0
  · exact T72
  · exact h.safe_frame true 32 8 (by decide)
  · exact h.text_of (h.memOK_store (h.memOK_store ok 72 (by decide) _) 32 (by decide) _)

set_option maxHeartbeats 4000000 in
/-- ENTER and the head: the state at the `jz` of offset 0x2e. -/
theorem head_instrs : ∃ tr u, Piece e m a e.cpu u tr 18 ∧
    tr.map Prod.snd = enterCode 0x58 4 ++ pHead.map Prod.snd ∧ Base e m a u ∧ u.rip = pcAt e.link 54 ∧
    u.regs.get .r14 = nv (sl m a).p ∧ u.regs.get .r15 = nv (sl m a).b ∧ u.regs.get .rax = nv (sl m a).form ∧
    u.regs.get .rcx = nv (nd m a).kind ∧ Cc.e.eval u.flags = decide (nv (sl m a).form = 0) ∧
    Out m a u.mem ByteArray.empty := by
  have r := h.rR
  have live := h.adm.live
  obtain ⟨tr1, p1, seq1⟩ := h.enter_piece_instrs
  obtain ⟨l1, rip1, rsp1, g1, mem1⟩ := enter_final e.cpu live 0x58 4
  generalize hs1 : runBlock (enterCode 0x58 4) e.cpu = s1 at p1 l1 rip1 rsp1 g1 mem1
  have df1 : s1.flags.df = false := by rw [← hs1, enter_df' e.cpu live, h.adm.direction]
  have sp1 : s1.regs.get .rsp = SP e := by
    rw [rsp1, show (48 : Val) = BitVec.ofNat 64 48 from rfl, h.rsp_sub 48 (by omega), SP]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, nv_toNat (by omega), nv_toNat (by omega)]
    rw [show (0x58 : Val).toNat = 88 from rfl]; omega
  have ok1 : MemOK e m a s1.mem := by rw [mem1]; exact h.memOK_M1
  have pc1 : s1.rip = pcAt e.link 14 := by rw [rip1, h.adm.pc]; exact pc_next e.link 0 14
  have hdi : s1.regs.get .rdi = nv a.ctx := by rw [g1 _ (by decide)]; exact h.rdi
  have hsi : s1.regs.get .rsi = nv a.node := by rw [g1 _ (by decide)]; exact h.rsi
  have hdx : s1.regs.get .rdx = nv a.slot := by rw [g1 _ (by decide)]; exact h.rdx
  have hcx : s1.regs.get .rcx = nv a.cursor := by rw [g1 _ (by decide)]; exact h.rcx
  obtain ⟨tr2, p2, seq2⟩ := path_piece_instrs pHead s1 l_head (h.head_ok s1 l1 pc1 ok1 sp1 hdi hsi hcx hdx)
  have ok72 : MemOK e m a (s1.mem.writeSize .q (nv (R e - 136 + 72)) (nv (u64At s1.mem.read a.cursor))) :=
    h.memOK_store ok1 72 (by decide) _
  have L0 := h.slot_load0 ok72
  have L8 := h.slot_load ok72 8 (by decide)
  have L16 := h.slot_load ok72 16 (by decide)
  have N0 := h.node_load0 ok72
  have c0 : u64At s1.mem.read a.cursor = u64At m a.cursor := by
    have cf := h.cursor_frame
    have cuf := h.cursorFits
    rw [mem1, show m = e.cpu.mem.read from funext fun p => (h.adm.memory p).symm]
    apply ssz_child_level.u64_congr
    intro i hi
    rw [pushMem_outside _ _ _ (by unfold R at r; omega) _ (by rw [nv_toNat (by omega)]; unfold R at cf; omega)]
  have CR := h.cursor_read s1.mem
  refine ⟨tr1 ++ tr2, _, p1.append p2, by rw [List.map_append, seq1, seq2],
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [pHead] <;> ev_path [l1, pc1, sp1, hdi, hsi, hdx, hcx, L0, L8, L16, N0, CR, SP, df_logic, df1,
      ssz_get_generalized_index.e_logic]
  · exact h.memOK_store (h.memOK_store ok1 72 (by decide) _) 32 (by decide) _
  · rw [h.local_same _ 32 (by decide), nv_toNat (ssz_child_level.u64_lt _ _), h.kind_eq]
  · rw [h.local_other _ 32 72 (by decide) (by decide) (by decide), h.local_same _ 72 (by decide),
      nv_toNat (ssz_child_level.u64_lt _ _)]
    exact c0
  · rfl
  · rfl
  · rfl
  · rw [h.kind_eq]
  · rfl
  · refine ⟨?_, fun _ i => absurd i.isLt (by simp)⟩
    have cf := h.cursor_frame
    have cuf := h.cursorFits
    rw [ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _,
      ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _, mem1]
    show u64At _ a.cursor = u64At m a.cursor + 0
    rw [Nat.add_zero, show m = e.cpu.mem.read from funext fun p => (h.adm.memory p).symm]
    apply ssz_child_level.u64_congr
    intro i hi
    rw [pushMem_outside _ _ _ (by unfold R at r; omega) _ (by rw [nv_toNat (by omega)]; unfold R at cf; omega)]

theorem head : ∃ tr u, Piece e m a e.cpu u tr 18 ∧ Base e m a u ∧ u.rip = pcAt e.link 54 ∧
    u.regs.get .r14 = nv (sl m a).p ∧ u.regs.get .r15 = nv (sl m a).b ∧ u.regs.get .rax = nv (sl m a).form ∧
    u.regs.get .rcx = nv (nd m a).kind ∧ Cc.e.eval u.flags = decide (nv (sl m a).form = 0) ∧
    Out m a u.mem ByteArray.empty := by
  obtain ⟨tr, u, piece, _, facts⟩ := h.head_instrs
  exact ⟨tr, u, piece, facts⟩

end Setup

end Ssz.X86_64.ssz_encode_value
