import SszProofs.X86_64.ssz_encode_value.Dispatch

/-! Instruction observations from the encoder entry through its dispatch. -/
namespace Ssz.X86_64.ssz_encode_value

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private def headAccess (sp : Val) (a : Args) : List DataAccess :=
  [⟨false, nv a.cursor, 8⟩, ⟨true, sp + 72#64, 8⟩,
    ⟨false, nv a.slot, 8⟩, ⟨false, nv (a.slot + 8), 8⟩, ⟨false, nv (a.slot + 16), 8⟩,
    ⟨false, nv a.node, 8⟩, ⟨true, sp + 32#64, 8⟩]

private theorem head_path_access {s : Cpu} {sp : Val} {a : Args} (live : s.ms = none)
    (rsp : s.regs.get .rsp = sp) (si : s.regs.get .rsi = nv a.node)
    (cx : s.regs.get .rcx = nv a.cursor) (dx : s.regs.get .rdx = nv a.slot) :
    accessList (observe s (pHead.map Prod.snd)) = headAccess sp a := by
  have zero : sp + (0 : Val) = sp := by
    change sp + 0#64 = sp
    exact BitVec.add_zero sp
  ev_path [pHead, observe, accessList, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    headAccess, live, rsp, si, cx, dx]
  all_goals simp only [zero, List.cons_append, List.nil_append]

private theorem dispatch_tail_access {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {s : Cpu} (B : Base e m a s) (pc : s.rip = pcAt e.link 54) :
    accessList (observe s (dispatchTail (sl m a).form (nd m a).sszSize (nd m a).kind)) =
      if (sl m a).form = 0 then [⟨false, nv a.node + 24#64, 8⟩] else [] := by
  have jump : (X86.step i54 s).regs.get .r12 = nv a.node := by
    change (X86.step ⟨.jcc .e 0x13#64, 2⟩ s).regs.get .r12 = _
    by_cases taken : Cc.e.eval s.flags = true
    · have next : canonical (s.rip + 2#64 + 0x13#64) = true := by
        rw [pc, pc_jump e.link 54 2 75 (0x13#64) (by rw [ev_offset]; decide)]
        exact pc_canonical e.link h.adm.valid 75 (by decide)
      rw [jcc_taken s B.live .e 0x13#64 2 taken next]
      exact B.r12
    · have fall : Cc.e.eval s.flags = false := Bool.eq_false_of_not_eq_true taken
      rw [jcc_not s B.live .e 0x13#64 2 fall]
      exact B.r12
  by_cases hf : (sl m a).form = 0 <;> by_cases hs : (nd m a).sszSize = 0 <;>
    by_cases hk : (nd m a).kind = kindContainer
  all_goals
    simp only [dispatchTail, hf, hs, hk, if_true, if_false, List.cons_append, List.nil_append, observe, accessList,
      List.flatMap_cons, List.flatMap_nil, accessOf_jcc, accessOf_jmp, accessOf_binRegImm, accessOf_binRegReg,
      accessOf_movReg, accessOf_load, List.nil_append, jump, Ea.addr, Ea.offset, BitVec.add_zero]

theorem dispatch_calls (link : Link) (s : Cpu) (form size kind : Nat) :
    Machine.calls link (observe s ((enterCode 0x58 4 ++ pHead.map Prod.snd) ++ dispatchTail form size kind)) = [] := by
  apply calls_none
  intro x hx
  have h : ((enterCode 0x58 4 ++ pHead.map Prod.snd) ++ dispatchTail form size kind).all
      (fun i => !isCall i) = true := by
    by_cases hf : form = 0 <;> by_cases hs : size = 0 <;> by_cases hk : kind = kindContainer <;>
      simp only [dispatchTail, hf, hs, hk, if_true, if_false] <;> decide
  have mem : x.2 ∈ (enterCode 0x58 4 ++ pHead.map Prod.snd) ++ dispatchTail form size kind := by
    simpa only [observe_instr] using List.mem_map_of_mem (f := Prod.snd) hx
  simpa only [Bool.not_eq_true'] using List.all_eq_true.mp h x.2 mem

theorem dispatch_access {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) :
    accessList (observe e.cpu ((enterCode 0x58 4 ++ pHead.map Prod.snd) ++
      dispatchTail (sl m a).form (nd m a).sszSize (nd m a).kind)) =
    [⟨true, e.cpu.regs.get .rsp - 8, 8⟩, ⟨true, e.cpu.regs.get .rsp - 16, 8⟩,
     ⟨true, e.cpu.regs.get .rsp - 24, 8⟩, ⟨true, e.cpu.regs.get .rsp - 32, 8⟩,
     ⟨true, e.cpu.regs.get .rsp - 40, 8⟩, ⟨true, e.cpu.regs.get .rsp - 48, 8⟩] ++
       headAccess (SP e) a ++ (if (sl m a).form = 0 then [⟨false, nv a.node + 24#64, 8⟩] else []) := by
  obtain ⟨trace, u, piece, seq, base, pc, _⟩ := h.head_instrs
  have fin := Machine.Run.final piece.run
  rw [seq] at fin
  have initial := h.rR
  obtain ⟨live, _, rsp, regs, _⟩ := enter_final e.cpu h.adm.live 0x58 4
  have sp : (runBlock (enterCode 0x58 4) e.cpu).regs.get .rsp = SP e := by
    rw [rsp, show (48 : Val) = BitVec.ofNat 64 48 from rfl, h.rsp_sub 48 (by omega), SP]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, nv_toNat (by omega), nv_toNat (by omega)]
    rw [show (0x58 : Val).toNat = 88 from rfl]; omega
  have si : (runBlock (enterCode 0x58 4) e.cpu).regs.get .rsi = nv a.node := by rw [regs _ (by decide)]; exact h.rsi
  have cx : (runBlock (enterCode 0x58 4) e.cpu).regs.get .rcx = nv a.cursor := by rw [regs _ (by decide)]; exact h.rcx
  have dx : (runBlock (enterCode 0x58 4) e.cpu).regs.get .rdx = nv a.slot := by rw [regs _ (by decide)]; exact h.rdx
  rw [observe_append, fin, accessList_append, observe_append, accessList_append,
    enter_access e.cpu h.adm.live, head_path_access live sp si cx dx, dispatch_tail_access h base pc]

end Ssz.X86_64.ssz_encode_value
