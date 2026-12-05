import SszProofs.X86_64.ssz_serialize_size.PubLocal

/-! The slot, cursor and argument blocks before the measuring call, and `test`/`jne` after it,
with their instructions and access lists (see `PubLocal`). -/
namespace Ssz.X86_64.SerTop
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved zeroD retI stI)
open Ssz.X86_64.ssz_hash_tree_root (preB slot_facts slot_access slot_straight slotM slotM0 movE jmpI)
open Crypto.ARM64.Imported (DataAccess)

theorem chk_access (d : Val) (s : Cpu) : accessList (observe s [testI, jneI d]) = [] := by
  simp [observe, accessList, testI, jneI, accessOf_binRegReg, accessOf_jcc]

namespace Setup
variable {r : Routine} {e : Env} {m : Bytes} {a : Args} {R : Address → Prop} (h : Setup r e m a R)
include h

/-- TOP_SLOT, the cursor word and the arguments with their instructions and access list. -/
theorem call_x (C : TopCode r) {v : Cpu} (hv : AtC r e m a v) (hb : Big m a) :
    ∃ tr w, SPiece e m a R v w tr 12 ∧ AtCall r e m a (CtxBytes a) 0xba 0 0 w ∧
      tr.map Prod.snd = ssz_hash_tree_root.slotB ++ [curI] ++ argB ∧
      accessList (observe v (tr.map Prod.snd)) = accessList (observe v ssz_hash_tree_root.slotB) ++ [⟨true, SP e + 0x20, 8⟩] := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  have rm := h.room
  have sp := h.sp_toNat
  have spv : SP e = nv ((e.cpu.regs.get .rsp).toNat - 104) := rfl
  obtain ⟨tr, w, P, A⟩ := h.to_call C hv hb
  have text : TextLoaded e.link v.mem := by
    rw [hv.mem]
    exact h.adm.loaded.text.frame (fun p hp => by
      have cd : code e.link p := Or.inl hp
      have nc : ¬CtxBytes a p := fun c => h.adm.dataApart p (h.ctx_w hb p c) cd
      rw [ctx_keep _ (by omega) p nc]
      exact h.keep0_M1 p (h.code_not_stack cd))
  obtain ⟨T1, R1, E1⟩ := rebuild r C.member e.link 0x88 ssz_hash_tree_root.slotB C.l_slot v hv.rip
    (slot_straight v hv.live e.link text (fun k hk => by
      have : k ≤ 16 := by simp at hk; omega
      rw [hv.rsp, spv, nv_nv]; exact h.textApart_stack _ (by omega) (by omega)))
  obtain ⟨l1, rip1, mem1, df1, g1⟩ := slot_facts v hv.live
  generalize hw1 : runBlock ssz_hash_tree_root.slotB v = w1 at R1 l1 rip1 mem1 df1 g1
  have sp1 : w1.regs.get .rsp = SP e := by rw [g1 .rsp (by decide), hv.rsp]
  have text1 : TextLoaded e.link w1.mem := by
    rw [mem1]; unfold slotM slotM0
    rw [hv.rsp, spv]
    simp only [ofNat_add_lit]
    rw [textLoaded_store (h.textApart_stack ((e.cpu.regs.get .rsp).toNat - 104 + 16) (by omega) (by omega)),
      textLoaded_store (h.textApart_stack ((e.cpu.regs.get .rsp).toNat - 104 + 8) (by omega) (by omega)),
      textLoaded_store (h.textApart_stack ((e.cpu.regs.get .rsp).toNat - 104 + 0) (by omega) (by omega))]
    exact text
  have pc1 : w1.rip = pcOf r e.link 0xa3 := by rw [rip1, hv.rip, pcOf_next]
  have R2 := one_run r C.member e.link 0xa3 curI C.l_cur w1 pc1 l1 text1
  have st2 : X86.step curI w1 = {w1 with mem := w1.mem.writeSize .q (w1.regs.get .rsp + 0x20) 0, rip := w1.rip + BitVec.ofNat 64 9} :=
    stImm_step w1 l1 .rsp 0x20 0 9
  rw [st2] at R2
  generalize hw2 : ({w1 with mem := w1.mem.writeSize .q (w1.regs.get .rsp + 0x20) 0, rip := w1.rip + BitVec.ofNat 64 9} : Cpu) = w2 at R2
  have l2 : w2.ms = none := by rw [← hw2]; exact l1
  have pc2 : w2.rip = pcOf r e.link 0xac := by rw [← hw2]; show w1.rip + _ = _; rw [pc1, pcOf_next]
  have mem2 : w2.mem = w1.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 104 + 32)) 0 := by
    rw [← hw2]; show w1.mem.writeSize .q (w1.regs.get .rsp + 0x20) 0 = _; rw [sp1, spv, ofNat_add_lit]
  have text2 : TextLoaded e.link w2.mem := by
    rw [mem2, textLoaded_store (h.textApart_stack _ (by omega) (by omega))]; exact text1
  obtain ⟨T3, R3, E3⟩ := rebuild r C.member e.link 0xac argB C.l_arg w2 pc2 (arg_straight w2 l2 e.link text2)
  obtain rfl := instrs_of P ((R1.append R2).append R3) (by
    simp only [List.length_append, List.length_singleton]
    rw [← List.length_map (f := Prod.snd) (as := T1), ← List.length_map (f := Prod.snd) (as := T3), E1, E3]; rfl)
  have hm : (T1 ++ [(w1.rip, curI)] ++ T3).map Prod.snd = ssz_hash_tree_root.slotB ++ [curI] ++ argB := by
    simp only [List.map_append, E1, E3, List.map_cons, List.map_nil]
  refine ⟨_, w, P, A, hm, ?_⟩
  rw [hm, observe_append, accessList_append, observe_append, accessList_append, hw1, arg_access]
  have ac : accessList (observe w1 [curI]) = [⟨true, SP e + 0x20, 8⟩] := by
    simp [observe, accessList, curI, stI, accessOf_stImm, sp1]
  rw [ac, List.append_nil]

/-- `test` and `jne` with their instructions. -/
theorem chk_x (C : TopCode r) {f : Cpu} (live : f.ms = none) (text : TextLoaded e.link f.mem)
    (df : f.flags.df = false) (rip : f.rip = pcOf r e.link 0xbf) (rsp : f.regs.get .rsp = SP e) :
    ∃ tr g, SPiece e m a R f g tr 2 ∧ g.ms = none ∧ g.mem = f.mem ∧ g.regs = f.regs ∧ g.flags.df = false ∧
      (f.regs.get .rax = 0 → g.rip = pcOf r e.link 0xc4) ∧
      (f.regs.get .rax ≠ 0 → g.rip = pcOf r e.link (C.jE + 5)) ∧ tr.map Prod.snd = [testI, jneI C.dn] := by
  obtain ⟨tr, g, P, rest⟩ := h.chk C live text df rip rsp
  have R1 := one_run r C.member e.link 0xbf testI C.l_test f rip live text
  rw [show X86.step testI f = _ from testRR_step f live .rax 3] at R1
  generalize ht : ({f with rip := f.rip + BitVec.ofNat 64 3, flags := Flags.logic .q (f.regs.get .rax) (f.oracle.bits f.oracle.cursor) f.flags, oracle := f.oracle.draw.2} : Cpu) = t at R1
  have tl : t.ms = none := by rw [← ht]; exact live
  have tm : t.mem = f.mem := by rw [← ht]
  have tp : t.rip = pcOf r e.link 0xc2 := by rw [← ht]; show f.rip + _ = _; rw [rip, pcOf_next]
  have R2 := one_run r C.member e.link 0xc2 (jneI C.dn) C.l_jne t tp tl (by rw [tm]; exact text)
  obtain rfl := instrs_of P (R1.append R2) rfl
  exact ⟨_, g, P, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2.1, rest.2.2.2.2.2, rfl⟩

end Setup

end Ssz.X86_64.SerTop
