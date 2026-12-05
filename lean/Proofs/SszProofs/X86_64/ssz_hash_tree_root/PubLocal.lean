import SszProofs.X86_64.ssz_hash_tree_root.Equal
import SszProofs.X86_64.ssz_subtree_root.PubTwo

/-! The local parts of `ssz_hash_tree_root` with their instructions, for the two-run proof.
Each existing piece (`head`, `err`, `ctx_part`, `to_callV`, `work_part`, `ok_tail`, `post`)
and a rebuilt run of the listed instructions start at one state with one length, so they
are one run (`run_unique`); the trace's instructions are the listed block, and the block
lemmas (`pre_access`, `ctx_access`, ...) give the access list from the start registers. -/
namespace Ssz.X86_64.ssz_hash_tree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.HashTreeRoot Ssz.Contract.L2 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved zeroD retI)
open Crypto.ARM64.Imported (DataAccess)

/-- A listed straight block of `ssz_hash_tree_root` as a run. -/
theorem rebuild (link : Link) (j : Nat) (blk : List Instr) (ok : listed htr j blk = true) (s : Cpu)
    (pc : s.rip = pcAt link j) (str : Straight link blk s) :
    ∃ T, Ssz.X86_64.Run link s T (runBlock blk s) ∧ T.map Prod.snd = blk := by
  have small := routines_end htr member
  have ts : textSize < 2 ^ 64 := by decide
  exact run_block_instrs link htr member blk j s
    (blockOk_of_straight link htr (fun j hj => routineAt_member member j hj) (by omega) blk j s ok pc str)

/-- A piece and a run of one length from one state have one trace. -/
theorem instrs_of {e : Env} {m : Bytes} {a : Args} {s t u : Cpu} {tr T : List (Val × Instr)} {n : Nat}
    (P : HPiece e m a s t tr n) (R : Ssz.X86_64.Run e.link s T u) (hl : n = T.length) : tr = T :=
  (ssz_child_level.run_unique P.run R (by rw [P.len]; exact hl)).1

/-- The reads of the pre block: the descriptor words at 0x28 and 8, the size word, the
root node's `scratch` word. -/
def preAcc (T S Q : Val) : List DataAccess :=
  [⟨false, T + 0x28, 8⟩, ⟨false, T + 8, 8⟩, ⟨false, S + 0, 8⟩, ⟨false, Q + 0x40, 8⟩]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The head with its access list. -/
theorem head_x : ∃ tr u, HPiece e m a e.cpu u tr 17 ∧
    Mid e m a (if scratchSize m a.scratch < (rootNode m a.type).scratch then 0xe1 else 0x35) u ∧
    accessList (observe e.cpu (tr.map Prod.snd)) =
      accessList (observe e.cpu (enterCode 0x28 4)) ++ preAcc (nv a.type) (nv a.scratch) (nv (rootAddr m a)) ∧
    Machine.calls e.link (observe e.cpu (tr.map Prod.snd)) = [] := by
  have r := h.room
  have live := h.adm.live
  obtain ⟨tr, u, P, M⟩ := h.head
  have st1 : Straight e.link (enterCode 0x28 4) e.cpu :=
    enter_straight e.cpu live 0x28 4 e.link h.adm.loaded.text (fun d d8 d48 => by
      have : e.cpu.regs.get .rsp - d = nv ((e.cpu.regs.get .rsp).toNat - d.toNat) := by
        rw [← h.rsp_sub d.toNat (by omega)]; simp
      rw [this]; exact h.textApart_stack _ (by omega) (by omega))
  obtain ⟨T1, R1, E1⟩ := rebuild e.link 0 (enterCode 0x28 4) l_enter e.cpu (by rw [h.adm.pc]; rfl) st1
  obtain ⟨l1, rip1, rsp1, g1, mem1⟩ := enter_final e.cpu live 0x28 4
  generalize hs1 : runBlock (enterCode 0x28 4) e.cpu = s1 at R1 l1 rip1 rsp1 g1 mem1
  have k1 : Keep0 e s1.mem := by rw [mem1]; exact h.keep0_M1
  have t1 : TextLoaded e.link s1.mem := h.keep0_text k1
  have pc1 : s1.rip = pcAt e.link 0x0e := by
    rw [rip1, h.adm.pc]; exact pcOf_next htr e.link 0 14
  obtain ⟨T2, R2, E2⟩ := rebuild e.link 0x0e preB l_pre s1 pc1 (pre_straight s1 l1 e.link t1)
  obtain ⟨l2, rip2, mem2, -, -, -, r12, -, -, rdi2, -, -, -, -⟩ := pre_facts s1 l1
  generalize hs2 : runBlock preB s1 = s2 at R2 l2 rip2 mem2 r12 rdi2
  have pc2 : s2.rip = pcAt e.link 0x2f := by rw [rip2, pc1, pcOf_next]
  have t2 : TextLoaded e.link s2.mem := by rw [mem2]; exact t1
  have R3 := one_run htr member e.link 0x2f jbI l_jb s2 pc2 l2 t2
  obtain rfl := instrs_of P (R1.append (R2.append R3)) (by
    simp only [List.length_append, List.length_singleton]
    rw [← List.length_map (f := Prod.snd) (as := T1), ← List.length_map (f := Prod.snd) (as := T2), E1, E2]; rfl)
  -- the root node address
  obtain ⟨d8, fit, n48, rA, rE, nE, _⟩ := h.desc_facts
  have rdi1 : s1.regs.get .rdi = nv a.type := by rw [g1 .rdi (by decide), h.rdi]
  have rdx1 : s1.regs.get .rdx = nv a.scratch := by rw [g1 .rdx (by decide), h.rdx]
  have w40 : s1.mem.readSize .q (s1.regs.get .rdi + 0x28) = nv (descriptorAt m a.type).root := by
    rw [rdi1, nv_add]; exact h.desc_u64 k1 40 (by omega)
  have w8 : s1.mem.readSize .q (s1.regs.get .rdi + 8) = nv (descriptorAt m a.type).nodesOffset := by
    rw [rdi1, nv_add]; exact h.desc_u64 k1 8 (by omega)
  have hroot : rootR s1 = nv (rootAddr m a) := by
    unfold rootR
    rw [w40, w8, rdi1, rE]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, BitVec.toNat_ofNat]
    rw [show (0x48 : Val).toNat = 72 from rfl]
    have : a.type + (descriptorAt m a.type).nodesOffset + 72 * (descriptorAt m a.type).root < 2 ^ 64 := by omega
    rw [Nat.mod_eq_of_lt this]
    have h1 : (descriptorAt m a.type).root % 2 ^ 64 * 72 % 2 ^ 64 = 72 * (descriptorAt m a.type).root := by
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [h1, Nat.mod_eq_of_lt (show (descriptorAt m a.type).nodesOffset < 2 ^ 64 by omega),
      Nat.mod_eq_of_lt (show a.type < 2 ^ 64 by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hm : (T1 ++ (T2 ++ [(s2.rip, jbI)])).map Prod.snd = enterCode 0x28 4 ++ (preB ++ [jbI]) := by
    simp only [List.map_append, E1, E2, List.map_cons, List.map_nil]
  refine ⟨_, u, P, M, ?_, ?_⟩
  · rw [hm, observe_append, hs1, observe_append, hs2, accessList_append, accessList_append, pre_access s1 l1,
      rdi1, rdx1, hroot]
    simp [preAcc, observe, accessList, jbI, accessOf_jcc]
  · rw [hm]
    apply MerkleRec.calls_none
    intro x hx
    have hi : x.2 ∈ enterCode 0x28 4 ++ (preB ++ [jbI]) := by
      rw [← MerkleRec.observe_instr (enterCode 0x28 4 ++ (preB ++ [jbI])) e.cpu]; exact List.mem_map_of_mem hx
    simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | hi | hi
    · exact (enter_plain _ _ x.2 hi).2
    · exact (pre_plain x.2 hi).2
    · rw [hi]; rfl

/-- Label 80 with its instruction. -/
theorem err_x {u : Cpu} (hu : Mid e m a 0xe1 u) :
    ∃ tr g, HPiece e m a u g tr 1 ∧ Exit e g ∧ g.regs.get .rax = 1 ∧ tr.map Prod.snd = [movE] := by
  obtain ⟨tr, g, P, X, ga, -⟩ := h.err hu
  have text : TextLoaded e.link u.mem := by rw [hu.mem]; exact h.keep0_text h.keep0_M1
  obtain rfl := instrs_of P (one_run htr member e.link 0xe1 movE l_err u hu.rip hu.live text) rfl
  exact ⟨_, g, P, X, ga, rfl⟩

/-- SETUP_CTX with its instructions. -/
theorem ctx_x {u : Cpu} (hu : Mid e m a 0x35 u) (hb : Big m a) :
    ∃ tr v, HPiece e m a u v tr 16 ∧ AtC e m a v ∧ tr.map Prod.snd = ctxB := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have r := h.room
  obtain ⟨tr, v, P, A⟩ := h.ctx_part hu hb
  have text : TextLoaded e.link u.mem := by rw [hu.mem]; exact h.keep0_text h.keep0_M1
  have tw (k : Nat) (hk : k ∈ [8, 16, 24, 96, 104, 112, 120, 128, 136]) :
      TextApart e.link (u.regs.get .rbp + BitVec.ofNat 64 k) := by
    have k8 : 8 ≤ k ∧ k ≤ 136 := by simp at hk; omega
    rw [hu.rbp, nv_nv]
    exact h.textApart_writable _ (by omega) (fun j hj => h.scr_w _ (by omega) (by omega))
  obtain ⟨T, R, E⟩ := rebuild e.link 0x35 ctxB l_ctx u hu.rip (ctx_straight u hu.live e.link text tw)
  obtain rfl := instrs_of P R (by rw [← List.length_map (f := Prod.snd) (as := T), E]; rfl)
  exact ⟨_, v, P, A, E⟩

/-- TOP_SLOT and the arguments of `ssz_value_level` with their instructions. -/
theorem slot_x {v : Cpu} (hv : AtC e m a v) (hb : Big m a) :
    ∃ tr w, HPiece e m a v w tr 12 ∧ AtV e m a w ∧ tr.map Prod.snd = slotB ++ argB := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have r := h.room
  have sp := h.sp_toNat
  have spv : SP e = nv ((e.cpu.regs.get .rsp).toNat - 88) := rfl
  obtain ⟨tr, w, P, A⟩ := h.to_callV hv hb
  have text : TextLoaded e.link v.mem := by
    rw [hv.mem]
    exact h.adm.loaded.text.frame (fun p hp => by
      have cd : code e.link p := Or.inl hp
      have nc : ¬CtxBytes a p := fun c => by
        have w : writable m a p := by
          right; show Within a.scratch (scratchSize m a.scratch) p
          rcases c with c | c <;> (unfold Within at c ⊢; omega)
        exact h.adm.dataApart p w cd
      rw [ctx_keep _ (by omega) p nc]
      exact h.keep0_M1 p (h.code_not_stack cd))
  obtain ⟨T1, R1, E1⟩ := rebuild e.link 0x88 slotB l_slot v hv.rip
    (slot_straight v hv.live e.link text (fun k hk => by
      have : k ≤ 16 := by simp at hk; omega
      rw [hv.rsp, spv, nv_nv]; exact h.textApart_stack _ (by omega) (by omega)))
  obtain ⟨l1, rip1, mem1, -, -⟩ := slot_facts v hv.live
  generalize hs1 : runBlock slotB v = s1 at R1 l1 rip1 mem1
  have t1 : TextLoaded e.link s1.mem := by
    rw [mem1]
    unfold slotM slotM0
    rw [hv.rsp, spv]
    simp only [ofNat_add_lit]
    rw [textLoaded_store (h.textApart_stack ((e.cpu.regs.get .rsp).toNat - 88 + 16) (by omega) (by omega)),
      textLoaded_store (h.textApart_stack ((e.cpu.regs.get .rsp).toNat - 88 + 8) (by omega) (by omega)),
      textLoaded_store (h.textApart_stack ((e.cpu.regs.get .rsp).toNat - 88 + 0) (by omega) (by omega))]
    exact text
  have pc1 : s1.rip = pcAt e.link 0xa3 := by rw [rip1, hv.rip, pcOf_next]
  obtain ⟨T2, R2, E2⟩ := rebuild e.link 0xa3 argB l_arg s1 pc1 (arg_straight s1 l1 e.link t1)
  obtain rfl := instrs_of P (R1.append R2) (by
    rw [List.length_append, ← List.length_map (f := Prod.snd) (as := T1), ← List.length_map (f := Prod.snd) (as := T2),
      E1, E2]; rfl)
  exact ⟨_, w, P, A, by rw [List.map_append, E1, E2]⟩

/-- The work size word and the arguments of `ssz_level_root` with their instructions. -/
theorem work_x (hb : Big m a) {f : Cpu} (hf : AfterV e m a f) :
    ∃ tr x, HPiece e m a f x tr 7 ∧ AtR e m a x ∧ tr.map Prod.snd = workB := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have r := h.room
  obtain ⟨tr, x, P, A⟩ := h.work_part hb hf
  have tw : TextApart e.link (f.regs.get .rbp + BitVec.ofNat 64 0x100) := by
    rw [hf.rbp, nv_nv]
    exact h.textApart_writable _ (by omega) (fun j hj => h.scr_w _ (by omega) (by omega))
  obtain ⟨T, R, E⟩ := rebuild e.link 0xbb workB l_work f hf.rip (work_straight f hf.live e.link hf.text tw)
  obtain rfl := instrs_of P R (by rw [← List.length_map (f := Prod.snd) (as := T), E]; rfl)
  exact ⟨_, x, P, A, E⟩

/-- `xor %eax, %eax; jmp 90f` with its instructions. -/
theorem ok_x {f : Cpu} (hf : AfterR e m a f) :
    ∃ tr g, HPiece e m a f g tr 2 ∧ Exit e g ∧ g.regs.get .rax = 0 ∧ tr.map Prod.snd = [zeroD, jmpI] := by
  obtain ⟨tr, g, P, X, ga, -⟩ := h.ok_tail hf
  have R1 := one_run htr member e.link 0xdd zeroD l_zero f hf.rip hf.live hf.text
  have st := zeroEax_step f hf.live 2
  generalize hZ : X86.step zeroD f = Z at R1
  have eZ : Z = X86.step zeroD f := hZ.symm
  have lZ : Z.ms = none := by rw [eZ, zeroD, st]; exact hf.live
  have pZ : Z.rip = pcAt e.link 0xdf := by rw [eZ, zeroD, st]; show f.rip + _ = _; rw [hf.rip, pcOf_next]
  have mZ : Z.mem = f.mem := by rw [eZ, zeroD, st]
  have R2 := one_run htr member e.link 0xdf jmpI l_jmp Z pZ lZ (by rw [mZ]; exact hf.text)
  obtain rfl := instrs_of P (R1.append R2) rfl
  exact ⟨_, g, P, X, ga, rfl⟩

/-- LEAVE with its instructions. -/
theorem post_x {f : Cpu} (hf : Exit e f) :
    ∃ tr W, HPiece e m a f W tr 7 ∧ W.ms = none ∧ W.rip = pcAt e.link 0xf4 ∧ W.flags.df = false ∧
      W.regs.get .rsp = e.cpu.regs.get .rsp ∧ (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧
      W.regs.get .rax = f.regs.get .rax ∧ W.mem = f.mem ∧ tr.map Prod.snd = leaveCode 0x28 4 := by
  obtain ⟨tr, W, P, rest⟩ := h.post hf
  obtain ⟨T, R, E⟩ := rebuild e.link 0xe6 (leaveCode 0x28 4) l_leave f hf.rip
    (leave_straight f hf.live _ _ _ hf.text)
  obtain rfl := instrs_of P R (by rw [← List.length_map (f := Prod.snd) (as := T), E]; rfl)
  exact ⟨_, W, P, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2.1, rest.2.2.2.2.2.1,
    rest.2.2.2.2.2.2, E⟩

end Setup

end Ssz.X86_64.ssz_hash_tree_root
