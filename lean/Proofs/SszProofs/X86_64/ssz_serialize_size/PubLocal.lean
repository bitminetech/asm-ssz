import SszProofs.X86_64.ssz_serialize_size.Equal
import SszProofs.X86_64.ssz_subtree_root.PubTwo

/-! The local parts of the shared top of `ssz_serialize_size` and `ssz_serialize` with their
instructions, for the two-run proof of the public trace. Each existing piece (`head`, `err`,
`ctx_part`, `to_call`, `chk`, `post`) and a rebuilt run of the listed instructions start at one
state with one length, so they are one run (`run_unique`); the trace's instructions are the listed
block, and the block lemmas (`pre_access`, `ctx_access`, ...) give the access list from the start
registers. -/
namespace Ssz.X86_64.SerTop
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved zeroD retI)
open Ssz.X86_64.ssz_hash_tree_root (preB pre_facts pre_access pre_rsp pre_straight rootR slotB slot_facts slot_access
  slotM slotM0 movE jmpI)
open Crypto.ARM64.Imported (DataAccess)

/-- A listed straight block of routine `r` as a run. -/
theorem rebuild (r : Routine) (member : r ∈ routines) (link : Link) (j : Nat) (blk : List Instr)
    (ok : listed r j blk = true) (s : Cpu) (pc : s.rip = pcOf r link j) (str : Straight link blk s) :
    ∃ T, Ssz.X86_64.Run link s T (runBlock blk s) ∧ T.map Prod.snd = blk := by
  have small := routines_end r member
  have ts : textSize < 2 ^ 64 := by decide
  exact run_block_instrs link r member blk j s
    (blockOk_of_straight link r (fun j hj => routineAt_member member j hj) (by omega) blk j s ok pc str)

/-- A piece and a run of one length from one state have one trace. -/
theorem instrs_of {e : Env} {N : Nat} {Al : Bool → Address → Prop} {C : String → Prop} {s t u : Cpu}
    {tr T : List (Val × Instr)} {n : Nat} (P : Piece e N Al C s t tr n) (R : Ssz.X86_64.Run e.link s T u)
    (hl : n = T.length) : tr = T :=
  (ssz_child_level.run_unique P.run R (by rw [P.len]; exact hl)).1

/-- The reads of the pre block: the descriptor words at 0x28 and 8, the size word, the root
node's `scratch` word. -/
def preAcc (T S Q : Val) : List DataAccess :=
  [⟨false, T + 0x28, 8⟩, ⟨false, T + 8, 8⟩, ⟨false, S + 0, 8⟩, ⟨false, Q + 0x40, 8⟩]

namespace Setup
variable {r : Routine} {e : Env} {m : Bytes} {a : Args} {R : Address → Prop} (h : Setup r e m a R)
include h

/-- The head with its access list. -/
theorem head_x (C : TopCode r) : ∃ tr u, SPiece e m a R e.cpu u tr 17 ∧
    Mid r e m a (if scratchSize m a.scratch < (rootNode m a.type).scratch then C.jE else 0x35) u ∧
    accessList (observe e.cpu (tr.map Prod.snd)) =
      accessList (observe e.cpu (enterCode 0x38 4)) ++ preAcc (nv a.type) (nv a.scratch) (nv (rootAddr m a)) ∧
    Machine.calls e.link (observe e.cpu (tr.map Prod.snd)) = [] := by
  have rm := h.room
  have live := h.adm.live
  obtain ⟨tr, u, P, M⟩ := h.head C
  have st1 : Straight e.link (enterCode 0x38 4) e.cpu :=
    enter_straight e.cpu live 0x38 4 e.link h.adm.loaded.text (fun d d8 d48 => by
      have : e.cpu.regs.get .rsp - d = nv ((e.cpu.regs.get .rsp).toNat - d.toNat) := by
        rw [← h.rsp_sub d.toNat (by omega)]; simp
      rw [this]; exact h.textApart_stack _ (by omega) (by omega))
  obtain ⟨T1, R1, E1⟩ := rebuild r C.member e.link 0 (enterCode 0x38 4) C.l_enter e.cpu (by rw [h.adm.pc]; rfl) st1
  obtain ⟨l1, rip1, rsp1, g1, mem1⟩ := enter_final e.cpu live 0x38 4
  generalize hs1 : runBlock (enterCode 0x38 4) e.cpu = s1 at R1 l1 rip1 rsp1 g1 mem1
  have k1 : Keep0 e s1.mem := by rw [mem1]; exact h.keep0_M1
  have t1 : TextLoaded e.link s1.mem := h.keep0_text k1
  have pc1 : s1.rip = pcOf r e.link 0x0e := by
    rw [rip1, h.adm.pc]; exact pcOf_next r e.link 0 14
  obtain ⟨T2, R2, E2⟩ := rebuild r C.member e.link 0x0e preB C.l_pre s1 pc1 (pre_straight s1 l1 e.link t1)
  obtain ⟨l2, rip2, mem2, -, -, -, -, -, -, -, -, -, -, -⟩ := pre_facts s1 l1
  generalize hs2 : runBlock preB s1 = s2 at R2 l2 rip2 mem2
  have pc2 : s2.rip = pcOf r e.link 0x2f := by rw [rip2, pc1, pcOf_next]
  have t2 : TextLoaded e.link s2.mem := by rw [mem2]; exact t1
  have R3 := one_run r C.member e.link 0x2f (jbI C.dj) C.l_jb s2 pc2 l2 t2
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
  have hm : (T1 ++ (T2 ++ [(s2.rip, jbI C.dj)])).map Prod.snd = enterCode 0x38 4 ++ (preB ++ [jbI C.dj]) := by
    simp only [List.map_append, E1, E2, List.map_cons, List.map_nil]
  refine ⟨_, u, P, M, ?_, ?_⟩
  · rw [hm, observe_append, hs1, observe_append, hs2, accessList_append, accessList_append, pre_access s1 l1,
      rdi1, rdx1, hroot]
    simp [preAcc, observe, accessList, jbI, accessOf_jcc]
  · rw [hm]
    apply MerkleRec.calls_none
    intro x hx
    have hi : x.2 ∈ enterCode 0x38 4 ++ (preB ++ [jbI C.dj]) := by
      rw [← MerkleRec.observe_instr (enterCode 0x38 4 ++ (preB ++ [jbI C.dj])) e.cpu]; exact List.mem_map_of_mem hx
    simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | hi | hi
    · exact (enter_plain _ _ x.2 hi).2
    · exact (ssz_hash_tree_root.pre_plain x.2 hi).2
    · rw [hi]; rfl

/-- Label 80 with its instruction. -/
theorem err_x (C : TopCode r) {u : Cpu} (hu : Mid r e m a C.jE u) :
    ∃ tr g, SPiece e m a R u g tr 1 ∧ Exit r e (C.jE + 5) g ∧ g.regs.get .rax = 1 ∧ tr.map Prod.snd = [movE] := by
  obtain ⟨tr, g, P, X, ga, -⟩ := h.err C hu
  have text : TextLoaded e.link u.mem := by rw [hu.mem]; exact h.keep0_text h.keep0_M1
  obtain rfl := instrs_of P (one_run r C.member e.link C.jE movE C.l_err u hu.rip hu.live text) rfl
  exact ⟨_, g, P, X, ga, rfl⟩

/-- SETUP_CTX with its instructions. -/
theorem ctx_x (C : TopCode r) {u : Cpu} (hu : Mid r e m a 0x35 u) (hb : Big m a) :
    ∃ tr v, SPiece e m a R u v tr 16 ∧ AtC r e m a v ∧ tr.map Prod.snd = ctxB C.dz := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have rm := h.room
  obtain ⟨tr, v, P, A⟩ := h.ctx_part C hu hb
  have text : TextLoaded e.link u.mem := by rw [hu.mem]; exact h.keep0_text h.keep0_M1
  have tw (k : Nat) (hk : k ∈ [8, 16, 24, 96, 104, 112, 120, 128, 136]) :
      TextApart e.link (u.regs.get .rbp + BitVec.ofNat 64 k) := by
    have k8 : 8 ≤ k ∧ k ≤ 136 := by simp at hk; omega
    rw [hu.rbp, nv_nv]
    exact h.textApart_writable _ (by omega) (fun j hj => h.scr_w _ (by omega) (by omega))
  obtain ⟨T, R', E⟩ := rebuild r C.member e.link 0x35 (ctxB C.dz) C.l_ctx u hu.rip
    (ctx_straight u hu.live C.dz e.link text tw)
  obtain rfl := instrs_of P R' (by rw [← List.length_map (f := Prod.snd) (as := T), E]; rfl)
  exact ⟨_, v, P, A, E⟩

/-- LEAVE with its instructions. -/
theorem post_x (C : TopCode r) {f : Cpu} (hf : Exit r e (C.jE + 5) f) :
    ∃ tr W, SPiece e m a R f W tr 7 ∧ W.ms = none ∧ W.rip = pcOf r e.link (C.jE + 19) ∧ W.flags.df = false ∧
      W.regs.get .rsp = e.cpu.regs.get .rsp ∧ (∀ g ∈ calleeSaved, W.regs.get g = e.cpu.regs.get g) ∧
      W.regs.get .rax = f.regs.get .rax ∧ W.mem = f.mem ∧ tr.map Prod.snd = leaveCode 0x38 4 := by
  obtain ⟨tr, W, P, rest⟩ := h.post C hf
  obtain ⟨T, R', E⟩ := rebuild r C.member e.link (C.jE + 5) (leaveCode 0x38 4) C.l_leave f hf.rip
    (leave_straight f hf.live _ _ _ hf.text)
  obtain rfl := instrs_of P R' (by rw [← List.length_map (f := Prod.snd) (as := T), E]; rfl)
  exact ⟨_, W, P, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1, rest.2.2.2.2.1, rest.2.2.2.2.2.1,
    rest.2.2.2.2.2.2, E⟩

end Setup

end Ssz.X86_64.SerTop
