import SszProofs.X86_64.ssz_deserialize_size.PubBase
import SszProofs.X86_64.ssz_deserialize.Ctx
import SszProofs.X86_64.ssz_deserialize.PubInputs
import SszProofs.X86_64.ssz_subtree_root.PubTwo

/-! The public accesses of the x86-64 entry, up to the scratch size branch. -/
namespace Ssz.X86_64.ssz_deserialize
open Ssz.X86_64.DeSer (dsr preD jbI ctxD ctx_straight ctx_access pre_straight pre_facts pre_access rebuild_block piece_trace_eq ctx_plain)
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.Deserialize Ssz.Contract.L2 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_hash_tree_root (rootR)
open Crypto.ARM64.Imported (DataAccess)

/-- The reads of the pre block: the descriptor words at 0x28 and 8, the size word, the root
node's `scratch` word. -/
def headReads (T S Q : Val) : List DataAccess :=
  [⟨false, T + 0x28, 8⟩, ⟨false, T + 8, 8⟩, ⟨false, S + 0, 8⟩, ⟨false, Q + 0x40, 8⟩]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The head with its access list. -/
theorem head_x (C : HeadCode dsr) : ∃ tr u, SPiece e m a e.cpu u tr 17 ∧
    Mid dsr e m a (if scratchSize m a.scratch < (rootNode m a.type).scratch then C.jE else 0x35) u ∧
    accessList (observe e.cpu (tr.map Prod.snd)) =
      accessList (observe e.cpu (enterCode 0x48 4)) ++ headReads (nv a.type) (nv a.scratch) (nv (rootAddr m a)) ∧
    Machine.calls e.link (observe e.cpu (tr.map Prod.snd)) = [] := by
  have rm := h.room
  have live := h.adm.live
  obtain ⟨tr, u, P, M⟩ := h.head C
  have st1 : Straight e.link (enterCode 0x48 4) e.cpu :=
    enter_straight e.cpu live 0x48 4 e.link h.adm.loaded.text (fun d d8 d48 => by
      have : e.cpu.regs.get .rsp - d = nv ((e.cpu.regs.get .rsp).toNat - d.toNat) := by
        rw [← h.rsp_sub d.toNat (by omega)]; simp
      rw [this]; exact h.textApart_stack _ (by omega) (by omega))
  obtain ⟨T1, R1, E1⟩ := rebuild_block dsr C.member e.link 0 (enterCode 0x48 4) C.l_enter e.cpu (by rw [h.adm.pc]; rfl) st1
  obtain ⟨l1, rip1, rsp1, g1, mem1⟩ := enter_final e.cpu live 0x48 4
  generalize hs1 : runBlock (enterCode 0x48 4) e.cpu = s1 at R1 l1 rip1 rsp1 g1 mem1
  have k1 : Keep0 e s1.mem := by rw [mem1]; exact h.keep0_M1
  have t1 : TextLoaded e.link s1.mem := h.keep0_text k1
  have pc1 : s1.rip = pcOf dsr e.link 0x0e := by
    rw [rip1, h.adm.pc]; exact pcOf_next dsr e.link 0 14
  obtain ⟨T2, R2, E2⟩ := rebuild_block dsr C.member e.link 0x0e preD C.l_pre s1 pc1 (pre_straight s1 l1 e.link t1)
  obtain ⟨l2, rip2, mem2, -, -, -, -, -, -, -, -, -, -, -⟩ := pre_facts s1 l1
  generalize hs2 : runBlock preD s1 = s2 at R2 l2 rip2 mem2
  have pc2 : s2.rip = pcOf dsr e.link 0x2f := by rw [rip2, pc1, pcOf_next]
  have t2 : TextLoaded e.link s2.mem := by rw [mem2]; exact t1
  have R3 := one_run dsr C.member e.link 0x2f (jbI C.dj) C.l_jb s2 pc2 l2 t2
  obtain rfl := piece_trace_eq P (R1.append (R2.append R3)) (by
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
  have hm : (T1 ++ (T2 ++ [(s2.rip, jbI C.dj)])).map Prod.snd = enterCode 0x48 4 ++ (preD ++ [jbI C.dj]) := by
    simp only [List.map_append, E1, E2, List.map_cons, List.map_nil]
  refine ⟨_, u, P, M, ?_, ?_⟩
  · rw [hm, observe_append, hs1, observe_append, hs2, accessList_append, accessList_append, DeSer.pre_access s1 l1,
      rdi1, rdx1, hroot]
    simp [headReads, observe, accessList, jbI, accessOf_jcc]
  · rw [hm]
    apply MerkleRec.calls_none
    intro x hx
    have hi : x.2 ∈ enterCode 0x48 4 ++ (preD ++ [jbI C.dj]) := by
      rw [← MerkleRec.observe_instr (enterCode 0x48 4 ++ (preD ++ [jbI C.dj])) e.cpu]; exact List.mem_map_of_mem hx
    simp only [List.mem_append, List.mem_singleton] at hi
    rcases hi with hi | hi | hi
    · exact (enter_plain _ _ x.2 hi).2
    · exact (DeSer.pre_plain x.2 hi).2
    · rw [hi]; rfl

end Setup

theorem head_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a)
    (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a) (C : HeadCode dsr) :
    ∃ tr₁ u₁ tr₂ u₂,
      SPiece e₁ m₁ a e₁.cpu u₁ tr₁ 17 ∧
      SPiece e₂ m₂ a e₂.cpu u₂ tr₂ 17 ∧
      Mid dsr e₁ m₁ a (if scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch then C.jE else 0x35) u₁ ∧
      Mid dsr e₂ m₂ a (if scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch then C.jE else 0x35) u₂ ∧
      SameObs e₁ e₂ (observe e₁.cpu (tr₁.map Prod.snd)) (observe e₂.cpu (tr₂.map Prod.snd)) := by
  obtain ⟨tr₁, u₁, p₁, k₁, obs₁, calls₁⟩ := h₁.head_x C
  obtain ⟨tr₂, u₂, p₂, k₂, obs₂, calls₂⟩ := h₂.head_x C
  rw [A.scratch, A.rootNode h₁.desc_valid] at k₂
  refine ⟨tr₁, u₁, tr₂, u₂, p₁, p₂, k₁, k₂, SameObs.of_access E ?_ (calls₁.trans calls₂.symm)⟩
  rw [obs₁, obs₂, enter_access e₁.cpu h₁.adm.live, enter_access e₂.cpu h₂.adm.live, E.rsp, A.rootAddr h₁.desc_valid]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- SETUP_CTX runs a fixed instruction block. -/
theorem ctx_x {r : Routine} (C : DCode r) {u : Cpu} (hu : Mid r e m a 0x35 u) (hb : Big m a) :
    ∃ tr v, SPiece e m a u v tr 16 ∧ AtC r e m a v ∧ tr.map Prod.snd = ctxD C.dz := by
  obtain ⟨_, sfit, _⟩ := h.scr_big hb
  have text : TextLoaded e.link u.mem := by rw [hu.mem]; exact h.keep0_text h.keep0_M1
  have tw (k : Nat) (hk : k ∈ [8, 16, 24, 96, 104, 112, 120, 128, 136]) :
      TextApart e.link (u.regs.get .rbp + BitVec.ofNat 64 k) := by
    have k8 : 8 ≤ k ∧ k ≤ 136 := by simp at hk; omega
    rw [hu.rbp, nv_nv]
    exact h.textApart_writable _ (by omega) (fun j hj => h.scr_w _ (by omega) (by omega))
  obtain ⟨tr, v, p, cv⟩ := h.ctx_part C hu hb
  obtain ⟨T, R, E⟩ := rebuild_block r C.member e.link 0x35 (ctxD C.dz) C.l_ctx u hu.rip
    (ctx_straight u hu.live C.dz e.link text tw)
  obtain rfl := piece_trace_eq p R (by rw [← List.length_map (f := Prod.snd) (as := T), E]; rfl)
  exact ⟨_, v, p, cv, E⟩

end Setup

theorem ctx_same {r : Routine} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (C : DCode r)
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    {u₁ u₂ : Cpu} (hu₁ : Mid r e₁ m₁ a 0x35 u₁) (hu₂ : Mid r e₂ m₂ a 0x35 u₂)
    (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) :
    ∃ tr₁ v₁ tr₂ v₂, SPiece e₁ m₁ a u₁ v₁ tr₁ 16 ∧ SPiece e₂ m₂ a u₂ v₂ tr₂ 16 ∧
      AtC r e₁ m₁ a v₁ ∧ AtC r e₂ m₂ a v₂ ∧
      SameObs e₁ e₂ (observe u₁ (tr₁.map Prod.snd)) (observe u₂ (tr₂.map Prod.snd)) := by
  obtain ⟨tr₁, v₁, p₁, cv₁, t₁⟩ := h₁.ctx_x C hu₁ hb₁
  obtain ⟨tr₂, v₂, p₂, cv₂, t₂⟩ := h₂.ctx_x C hu₂ hb₂
  refine ⟨tr₁, v₁, tr₂, v₂, p₁, p₂, cv₁, cv₂,
    ssz_subtree_root.sameObs_block E t₁ t₂ (fun i hi => (ctx_plain _ i hi).2) ?_⟩
  rw [ctx_access u₁ hu₁.live, ctx_access u₂ hu₂.live, hu₁.rbp, hu₂.rbp, hu₁.rdi, hu₂.rdi]

end Ssz.X86_64.ssz_deserialize
