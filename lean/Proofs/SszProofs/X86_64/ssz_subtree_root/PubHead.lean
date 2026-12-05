import SszProofs.X86_64.ssz_subtree_root.PubTwo

/-! The head of `ssz_subtree_root` (ENTER, the pre block, `jb`: 19 instructions) with its
exact access list `headAcc`, a function of the entry RSP, `range` and `level` only
(`Setup.head_acc`), and its two-run form (`head_two`). Same method as
`ssz_level_root.Setup.head_acc`: the existing piece (`Setup.head`) and the rebuilt run are
one run (`run_unique`). -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

/-- The accesses of ENTER, the pre block and `jb` from entry RSP `R`, `range` `G`, `level` `L`. -/
def headAcc (R G L : Val) : List DataAccess :=
  [⟨true, R - 8, 8⟩, ⟨true, R - 16, 8⟩, ⟨true, R - 24, 8⟩, ⟨true, R - 32, 8⟩, ⟨true, R - 40, 8⟩,
    ⟨true, R - 48, 8⟩, ⟨false, G + 0, 8⟩, ⟨true, R - 48 - 0x48 + 0, 8⟩, ⟨false, G + 8, 8⟩,
    ⟨true, R - 48 - 0x48 + 8, 8⟩, ⟨true, R - 48 - 0x48 + 0x10, 8⟩, ⟨false, L + 8, 8⟩,
    ⟨false, R - 48 - 0x48 + 0, 8⟩]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

/-- The head with its access list. -/
theorem head_acc : ∃ tr u, SPiece e m a N e.cpu u tr 19 ∧ AtB e m a u ∧
    ((lo0 m a < cnt m a ∧ u.rip = pcAt e.link 0x6f) ∨ (cnt m a ≤ lo0 m a ∧ u.rip = pcAt e.link 0x3a)) ∧
    accessList (observe e.cpu (tr.map Prod.snd)) = headAcc (e.cpu.regs.get .rsp) (nv a.range) (nv a.level) ∧
    Machine.calls e.link (observe e.cpu (tr.map Prod.snd)) = [] := by
  have r := h.room
  have := h.big
  have live := h.adm.live
  obtain ⟨tr, u, P, hA, hb⟩ := h.head
  have st1 : Straight e.link (enterCode 0x48 4) e.cpu :=
    enter_straight e.cpu live 0x48 4 e.link h.adm.loaded.text (fun d d8 d48 => by
      have : e.cpu.regs.get .rsp - d = nv ((e.cpu.regs.get .rsp).toNat - d.toNat) := by
        rw [← h.rsp_sub d.toNat (by omega)]; simp
      rw [this]; exact h.textApart_stack _ (by omega) (by omega))
  obtain ⟨T1, R1, E1⟩ := rebuild e.link 0 _ l_enter e.cpu (by rw [h.adm.pc]; rfl) st1
  obtain ⟨l1, rip1, rsp1, g1, mem1⟩ := enter_final e.cpu live 0x48 4
  generalize hs1 : runBlock (enterCode 0x48 4) e.cpu = s1 at R1 l1 rip1 rsp1 g1 mem1
  have sp1 : s1.regs.get .rsp = SP e := by
    rw [rsp1]; unfold SP; rw [← h.rsp_sub 120 (by omega)]; bv_omega
  have off1 : ∀ p, ¬stack e p → s1.mem.read p = m p := fun p ns => by
    rw [mem1]; exact (h.keep0_M1 p ns).trans (h.adm.memory p)
  have t1 : TextLoaded e.link s1.mem := h.text_off off1
  have pc1 : s1.rip = pcAt e.link 0x0e := by
    rw [rip1, h.adm.pc]; exact pcOf_next st e.link 0 14
  have g (q : GPR) (hq : q ≠ .rsp) : s1.regs.get q = e.cpu.regs.get q := by
    rw [g1 q hq]
  have spk0 : s1.regs.get .rsp + 0 = fs e 0 := by rw [sp1, h.sp_add]; rfl
  have spk8 : s1.regs.get .rsp + 8 = fs e 8 := by rw [sp1, h.sp_add]; rfl
  have spk16 : s1.regs.get .rsp + 0x10 = fs e 16 := by rw [sp1, h.sp_add]; rfl
  have rdx1 : s1.regs.get .rdx = nv a.range := by rw [g .rdx (by decide), h.rdx]
  have rsi1 : s1.regs.get .rsi = nv a.level := by rw [g .rsi (by decide), h.rsi]
  have ta : ∀ d : Val, d ∈ [(0 : Val), 8, 0x10] → TextApart e.link (s1.regs.get .rsp + d) := by
    intro d hd
    have hd' : d.toNat ≤ 16 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl | rfl <;> decide
    rw [sp1, h.sp_add, fs]
    exact h.textApart_stack _ (by omega) (by omega)
  obtain ⟨T2, R2, E2⟩ := rebuild e.link 0x0e preB l_pre s1 pc1 (pre_straight s1 l1 e.link t1 ta)
  obtain ⟨l2, rip2, mem2, -⟩ := pre_facts s1 l1
  have M1d : ∀ p, ¬stack e p →
      (s1.mem.writeSize .q (fs e 0) (s1.mem.readSize .q (nv a.range + 0))).read p = m p := by
    intro p ns; exact h.off_fs off1 0 (by omega) _ p ns
  have pm : preM s1 = ((s1.mem.writeSize .q (fs e 0) (s1.mem.readSize .q (nv a.range + 0))).writeSize .q (fs e 8)
      ((s1.mem.writeSize .q (fs e 0) (s1.mem.readSize .q (nv a.range + 0))).readSize .q (nv a.range + 8))).writeSize .q
      (fs e 16) (nv a.out) := by
    unfold preM; rw [spk0, spk8, spk16, rdx1, g .r8 (by decide), h.r8]
  have offP : ∀ p, ¬stack e p → (preM s1).read p = m p := by
    intro p ns
    rw [pm, h.store_fs_off _ 16 (by omega) _ p ns, h.store_fs_off _ 8 (by omega) _ p ns]
    exact M1d p ns
  generalize hs2 : runBlock preB s1 = s2 at R2 l2 rip2 mem2
  have t2 : TextLoaded e.link s2.mem := by rw [mem2]; exact h.text_off offP
  obtain ⟨T3, R3, E3⟩ := rebuild_one e.link 0x38 (jcc .b 0x35 2) l_jb s2 (by rw [rip2, pc1, pcOf_next]) l2 t2
  have len : tr.length = (T1 ++ (T2 ++ T3)).length := by
    rw [P.len, List.length_append, List.length_append, ← List.length_map (f := Prod.snd) (as := T1),
      ← List.length_map (f := Prod.snd) (as := T2), ← List.length_map (f := Prod.snd) (as := T3), E1, E2, E3]; rfl
  obtain ⟨rfl, -⟩ := ssz_child_level.run_unique P.run (R1.append (R2.append R3)) len
  refine ⟨T1 ++ (T2 ++ T3), u, P, hA, hb, ?_, ?_⟩
  · rw [List.map_append, List.map_append, E1, E2, E3, observe_append, observe_append, hs1, hs2,
      accessList_append, accessList_append, enter_access e.cpu live, pre_access s1 l1, rsp1, rdx1, rsi1]
    simp [observe, accessList, jcc, accessOf_jcc, headAcc]
  · rw [List.map_append, List.map_append, E1, E2, E3, ← List.append_assoc]
    apply calls_block
    intro i hi
    rcases List.mem_append.mp hi with hi | hi
    · rcases List.mem_append.mp hi with hi | hi
      · exact (enter_plain _ _ i hi).2
      · exact (pre_plain i hi).2
    · simp at hi; subst hi; rfl

end Setup

/-- The heads of two runs: the same observations. -/
theorem head_two {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {N₁ N₂ : Nat} (h₁ : Setup e₁ m₁ a N₁)
    (h₂ : Setup e₂ m₂ a N₂) (E : SameEnv e₁ e₂) :
    ∃ u₁ u₂, Two e₁ e₂ m₁ m₂ a N₁ N₂ e₁.cpu u₁ e₂.cpu u₂ ∧ AtB e₁ m₁ a u₁ ∧ AtB e₂ m₂ a u₂ ∧
      ((lo0 m₁ a < cnt m₁ a ∧ u₁.rip = pcAt e₁.link 0x6f) ∨ (cnt m₁ a ≤ lo0 m₁ a ∧ u₁.rip = pcAt e₁.link 0x3a)) ∧
      ((lo0 m₂ a < cnt m₂ a ∧ u₂.rip = pcAt e₂.link 0x6f) ∨ (cnt m₂ a ≤ lo0 m₂ a ∧ u₂.rip = pcAt e₂.link 0x3a)) := by
  obtain ⟨tr₁, u₁, P₁, A₁, b₁, acc₁, c₁⟩ := h₁.head_acc
  obtain ⟨tr₂, u₂, P₂, A₂, b₂, acc₂, c₂⟩ := h₂.head_acc
  exact ⟨u₁, u₂, ⟨tr₁, tr₂, 19, P₁, P₂, SameObs.of_access E (by rw [acc₁, acc₂, E.rsp]) (by rw [c₁, c₂])⟩,
    A₁, A₂, b₁, b₂⟩

end Ssz.X86_64.ssz_subtree_root
