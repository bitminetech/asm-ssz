import SszProofs.X86_64.ssz_level_root.Head
import SszProofs.X86_64.ssz_child_level.Trace
import SszProofs.X86_64.MerkleRecPub3

/-! The head of `ssz_level_root` (ENTER and the pre block, 19 instructions) with its exact
access list `headAcc`, a function of the entry RSP and `level` only, and its two-run form
`head_same`. Template of the two-run proof of a local part: the existing piece (`Setup.head`)
and a rebuilt run of the listed blocks start at one state with one length, so they are one
run (`run_unique`); the block lemmas give the access list of the rebuilt run. -/
namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelRoot Ssz.Contract.L0 MerkleRec
open Crypto.ARM64.Imported (DataAccess)

/-- The accesses of ENTER and the pre block from entry RSP `R` with `level` at `L`. -/
def headAcc (R L : Val) : List DataAccess :=
  [⟨true, R - 8, 8⟩, ⟨true, R - 16, 8⟩, ⟨true, R - 24, 8⟩, ⟨true, R - 32, 8⟩, ⟨true, R - 40, 8⟩,
    ⟨true, R - 48, 8⟩, ⟨true, R - 48 - 0x38 + 0, 8⟩, ⟨false, L + 0x28, 8⟩, ⟨true, R - 48 - 0x38 + 8, 8⟩]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

/-- The head with its access list. -/
theorem head_acc : ∃ tr u, RPiece e m a N e.cpu u tr 19 ∧ AtS e m a u 0x3b (L m a).depth ∧
    accessList (observe e.cpu (tr.map Prod.snd)) = headAcc (e.cpu.regs.get .rsp) (nv a.level) ∧
    Machine.calls e.link (observe e.cpu (tr.map Prod.snd)) = [] := by
  have r := h.room
  have := h.big
  have live := h.adm.live
  have small := routines_end lr member
  have ts : textSize < 2 ^ 64 := by decide
  obtain ⟨tr, u, P, hA⟩ := h.head
  -- the rebuilt run: ENTER, then the pre block
  have st1 : Straight e.link (enterCode 0x38 4) e.cpu :=
    enter_straight e.cpu live 0x38 4 e.link h.adm.loaded.text (fun d d8 d48 => by
      have : e.cpu.regs.get .rsp - d = nv ((e.cpu.regs.get .rsp).toNat - d.toNat) := by
        rw [← h.rsp_sub d.toNat (by omega)]; simp
      rw [this]; exact h.textApart_stack _ (by omega) (by omega))
  obtain ⟨T1, R1, E1⟩ := run_block_instrs e.link lr member (enterCode 0x38 4) 0 e.cpu
    (blockOk_of_straight e.link lr (fun j hj => routineAt_member member j hj) (by omega) _ 0 e.cpu l_enter
      (by rw [h.adm.pc]; rfl) st1)
  obtain ⟨l1, rip1, rsp1, g1, mem1⟩ := enter_final e.cpu live 0x38 4
  generalize hs1 : runBlock (enterCode 0x38 4) e.cpu = s1 at R1 l1 rip1 rsp1 g1 mem1
  have sp1 : s1.regs.get .rsp = SP e := by
    rw [rsp1]; unfold SP; rw [← h.rsp_sub 104 (by omega)]; bv_omega
  have k1 : Keep0 e s1.mem := by rw [mem1]; exact h.keep0_M1
  have t1 : TextLoaded e.link s1.mem := h.keep0_text k1
  have pc1 : s1.rip = pcAt e.link 0x0e := by
    rw [rip1, h.adm.pc]; exact pcOf_next lr e.link 0 14
  obtain ⟨T2, R2, E2⟩ := run_block_instrs e.link lr member preB 0x0e s1
    (blockOk_of_straight e.link lr (fun j hj => routineAt_member member j hj) (by omega) _ 0x0e s1 l_pre pc1
      (pre_straight s1 l1 e.link t1 (by rw [sp1]; simpa using h.text_sp 0 (by decide))
        (by rw [sp1]; exact h.text_sp 8 (by decide))))
  have len : tr.length = (T1 ++ T2).length := by
    rw [P.len, List.length_append, ← List.length_map (f := Prod.snd) (as := T1),
      ← List.length_map (f := Prod.snd) (as := T2), E1, E2]; rfl
  obtain ⟨rfl, -⟩ := ssz_child_level.run_unique P.run (R1.append R2) len
  refine ⟨T1 ++ T2, u, P, hA, ?_, ?_⟩
  · rw [List.map_append, E1, E2, observe_append, hs1, accessList_append, enter_access e.cpu live, pre_access s1 l1,
      rsp1, g1 .rsi (by decide), h.rsi]
    rfl
  · apply MerkleRec.calls_none
    intro x hx
    have hi : x.2 ∈ enterCode 0x38 4 ++ preB := by
      rw [← MerkleRec.observe_instr (enterCode 0x38 4 ++ preB) e.cpu, ← E1, ← E2, ← List.map_append]
      exact List.mem_map_of_mem hx
    rcases List.mem_append.mp hi with hi | hi
    · exact (enter_plain _ _ x.2 hi).2
    · exact (pre_plain x.2 hi).2

end Setup

/-- The heads of two runs from entries with the same public state. -/
theorem head_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {N₁ N₂ : Nat} (h₁ : Setup e₁ m₁ a N₁)
    (h₂ : Setup e₂ m₂ a N₂) (E : SameEnv e₁ e₂) :
    ∃ tr₁ u₁ tr₂ u₂, RPiece e₁ m₁ a N₁ e₁.cpu u₁ tr₁ 19 ∧ AtS e₁ m₁ a u₁ 0x3b (L m₁ a).depth ∧
      RPiece e₂ m₂ a N₂ e₂.cpu u₂ tr₂ 19 ∧ AtS e₂ m₂ a u₂ 0x3b (L m₂ a).depth ∧
      SameObs e₁ e₂ (observe e₁.cpu (tr₁.map Prod.snd)) (observe e₂.cpu (tr₂.map Prod.snd)) := by
  obtain ⟨tr₁, u₁, P₁, A₁, acc₁, c₁⟩ := h₁.head_acc
  obtain ⟨tr₂, u₂, P₂, A₂, acc₂, c₂⟩ := h₂.head_acc
  exact ⟨tr₁, u₁, tr₂, u₂, P₁, A₁, P₂, A₂, SameObs.of_access E (by rw [acc₁, acc₂, E.rsp]) (by rw [c₁, c₂])⟩

end Ssz.X86_64.ssz_level_root
