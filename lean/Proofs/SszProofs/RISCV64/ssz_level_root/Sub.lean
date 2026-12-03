import SszProofs.RISCV64.ssz_level_root.Call1
import SszProofs.RISCV64.MerkleRecCall

/-! `ssz_level_root`: the call of `ssz_subtree_root` at 0x13c2 as one segment (`callSub`),
from the callee's `EqualAt` at the call memory. -/

namespace Ssz.RISCV64.ssz_level_root

open Crypto.RISCV64
open Ssz.Contract.LevelRoot
open Ssz.Layout
open Ssz.RISCV64 (localAt routineBase)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.LevelRootCall (RangeSetup stArgs subtreeRoot_call)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The call memory of the first call. -/
abbrev mcOf (s : CPU) : Bytes := fun p => s.mem.read8 p

/-- The arguments of the first call. -/
abbrev subArgs (e : Env) (a : Args) : Ssz.Contract.SubtreeRoot.Args := stArgs a (sp1 e).toNat

theorem viewJ_known {s : CPU} {sp : Addr} (h : ∀ x v, viewJ a sp x = some v → s.reg x = v) :
    s.reg 9 = ofN a.ctx ∧ s.reg 18 = ofN a.level ∧ s.reg 19 = ofN a.work ∧ s.reg 20 = ofN a.out ∧
    s.reg 2 = sp ∧ s.reg 10 = ofN a.ctx ∧ s.reg 11 = ofN a.level ∧ s.reg 12 = sp ∧ s.reg 13 = ofN a.work ∧
    s.reg 14 = ofN a.out :=
  ⟨h 9 _ rfl, h 18 _ rfl, h 19 _ rfl, h 20 _ rfl, h 2 _ rfl, h 10 _ rfl, h 11 _ rfl, h 12 _ rfl, h 13 _ rfl,
    h 14 _ rfl⟩

theorem argRegs5 {t : CPU} {x0 x1 x2 x3 x4 : Nat} (h0 : t.reg 10 = ofN x0) (h1 : t.reg 11 = ofN x1)
    (h2 : t.reg 12 = ofN x2) (h3 : t.reg 13 = ofN x3) (h4 : t.reg 14 = ofN x4) :
    ∀ i (h : i < [x0, x1, x2, x3, x4].length), t.reg (BitVec.ofNat 5 (10 + i)) = ofN [x0, x1, x2, x3, x4][i] := by
  intro i h
  simp only [List.length_cons, List.length_nil] at h
  match i, h with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4

/-- The first call, as one segment. -/
theorem callSub (ent : entry m a) (adm : Adm b e m a) (hb : 144 + 576 ≤ b)
    {sbS : Bytes → Ssz.Contract.SubtreeRoot.Args → Nat}
    (eqS : ∀ mc, Ssz.Contract.SubtreeRoot.entry mc (subArgs e a) → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbS (Sub.machine (b - 144)) mc (subArgs e a))
    {s : CPU} (st : St Tr e.base e.cpu 0x13c2 (W1 e.cpu (L m a).depth) (viewJ a (sp1 e)) s) :
    ∃ out A n cs, Seg e.base e.cpu.mem s 0 out 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      n ≤ 1 + sbS (mcOf s) (subArgs e a) ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧
      Post Ssz.Contract.SubtreeRoot.spec b e (writable m a) m 144 (b - 144) (mcOf s) (subArgs e a) s out ∧
      RangeSetup m (mcOf s) a (sp1 e).toNat := by
  have F := facts ent adm
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hR := rangeSetup ent adm (by omega) st
  obtain ⟨hE, -, hRd, hWr⟩ := subtreeRoot_call ent hR
  have hD : AgreeOn (descriptorBytes m a.desc) m (mcOf s) := fun p hp => hR.agree p (Or.inl (Or.inl hp))
  have K := viewJ_known st.known
  have hw := work_ge ent
  obtain ⟨⟨_, ⟨_, cF, _⟩⟩, _, _, lF, ⟨_, _, wF⟩, ⟨_, oF⟩, _⟩ := ent
  unfold Fits at cF lF wF oF
  have hsp : (sp1 e) = ofN (sp1 e).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨out, A, n, cs, seg, ok, hn, hc, P⟩ := callStep (eqS _ hE hD) adm st.auth st.pc Listed.at_32 (by imgR)
    (by decide) (by decide) (fun _ => rfl) (by rw [st.mem]; exact Chg.writes (Chg.entry adm) (w1_stack adm (by omega) _)) (by rw [K.2.2.2.2.1]; exact sp1_eq) (by omega) (by decide)
    (argRegs5 K.2.2.2.2.2.1 K.2.2.2.2.2.2.1 (by rw [K.2.2.2.2.2.2.2.1]; exact hsp) K.2.2.2.2.2.2.2.2.1
      K.2.2.2.2.2.2.2.2.2)
    (by
      intro x hx
      simp only [Sub.args, subArgs, stArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h | h | h | h <;> rw [h]
      · omega
      · unfold levelSize at lF; omega
      · exact (sp1 e).isLt
      · omega
      · omega)
    (by simp only [Sub.args, List.length_cons, List.length_nil]; omega)
    (fun p hp => by
      rcases hRd p hp with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (frame_of_range adm (by omega) h)))
    hWr
  refine ⟨out, A, n, cs, seg, ok, hn, ?_, P, hR⟩
  intro c hcs
  rcases hc c hcs with h | h
  · rw [h, name_sub]; exact (by decide : "ssz_subtree_root" ∈ spec.callees)
  · exact (by decide : ∀ c ∈ Ssz.Contract.SubtreeRoot.spec.callees, c ∈ spec.callees) c h

end

end Ssz.RISCV64.ssz_level_root
