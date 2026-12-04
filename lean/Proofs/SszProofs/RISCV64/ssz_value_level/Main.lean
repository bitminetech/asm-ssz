import SszProofs.RISCV64.ssz_value_level.AsmEq

/-! `ssz_value_level` on RISC-V: the general contract machine (`MachineL`), `equal` (the
guarantees of every run) and `public_trace`. -/

namespace Ssz.RISCV64.ssz_value_level

open Crypto.RISCV64
open Ssz.Contract.ValueLevel
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)

local notation "ofN" => BitVec.ofNat 64

/-- The instruction bound: 320 instructions on every path (the depth loop runs at most
64 times). -/
def stepBound : Bytes → Args → Nat := fun _ _ => 320

/-- The RISC-V contract machine of `ssz_value_level`: the general machine (`MachineL`);
`ssz_value_level` is only ever called locally (by `ssz_child_level`). -/
def machine : Ssz.Contract.Machine Args :=
  MachineL.machine Image.ssz_value_level args bound readable writable

/-- The run from an admissible entry. -/
theorem run {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) :
    ∃ W A n, InLevel a.level W ∧ n ≤ 320 ∧ (∀ x ∈ A, Q e m a x) ∧
      HoldsLevel (fun p => (writes e.cpu.mem W).read8 p) a.level (asmLevel m a (pubOf m a)) ∧
      ∃ out, Seg.Done e.base e.cpu out A n [] ∧ Out e W out := by
  obtain ⟨W, hin, ⟨A, n, hn, hr⟩, hl⟩ := res e.base a (pubOf m a)
  have g : Good e.base e m a (pubOf m a) := ⟨rfl, ent, adm, rfl, safe ent⟩
  obtain ⟨hq, out, dn, O⟩ := hr e m g
  exact ⟨W m, A, n, hin m, hn, hq, hl e m g, out, dn, O⟩

/-- Bytes outside `level` keep their entry value. -/
theorem outside {M : Memory} {L : Nat} (hL : L + 96 ≤ 2 ^ 64) {W : List (Addr × Addr)} (hW : InLevel L W)
    (p : Addr) (hp : ¬Within L levelSize p) : (writes M W).read8 p = M.read8 p := by
  apply Ssz.RISCV64.Mem.writes_read8_outside
  intro w hw
  obtain ⟨k, hk, -, he⟩ := hW w hw
  unfold Within levelSize at hp
  rw [he, ← BitVec.ofNat_add, BitVec.toNat_sub, toNat_of (by omega)]
  have := p.isLt
  omega

/-- Section 8, all groups: the modeled call
terminates, and every run returns `SSZ_OK` with `level` as `valueLevel` gives it, writes
only `level`, reads only the `Ctx`, the descriptor, the slot and its value, changes
nothing else, calls nothing, uses no stack, stays within 320 instructions, and returns
under the LP64D ABI. -/
theorem equal : spec.Equal .riscv64 stepBound machine := by
  intro e m a ent adm
  have adm' : Adm e m a := adm
  obtain ⟨W, A, n, hin, hn, hq, hl, out, ⟨evs, hrun, hacc, hlen, hcalls⟩, O⟩ := run ent adm'
  refine ⟨?_, ?_⟩
  · obtain ⟨fn, ex, -⟩ := MachineL.exec_of_runCall adm' hrun
    exact ⟨fn, _, ex⟩
  · intro fn r ex
    obtain ⟨hf, hr⟩ := Machine.exec_unique ex hrun
    subst hr
    have fp : ∀ x ∈ Machine.accesses evs, Footprint.Ok bound e (readable m a) (writable m a) x := by
      intro x hx; exact hq x (by rw [← hacc]; exact hx)
    have hL : a.level + 96 ≤ 2 ^ 64 := ent.2.2.2.2.2.2.1
    refine ⟨⟨?_, Footprint.writes_of fp, Footprint.reads_of fp, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · show result m a (out.reg 10).toNat (fun p => out.mem.read8 p)
      rw [show result m a (out.reg 10).toNat (fun p => out.mem.read8 p) ↔ _ from
        Ssz.Proofs.Reference.ValueLevelWalk.ValueLevel.result_iff_walk m a _ _ ent]
      refine ⟨by rw [O.a0]; rfl, ?_⟩
      rw [O.mem, ← asm_eq ent adm']
      exact hl
    · intro p hw _
      show out.mem.read8 p = m p
      rw [O.mem, outside hL hin p hw, adm'.memory]
    · intro _ p hp; exact hp.elim
    · intro c hc
      have hc' : c ∈ Machine.calls e.base evs := hc
      rw [hcalls] at hc'
      simp at hc'
    · exact Machine.stackUse_le _ _ _
    · show evs.length ≤ 320
      omega
    · show fn.cpu.pc = _ ∧ _
      rw [hf]
      exact ⟨O.pc, O.sp, O.saved⟩

theorem u64At_agree {m₁ m₂ : Bytes} {x : Nat}
    (h : ∀ i, i < 8 → m₁ (BitVec.ofNat 64 (x + i)) = m₂ (BitVec.ofNat 64 (x + i))) : u64At m₁ x = u64At m₂ x := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega); have h3 := h 3 (by omega)
  have h4 := h 4 (by omega); have h5 := h 5 (by omega); have h6 := h 6 (by omega); have h7 := h 7 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [u64At, Ssz.Layout.readLE, Ssz.Layout.byteAt, Ssz.Layout.addr, Nat.add_assoc] at *
  simp [h0, h1, h2, h3, h4, h5, h6, h7]

theorem Pub.ext' {P Q : Pub} (h1 : P.p = Q.p) (h2 : P.form = Q.form) (h3 : P.kind = Q.kind) (h4 : P.ssz = Q.ssz)
    (h5 : P.chunks = Q.chunks) (h6 : P.elem = Q.elem) (h7 : P.nodes = Q.nodes) (h8 : P.eSsz = Q.eSsz)
    (h9 : P.eKind = Q.eKind) (h10 : P.len = Q.len) (h11 : P.flds = Q.flds) : P = Q := by
  cases P; cases Q; simp_all

theorem pubOf_e (m : Bytes) (a : Args) (hu : usesElem (pubOf m a).form (pubOf m a).kind (pubOf m a).ssz) :
    (pubOf m a).eSsz = u64At m (eAddr (pubOf m a).nodes (pubOf m a).elem + 24) ∧
      (pubOf m a).eKind = u64At m (eAddr (pubOf m a).nodes (pubOf m a).elem) := by
  unfold pubOf at hu ⊢
  dsimp only at hu ⊢
  rw [if_pos hu, if_pos hu]
  exact ⟨rfl, rfl⟩

theorem pubOf_e0 (m : Bytes) (a : Args) (hu : ¬usesElem (pubOf m a).form (pubOf m a).kind (pubOf m a).ssz) :
    (pubOf m a).eSsz = 0 ∧ (pubOf m a).eKind = 0 := by
  unfold pubOf at hu ⊢
  dsimp only at hu ⊢
  rw [if_neg hu, if_neg hu]
  exact ⟨rfl, rfl⟩

/-- Memories that agree on the readable bytes have the same public values. -/
theorem pub_agree {m₁ m₂ : Bytes} {a : Args} (ent : entry m₁ a)
    (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) : pubOf m₁ a = pubOf m₂ a := by
  have S := safe ent
  have U : ∀ x, ReadSafe m₁ a x → u64At m₁ x = u64At m₂ x :=
    fun x h => u64At_agree fun i hi => agree _ (h.rd i hi)
  have e1 : (pubOf m₁ a).p = (pubOf m₂ a).p := by unfold pubOf; exact U _ S.slot0
  have e2 : (pubOf m₁ a).form = (pubOf m₂ a).form := by unfold pubOf; exact U _ S.slot16
  have e3 : (pubOf m₁ a).kind = (pubOf m₂ a).kind := by unfold pubOf; exact U _ S.node0
  have e4 : (pubOf m₁ a).ssz = (pubOf m₂ a).ssz := by unfold pubOf; exact U _ S.node24
  have e5 : (pubOf m₁ a).chunks = (pubOf m₂ a).chunks := by unfold pubOf; exact U _ S.node56
  have e6 : (pubOf m₁ a).elem = (pubOf m₂ a).elem := by unfold pubOf; exact U _ S.node16
  have e7 : (pubOf m₁ a).nodes = (pubOf m₂ a).nodes := by unfold pubOf; exact U _ S.ctx0
  have e10 : (pubOf m₁ a).len = (pubOf m₂ a).len := by unfold pubOf; exact U _ S.node8
  have e11 : (pubOf m₁ a).flds = (pubOf m₂ a).flds := by unfold pubOf; exact U _ S.ctx8
  by_cases hu : usesElem (pubOf m₁ a).form (pubOf m₁ a).kind (pubOf m₁ a).ssz
  · have hu₂ : usesElem (pubOf m₂ a).form (pubOf m₂ a).kind (pubOf m₂ a).ssz := by rwa [← e2, ← e3, ← e4]
    obtain ⟨s1, k1⟩ := pubOf_e m₁ a hu
    obtain ⟨s2, k2⟩ := pubOf_e m₂ a hu₂
    refine Pub.ext' e1 e2 e3 e4 e5 e6 e7 ?_ ?_ e10 e11
    · rw [s1, s2, ← e6, ← e7]; exact U _ (S.elem hu).2.2.1
    · rw [k1, k2, ← e6, ← e7]; exact U _ (S.elem hu).2.1
  · have hu₂ : ¬usesElem (pubOf m₂ a).form (pubOf m₂ a).kind (pubOf m₂ a).ssz := by rwa [← e2, ← e3, ← e4]
    obtain ⟨s1, k1⟩ := pubOf_e0 m₁ a hu
    obtain ⟨s2, k2⟩ := pubOf_e0 m₂ a hu₂
    exact Pub.ext' e1 e2 e3 e4 e5 e6 e7 (by rw [s1, s2]) (by rw [k1, k2]) e10 e11

/-- Section 8, confidentiality: two runs from entries with the same public state and the
same readable bytes have the same reads, writes, calls and step count. -/
theorem public_trace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ same agree ex₁ ex₂
  have adm₁' : Adm e₁ m₁ a := adm₁
  have adm₂' : Adm e₂ m₂ a := adm₂
  obtain ⟨hb, -, hregs⟩ := same
  have hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2 := hregs 2 (by decide)
  have hP : pubOf m₁ a = pubOf m₂ a := pub_agree ent₁ (fun p hp => agree p hp (fun h => h))
  obtain ⟨W₁, hin₁, ⟨A, n, hn, hr⟩, -⟩ := res e₁.base a (pubOf m₁ a)
  have g₁ : Good e₁.base e₁ m₁ a (pubOf m₁ a) := ⟨rfl, ent₁, adm₁', rfl, safe ent₁⟩
  have g₂ : Good e₁.base e₂ m₂ a (pubOf m₁ a) := ⟨hb.symm, ent₂, adm₂', hP.symm, hP ▸ safe ent₂⟩
  obtain ⟨-, o₁, ⟨evs₁, run₁, acc₁, len₁, calls₁⟩, -⟩ := hr e₁ m₁ g₁
  obtain ⟨-, o₂, ⟨evs₂, run₂, acc₂, len₂, calls₂⟩, -⟩ := hr e₂ m₂ g₂
  obtain ⟨-, rfl⟩ := Machine.exec_unique ex₁ run₁
  have run₂' : Ssz.RISCV64.runCall e₂.base e₂.cpu 0 n = some (o₂, evs₂) := by rw [← hb]; exact run₂
  obtain ⟨-, rfl⟩ := Machine.exec_unique ex₂ run₂'
  have hacc : Machine.accesses evs₁ = Machine.accesses evs₂ := by
    show evs₁.flatMap (·.1) = evs₂.flatMap (·.1)
    rw [acc₁, acc₂]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Footprint.dataBytes_congr hacc hsp hb
  · exact Footprint.dataBytes_congr hacc hsp hb
  · show Machine.calls e₁.base evs₁ = Machine.calls e₂.base evs₂
    rw [← hb, calls₁, calls₂]
  · show evs₁.length = evs₂.length
    rw [len₁, len₂]

end Ssz.RISCV64.ssz_value_level
