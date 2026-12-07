import SszProofs.X86_64.ssz_value_level.Safe
import SszProofs.X86_64.ssz_value_level.Cover

/-! `ssz_value_level` on x86-64 against its contract `Ssz.Contract.ValueLevel.spec`.

The contract cannot be met as written (see the report, findings C1 and C2): the run
writes the 64-bit sums `b + offset` (or `p + offset`) and, for a `BitList`, `count + 7`,
and the entry conditions do not keep them below 2^64. `equal_of_noWrap` is the contract
statement with the one extra entry condition `NoWrap`; every guarantee but `result` holds
without it (`guarantees_but_result`). -/
namespace Ssz.X86_64.ssz_value_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ValueLevel Ssz.Contract.L0 Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- The instruction bound: at most 64 instructions on every path. -/
def stepBound (_ : Bytes) (_ : Args) : Nat := 64

theorem setup_of {e : Env} {m : Bytes} {a : Args} (entry : spec.entry m a) (adm : machine.admissible e m a) :
    Setup e m a := ⟨entry, adm.1, adm.2⟩

theorem tr30_le (rd : Nat → Nat) (lv ea : Nat) (sp : Val) : (tr30 rd lv ea sp).1 ≤ 15 := by
  unfold tr30; split_ifs <;> simp

theorem trL40_le (rd : Nat → Nat) (lv node ctx : Nat) (sp : Val) : (trL40 rd lv node ctx sp).1 ≤ 18 := by
  unfold trL40; split_ifs <;> simp

theorem trPart_le (rd : Nat → Nat) (lv node ctx : Nat) (sp : Val) : (trPart rd lv node ctx sp).1 ≤ 28 := by
  have := tr30_le rd lv (rd (node + 16) * 72 + rd ctx) sp
  have := trL40_le rd lv node ctx sp
  unfold trPart; split_ifs <;> simp <;> omega

theorem trTop_le (rd : Nat → Nat) (ctx node slot lv : Nat) (sp : Val) :
    (trTop rd ctx node slot lv sp).1 ≤ 64 := by
  have := trPart_le rd lv node ctx sp
  have := tr30_le rd lv (rd (node + 16) * 72 + rd ctx) sp
  have := trL40_le rd lv node ctx sp
  unfold trTop trTail; split_ifs <;> simp <;> omega

theorem apart_of {S : Crypto.Baseline.Address → Prop} (x n lv : Nat) (hspan : ∀ q, Within x n q → S q)
    (hS : ∀ q, S q → ¬Within lv 96 q) : ∀ q, Within x n q → ¬Within lv 96 q := fun q hq => hS q (hspan q hq)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 2000000 in
/-- A packed level's length plus 31 is below 2^64: the packed bytes lie in the value, which is
apart from the 96 bytes of `level`. -/
theorem packedFits : PackedFits m a := by
  intro hp
  have hk := Ssz.Proofs.Reference.ValueLevelWalk.kind_ne_zero m a.desc h.valid
  have hs := Ssz.Proofs.Reference.ValueLevelWalk.spineOk m a.desc h.valid
  have hw := Ssz.Proofs.Reference.ValueLevelWalk.valueLevelWalk_eq (D m a) hk hs m (nodeIndex m a) (slotRef m a)
  rw [hw] at hp ⊢
  have pc := Ssz.X86_64.ssz_value_level.Cover.packed_cover (D m a) h.allValid m (nodeIndex m a) (slotRef m a)
    h.slotValid hp
  obtain ⟨_, x, n, hx, hxa, hab, hspan⟩ := pc
  have hr : ∀ q, slotSpan (D m a) m (nodeIndex m a) (slotRef m a) q → ¬Within a.level 96 q := fun q hq =>
    h.readable_not_level (Or.inr (Or.inr hq))
  have hap := apart_of (S := slotSpan (D m a) m (nodeIndex m a) (slotRef m a)) x n a.level hspan hr
  have := Ssz.X86_64.ssz_value_level.Reader.apart_bound x n a.level 96 hx h.levelFits (by decide) hap
  omega

/-- The finished run, its projection, and every guarantee but `result`. -/
theorem final :
    ∃ tr f Mf, Ssz.X86_64.Run e.link e.cpu tr f ∧ closes 0 tr = true ∧ f.mem = Mf ∧ Keep e a Mf ∧
      f.regs.get .rax = 0 ∧ Returned e f ∧
      accessList (observe e.cpu (tr.map Prod.snd)) =
        (trTop (u64At m) a.ctx a.node a.slot a.level (e.cpu.regs.get .rsp)).2 ∧
      tr.length = (trTop (u64At m) a.ctx a.node a.slot a.level (e.cpu.regs.get .rsp)).1 ∧
      (∀ x ∈ observe e.cpu (tr.map Prod.snd), x.1.regs.get .rsp = e.cpu.regs.get .rsp) ∧
      Machine.calls e.link (observe e.cpu (tr.map Prod.snd)) = [] ∧
      (NoWrap m a → HoldsLevel Mf.read a.level (valueLevelWalk (D m a) m (nodeIndex m a) (slotRef m a))) := by
  obtain ⟨Mf, ⟨tr, f, run, len, cl, acc, rs, nc, fm, fr, fsp, fs, fa⟩, kf, lf⟩ := h.runTop
  refine ⟨tr, f, Mf, run, cl, fm, kf, fa, ⟨by rw [fr, h.keep_ret kf], fsp, fs, run.df.trans h.adm.direction⟩, acc, len, rs, ?_,
    fun nw => lf nw h.packedFits⟩
  apply calls_none
  intro x hx
  have := List.mem_map_of_mem (f := Prod.snd) hx
  rw [observe_instr] at this
  obtain ⟨y, hy, hyx⟩ := List.mem_map.mp this
  rw [← hyx]; exact nc y hy

omit h in
theorem not_level_of_not_writable {p : Address} (hp : ¬writable m a p) : ¬Within a.level 96 p := hp

end Setup

/-- Every guarantee of section 8 but `result`, and the ABI at return, for every finished run. -/
theorem guarantees_but_result {e : Env} {m : Bytes} {a : Args} (entry : spec.entry m a)
    (adm : machine.admissible e m a) :
    (∃ f run, machine.exec e f run) ∧ ∀ f run, machine.exec e f run →
      (∀ p ∈ run.writes, spec.writable m a p) ∧ (∀ p ∈ run.reads, spec.readable m a p ∨ spec.writable m a p) ∧
      (∀ p, ¬spec.writable m a p → ¬machine.stack e p → run.after p = m p) ∧
      (run.status ≠ 0 → ∀ p, spec.state m a p → run.after p = m p) ∧
      (∀ c ∈ run.calls, c ∈ spec.callees) ∧ run.stack ≤ spec.stackBound .x86_64 m a ∧
      run.steps ≤ stepBound m a ∧ machine.returned e f ∧ run.status = 0 ∧
      (NoWrap m a → HoldsLevel run.after a.level (valueLevelWalk (D m a) m (nodeIndex m a) (slotRef m a))) := by
  have h := setup_of entry adm
  obtain ⟨tr, f, Mf, run, cl, fm, kf, fa, ret, acc, len, rs, nc, lf⟩ := h.final
  refine ⟨⟨f, _, tr, run, cl, rfl⟩, fun f' r' ex => ?_⟩
  obtain ⟨tr', run', cl', rfl⟩ := ex
  obtain ⟨rfl, rfl⟩ := finished_unique run' cl' run cl
  have ok (w : Bool) (p : Address) (hp : p ∈ dataBytes e w (observe e.cpu (tr'.map Prod.snd))) :
      if w then writable m a p else readable m a p ∨ writable m a p := by
    obtain ⟨⟨x, hx, hw, j, hj, rfl⟩, ns, nc'⟩ := mem_dataBytes hp
    rw [acc] at hx
    rcases h.ok_trTop x hx j hj with s | c | o
    · exact absurd s ns
    · exact absurd c nc'
    · rw [hw] at o; exact o
  refine ⟨fun p hp => by simpa [spec] using ok true p hp, fun p hp => by simpa [spec] using ok false p hp, ?_,
    fun _ p hp => absurd hp id, ?_, ?_, ?_, ret, ?_, ?_⟩
  · intro p nw ns
    show f'.mem.read p = m p
    rw [fm, kf p (fun w => nw w), h.adm.memory]
  · intro c hc; simp [project, nc] at hc
  · show stackUse e _ ≤ 8
    apply stackUse_le
    intro x hx
    rw [rs x hx, BitVec.add_comm, BitVec.add_sub_cancel]; decide
  · show tr'.length ≤ 64; rw [len]; exact trTop_le _ _ _ _ _ _
  · show (f'.regs.get .rax).toNat = 0; rw [fa]; rfl
  · intro nw; show HoldsLevel f'.mem.read _ _; rw [fm]; exact lf nw

/-- `ssz_value_level` on x86-64 meets its contract under the extra entry condition
`NoWrap` (findings C1, C2). -/
theorem equal_of_noWrap (nw : ∀ e m a, spec.entry m a → machine.admissible e m a → NoWrap m a) :
    spec.Equal .x86_64 stepBound machine := by
  intro e m a entry adm
  obtain ⟨ex, all⟩ := guarantees_but_result entry adm
  refine ⟨ex, fun f run hr => ?_⟩
  obtain ⟨w, r, u, rb, c, s, st, ret, st0, lv⟩ := all f run hr
  refine ⟨⟨?_, w, r, u, rb, c, s, st⟩, ret⟩
  rw [show spec.result m a run.status run.after ↔ _ from
    Ssz.Proofs.Reference.ValueLevelWalk.ValueLevel.result_iff_walk m a run.status run.after entry]
  exact ⟨st0, lv (nw e m a entry adm)⟩

end Ssz.X86_64.ssz_value_level
