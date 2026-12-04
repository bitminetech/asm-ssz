import SszProofs.RISCV64.ssz_active_fields_word.Entry
import SszProofs.RISCV64.ssz_active_fields_word.Word

/-! `ssz_active_fields_word` on RISC-V: the general contract machine (`MachineL`), `equal` (the
guarantees of every run) and `public_trace`. -/

namespace Ssz.RISCV64.ssz_active_fields_word

open Crypto.RISCV64
open Ssz.Contract.ActiveFieldsWord
open Ssz.Layout
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_active_fields_word.Listed

local notation "ofN" => BitVec.ofNat 64

/-- The instruction bound: 13 instructions per field record and 20 outside the loop. -/
def stepBound : Bytes → Args → Nat := fun m a => 13 * u64At m (a.node + 8) + 20

/-- The RISC-V contract machine of `ssz_active_fields_word`: the general machine (`MachineL`). -/
def machine : Ssz.Contract.Machine Args :=
  MachineL.machine Image.ssz_active_fields_word args bound readable writable

/-! ## The entry state -/

theorem entry_st {base : Addr} {e : Env} {m : Bytes} {a : Args} (adm : Adm e m a) (hb : e.base = base) :
    E.St base e.cpu.mem 0x740 (regsOf (fixR e.cpu a.ctx a.node a.out)) (ZI e.cpu.mem a.out 0) e.cpu where
  pc := by rw [adm.pc, ← hb]; rfl
  auth := Ssz.RISCV64.Bytes.Auth.refl _
  known := by
    have arg := adm.argRegs
    have h0 : e.cpu.reg 10 = ofN a.ctx := arg 0 (by simp [args])
    have h1 : e.cpu.reg 11 = ofN a.node := arg 1 (by simp [args])
    have h2 : e.cpu.reg 12 = ofN a.out := arg 2 (by simp [args])
    have key := regsOf_weaken (R := fun x => some (e.cpu.reg x)) (l := fixR e.cpu a.ctx a.node a.out) (by
      simp only [fixR, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
      refine ⟨⟨by decide, by simp [CPU.reg]⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ?_⟩
      · rw [← h0]; rfl
      · rw [← h1]; rfl
      · rw [← h2]; rfl
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact ⟨by decide, rfl⟩)
    intro x v hx
    exact Option.some.inj (key x v hx)
  mem := ⟨fun k hk => by omega, fun _ _ => rfl⟩

/-- A `ret` at the end: the registers and the memory of the returning state. -/
structure Out (e : Env) (u : CPU) : Prop where
  pc : u.pc = e.cpu.reg 1
  sp : u.reg 2 = e.cpu.reg 2
  saved : ∀ r ∈ Machine.calleeSaved, u.reg r = e.cpu.reg r
  a0 : u.reg 10 = 0

theorem aligned_return (addr : Addr) (even : addr.toNat % 2 = 0) : addr &&& ~~~(1 : Addr) = addr := by
  have bit0 : addr &&& (1 : Addr) = 0 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change addr.toNat &&& (2^1-1) = 0
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact even
  have ones : (1 : Addr) ||| ~~~(1 : Addr) = BitVec.allOnes 64 := by decide
  calc
    addr &&& ~~~(1 : Addr) = (addr &&& (1 : Addr)) ||| (addr &&& ~~~(1 : Addr)) := by
      rw [bit0]
      exact BitVec.zero_or.symm
    _ = addr &&& ((1 : Addr) ||| ~~~(1 : Addr)) := BitVec.and_or_distrib_left.symm
    _ = addr := by rw [ones, BitVec.and_allOnes]

/-- The accesses of the whole run, with the `ret`. -/
def accRun (base : Addr) (m0 : Memory) (ctx node out : Nat) : List Access :=
  accAll base m0 ctx node out ++ [.fetch (base + ofN 0x794) 2]

/-- The run from an admissible entry: the accesses, the step count and the state at the return. -/
theorem run {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) :
    ∃ u, Done e.base e.cpu u (accRun e.base e.cpu.mem a.ctx a.node a.out)
        (11 + (13 * nrec e.cpu.mem a.node + 1) + 1 + 1) [] ∧
      Out e u ∧ MI e.cpu.mem a.out (plist e.cpu.mem a.ctx a.node) u.mem := by
  have H := hyp_of ent adm
  have pl : Placed e.base e.cpu.mem := adm.placed
  obtain ⟨t, sg, st⟩ := (runAll (base := e.base) (m0 := e.cpu.mem) e.cpu H) pl e.cpu (entry_st adm rfl)
  obtain ⟨v, dn, vpc, vreg, vmem⟩ := Ssz.RISCV64.Ops.ret pl st.auth st.pc (by img) (by decide) at_54
  have k1 : t.reg 1 = e.cpu.reg 1 := st.known 1 _ rfl
  have k2 : t.reg 2 = e.cpu.reg 2 := st.known 2 _ rfl
  have k10 : t.reg 10 = 0 := st.known 10 0 rfl
  refine ⟨v, (sg.done dn).cast rfl rfl rfl, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [vpc, k1]; exact aligned_return _ adm.raEven
  · rw [vreg, k2]
  · intro r hr
    simp only [Machine.calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hr
    rw [vreg]
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact st.known _ _ rfl
  · rw [vreg, k10]
  · rw [vmem]; exact st.mem

/-! ## The footprint -/

section
variable {e : Env} {m : Bytes} {a : Args}

theorem q_fetch (ad : Addr) (k : Nat) : Q e m a (.fetch ad k) := Footprint.ok_fetch ad k

/-- A store of `n` bytes inside `out`. -/
theorem q_write {x : Nat} {w : Width} {n : Nat} {c : Addr} (hc : c = ofN x) (hn : w.bytes = n) (hlo : a.out ≤ x)
    (hhi : x + n ≤ a.out + 32) (hf : a.out + 32 ≤ 2 ^ 64) : Q e m a (.write c w) := by
  subst hc
  apply Footprint.ok_write
  intro i hi _ _
  rw [hn] at hi
  rw [ofN_add]
  show a.out ≤ (ofN (x + i)).toNat ∧ (ofN (x + i)).toNat < a.out + 32
  rw [toNat_ofN (by omega)]; omega

/-- A load of `n` bytes inside `out`. -/
theorem q_read_out {x : Nat} {w : Width} {n : Nat} {c : Addr} (hc : c = ofN x) (hn : w.bytes = n) (hlo : a.out ≤ x)
    (hhi : x + n ≤ a.out + 32) (hf : a.out + 32 ≤ 2 ^ 64) : Q e m a (.read c w) := by
  subst hc
  apply Footprint.ok_read
  intro i hi _ _
  rw [hn] at hi
  rw [ofN_add]
  right
  show a.out ≤ (ofN (x + i)).toNat ∧ (ofN (x + i)).toNat < a.out + 32
  rw [toNat_ofN (by omega)]; omega

/-- A 64-bit load inside the descriptor. -/
theorem q_read_desc {x : Nat} {c : Addr} (hc : c = ofN x) (hlo : a.desc ≤ x)
    (hhi : x + 8 ≤ a.desc + (D m a).size) (hf : a.desc + (D m a).size ≤ 2 ^ 64) : Q e m a (.read c .double) := by
  subst hc
  apply Footprint.ok_read
  intro i hi _ _
  have hi' : i < 8 := hi
  rw [ofN_add]
  left; right
  show a.desc ≤ (ofN (x + i)).toNat ∧ (ofN (x + i)).toNat < a.desc + (D m a).size
  rw [toNat_ofN (by omega)]; omega

/-- A 64-bit load of `ctx.fields`. -/
theorem q_read_ctx {c : Addr} (hc : c = ofN (a.ctx + 8)) (hf : a.ctx + 8 + 8 ≤ 2 ^ 64) :
    Q e m a (.read c .double) := by
  subst hc
  apply Footprint.ok_read
  intro i hi _ _
  have hi' : i < 8 := hi
  rw [ofN_add]
  left; left
  show a.ctx + 8 ≤ (ofN (a.ctx + 8 + i)).toNat ∧ (ofN (a.ctx + 8 + i)).toNat < a.ctx + 8 + 8
  rw [toNat_ofN (by omega)]; omega

end

end Ssz.RISCV64.ssz_active_fields_word
