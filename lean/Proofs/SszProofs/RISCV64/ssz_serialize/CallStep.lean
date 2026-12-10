import SszProofs.RISCV64.ssz_serialize.CallGen
import SszProofs.RISCV64.ssz_encode_value.Spec
import SszProofs.RISCV64.ssz_encode_value.CallRun

/-! One call of `ssz_encode_value` from `ssz_serialize` (either `jal`), through
`LocalCallL.call` with the callee's `equal` (bound 1728): the segment, the callee's result,
its accesses checked against the caller's footprint, and the bytes it leaves unchanged. -/

namespace Ssz.RISCV64.ssz_serialize

open Crypto.RISCV64
open Ssz.Contract.Serialize
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (Op localAt Event runCall routineBase)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000

/-- The callee's `equal` (its contract statement), the first hypothesis of the L2 proofs. -/
abbrev EncEq : Prop :=
  Ssz.Contract.EncodeValue.spec.Equal .riscv64 ssz_encode_value.stepBound ssz_encode_value.machine

/-- The callee's trace statement at the contract machine, the second hypothesis of the
public trace proofs (`ssz_encode_value.TraceAt` at the bound of the contract machine). -/
abbrev EncTr : Prop :=
  ∀ m a, Ssz.Contract.EncodeValue.entry m a → ssz_encode_value.TraceAt ssz_encode_value.bound m a

/-- `EqualAt` of the callee at one entry, from its `equal`. -/
theorem EncEq.at (h : EncEq) {m : Bytes} {a : Ssz.Contract.EncodeValue.Args}
    (ent : Ssz.Contract.EncodeValue.entry m a) :
    MachineL.EqualAt Ssz.Contract.EncodeValue.spec .riscv64 ssz_encode_value.stepBound
      (ssz_encode_value.machineB ssz_encode_value.bound) m a :=
  (MachineL.equal_iff _ _ _ _).mp h m a ent

theorem callee_name (base : Addr) : Machine.calleeName base (base + ofN 0x1010) = "ssz_encode_value" :=
  ssz_encode_value.callee_name base

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) (W : WordFacts e m a P)
include g W

/-- One call: the callee's run and what the caller needs of it. -/
theorem callStep (hEq : EncEq) {mc : Bytes} {N : Nat} {rel : Addr} {s : CPU}
    (hN : N + 4 ≤ 0x15c0) (even : N % 2 = 0) (hrel : ofN N + rel = ofN 0x1010) (listed : localAt N = some (jalR rel))
    (F : CalleeFoot base m a P mc) (J : AtJal base e m a P mc N s)
    (hlv : ssz_encode_value.levels mc (calleeA m a P) ≤ 12) :
    ∃ (e' : Env) (out : CPU) (trace : List Event),
      e'.cpu = (jalR rel).step s ∧ e'.base = base ∧
      ssz_encode_value.AdmB ssz_encode_value.bound e' mc (calleeA m a P) ∧
      runCall base ((jalR rel).step s) 0 trace.length = some (out, trace) ∧
      Seg base e.cpu.mem s 0 out 0 (Access.fetch (base + ofN N) 4 :: Machine.accesses trace) (1 + trace.length)
        ("ssz_encode_value" :: Machine.calls base trace) ∧
      (∀ x ∈ Machine.accesses trace, Q e m a x) ∧
      trace.length ≤ ssz_encode_value.stepBound mc (calleeA m a P) ∧
      (∀ c ∈ Machine.calls base trace, c = "ssz_encode_value") ∧
      Ssz.Contract.EncodeValue.result mc (calleeA m a P) (out.reg 10).toNat (fun p => out.mem.read8 p) ∧
      out.pc = base + ofN (N + 4) ∧ out.reg 2 = spc P ∧ (∀ x ∈ Machine.calleeSaved, out.reg x = s.reg x) ∧
      Placed base out.mem ∧
      (∀ p, ¬Ssz.Contract.EncodeValue.writable mc (calleeA m a P) p →
        ¬(144 < (P.sp - p).toNat ∧ (P.sp - p).toNat ≤ 1872) → out.mem.read8 p = mc p) := by
  have C := W.C
  have adm := g.adm
  have placed : Placed base e.cpu.mem := g.base ▸ adm.placed
  have big := spBig W
  have sl := slN_eq g W
  have perms : ((jalR rel).accesses s).all (Access.permitted e.cpu.mem) = true := by
    show [Access.fetch s.pc 4].all _ = true
    rw [J.pc]
    simp [Ssz.RISCV64.Ops.fetch_ok placed (N := N) (w := 4) (by have := span_ge; omega) even]
  have listed' : localAt (s.pc - base).toNat = some (jalR rel) := by
    rw [J.pc, Ssz.RISCV64.Ops.off_toNat base (by omega)]; exact listed
  have eqC := hEq.at F.entry
  obtain ⟨e', out, trace, he'c, he'b, adm', hrun, segC, G, opc, osp, osaved, opl⟩ :=
    LocalCallL.call eqC adm.view.ram 0 J.auth listed' perms rfl
      (fun sail bd vw => callee_admG g W hN even hrel F J sail bd vw)
  have stkN : ∀ q : Addr, 0 < (P.sp - q).toNat → (P.sp - q).toNat ≤ 1872 → Machine.stack bound e q := by
    intro q h1 h2; rw [stk_iff g W]; exact ⟨h1, h2⟩
  have e2 : e'.cpu.reg 2 = spc P := by rw [he'c, jalR_reg' rel s (by decide) (by decide), J.r2]
  have cstk' : ∀ q, Machine.stack ssz_encode_value.bound e' q ↔ 144 < (P.sp - q).toNat ∧ (P.sp - q).toNat ≤ 1872 := by
    intro q
    unfold Machine.stack ssz_encode_value.bound
    rw [e2]; unfold spc
    generalize P.sp = sp at *
    constructor <;> intro h <;> bv_omega
  have cstk : ∀ q, Machine.stack ssz_encode_value.bound e' q → Machine.stack bound e q := by
    intro q hq
    have := (cstk' q).mp hq
    exact stkN q (by omega) this.2
  have cimg : ∀ q, Machine.image e' q ↔ Machine.image e q := by
    intro q; unfold Machine.image; rw [he'b, g.base]
  have curStk : ∀ q, Within (slN P) 48 q → Machine.stack bound e q := fun q h => loc_stack g W h
  have hjpc : ((jalR rel).step s).pc = base + ofN 0x1010 := by rw [jalR_pc, J.pc, BitVec.add_assoc, hrel]
  refine ⟨e', out, trace, he'c, he'b, adm', hrun, ?_, ?_, ?_, ?_, G.result, ?_, ?_, ?_, opl, ?_⟩
  · have hc : Machine.calleeName base ((jalR rel).step s).pc = "ssz_encode_value" := by
      rw [hjpc]; exact callee_name base
    rw [hc] at segC
    refine segC.cast ?_ rfl rfl
    show Access.fetch s.pc 4 :: _ = _
    rw [J.pc]; rfl
  · -- the footprint of every access of the callee
    intro x hx p hp hs hi
    have hs' : ¬Machine.stack ssz_encode_value.bound e' p := fun h => hs (cstk p h)
    have hi' : ¬Machine.image e' p := fun h => hi ((cimg p).mp h)
    have mem : ∀ pick : Access → Bool, pick x = true → p ∈ Machine.dataBytes ssz_encode_value.bound e' pick trace := by
      intro pick hpk
      unfold Machine.dataBytes
      simp only [List.mem_filter, List.mem_flatMap, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨⟨x, ⟨hx, hpk⟩, hp⟩, hs', hi'⟩
    have hwr : ∀ q, Ssz.Contract.EncodeValue.writable mc (calleeA m a P) q → ¬Machine.stack bound e q →
        writable m a q := by
      intro q hw hq
      rcases F.writes q hw with h | h
      · exact absurd (curStk q (within_sub g W (by omega) (by omega) h)) hq
      · exact Or.inl h
    refine ⟨fun hw => hwr p (G.writes p (mem _ hw)) hs, fun hr => ?_⟩
    rcases G.reads p (mem _ hr) with h | h
    · rcases F.reads p h with h | h | h | h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · have sF := C.sF; have sbig := C.big; unfold scr at sF sbig
        exact Or.inr (scr_w g W (within_sub g W (by unfold scrSha; omega) (by unfold scrSha scratchSize; omega) h))
      · exact absurd (zt_image g h) hi
      · exact absurd (curStk p (within_sub g W (by omega) (by omega) h)) hs
      · exact absurd (curStk p (within_sub g W (by omega) (by omega) h)) hs
    · exact Or.inr (hwr p h hs)
  · exact G.steps
  · intro c hc
    have := G.calls c (by show c ∈ Machine.calls e'.base trace; rw [he'b]; exact hc)
    simpa [Ssz.Contract.EncodeValue.spec] using this
  · rw [opc, jalR_reg, if_neg (by decide), if_pos rfl, J.pc, show (4#64 : Addr) = ofN 4 from rfl,
      Ssz.RISCV64.Ops.pc_add]
  · rw [osp, jalR_reg' rel s (by decide) (by decide), J.r2]
  · intro x hx
    rw [osaved x hx]
    have : x ≠ 0 ∧ x ≠ 1 := by
      simp only [Machine.calleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    exact jalR_reg' rel s this.1 this.2
  · intro p hw hs
    exact G.unchanged p hw (fun h => hs ((cstk' p).mp h))

end

end Ssz.RISCV64.ssz_serialize
