import SszProofs.RISCV64.ssz_deserialize.PubGate
import SszProofs.RISCV64.ssz_deserialize.PubWriteRead
import SszProofs.RISCV64.ssz_deserialize.WriteEnd

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64 Ssz.Contract.Deserialize Ssz.Layout Ssz.Reference
open Ssz.RISCV64 (Event)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.FrameMacros (leaveAcc)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.ssz_encode_value.E (St)
open Ssz.RISCV64.ssz_deserialize_size (decTraceTop4224 pubReadT)
open Ssz.Proofs.Reference.CallSite.DecodeTop (TopSetup)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def clearTrace (base : Addr) (a : Args) (P : Pub) (size : Nat) : List Access :=
  gateAcceptTrace base a P ++ zeroWordTrace base (zeroStart a P) (a.value + size - zeroStart a P)

def clearSteps (a : Args) (P : Pub) (size : Nat) : Nat :=
  let gap := a.value + size - zeroStart a P
  gateAcceptSteps P + (5 * (gap / 8) + 4 * (gap % 8) + 3)

structure PublicWriteRun (base : Addr) (e callee : Env) (m : Bytes) (a : Args) (P : Pub) (size : Nat)
    (s out fin : CPU) (cm : Memory) (trace : List Event) : Prop where
  setup : TopSetup m (fun p => cm.read8 p) a.type (a.scratch + 96) (slN P) (slN P + 32)
    (startOf m a) (countOf m a) a.value (u64At (fun p => cm.read8 p) (slN P + 40))
  entry : Ssz.Contract.DecodeValue.entry (fun p => cm.read8 p) (writeCallee m a P size)
  mode : ctxWrite (fun p => cm.read8 p) (a.scratch + 96) = 1
  admitted : ssz_decode_value.AdmB cBound callee (fun p => cm.read8 p) (writeCallee m a P size)
  sameBase : callee.base = base
  stack : callee.cpu.reg 2 = spc P
  actual : Ssz.RISCV64.runCall callee.base callee.cpu 0 trace.length = some (out, trace)
  done : Done base s fin
    ((clearTrace base a P size ++ (writeReadyTrace base a P ++
      ([.fetch (base + BitVec.ofNat 64 (writeJump P)) 4] ++ Machine.accesses trace))) ++
      (writePostTrace base a P ++ leaveAcc base 0x1c7c P.sp))
    ((clearSteps a P size + ((14 + writeDispatchSteps P) + (1 + trace.length))) + (writePostSteps P + 13))
    ("ssz_decode_value" :: Machine.calls base trace)

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}
variable {J : Nat} {xn : List (Addr × Addr)} {ca : Env} {out : CPU} {tr : List Event}

theorem publicWriteRun (g : Good base e m a P) (hp : P.nScr ≤ P.scr)
    {W : List (Addr × Addr)} (eqW : W = xn) (hW : InFrame P.sp W) (hx : XN P xn)
    (O : Out base e m a P xn J out tr ca) {s : CPU} {st : DState} {size : Nat}
    (state : St base out.mem 0x1ba2 (valueView (keepRegs e) a P size) (GateMem out.mem) s)
    (h64 : size < 2 ^ 64) (hm : measureWalk m a = .ok (st, size))
    (room : (root m a).sszSize = 0 → size ≤ u64At m a.value)
    (hGo : P.nSsz ≠ 0 → FixGo P)
    (old : TopSetup m (mcOf base e a P xn) a.type (a.scratch + 96) (slN P) (slN P + 32)
      (startOf m a) (countOf m a) 0 (u64At (mcOf base e a P xn) (slN P + 40))) :
    ∃ callee ret fin cm trace, PublicWriteRun base e callee m a P size s ret fin cm trace := by
  have C := callFacts g hp
  obtain ⟨u, clear, zu⟩ := clearAfterGate g hp eqW hW hx O state h64 hm room
  have hSize := (measuredSize_fits g.ent hm room).1
  have hBound := (measuredIsWritable g hm room).2
  have hfixed : P.nSsz ≠ 0 → size = P.nMem := by
    intro h
    have h' : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 := by rwa [nrZ g]
    rw [← nrM g]
    exact Ssz.Proofs.Reference.DecodeEntry2.top_size_fixed m a.type _ _ _ h' st size hm
  obtain ⟨_, st', _, htop⟩ := measureToWrite g.ent hm
  obtain ⟨ret, callee, trace, _, _, _, run, baseEq, stackEq, adm, actual, Owrite, top, ent, mode, pos, next⟩ :=
    writePassExact g C hx O zu rfl old hSize hBound hGo hfixed htop
  obtain ⟨fin, ending, _, _, _, _⟩ := writeEndExact g C Owrite top hSize htop pos next
  have modeEq : ctxWrite (writeMemory u.mem (writeStores a P)) (a.scratch + 96) = 1 := by
    change decide (_ = 1) = true at mode
    exact of_decide_eq_true mode
  refine ⟨callee, ret, fin, writes u.mem (writeStores a P), trace,
    ⟨top, ent, modeEq, adm, baseEq, stackEq, actual, ?_⟩⟩
  simpa only [clearTrace, clearSteps, List.nil_append, List.append_nil] using (clear.trans run).done ending

end

/-- Matching the real second calls gives identical observations through both final returns. -/
theorem writePair {base : Addr} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {P : Pub} {size : Nat}
    (g₁ : Good base e₁ m₁ a P) (g₂ : Good base e₂ m₂ a P) (hp : P.nScr ≤ P.scr)
    (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    {c₁ c₂ : Env} {s₁ s₂ out₁ out₂ fin₁ fin₂ : CPU} {cm₁ cm₂ : Memory} {t₁ t₂ : List Event}
    (W₁ : PublicWriteRun base e₁ c₁ m₁ a P size s₁ out₁ fin₁ cm₁ t₁)
    (W₂ : PublicWriteRun base e₂ c₂ m₂ a P size s₂ out₂ fin₂ cm₂ t₂) :
    ∃ A n cs, Done base s₁ fin₁ A n cs ∧ Done base s₂ fin₂ A n cs := by
  obtain ⟨arg, read⟩ := writeTopAgree g₁ g₂ hp agree W₁.setup W₂.setup W₁.mode W₂.mode
  have rank := writeTop_rank W₁.setup W₁.entry
  obtain ⟨A, n, cs, uniform⟩ := decTraceTop4224 _ _ W₁.entry rank base (spc P)
  obtain ⟨a₁, n₁, cs₁⟩ := uniform c₁ _ W₁.sameBase W₁.stack W₁.entry W₁.admitted (fun _ _ => rfl) _ _ _ W₁.actual
  have entry₂ := W₂.entry
  have adm₂ := W₂.admitted
  rw [arg] at entry₂ adm₂
  obtain ⟨a₂, n₂, cs₂⟩ := uniform c₂ _ W₂.sameBase W₂.stack entry₂ adm₂ read _ _ _ W₂.actual
  have calls : Machine.calls base t₂ = Machine.calls base t₁ := by
    calc
      _ = Machine.calls c₂.base t₂ := congrArg (fun b => Machine.calls b t₂) W₂.sameBase.symm
      _ = cs := cs₂
      _ = Machine.calls c₁.base t₁ := cs₁.symm
      _ = _ := congrArg (fun b => Machine.calls b t₁) W₁.sameBase
  have done₂ := W₂.done
  rw [a₂.trans a₁.symm, n₂.trans n₁.symm, calls] at done₂
  exact ⟨_, _, _, W₁.done, done₂⟩

end Ssz.RISCV64.ssz_deserialize
