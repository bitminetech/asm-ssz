import SszProofs.RISCV64.ssz_decode_value.PubA4
import SszProofs.RISCV64.ssz_decode_value.Main

/-! The assembly of the public trace from the pieces (P0): `decTraceStep_of_pairs`, `decTraceMono`,
`publicTrace_of_groups`. -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.RISCV64.FrameMacros (slot savedReg)

local notation "ofN" => BitVec.ofNat 64

section
variable {C : Call} (g : Good C)
include g

/-- LEAVE 96 and `ret` from 0x190a, with the explicit access list (`leaveDone` without the other facts). -/
theorem leaveDone' {u : CPU} (auth : Ssz.RISCV64.Bytes.Auth C.e.cpu.mem u.mem)
    (pc : u.pc = C.e.base + ofN 0x190a) (sp : u.reg 2 = sp1 C)
    (fr : ∀ k < 11, u.mem.read64 (slot (sp0 C) k) = C.e.cpu.reg (savedReg k)) :
    ∃ t, Done C.e.base u t (FrameMacros.leaveAcc C.e.base 0x190a (sp0 C)) 13 [] := by
  have placed : Placed C.e.base C.e.cpu.mem := g.adm.placed
  have hs := g.spBig
  obtain ⟨t, d, -⟩ := FrameMacros.leave (N := 0x190a) (F := 192) (sp0 C) placed auth pc
    (by have := span_ge; omega) (by decide) (by decide) (by decide) (by omega) g.spAl sp listed_leave
    at_7a0 at_7a2 (fun j h0 hj => g.canRTop h0 hj)
  exact ⟨t, d⟩

end

/-- Every entry holds the contract: `DecAll`, from the proved groups. -/
theorem decAllExact : DecAllExact :=
  decAllExact_of_step (step_of_bodyP (body_of_pathsP groupAP groupBP groupCP groupDP PathE.groupE groupFP))

theorem decAll : DecAll :=
  fun B m a he hb hu => (decAllExact B m a he hb hu).1

end Ssz.RISCV64.ssz_decode_value

namespace Ssz.RISCV64.ssz_decode_value.Pub

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value
open Ssz.Proofs.Reference.Frame

set_option maxRecDepth 100000

/-- The rank is a function of the public numbers. -/
theorem rank_same {m m' : Bytes} {a : Args} (he : entry m a) (ha : ∀ p, pubReadTop m a p → m' p = m p) :
    rank m' a = rank m a := by
  obtain ⟨hS, hi, hr, -⟩ := nums_pub he ha
  obtain ⟨-, ⟨j, hj, hn⟩, -⟩ := he
  have hj' : nodeIndex m a = j := by
    unfold nodeIndex; rw [hn, Ssz.Proofs.Reference.MerkleLevels.nodeIndex_nodeAddr]
  have hlt : nodeIndex m a < (D m a).nodesCount := by rw [hj']; exact hj
  unfold rank Ssz.Proofs.Reference.CallSite.DecodeBounds.decRank Ssz.Proofs.Reference.CallSite.DecodeBounds.extra
  rw [hi, hr, ssz_encode_value.levelsOf_same hS, Ssz.Proofs.Reference.Frame.nodeRec_same hS hlt]

theorem headPair : HeadPair := fun _ _ g => headPair' g.g₁ g.g₂ g.agree

theorem tail280Pair : Tail280Pair := fun _ _ g c => tail280Pair' g.g₁ g.g₂ g.agree c

theorem tail288Pair : Tail288Pair := fun _ _ g st hs hs₂ => tail288Pair' g.g₁ g.g₂ g.agree st hs hs₂

theorem list_eq_of_len {l₁ l₂ : List String} (s : String) (h₁ : ∀ x ∈ l₁, x = s) (h₂ : ∀ x ∈ l₂, x = s)
    (hl : l₁.length = l₂.length) : l₁ = l₂ := by
  have e₁ := (List.eq_replicate_iff.mpr ⟨rfl, h₁⟩ : l₁ = List.replicate l₁.length s)
  have e₂ := (List.eq_replicate_iff.mpr ⟨rfl, h₂⟩ : l₂ = List.replicate l₂.length s)
  rw [e₁, e₂, hl]

/-- Two finished runs with the same accesses have the same step count and calls. -/
theorem done_same {base : Addr} {s₁ s₂ out₁ out₂ : CPU} {A : List Access} {n₁ n₂ : Nat} {cs₁ cs₂ : List String}
    (d₁ : Done base s₁ out₁ A n₁ cs₁) (d₂ : Done base s₂ out₂ A n₂ cs₂)
    (h₁ : ∀ x ∈ cs₁, x = "ssz_decode_value") (h₂ : ∀ x ∈ cs₂, x = "ssz_decode_value") :
    n₁ = n₂ ∧ cs₁ = cs₂ := by
  obtain ⟨a1, b1⟩ := done_counts d₁
  obtain ⟨a2, b2⟩ := done_counts d₂
  exact ⟨by rw [a1, a2], list_eq_of_len _ h₁ h₂ (by rw [b1, b2])⟩

/-- A finished run is the run of the pair: its trace is the segment's. -/
theorem done_trace {base : Addr} {s out : CPU} {A : List Access} {n : Nat} {cs : List String}
    (d : Done base s out A n cs) {fuel : Nat} {out' : CPU} {tr : List Ssz.RISCV64.Event}
    (run : Ssz.RISCV64.runCall base s 0 fuel = some (out', tr)) :
    Machine.accesses tr = A ∧ tr.length = n ∧ Machine.calls base tr = cs := by
  obtain ⟨evs, r, hA, hn, hc⟩ := d
  have := Ssz.RISCV64.runWith_unique run r
  have e : tr = evs := congrArg Prod.snd this
  subst e
  exact ⟨hA, hn, hc⟩

end Ssz.RISCV64.ssz_decode_value.Pub
