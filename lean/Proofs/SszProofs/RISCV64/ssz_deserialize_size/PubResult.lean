import SszProofs.RISCV64.ssz_deserialize_size.PubJoin
import SszProofs.Reference.DecodeWalkAgree

namespace Ssz.RISCV64.ssz_deserialize_size

open Crypto.RISCV64
open Ssz.Contract.DeserializeSize
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (Event)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.FrameMacros (leaveAcc)
open Ssz.RISCV64.VL
open Ssz.Proofs.Reference.CallSite.DecodeTop (deSlot deState Verdict)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- The reference walk before the wrapper checks for trailing bytes and stores the size. -/
abbrev topWalk (m : Bytes) (a : Args) : Except Nat DState :=
  decWalk (descriptorAt m a.type) m (startOf m a + countOf m a)
    (valueFuel (descriptorAt m a.type)) (descriptorAt m a.type).root
    (deSlot (descriptorAt m a.type) 0) (countOf m a)
    (deState (descriptorAt m a.type) 0 (startOf m a))

theorem topWalk_same {base : Addr} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {P : Pub}
    (g₁ : Good base e₁ m₁ a P) (g₂ : Good base e₂ m₂ a P) (hp : P.nScr ≤ P.scr)
    (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) : topWalk m₂ a = topWalk m₁ a := by
  have C₁ := callFacts g₁ hp
  have C₂ := callFacts g₂ hp
  have hstart := (st_eq g₂ C₂).symm.trans (st_eq g₁ C₁)
  have hcount := (cnt_eq g₂ C₂).symm.trans (cnt_eq g₁ C₁)
  have hd := Ssz.Proofs.Reference.Frame.descSame_of_agree g₁.ent.1
    (m' := m₂) (fun p h => (agree p (Or.inl h)).symm)
  have hn := Ssz.Proofs.Reference.Frame.nodeRec_same hd g₁.ent.1.2.2.2.2.2.2.2.1
  have hF : valueFuel (descriptorAt m₂ a.type) = valueFuel (descriptorAt m₁ a.type) := by
    unfold valueFuel
    rw [hd.nodesCount]
  have enc : ∀ p, Within (startOf m₁ a) (startOf m₁ a + countOf m₁ a - startOf m₁ a) p →
      m₂ p = m₁ p := by
    intro p h
    rw [Nat.add_sub_cancel_left] at h
    exact (agree p (Or.inr (Or.inr (Or.inl h)))).symm
  have c64 : countOf m₁ a < 2 ^ 64 := Ssz.RISCV64.ssz_child_level.u64_lt _ _
  have end56 : startOf m₁ a + countOf m₁ a ≤ 2 ^ 56 := g₁.ent.2.2.2.2.2.2.2.2.2.2.1
  have ok := Ssz.Proofs.Reference.DecodeEntry2.top_callOk m₁ a.type 0 (startOf m₁ a) (countOf m₁ a) g₁.ent.1 c64 end56
  have H := Ssz.Proofs.Reference.DecodeAgree.walk_agree_of_valid g₁.ent.1
    (m' := m₂) (fun p h => (agree p (Or.inl h)).symm) enc ok
  unfold topWalk deSlot deState
  rw [hstart, hcount, hF, hd.root, hn]
  exact H

theorem outReject {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}
    {xn : List (Addr × Addr)} {J : Nat} {out : CPU} {tr : List Event} {ca : Env}
    (O : Out base e m a P xn J out tr ca) {c : Nat} (hw : topWalk m a = .error c) :
    out.reg 10 = ofN c := by
  have H := O.CF.result _ _ O.G.result
  change Verdict (topWalk m a) _ _ _ _ _ at H
  rw [hw] at H
  unfold Verdict at H
  exact (reg_ofN _).trans (congrArg (BitVec.ofNat 64) H)

theorem outAccept {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}
    {xn : List (Addr × Addr)} {J : Nat} {out : CPU} {tr : List Event} {ca : Env}
    (O : Out base e m a P xn J out tr ca) {st : DState} (hw : topWalk m a = .ok st) :
    out.reg 10 = 0 ∧ HoldsU64 (fun p => out.mem.read8 p) (slN P + 32) st.pos ∧
      HoldsU64 (fun p => out.mem.read8 p) (slN P + 40) st.next := by
  have H := O.CF.result _ _ O.G.result
  change Verdict (topWalk m a) _ _ _ _ _ at H
  rw [hw] at H
  unfold Verdict at H
  exact ⟨(reg_ofN _).trans (congrArg (BitVec.ofNat 64) H.1), H.2.1, H.2.2.1⟩

/-- A fixed post-call continuation determined by the result of the reference walk. -/
abbrev PostPublic (base : Addr) (a : Args) (P : Pub) (xn : List (Addr × Addr)) (J : Nat)
    (w : Except Nat DState) : Prop :=
  ∃ A n, ∀ (e : Env) (m : Bytes) (out : CPU) (tr : List Event) (ca : Env),
    Good base e m a P → Out base e m a P xn J out tr ca → topWalk m a = w →
    ∃ t, Done base out t A n []

theorem rejectPublic (base : Addr) (a : Args) (P : Pub) (hp : P.nScr ≤ P.scr)
    (xn : List (Addr × Addr)) {J : Nat} {imm : Addr}
    (listed : Ssz.RISCV64.localAt (J + 4) = some (.base (.scalar ⟨.branch .ne 10 0 imm, 2⟩)))
    (hJ : J + 4 + 2 ≤ Ssz.RISCV64.SailRun.imageSpan) (hJ2 : (J + 4) % 2 = 0)
    (ht : ofN (J + 4) + imm = ofN 0x1a50)
    {c : Nat} (hc : c ≠ 0) (hc64 : c < 2 ^ 64) :
    PostPublic base a P xn J (.error c) := by
  obtain ⟨A, H⟩ := postErrU base listed hJ hJ2 ht a P
  refine ⟨A ++ leaveAcc base 0x1a5c P.sp, 2 + 13, fun e m out tr ca g O hw => ?_⟩
  exact finishOutU g hp O (outReject O hw) (H out c hc hc64) rfl

theorem joinPostPair {base : Addr} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {P : Pub}
    {xn : List (Addr × Addr)} {J : Nat}
    (g₁ : Good base e₁ m₁ a P) (g₂ : Good base e₂ m₂ a P)
    (hs : topWalk m₂ a = topWalk m₁ a) (post : PostPublic base a P xn J (topWalk m₁ a))
    (pre : ∃ ca₁ ca₂ out₁ out₂ tr₁ tr₂ A n cs, Seg base e₁.cpu.mem e₁.cpu 0 out₁ 0 A n cs ∧
      Seg base e₂.cpu.mem e₂.cpu 0 out₂ 0 A n cs ∧
      Out base e₁ m₁ a P xn J out₁ tr₁ ca₁ ∧ Out base e₂ m₂ a P xn J out₂ tr₂ ca₂) :
    TracePair base e₁ e₂ := by
  obtain ⟨ca₁, ca₂, out₁, out₂, tr₁, tr₂, A, n, cs, S₁, S₂, O₁, O₂⟩ := pre
  obtain ⟨A', n', H⟩ := post
  obtain ⟨t₁, D₁⟩ := H e₁ m₁ out₁ tr₁ ca₁ g₁ O₁ rfl
  obtain ⟨t₂, D₂⟩ := H e₂ m₂ out₂ tr₂ ca₂ g₂ O₂ hs
  exact ⟨t₁, t₂, _, _, _, S₁.done D₁, S₂.done D₂⟩

end Ssz.RISCV64.ssz_deserialize_size
