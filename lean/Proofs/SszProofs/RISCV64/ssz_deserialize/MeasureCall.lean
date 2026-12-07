import SszProofs.RISCV64.ssz_deserialize.MeasureBase

namespace Ssz.RISCV64.ssz_deserialize

open Crypto.RISCV64
open Ssz.Contract.Deserialize
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (Event)
open Ssz.RISCV64.VL
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.ssz_deserialize.Listed
open Ssz.Proofs.Reference.CallSite.DecodeTop (deSlot deSlot_fixed deSlot_var Verdict)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The path through the first decoder call, with its cursor and state available. -/
def MeasureCall (base : Addr) (e : Env) (m : Bytes) (a : Args) (P : Pub)
    (xn : List (Addr × Addr)) (J : Nat) : Prop :=
  ∃ ca out tr A n cs, n ≤ 90 + ssz_decode_value.stepsFor 22 ∧
    (∀ x ∈ A, Q e m a x) ∧ (∀ c ∈ cs, c = "ssz_decode_value") ∧
    Seg base e.cpu.mem e.cpu 0 out 0 A n cs ∧ Out base e m a P xn J out tr ca

section
variable {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub}

theorem measureCall_fixed (g : Good base e m a P) (hp : P.nScr ≤ P.scr) (h0 : P.nSsz ≠ 0) (hg : FixGo P) :
    MeasureCall base e m a P (fixN P) 0x1b5e := by
  have C := callFacts g hp
  have sl := slN_eq g C
  have big := spBig C
  have hx := xn_fix P
  have hs0 : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 := by rw [nrZ g]; exact h0
  have hf : u64At (mcOf base e a P (fixN P)) (slN P + 16) = (deSlot (descriptorAt m a.type) 0).form := by
    rw [(deSlot_fixed (descriptorAt m a.type) 0 (startOf m a) hs0).1]
    change _ = formPlace
    rw [show slN P + 16 = (P.sp - ofN 144).toNat by rw [sl]; bv_omega]
    exact w_formF C
  have hn : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 →
      u64At (mcOf base e a P (fixN P)) (slN P + 40) =
      (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).memSize := fun _ => by
    rw [show slN P + 40 = (P.sp - ofN 120).toNat by rw [sl]; bv_omega, w_nextF C, nrM g,
      Nat.mod_eq_of_lt (pub_lt g).2.2.2]
  obtain ⟨ca, out, tr, A, n, hN, QA, QT, S, O⟩ := callTo ssz_deserialize_size.decAll g hp (fixW_eq P) hx hf hn
    (J := 0x1b5e) (rel := 0xfffffffffffff622) at_de (by imgS) (by decide) (by decide) (fixRun base a P hp h0 hg)
  refine ⟨ca, out, tr, _, _, _, by have := O.steps; omega, ?_, ?_, S, O⟩
  · intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | rfl) | hx
    · exact QA _ hx
    · exact Footprint.ok_fetch _ _
    · exact QT _ hx
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · rfl
    · exact O.calls _ hc

theorem measureCall_variable (g : Good base e m a P) (hp : P.nScr ≤ P.scr) (h0 : P.nSsz = 0) :
    MeasureCall base e m a P (varN P) 0x1b76 := by
  have C := callFacts g hp
  have sl := slN_eq g C
  have big := spBig C
  have hx := xn_var P
  have hs0 : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize = 0 := by rw [nrZ g]; exact h0
  have hf : u64At (mcOf base e a P (varN P)) (slN P + 16) = (deSlot (descriptorAt m a.type) 0).form := by
    rw [(deSlot_var (descriptorAt m a.type) 0 (startOf m a) hs0).1]
    change _ = formTop
    rw [show slN P + 16 = (P.sp - ofN 144).toNat by rw [sl]; bv_omega]
    exact w_formV C
  have hn : (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 →
      u64At (mcOf base e a P (varN P)) (slN P + 40) =
      (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).memSize := fun h => absurd hs0 h
  obtain ⟨ca, out, tr, A, n, hN, QA, QT, S, O⟩ := callTo ssz_deserialize_size.decAll g hp (varW_eq P) hx hf hn
    (J := 0x1b76) (rel := 0xfffffffffffff60a) at_f6 (by imgS) (by decide) (by decide) (varRun base a P hp h0)
  refine ⟨ca, out, tr, _, _, _, by have := O.steps; omega, ?_, ?_, S, O⟩
  · intro x hx
    simp only [List.mem_append, List.mem_singleton] at hx
    rcases hx with (hx | rfl) | hx
    · exact QA _ hx
    · exact Footprint.ok_fetch _ _
    · exact QT _ hx
  · intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · rfl
    · exact O.calls _ hc

end

end Ssz.RISCV64.ssz_deserialize
