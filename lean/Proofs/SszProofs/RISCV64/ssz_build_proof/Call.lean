import SszProofs.RISCV64.ssz_build_proof.Slot

/-! `ssz_build_proof`: one call of a callee from a state with `Inv` (`callB`). The callee's
writable bytes must be `CallW` bytes (writable, outside the `Ctx` words and the two size
words) so the state after the return keeps `Inv`; the frame keeps its bytes (`Post.fkeep`). -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt routineBase Routine)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeName)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)

local notation "ofN" => BitVec.ofNat 64

theorem sp1_eq {e : Env} : sp1 e = e.cpu.reg 2 - ofN 208 := by unfold sp1; bv_omega

/-- A byte inside the 208-byte frame. -/
theorem frame_in {e : Env} (big : 208 ≤ (e.cpu.reg 2).toNat) {j n : Nat} (hj : j + n ≤ 208)
    {p : Address} (hp : Within ((sp1 e).toNat + j) n p) : Frame e 208 p := by
  have h1 := sp1_toNat (e := e) big
  unfold Within at hp
  unfold Frame
  rw [h1] at hp
  generalize e.cpu.reg 2 = S at big hp h1
  constructor <;> bv_omega

/-- The bytes a callee may write: writable, outside the `Ctx` words and the two size words. -/
def CallW (m : Bytes) (a : Args) (p : Address) : Prop :=
  writable m a p ∧ ¬InCtx a p ∧ ¬Within a.scratch 8 p ∧ ¬Within a.branch 8 p

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- Stores of `Safe` bytes keep `Inv`. -/
theorem Inv.writes (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a) {M : Memory}
    (h : Inv b e m a M) {W : List (Addr × Addr)} (hW : ∀ w ∈ W, ∀ i < 8, Safe b e m a (w.1 + ofN i)) :
    Inv b e m a (writes M W) := by
  apply h.mono ent adm hb hs
  intro p hp
  by_cases hk : ∀ w ∈ W, ∀ i < 8, p ≠ w.1 + ofN i
  · rw [writes_read8_keep hk] at hp; exact absurd rfl hp
  · push_neg at hk
    obtain ⟨w, hw, i, hi, rfl⟩ := hk
    exact hW w hw i hi

/-- Stores of frame words below the slots keep `Inv`. -/
theorem Inv.frame (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a) {M : Memory}
    (h : Inv b e m a M) {W : List (Addr × Addr)} (hW : ∀ w ∈ W, ∃ k, k + 8 ≤ 112 ∧ w.1 = sp1 e + ofN k) :
    Inv b e m a (Ssz.RISCV64.Mem.writes M W) := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  refine h.writes ent adm hb hs fun w hw i hi => ?_
  obtain ⟨k, hk, he⟩ := hW w hw
  rw [he]; exact fr_safe hb big hk hi

/-- **The call step** from a state with `Inv`. -/
theorem callB {Args' : Type} {spec : Ssz.Contract.Spec Args'} {sb : Bytes → Args' → Nat} {r : Routine}
    {argsOf : Args' → List Nat} {bc : Nat} {mc : Bytes} {ac : Args'}
    (eq : EqualAt spec .riscv64 sb (MachineL.machine r argsOf bc spec.readable spec.writable) mc ac)
    (ent : entry m a) (adm : Adm b e m a) (hb : 208 ≤ b) (hs : 144 ≤ scr m a)
    {s : CPU} {N : Nat} {rel : Addr}
    (auth : Auth e.cpu.mem s.mem) (pc : s.pc = e.base + ofN N)
    (listed : localAt N = some (.base (.jal 1 rel))) (hN : N + 4 ≤ imageSpan) (even : N % 2 = 0)
    (target : ofN N + rel = ofN r.offset)
    (mem : ∀ p, s.mem.read8 p = mc p) (chg : Chg b e (writable m a) m s.mem)
    (sp : s.reg 2 = sp1 e) (hbc : bc + 208 ≤ b)
    (args : ∀ i (h : i < (argsOf ac).length), s.reg (BitVec.ofNat 5 (10 + i)) = ofN (argsOf ac)[i])
    (fit : ∀ x ∈ argsOf ac, x < 2 ^ 64) (hlen : (argsOf ac).length ≤ 8)
    (rd : ∀ p, spec.readable mc ac p → readable m a p ∨ writable m a p ∨ Frame e 208 p ∨ Machine.image e p)
    (wr : ∀ p, spec.writable mc ac p → CallW m a p)
    (inv : Inv b e m a s.mem) :
    ∃ out A n cs, Seg e.base e.cpu.mem s 0 out 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      n ≤ 1 + sb mc ac ∧ (∀ c ∈ cs, c = calleeName e.base (routineBase e.base r) ∨ c ∈ spec.callees) ∧
      Post spec b e (writable m a) m 208 bc mc ac s out ∧ Inv b e m a out.mem ∧
      (∀ p, out.mem.read8 p ≠ s.mem.read8 p → spec.writable mc ac p ∨ CStack e 208 bc p) := by
  obtain ⟨out, A, n, cs, seg, ok, hn, hc, P⟩ := callStepI eq adm auth pc listed hN even target mem chg
    (by rw [sp, sp1_eq]) hbc (by decide) args fit hlen rd (fun p hp => (wr p hp).1)
  have hch : ∀ p, out.mem.read8 p ≠ s.mem.read8 p → spec.writable mc ac p ∨ CStack e 208 bc p := by
    intro p hp
    by_contra hc
    push_neg at hc
    exact hp ((P.keep p hc.1 hc.2).trans (mem p).symm)
  refine ⟨out, A, n, cs, seg, ok, hn, hc, P, inv.mono ent adm hb hs fun p hp => ?_, hch⟩
  rcases hch p hp with h | h
  · exact Or.inr (wr p h)
  · left; unfold CStack at h; omega

/-- After a call, a byte that is neither callee writable nor callee stack keeps its value. -/
theorem keep_of {Args' : Type} {spec : Ssz.Contract.Spec Args'} {bc : Nat} {mc : Bytes} {ac : Args'}
    {s out : CPU} (hch : ∀ p, out.mem.read8 p ≠ s.mem.read8 p → spec.writable mc ac p ∨ CStack e 208 bc p)
    {p : Address} (hw : ¬spec.writable mc ac p) (hc : ¬CStack e 208 bc p) : out.mem.read8 p = s.mem.read8 p := by
  by_contra h
  rcases hch p h with h' | h'
  · exact hw h'
  · exact hc h'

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

end

end Ssz.RISCV64.ssz_build_proof
