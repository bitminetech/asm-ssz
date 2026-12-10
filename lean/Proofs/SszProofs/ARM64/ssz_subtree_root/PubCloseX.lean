import SszProofs.ARM64.ssz_subtree_root.PubLoopTwo2

/-!
The closing loop of `ssz_subtree_root` with exact event lists. `HashEv`: an event list
that is own events `X`, a BL to `ssz_hash_pair` from a loop state with nodes `L` and `R`
and the callee's walk, and own events `Y`. `close_hash_x`: `close_hash` with its `HashEv`.
-/

namespace Ssz.ARM64.ssz_subtree_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.SubtreeCall Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.ARM64.ssz_verify_merkle_proof (pc_next subFlags Keep)

set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

/-- Own events `X`, a hash call at offset `o` with nodes `L` and `R`, own events `Y`. -/
def HashEv (e : Env) (m : Bytes) (a : SubtreeRoot.Args) (o : Nat) (off : BitVec 64) (L R : Nat)
    (X Y evs : List Event) : Prop :=
  ∃ th g cevs, evs = X ++ (mkEvent e.sha (.bl off) th :: cevs ++ Y) ∧
    Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) th ∧ th.pc = e.base + BitVec.ofNat 64 o ∧
    HashPair.entry (fun p => th.mem.read8 p) (hashArgs m a L R) ∧
    ssz_hash_pair.Adm (calleeEnv e.base e.sha (.bl off) th 512) (fun p => th.mem.read8 p) (hashArgs m a L R) ∧
    DWalk e.base e.sha 0 (calleeEnv e.base e.sha (.bl off) th 512).state g cevs

theorem HashEv.prepend {e : Env} {m : Bytes} {a : SubtreeRoot.Args} {o : Nat} {off : BitVec 64} {L R : Nat}
    {X Y evs : List Event} (h : HashEv e m a o off L R X Y evs) (P : List Event) {l : List Event}
    (hl : l = P ++ evs) : HashEv e m a o off L R (P ++ X) Y l := by
  obtain ⟨th, g, cevs, he, r⟩ := h
  exact ⟨th, g, cevs, by rw [hl, he, List.append_assoc], r⟩

/-- Two `HashEv` lists with the same own events, offset and nodes. -/
theorem hashEv_two {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : SubtreeRoot.Args} (P : P2 e₁ e₂ m₁ m₂ a) {o : Nat}
    {off : BitVec 64} {L R : Nat} {X₁ Y₁ X₂ Y₂ evs₁ evs₂ : List Event}
    (h₁ : HashEv e₁ m₁ a o off L R X₁ Y₁ evs₁) (h₂ : HashEv e₂ m₂ a o off L R X₂ Y₂ evs₂)
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hoff : BitVec.ofNat 64 o + off = BitVec.ofNat 64 0) :
    SameEv e₁.sha evs₁ evs₂ := by
  obtain ⟨th₁, g₁, c₁, rfl, cx₁, pc₁, en₁, ad₁, w₁⟩ := h₁
  obtain ⟨th₂, g₂, c₂, rfl, cx₂, pc₂, en₂, ad₂, w₂⟩ := h₂
  subst hX hY
  have ne : th₁.pc + off ≠ e₁.sha := by
    have h : th₁.pc + off = e₁.base + BitVec.ofNat 64 0 := by rw [pc₁, BitVec.add_assoc, hoff]
    rw [h]; exact local_ne_sha (by decide) P.A₁.placed
  rw [P.hashArgs_eq] at en₂ ad₂
  exact SameEv.append (SameEv.refl _ _) (SameEv.append
    (hash_two P cx₁ cx₂ (by rw [pc₁, pc₂, P.hb]) ne en₁ (by rw [P.hashArgs_eq]; exact en₂) ad₁
      (by rw [P.hashArgs_eq]; exact ad₂) w₁ w₂) (SameEv.refl _ _))

section
variable {e : Env} {m : Bytes} {a : SubtreeRoot.Args}

theorem close_hash_x (he : SubtreeRoot.entry m a) (A : Adm e m a) (hz : lo m a < cnt m a)
    {s1 t : State} (c1 : Ctx e.base e.sha (s0 e.state) F18 (Wall e m a) s1) (so : SOut e m a s1)
    {j : Nat} {pend : Bool} {hc : ByteArray} {Fr : Frontier} (C : COut e m a s1 t 1776 j pend hc Fr)
    {L R : Nat} (hl : Node m a L) (hr : Node m a R)
    (h1 : t.readReg64 (.gpr 1#5) = BitVec.ofNat 64 L) (h2 : t.readReg64 (.gpr 2#5) = BitVec.ofNat 64 R) :
    ∃ u evs, Seg e.base e.sha (e.state.readReg64 (x 30)) t u evs ∧
      COut e m a s1 u 1824 j pend (hashPair (rootAt (fun p => t.mem.read8 p) L) (rootAt (fun p => t.mem.read8 p) R)) Fr ∧
      HashEv e m a 1784 0xfffffffffffff908#64 L R [pev e.base 1776 (S0 e.state), pev e.base 1780 (S0 e.state)]
        [pev e.base 1788 (S0 e.state)] evs ∧ LvK a t.mem u.mem := by
  have hs1 : s1.sp = S0 e.state := c1.sp
  have d := S0_dist he A
  obtain ⟨u1, s1', c1', r1⟩ := step_mov (ret := e.state.readReg64 (x 30)) C.ctx C.pc (by decide) i1776 (by decide)
    (by decide)
  obtain ⟨u2, s2, c2, r2⟩ := step_mov (ret := e.state.readReg64 (x 30)) c1' r1.pc (by decide) i1780 (by decide)
    (by decide)
  have m2 : u2.mem = t.mem := by rw [r2.mem, r1.mem]
  have C2 := cout_same (o' := 1784) he C c2 r2.pc m2 (by rw [r2.other _ (by decide), r1.other _ (by decide)])
  obtain ⟨g, evs, sg, HO, entH, admH, cwH, lvH⟩ := hash_call_x (ret := e.state.readReg64 (x 30)) he A hz c1 c2 r2.pc (by decide) i1784
    (by rw [r2.pc]; bv_omega) hl hr
    (by rw [r2.other _ (by decide), r1.val]; exact (regs_of so C.ctx).x19)
    (by rw [r2.other _ (by decide), r1.other _ (by decide), h1])
    (by rw [r2.other _ (by decide), r1.other _ (by decide), h2])
    (by rw [r2.val]; exact (regs_of so c1').x28) C2.inv
  obtain ⟨u, s3, c3, j3⟩ := step_b (ret := e.state.readReg64 (x 30)) (d := 1824) HO.ctx HO.pc (by decide) i1788
    (by decide)
  refine ⟨u, _, s1'.trans (s2.trans (sg.trans s3)), ⟨c3, j3.pc, ?_, ?_, ?_, ?_⟩,
    ⟨u2, g, evs, ?_, Ctx.trans c1 c2 fl18, r2.pc, entH, admH, cwH⟩, ?_⟩
  · rw [j3.regs, HO.regs 26#5 (Or.inr ⟨by decide, by decide⟩), C2.x26]
  · rw [j3.mem, pw_after he A HO.loc, ← C.pw, m2]
  · exact inv_of_same he HO.inv (fun p _ => by rw [j3.mem]) (by have w := HO.inv.walk; rw [← j3.mem] at w; exact w)
      (fun h => by have w := HO.inv.lwz h; rw [← j3.mem] at w; exact w)
  · rw [j3.mem, HO.res, m2]
  · simp only [hs1, List.cons_append, List.nil_append, List.append_assoc]
  · intro i hi; rw [j3.mem, lvH i hi, m2]

end

end Ssz.ARM64.ssz_subtree_root
