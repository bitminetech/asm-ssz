import SszProofs.ARM64.ssz_progressive_root.PubTwo
import SszProofs.ARM64.MerkleRecMain

/-!
One turn of the second loop of `ssz_progressive_root` in both runs (`iter_two`): the events are
the same (`SameEv`: the subtree call by the induction hypothesis `PubS`, the hash call by
`hash_same`) and the `level` bytes stay equal.
-/

namespace Ssz.ARM64.ssz_progressive_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite Ssz.Proofs.Reference.CallSite.ProgressiveCall
  Ssz.Proofs.Reference.CallSite.ProgressiveBounds Ssz.Proofs.Reference.CallSite.MeasureP

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : ProgressiveRoot.Args}

theorem ne_sub {e : Env} {m : Bytes} (A : Adm e m a) {t : State} (pc : t.pc = e.base + BitVec.ofNat 64 2064) :
    t.pc + 0xfffffffffffffd80#64 ≠ e.sha := by
  rw [show t.pc + 0xfffffffffffffd80#64 = e.base + BitVec.ofNat 64 1424 by rw [pc]; bv_omega]
  exact local_ne_sha (by decide) A.placed

theorem ne_hash {e : Env} {m : Bytes} (A : Adm e m a) {t : State} (pc : t.pc = e.base + BitVec.ofNat 64 2084) :
    t.pc + 0xfffffffffffff7dc#64 ≠ e.sha := by
  rw [show t.pc + 0xfffffffffffff7dc#64 = e.base + BitVec.ofNat 64 0 by rw [pc]; bv_omega]
  exact local_ne_sha (by decide) A.placed

/-- Two hash calls. -/
theorem hash_two (P : P2 e₁ e₂ m₁ m₂ a) {s₁ s₂ v₁ v₂ g₁ g₂ : State} {evs₁ evs₂ : List Event}
    (c₁ : Ctx e₁.base e₁.sha (s0 e₁.state) F18 (Wall e₁ m₁ a) v₁)
    (c₂ : Ctx e₂.base e₂.sha (s0 e₂.state) F18 (Wall e₂ m₂ a) v₂)
    (pc₁ : v₁.pc = e₁.base + BitVec.ofNat 64 2084) (pc₂ : v₂.pc = e₂.base + BitVec.ofNat 64 2084)
    (H₁ : HashOut e₁ m₁ a s₁ v₁ g₁ evs₁) (H₂ : HashOut e₂ m₂ a s₂ v₂ g₂ evs₂) :
    SameEv e₁.sha (mkEvent e₁.sha (.bl 0xfffffffffffff7dc#64) v₁ :: evs₁)
      (mkEvent e₂.sha (.bl 0xfffffffffffff7dc#64) v₂ :: evs₂) := by
  have tsp : v₁.sp = v₂.sp := by rw [c₁.sp, c₂.sp]; exact P.S0
  have hpa : hpArgs a (tN e₂.state) = hpArgs a (tN e₁.state) := by rw [ptN_eq P]
  have en₂ := H₂.ent
  have ad₂ := H₂.adm
  rw [hpa] at en₂ ad₂
  refine SameEv.cons2 (by rw [← P.hs]; exact mkEvent_bl_congr (by rw [pc₁, pc₂, P.hb]) tsp (ne_hash P.A₁ pc₁)) ?_
  refine hash_same H₁.ent en₂ H₁.adm ad₂ P.hb P.hs (by rw [callee_sp, callee_sp, tsp]) ?_ H₁.dw H₂.dw
  have k₁ : ctxSha (fun p => v₁.mem.read8 p) a.ctx = ctxSha m₁ a.ctx :=
    (ctx_fields_frame (l0_of P.he₁ P.A₁ c₁).ctx).2.2.2.2.1
  have k₂ : ctxSha (fun p => v₂.mem.read8 p) a.ctx = ctxSha m₂ a.ctx :=
    (ctx_fields_frame (l0_of P.he₂ P.A₂ c₂).ctx).2.2.2.2.1
  show BitVec.ofNat 64 (ctxSha (fun p => v₁.mem.read8 p) a.ctx) = BitVec.ofNat 64 (ctxSha (fun p => v₂.mem.read8 p) a.ctx)
  rw [k₁, k₂, P.pctxSha_eq]

theorem lvE_of_lvEq {f₁ f₂ : State} (hf : a.level + 80 ≤ 2 ^ 64) (h : MerkleRec.LvEq a.level f₁ f₂) :
    LvE a (fun p => f₁.mem.read8 p) (fun p => f₂.mem.read8 p) := fun i hi =>
  h _ (byte_addr hi hf)

/-- One turn of the second loop in both runs. -/
theorem iter_two (P : P2 e₁ e₂ m₁ m₂ a)
    (ihP : ∀ m' a', SubtreeRoot.entry m' a' →
      measure4 (SubtreeRoot.D m' a') a'.node .subtree <
        measure4 (ProgressiveRoot.D m₁ a) a.node .progressive → PubS m' a')
    {s1₁ s1₂ t₁ t₂ : State} {lo' d' : Nat} {acc₁ acc₂ : ByteArray}
    (c1₁ : Ctx e₁.base e₁.sha (s0 e₁.state) F18 (Wall e₁ m₁ a) s1₁)
    (c1₂ : Ctx e₂.base e₂.sha (s0 e₂.state) F18 (Wall e₂ m₂ a) s1₂)
    (so₁ : SOut e₁ m₁ a s1₁) (so₂ : SOut e₂ m₂ a s1₂)
    (S₁ : FS e₁ m₁ a s1₁ t₁ 2036 lo' d' acc₁) (S₂ : FS e₂ m₂ a s1₂ t₂ 2036 lo' d' acc₂)
    (hsp : SpineStart lo' d') (hlt : lo' < cnt m₁ a)
    (lv : LvE a (fun p => t₁.mem.read8 p) (fun p => t₂.mem.read8 p)) :
    ∃ (g₁ g₂ : State) (evs₁ evs₂ : List Event),
      Seg e₁.base e₁.sha (e₁.state.readReg64 (x 30)) t₁ g₁ evs₁ ∧
      Seg e₂.base e₂.sha (e₂.state.readReg64 (x 30)) t₂ g₂ evs₂ ∧
      FS e₁ m₁ a s1₁ g₁ 2088 lo' d' (hashPair (subtreeWith (leafR m₁ a) (cnt m₁ a) lo' d') acc₁) ∧
      FS e₂ m₂ a s1₂ g₂ 2088 lo' d' (hashPair (subtreeWith (leafR m₂ a) (cnt m₂ a) lo' d') acc₂) ∧
      SameEv e₁.sha evs₁ evs₂ ∧ LvE a (fun p => g₁.mem.read8 p) (fun p => g₂.mem.read8 p) := by
  have sub_ih : ∀ (m : Bytes) (a' : ProgressiveRoot.Args), IHSub m a' :=
    fun _ _ e' m' a' he' _ adm' => sub_tight e' m' a' he' adm'
  obtain ⟨g₁, evs₁, sg₁, F₁, G₁, L₁, u7₁, gS₁, v4₁, evsS₁, evsH₁, hev₁, SO₁, HO₁, cu₁, pcu₁, spu₁, hr0₁, hr1₁, lvk7₁,
    cv₁, pcv₁, spv₁, lvkS₁⟩ := fold_iter P.he₁ P.A₁ (sub_ih m₁ a) c1₁ so₁ S₁ hsp hlt
  have hlt₂ : lo' < cnt m₂ a := by rw [P.cnt]; exact hlt
  obtain ⟨g₂, evs₂, sg₂, F₂, G₂, L₂, u7₂, gS₂, v4₂, evsS₂, evsH₂, hev₂, SO₂, HO₂, cu₂, pcu₂, spu₂, hr0₂, hr1₂, lvk7₂,
    cv₂, pcv₂, spv₂, lvkS₂⟩ := fold_iter P.he₂ P.A₂ (sub_ih m₂ a) c1₂ so₂ S₂ hsp hlt₂
  have hlo' : lo' < 2 ^ 64 := by have := cnt_lt m₁ a; omega
  have hd' : d' < 2 ^ 64 := by obtain ⟨k, hk, hd, _⟩ := hsp; omega
  have lvu : LvE a (fun p => u7₁.mem.read8 p) (fun p => u7₂.mem.read8 p) := LvE.keep lv lvk7₁ lvk7₂
  have agree := sub_agree P hlo' hd' cu₁ cu₂ hr0₁ hr1₁ hr0₂ hr1₂ lvu
  have e2 : stArgs a (rN e₂.state) (tN e₂.state) = stArgs a (rN e₁.state) (tN e₁.state) := by
    rw [prN_eq P, ptN_eq P]
  have ent₂ := SO₂.ent
  have adm₂ := SO₂.adm
  have dw₂ := SO₂.dw
  have lv₂ := SO₂.lv
  rw [e2] at ent₂ adm₂ dw₂ lv₂
  have hS := ihP _ _ SO₁.ent SO₁.meas
    (calleeEnv e₁.base e₁.sha (.bl 0xfffffffffffffd80#64) u7₁
      (tS (subLv (fun p => u7₁.mem.read8 p) (stArgs a (rN e₁.state) (tN e₁.state)))))
    (calleeEnv e₂.base e₂.sha (.bl 0xfffffffffffffd80#64) u7₂
      (tS (subLv (fun p => u7₂.mem.read8 p) (stArgs a (rN e₁.state) (tN e₁.state)))))
    (fun p => u7₂.mem.read8 p) gS₁ gS₂ evsS₁ evsS₂ ent₂ SO₁.adm adm₂ P.hb P.hs
    (by rw [callee_sp, callee_sp, spu₁, spu₂, P.S0]) agree SO₁.dw dw₂
  have evEq : mkEvent e₁.sha (.bl 0xfffffffffffffd80#64) u7₁ = mkEvent e₂.sha (.bl 0xfffffffffffffd80#64) u7₂ := by
    rw [← P.hs]
    have h1 : u7₁.pc = u7₂.pc := by rw [pcu₁, pcu₂, P.hb]
    have h2 : u7₁.sp = u7₂.sp := by rw [spu₁, spu₂, P.S0]
    exact mkEvent_bl_congr h1 h2 (ne_sub P.A₁ pcu₁)
  have sameS : SameEv e₁.sha (mkEvent e₁.sha (.bl 0xfffffffffffffd80#64) u7₁ :: evsS₁)
      (mkEvent e₂.sha (.bl 0xfffffffffffffd80#64) u7₂ :: evsS₂) := SameEv.cons2 evEq hS.1
  have lvS : LvE a (fun p => gS₁.mem.read8 p) (fun p => gS₂.mem.read8 p) := lvE_of_lvEq (by have := level_fit P.he₁; omega) hS.2
  have lvV : LvE a (fun p => v4₁.mem.read8 p) (fun p => v4₂.mem.read8 p) := LvE.keep lvS lvkS₁ lvkS₂
  have sameH := hash_two P cv₁ cv₂ pcv₁ pcv₂ HO₁ HO₂
  have lvG : LvE a (fun p => g₁.mem.read8 p) (fun p => g₂.mem.read8 p) :=
    LvE.keep lvV (fun i hi => HO₁.lvk i hi) (fun i hi => HO₂.lvk i hi)
  refine ⟨g₁, g₂, evs₁, evs₂, sg₁, sg₂, F₁, F₂, ?_, lvG⟩
  rw [hev₁, hev₂]
  refine SameEv.append (SameEv.of_eq ?_) (SameEv.append sameS (SameEv.append (SameEv.of_eq ?_) sameH))
  · simp only [itA]; rw [P.S0, P.hb]
  · simp only [itB]; rw [P.S0, P.hb]

end

end Ssz.ARM64.ssz_progressive_root
