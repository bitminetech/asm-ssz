import SszProofs.RISCV64.ssz_level_root.Sub

/-! `ssz_level_root` after its call of `ssz_subtree_root`: the bytes the call keeps (the first
64 bytes of `level`, the `Ctx`, the `sha` header and the frame), and the words read back. -/

namespace Ssz.RISCV64.ssz_level_root

open Crypto.RISCV64
open Ssz.Contract.LevelRoot
open Ssz.Layout
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)
open Ssz.Proofs.Reference.Frame (AgreeOn u64At_same)
open Ssz.Proofs.Reference.CallSite.LevelRootCall (RangeSetup stArgs)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- After the first call, a readable byte that the callee may not write is as at entry. -/
theorem keep1 (adm : Adm b e m a) (hb : 144 + 576 ≤ b) {s out : CPU}
    (st : St Tr e.base e.cpu 0x13c2 (W1 e.cpu (L m a).depth) (viewJ a (sp1 e)) s)
    (P : Post Ssz.Contract.SubtreeRoot.spec b e (writable m a) m 144 (b - 144) (mcOf s) (subArgs e a) s out)
    {p : Address} (hrd : readable m a p) (hnw : ¬Ssz.Contract.SubtreeRoot.writable (mcOf s) (subArgs e a) p) :
    out.mem.read8 p = m p :=
  (P.keep p hnw (fun hc => (adm.stackApart p (cstack_stack (by omega) hc)).2.1 hrd)).trans
    (keep_readable adm (by omega) st.mem hrd)

/-- The callee's writable bytes, in entry terms. -/
theorem subW {s : CPU} (hR : RangeSetup m (mcOf s) a (sp1 e).toNat) {p : Address} (ent : entry m a)
    (h : Ssz.Contract.SubtreeRoot.writable (mcOf s) (subArgs e a) p) :
    Within a.out 32 p ∨ Within a.work (workSize m a.work) p ∨ Ssz.Contract.L0.walkBytes a.level p ∨
      Ssz.Contract.L0.shaInput m a.ctx p := by
  have cF := ent.1.2.2.1
  have hws : workSize (mcOf s) a.work = workSize m a.work := u64At_same hR.work
  have hctx : SameBytes m (mcOf s) a.ctx 64 :=
    Ssz.Proofs.Reference.Frame.sameBytes_of_agree (hR.agree.mono fun q hq => Or.inl (Or.inr (Or.inl hq))) cF
  have hsha : ctxSha (mcOf s) a.ctx = ctxSha m a.ctx :=
    (Ssz.Proofs.Reference.Frame.ctx_fields_frame hctx).2.2.2.2.1
  rcases h with h | h | h | h
  · exact Or.inl h
  · have h' : Within a.work (workSize (mcOf s) a.work) p := h
    rw [hws] at h'; exact Or.inr (Or.inl h')
  · exact Or.inr (Or.inr (Or.inl h))
  · have h' : Within (ctxSha (mcOf s) a.ctx + 24) 64 p := h
    rw [hsha] at h'; exact Or.inr (Or.inr (Or.inr h'))

/-- The first 64 bytes of `level` are not in the callee's footprint. -/
theorem level_notW (ent : entry m a) {p : Address} (hp : Within a.level 64 p) :
    ¬(Within a.out 32 p ∨ Within a.work (workSize m a.work) p ∨ Ssz.Contract.L0.walkBytes a.level p ∨
      Ssz.Contract.L0.shaInput m a.ctx p) := by
  obtain ⟨_, _, _, _, _, _, _, h2, h3, _, _, h6, _⟩ := ent
  have h6' := h6.2.2.1
  unfold Apart at h2 h3 h6'
  unfold Within levelSize at *
  unfold Ssz.Contract.L0.walkBytes Ssz.Contract.L0.shaInput Within
  omega

/-- The `Ctx` is not in the callee's footprint. -/
theorem ctx_notW (ent : entry m a) {p : Address} (hp : Within a.ctx 64 p) :
    ¬(Within a.out 32 p ∨ Within a.work (workSize m a.work) p ∨ Ssz.Contract.L0.walkBytes a.level p ∨
      Ssz.Contract.L0.shaInput m a.ctx p) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h4, h5, h6, _, _, _, hx⟩ := ent
  have a1 := h4.2.1; have a2 := h5.2.1; have a3 := h6.2.1; have a4 := hx.1
  unfold Apart at a1 a2 a3 a4
  unfold Within levelSize at *
  unfold Ssz.Contract.L0.walkBytes Ssz.Contract.L0.shaInput Within
  omega

/-- The `sha` header is not in the callee's footprint. -/
theorem sha_notW (ent : entry m a) {p : Address} (hp : Within (ctxSha m a.ctx) 24 p) :
    ¬(Within a.out 32 p ∨ Within a.work (workSize m a.work) p ∨ Ssz.Contract.L0.walkBytes a.level p ∨
      Ssz.Contract.L0.shaInput m a.ctx p) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, h4, h5, h6, _⟩ := ent
  have a1 := h4.2.2.1; have a2 := h5.2.2.1; have a3 := h6.2.2.1
  unfold Apart at a1 a2 a3
  unfold Within levelSize at *
  unfold Ssz.Contract.L0.walkBytes Ssz.Contract.L0.shaInput Within
  omega

end

end Ssz.RISCV64.ssz_level_root
