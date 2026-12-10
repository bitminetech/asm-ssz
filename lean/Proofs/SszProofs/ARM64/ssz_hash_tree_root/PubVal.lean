import SszProofs.ARM64.ssz_hash_tree_root.PTLeaf.PubOkN
import SszProofs.ARM64.ssz_value_level.Public

/-!
`trOf_sameN`: the events of `ssz_value_level` depend only on the bytes of `PN` (the
descriptor, the first bytes of the `Ctx`, the first 24 bytes of the slot, the value's bytes).
A copy of `trOf_same` (`Public.lean`) over `PN`, for the two-run proof of `ssz_hash_tree_root`.
-/

namespace Ssz.ARM64.ssz_value_level.T

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.ValueLevel Ssz.Contract.L0

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section

variable {e₁ e₂ : Env} {m₁ m₂ : Crypto.Baseline.Memory} {a : Args}

theorem rd_sameN (adm₁ : Adm e₁ m₁ a) (adm₂ : Adm e₂ m₂ a) (same : ∀ p, PN m₁ a p → m₁ p = m₂ p)
    {A : BitVec 64} (h : Rd8 (PN m₁ a) A) : e₁.state.mem.read64 A = e₂.state.mem.read64 A :=
  read64_congr fun k hk => by
    rw [adm₁.memory, adm₂.memory]
    exact same _ (h _ (within_offset A k 8 hk (by omega)))

theorem trOf_sameN (he₁ : entry m₁ a) (adm₁ : Adm e₁ m₁ a) (adm₂ : Adm e₂ m₂ a) (hb : e₁.base = e₂.base)
    (hsp : e₁.state.sp = e₂.state.sp) (hr : ∀ k, k < 4 → e₁.state.readReg64 (x k) = e₂.state.readReg64 (x k))
    (same : ∀ p, PN m₁ a p → m₁ p = m₂ p) : trOf e₁.base e₁.state = trOf e₂.base e₂.state := by
  have ok := okRN he₁ adm₁
  have rs := fun {A : BitVec 64} (h : Rd8 (PN m₁ a) A) => rd_sameN adm₁ adm₂ same h
  have r0 : aC e₁.state = aC e₂.state := hr 0 (by decide)
  have r1 : aN e₁.state = aN e₂.state := hr 1 (by decide)
  have r2 : aS e₁.state = aS e₂.state := hr 2 (by decide)
  have r3 : Lv e₁.state = Lv e₂.state := hr 3 (by decide)
  have vp : vP e₁.state = vP e₂.state := by unfold vP; rw [rs ok.sl0, r2]
  have vf : vForm e₁.state = vForm e₂.state := by unfold vForm; rw [rs ok.sl16, r2]
  have vk : vKind e₁.state = vKind e₂.state := by unfold vKind; rw [rs ok.n0, r1]
  have vs : vSsz e₁.state = vSsz e₂.state := by unfold vSsz; rw [rs ok.n24, r1]
  have ea : EA e₁.state = EA e₂.state := by unfold EA; rw [rs ok.c0, rs ok.n16, r0, r1]
  have q : ∀ R : R30 (PN m₁ a) (EA e₁.state) (vEsz e₁.state) (vEkd e₁.state),
      Q30 (vEsz e₁.state) (vEkd e₁.state) (vEsz e₂.state) (vEkd e₂.state) := by
    intro R
    refine ⟨?_, fun hz => ?_⟩
    · unfold vEsz; rw [rs R.sz, ea]
    · unfold vEkd; rw [rs (R.kd hz), ea]
  have vch : vCh e₁.state = vCh e₂.state := by unfold vCh; rw [rs ok.n56, r1]
  have vfa : vKind e₁.state = 9#64 → vCh e₁.state = spineCh → vFA e₁.state = vFA e₂.state := by
    intro k9 hs
    obtain ⟨h16, h8, -⟩ := (ok.c40 k9).spine hs
    unfold vFA
    rw [rs h8, rs h16, rs ok.n8, r0, r1]
  unfold trOf
  rw [trV_congr (fun hf k9 k4 k6 => q (ok.elem.2 (fun h => absurd h hf) k9 k4 k6))
    (fun hf hz k9 k4 k6 => q (ok.elem.2 (fun _ => hz) k9 k4 k6)) (fun hf hz k7 => q (ok.elem.1 hf hz k7)) vfa]
  rw [hb, hsp, r3, r1, r0, r2, vp, vf, vk, vs, ea, vch]

end

end Ssz.ARM64.ssz_value_level.T
