import SszProofs.ARM64.ssz_decode_value.PubGE4

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue
open Ssz.ARM64.ssz_value_level (pev aev)
open Ssz.Proofs.Reference.DecodeWalk (lastStore)
open Ssz.Reference (DState decStep decFinish decElems partRefWrite)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def eEmptyEv (base sp : BitVec 64) (ctx cursor r : Nat) (w : Bool) : List Event :=
  [aev base 6684 sp false (BitVec.ofNat 64 cursor + 8#64)] ++ prEv base sp 6688 ctx r w ++
    [pev base 6708 sp]

/-- Write the empty part reference then take the common successful return. -/
theorem e_empty_trace {e : Env} {m : Bytes} {a : Args} (he : entry m a) (A : Adm e m a)
    {u : State} {evs : List Event} {r b : Nat} {stp : DState} (core : Core e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 6684) (pe : PEAt m a u r b stp)
    (hdec : decElems (D m a) m (kid m a) (nd m a) r b (scope m a) (endAddr m a) stp =
      .ok (stp.store (partRefWrite r stp.next b 0))) :
    let L := eEmptyEv e.base (T0 e).sp a.ctx a.cursor r (writes m a)
    ∃ v, Seg e.base e.sha (ret e) u v L ∧ At288 e m a v (evs ++ L) (stp.store (partRefWrite r stp.next b 0)) ∧
      decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
        decFinish (slotRef m a) (.ok (stp.store (partRefWrite r stp.next b 0))) := by
  have acc := Acc.start core
  have hstep : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok (stp.store (partRefWrite r stp.next b 0))) := by rw [pe.walk, hdec]
  obtain ⟨stf, hf, hsub⟩ := pe_fin (s := slotRef m a) (stp.store (partRefWrite r stp.next b 0))
  have hwv : wv m a = .ok stf := by rw [wv_eq, hstep, hf]
  have hmem : partRefWrite r stp.next b 0 ∈ stf.writes :=
    hsub _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hsz : (partRefWrite r stp.next b 0).2.size = 16 := pe_pr_size _ _
  have hr : writes m a = true → r + 16 ≤ 2 ^ 64 ∧ ∀ j, j < 16 → valueRegion m a (BitVec.ofNat 64 (r + j)) := by
    intro hw
    obtain ⟨h1, h2⟩ := pe_stores he hw hwv hmem
    rw [hsz] at h1 h2
    exact ⟨by have := h1 (r + 15) (by show r ≤ r + 15; omega) (by show r + 15 < r + 16; omega); omega,
      fun j hj => h2 j hj⟩
  have hlt : writes m a = true → ∀ q y, lastStore stp.writes q = some y → q < 2 ^ 64 := by
    intro hw q y hl
    obtain ⟨w, hw', h1, h2⟩ := Ssz.Proofs.Reference.DecodeRequests.lastStore_mem stp.writes q y hl
    exact (pe_stores he hw hwv (hsub w (List.mem_append_left _ hw'))).1 q h1 h2
  have nlt : stp.next < 2 ^ 64 := part_next_lt he pe.part
  -- 6684: X28 = next
  obtain ⟨u1, s1, c1, r1, g1⟩ := pe_curN he A acc.core pe.cur pc (by decide) i6684 rfl (by decide)
  have core1 := acc.regE s1 c1 g1 r1
  have pe1 := pe.keep (fun j hj => r1.other _ (pe_free hj (by decide))) r1.mem
  -- 6688..6704: the `PartRef`
  obtain ⟨v, core', pcv, _, bytes, keep⟩ := partref_reg_ev he A peCode6688 (by decide) core1 r1.pc
    pe1.regs.x22 pe1.regs.x23 r1.val (fun t _ => rfl) (fun hw => pe_base partBase he hw pe.part) nlt (by decide) hr
  -- 6708: to 7052
  obtain ⟨u2, s2, c2, j2⟩ := step_b (ret := ret e) (d := 7052) core'.ctx pcv (by decide) i6708 (by decide)
  have core2 := core'.jumpE s2 c2 (good_pev1 A 6708) j2
  have both : Acc e m a u evs u2 (eEmptyEv e.base (T0 e).sp a.ctx a.cursor r (writes m a)) :=
    Acc.of_eq (by simp [eEmptyEv, sp_T0]) core2
  exact ⟨u2, both.seg, ⟨both.core, j2.pc, (pe_cur_store he A hsz pe1.cur hr hlt bytes keep).mem_eq j2.mem⟩, hstep⟩

theorem e_empty_pair {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (pr : Pr e₁ e₂ m₁ m₂ a) (J : J288P e₁ e₂ m₁ m₂ a)
    (u₁ : State) (evs₁ : List Event) (u₂ : State) (evs₂ : List Event) (r b : Nat) (stp : DState)
    (core₁ : Core e₁ m₁ a u₁ evs₁) (core₂ : Core e₂ m₂ a u₂ evs₂)
    (pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 6684) (pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 6684)
    (pe₁ : PEAt m₁ a u₁ r b stp) (pe₂ : PEAt m₂ a u₂ r b stp)
    (ok₁ : decElems (D m₁ a) m₁ (kid m₁ a) (nd m₁ a) r b (scope m₁ a) (endAddr m₁ a) stp =
      .ok (stp.store (partRefWrite r stp.next b 0)))
    (ok₂ : decElems (D m₂ a) m₂ (kid m₂ a) (nd m₂ a) r b (scope m₂ a) (endAddr m₂ a) stp =
      .ok (stp.store (partRefWrite r stp.next b 0))) : RestTwo e₁ e₂ u₁ u₂ := by
  obtain ⟨v₁, sg₁, at₁, hs₁⟩ := e_empty_trace pr.he₁ pr.A₁ core₁ pc₁ pe₁ ok₁
  obtain ⟨v₂, sg₂, at₂, _⟩ := e_empty_trace pr.he₂ pr.A₂ core₂ pc₂ pe₂ ok₂
  exact (two_of_pr sg₁ sg₂ (by rw [pr.base, pge_T0 pr, (refAgree_of_pr pr).writes])).rest (J v₁ _ v₂ _ _ hs₁ at₁ at₂)

end Ssz.ARM64.ssz_decode_value.Pub
