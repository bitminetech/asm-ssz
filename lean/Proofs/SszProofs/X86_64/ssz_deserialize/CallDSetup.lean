import SszProofs.X86_64.ssz_deserialize.CallDMem

/-! The callee's setup at a call of DE_TOP: `TopSetup` of the call-site lemmas
`CallSite.DecodeTop` at the call memory `mcD`, for any site, any `ctx.write` word `wr` (0 or 1),
any value start `v`. -/
namespace Ssz.X86_64.ssz_deserialize
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 Ssz.Contract.Deserialize MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI)
open Ssz.X86_64.ssz_hash_tree_root (rd_over u64_of_read read_same apart_of zero_table zero_end)
open Ssz.X86_64.DeSer (DecSite cenvD mcD slN curN callI)
open Ssz.Proofs.Reference.CallSite.DecodeTop (TopSetup deSlot topArgs Verdict)

theorem startOf_eq (m : Bytes) (a : Args) : startOf m a = a.serialized + byteListOffset m a.serialized := rfl
theorem countOf_eq (m : Bytes) (a : Args) : countOf m a = byteListCount m a.serialized := rfl

namespace Setup
variable {r : Routine} {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h
variable {X : Address → Prop} {j wr v form : Nat}

/-- The call memory off the pushed slot agrees with the entry memory on readable bytes that are not writable. -/
theorem mc_agree (S : DecSite r j) (w : Cpu) (c : AtCall r e m a wr X v j form w) (p : Val)
    (hp : readable m a p) (nw : ¬writable m a p) : mcD S.dc w p = m p := by
  have ns := h.readable_not_stack hp
  rw [h.mc_off S w c p ns, c.mm.keep p ns (fun x => nw (c.mm.xw p x))]

theorem mc_ctx (S : DecSite r j) (hb : Big m a) (w : Cpu) (c : AtCall r e m a wr X v j form w) :
    CtxWords e m a wr (X86.step (callI S.dc) w).mem := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  exact c.mm.ctx.transfer (by omega) (fun p cb => by
    have ns : ¬stack e p := fun s' => h.writable_not_stack (h.ctx_w hb p cb) s'
    exact h.mc_off S w c p ns)

/-- A word of the frame at `SP + k` (`k ≤ 40`) is as before the call. -/
theorem mc_frame (S : DecSite r j) (w : Cpu) (c : AtCall r e m a wr X v j form w) (k : Nat) (hk : k ≤ 40) :
    (X86.step (callI S.dc) w).mem.readSize .q (nv (slN e + k)) = w.mem.readSize .q (nv (slN e + k)) := by
  have rm := h.room
  rw [h.call_step_eq S w c]
  exact rd_over _ (slN e + k) ((e.cpu.regs.get .rsp).toNat - 128) _ (by unfold slN; omega) (by omega) (by unfold slN; omega)

/-- A scratch word is as before the call. -/
theorem mc_scr (S : DecSite r j) (hb : Big m a) (w : Cpu) (c : AtCall r e m a wr X v j form w) (x : Nat)
    (lo : a.scratch ≤ x) (hi : x + 8 ≤ a.scratch + scratchSize m a.scratch) :
    (X86.step (callI S.dc) w).mem.readSize .q (nv x) = w.mem.readSize .q (nv x) := by
  have rm := h.room
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have o1 := h.scr_off x lo (by omega)
  have o2 := h.scr_off (x + 7) (by omega) (by omega)
  rw [h.call_step_eq S w c]
  exact rd_over _ x ((e.cpu.regs.get .rsp).toNat - 128) _ (by omega) (by omega) (by omega)

set_option maxHeartbeats 2000000 in
theorem topSetup (S : DecSite r j) (hb : Big m a) (w : Cpu) (c : AtCall r e m a wr X v j form w)
    (hw : wr = 0 ∨ wr = 1) (hv : v < 2 ^ 64) (hform : form = (deSlot (descriptorAt m a.type) v).form)
    (hvm : (rootNode m a.type).sszSize ≠ 0 → v + (rootNode m a.type).memSize < 2 ^ 64) :
    TopSetup m (mcD S.dc w) a.type (a.scratch + 96) (slN e) (curN e) (startOf m a) (countOf m a) v
      (u64At (mcD S.dc w) (curN e + 8)) := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  have rm := h.room
  have al := h.aligned
  have t := h.adm.valid.text
  have ze := zero_end
  have e56 := h.end56
  obtain ⟨hdr1, hdr2, hdr3⟩ := h.hdrOk
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, dE⟩ := h.entry
  unfold Ssz.Contract.Deserialize.D at dE
  have descNW : ∀ p, descriptorBytes m a.type p → ¬writable m a p := fun p hp => h.desc_nw (by
    unfold descriptorBytes Within at hp; exact hp)
  have encNW : ∀ p, Within (startOf m a) (countOf m a) p → ¬writable m a p := fun p hp => h.ser_nw (by
    unfold Within at hp; unfold startOf countOf at hp; omega)
  have encR : ∀ p, Within (startOf m a) (countOf m a) p → readable m a p := fun p hp => Or.inr (Or.inr (Or.inl hp))
  have dAg : Ssz.Proofs.Reference.Frame.AgreeOn (descriptorBytes m a.type) m (mcD S.dc w) :=
    fun p hp => h.mc_agree S w c p (Or.inl hp) (descNW p hp)
  have eAg : Ssz.Proofs.Reference.Frame.AgreeOn (Within (startOf m a) (countOf m a)) m (mcD S.dc w) :=
    fun p hp => h.mc_agree S w c p (encR p hp) (encNW p hp)
  have hS := Ssz.Proofs.Reference.Frame.descSame_of_agree h.desc_valid dAg
  have cw := h.mc_ctx S hb w c
  have rd (x v' : Nat) (hx : x + 8 ≤ 2 ^ 64) (hv' : v' < 2 ^ 64)
      (hr : (X86.step (callI S.dc) w).mem.readSize .q (nv x) = nv v') : u64At (mcD S.dc w) x = v' :=
    u64_of_read _ x v' hx hv' hr
  have rdw (k : Nat) (hk : k ≤ 40) (val : Nat) (hv' : val < 2 ^ 64)
      (hr : w.mem.readSize .q (nv (slN e + k)) = nv val) : u64At (mcD S.dc w) (slN e + k) = val :=
    rd _ _ (by unfold slN; omega) hv' ((h.mc_frame S w c k hk).trans hr)
  have q8 : nv (slN e + 8) = SP e + 8 := (ofNat_add_lit _ _).symm
  have q16 : nv (slN e + 16) = SP e + 0x10 := (ofNat_add_lit _ _).symm
  have q24 : nv (slN e + 24) = SP e + 0x18 := (ofNat_add_lit _ _).symm
  have q32 : nv (slN e + 32) = SP e + 0x20 := (ofNat_add_lit _ _).symm
  have q40 : nv (slN e + 40) = SP e + 0x28 := (ofNat_add_lit _ _).symm
  have cnt64 : countOf m a < 2 ^ 64 := by omega
  have st64 : startOf m a < 2 ^ 64 := by omega
  have f64 : form < 2 ^ 64 := by
    rw [hform]; unfold deSlot; split <;> (simp only [formPlace, formTop]; decide)
  have hp0 : u64At (mcD S.dc w) (slN e) = v := by
    have := rdw 0 (by omega) v hv (by rw [Nat.add_zero]; exact c.words.p)
    rwa [Nat.add_zero] at this
  have hb0 : u64At (mcD S.dc w) (slN e + 8) = v := rdw 8 (by omega) v hv (by rw [q8]; exact c.words.b)
  have hf0 : u64At (mcD S.dc w) (slN e + 16) = form := rdw 16 (by omega) form f64 (by rw [q16]; exact c.formW)
  have hsc : u64At (mcD S.dc w) (slN e + 24) = countOf m a := rdw 24 (by omega) _ cnt64 (by rw [q24]; exact c.words.scope)
  have hpos : u64At (mcD S.dc w) (slN e + 32) = startOf m a := rdw 32 (by omega) _ st64 (by rw [q32]; exact c.words.pos)
  have hend : u64At (mcD S.dc w) (a.scratch + 120) = startOf m a + countOf m a :=
    rd _ _ (by omega) (by omega) ((h.mc_scr S hb w c _ (by omega) (by omega)).trans c.words.fin)
  have hzero : ctxZero (mcD S.dc w) (a.scratch + 96) = e.link.base.toNat + zeroHashesOffset := by
    unfold ctxZero
    exact rd _ _ (by omega) (by omega) (by rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega]; exact cw.zero)
  have hsha : ctxSha (mcD S.dc w) (a.scratch + 96) = a.scratch + 8 := by
    unfold ctxSha
    exact rd _ _ (by omega) (by omega) (by rw [show a.scratch + 96 + 32 = a.scratch + 128 by omega]; exact cw.sha)
  have zt : ZeroTable (mcD S.dc w) (e.link.base.toNat + zeroHashesOffset) :=
    zero_table e.link h.adm.valid e.cpu.mem h.adm.loaded.zero _ (fun j' hj => by
      have eq : nv (e.link.base.toNat + zeroHashesOffset + j') = e.link.base + BitVec.ofNat 64 (zeroHashesOffset + j') := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_ofNat_lt (by omega), BitVec.toNat_add, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [h.mc_code S w c _ (h.zcode j' hj), eq])
  have stR : ∀ p, readable m a p → ¬stack e p := fun p q => h.readable_not_stack q
  have stW : ∀ p, writable m a p → ¬stack e p := fun p q => h.writable_not_stack q
  have scrW : ∀ i < scratchSize m a.scratch, writable m a (nv (a.scratch + i)) := fun i hi => h.scr_w _ (by omega) (by omega)
  have descR : ∀ i < (descriptorAt m a.type).size, readable m a (nv (a.type + i)) := fun i hi => h.desc_r _ (by omega) (by omega)
  have nrr := h.nodeRec_root
  have cN : curN e = (e.cpu.regs.get .rsp).toNat - 88 := rfl
  have sN : slN e = (e.cpu.regs.get .rsp).toNat - 120 := rfl
  have zfit : e.link.base.toNat + zeroHashesOffset + 2080 ≤ 2 ^ 64 := by omega
  refine ⟨h.desc_valid, dAg, eAg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- CtxFor
    refine ⟨by omega, by unfold Fits; omega, ?_, ?_, ?_, ?_, ?_⟩
    · show u64At (mcD S.dc w) (a.scratch + 96) = a.type + (descriptorAt (mcD S.dc w) a.type).nodesOffset
      rw [hS.nodesOffset]
      exact rd _ _ (by omega) (by omega) cw.nodes
    · show u64At (mcD S.dc w) (a.scratch + 96 + 8) = a.type + (descriptorAt (mcD S.dc w) a.type).fieldsOffset
      rw [hS.fieldsOffset, show a.scratch + 96 + 8 = a.scratch + 104 by omega]
      exact rd _ _ (by omega) (by omega) cw.fields
    · rw [hsha]
      refine ⟨by omega, by unfold Fits; omega, rd _ _ (by omega) (by omega) cw.s0, ?_, ?_⟩
      · rw [show a.scratch + 8 + 8 = a.scratch + 16 by omega]; exact rd _ _ (by omega) (by omega) cw.s8
      · rw [show a.scratch + 8 + 16 = a.scratch + 24 by omega]; exact rd _ _ (by omega) (by omega) cw.s16
    · rw [hzero]; exact zt
    · have : ctxWrite (mcD S.dc w) (a.scratch + 96) = wr := by
        unfold ctxWrite
        rw [show a.scratch + 96 + 16 = a.scratch + 112 by omega]
        exact rd _ _ (by omega) (by rcases hw with rfl | rfl <;> decide) cw.write
      rw [this]; exact hw
  · unfold ctxEnd; rw [show a.scratch + 96 + 24 = a.scratch + 120 by omega]; exact hend
  · -- the slot
    unfold slotAt slotP slotB slotForm
    rw [hp0, hb0, hf0, hform]
    obtain ⟨h1, h2⟩ := Ssz.Proofs.Reference.CallSite.DecodeTop.deSlot_bp (descriptorAt m a.type) v
    generalize deSlot (descriptorAt m a.type) v = s at h1 h2 ⊢
    cases s; simp_all
  · unfold slotScope; exact hsc
  · show ((e.cpu.regs.get .rsp).toNat - 120) % 8 = 0; omega
  · show (e.cpu.regs.get .rsp).toNat - 120 + 32 ≤ 2 ^ 64; omega
  · show ((e.cpu.regs.get .rsp).toNat - 88) % 8 = 0; omega
  · show (e.cpu.regs.get .rsp).toNat - 88 + 16 ≤ 2 ^ 64; omega
  · show (e.cpu.regs.get .rsp).toNat - 88 + 16 ≤ (e.cpu.regs.get .rsp).toNat - 120 ∨
      (e.cpu.regs.get .rsp).toNat - 120 + 32 ≤ (e.cpu.regs.get .rsp).toNat - 88
    omega
  · rw [hS.size]
    exact h.stack_apart _ 16 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (readable m a) descR stR
  · exact h.stack_apart _ 16 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (writable m a)
      (fun i hi => by rw [Nat.add_assoc]; exact scrW _ (by omega)) stW
  · rw [hsha]
    exact h.stack_apart _ 16 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (writable m a)
      (fun i hi => by rw [Nat.add_assoc]; exact scrW _ (by omega)) stW
  · rw [hzero]
    exact h.stack_apart _ 16 _ _ (by omega) (by decide) (by omega) (by omega) (by omega) (code e.link) h.zcode
      (fun p q => h.code_not_stack q)
  · by_cases hc0 : countOf m a = 0
    · exact Or.inl hc0
    · right
      exact h.stack_apart _ 16 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (readable m a)
        (fun i hi => encR _ (within_nv (by omega) hi)) stR
  · exact ⟨st64, by rw [show curN e = slN e + 32 by omega]; exact hpos⟩
  · exact ⟨Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _, rfl⟩
  · intro hs0
    rw [nrr] at hs0 ⊢
    have := hvm hs0
    rw [show curN e + 8 = slN e + 40 by omega]
    exact rdw 40 (by omega) _ this (by rw [q40]; exact c.nextW hs0)
  · unfold Fits; omega
  · exact cnt64
  · exact e56
  · exact dE

end Setup

end Ssz.X86_64.ssz_deserialize
