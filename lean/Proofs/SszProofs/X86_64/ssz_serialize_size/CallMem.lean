import SszProofs.X86_64.ssz_serialize_size.Ctx
import SszProofs.X86_64.ssz_hash_tree_root.CallV
import SszProofs.Reference.CallSiteEncodeTop2

/-! A call of `ssz_encode_value` at offset `j`: the callee environment (stack region
`[R - 1832, R - 104)`, bound 1728 = 12 × 144, the 8-byte return slot at `R - 112`), the
call memory `mcOf`, and the reference `StackSetup` at that memory (`stack_setup`). -/
namespace Ssz.X86_64.SerTop
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 MerkleRec Ssz.Reference Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_hash_tree_root (rd_over u64_of_read read_same apart_of zero_table zero_end)

/-- The callee environment of a call with displacement `dc` from state `w`. -/
def cenv (e : Env) (dc : Val) (w : Cpu) : Env := ⟨e.link, X86.step (callI dc) w, e.authority, 1728⟩

/-- The callee's contract memory. -/
abbrev mcOf (dc : Val) (w : Cpu) : Bytes := fun p => (X86.step (callI dc) w).mem.read p

/-- The slot address `R - 104` (`SP`). -/
def slN (e : Env) : Nat := (e.cpu.regs.get .rsp).toNat - 104

theorem encode_pc (link : Link) : ssz_encode_value.pcAt link 0 = link.base + BitVec.ofNat 64 encode_value.offset := by
  unfold ssz_encode_value.pcAt; rfl

namespace Setup
variable {r : Routine} {e : Env} {m : Bytes} {a : Args} {R : Address → Prop} (h : Setup r e m a R)
include h

theorem call_step_eq {X : Address → Prop} {j wr o : Nat} (S : Site r j) (w : Cpu) (c : AtCall r e m a X j wr o w) :
    X86.step (callI S.dc) w = {w with regs := w.regs.set .rsp (nv ((e.cpu.regs.get .rsp).toNat - 112)), mem := w.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 112)) (pcOf r e.link (j + 5)), rip := ssz_encode_value.pcAt e.link 0} := by
  have rm := h.room
  have tgt := call_target S e.link
  have cn : canonical (ssz_encode_value.pcAt e.link 0) = true :=
    pcOf_canonical encode_value (by simp [routines]) e.link h.adm.valid 0 (by decide +kernel)
  have st := call_step w c.live S.dc 5 (by rw [c.rip, tgt]; exact cn)
  have r8 : w.regs.get .rsp - 8 = nv ((e.cpu.regs.get .rsp).toNat - 112) := by
    rw [c.rsp]; unfold SP; rw [← h.rsp_sub 104 (by omega), ← h.rsp_sub 112 (by omega)]; bv_omega
  rw [callI, st, r8, c.rip, tgt, pcOf_next]

theorem cenv_rsp {X : Address → Prop} {j wr o : Nat} (S : Site r j) (w : Cpu) (c : AtCall r e m a X j wr o w) :
    (cenv e S.dc w).cpu.regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 112) := by
  show (X86.step (callI S.dc) w).regs.get .rsp = _
  rw [h.call_step_eq S w c]; simp

theorem cstack_iff {X : Address → Prop} {j wr o : Nat} (S : Site r j) (w : Cpu) (c : AtCall r e m a X j wr o w) (p : Address) :
    stack (cenv e S.dc w) p ↔ (e.cpu.regs.get .rsp).toNat - 1832 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 104 := by
  have rm := h.room
  have hr : ((cenv e S.dc w).cpu.regs.get .rsp).toNat = (e.cpu.regs.get .rsp).toNat - 112 := by
    rw [h.cenv_rsp S w c, toNat_ofNat_lt (by omega)]
  rw [stack_iff_gen (cenv e S.dc w) (by rw [hr]; show 1728 ≤ _; omega) (by rw [hr]; omega), hr,
    show (cenv e S.dc w).bound = 1728 from rfl]
  have e1 : (e.cpu.regs.get .rsp).toNat - 112 + 8 - 1728 = (e.cpu.regs.get .rsp).toNat - 1832 := by omega
  have e2 : (e.cpu.regs.get .rsp).toNat - 112 + 8 = (e.cpu.regs.get .rsp).toNat - 104 := by omega
  rw [e1, e2]

theorem cstack_sub {X : Address → Prop} {j wr o : Nat} (S : Site r j) (w : Cpu) (c : AtCall r e m a X j wr o w) (p : Address)
    (hp : stack (cenv e S.dc w) p) : stack e p := by
  have := h.room
  rw [h.cstack_iff S w c] at hp; exact h.stack_frame p (by omega) (by omega)

/-- The call memory off the pushed return slot. -/
theorem mc_eq {X : Address → Prop} {j wr o : Nat} (S : Site r j) (w : Cpu) (c : AtCall r e m a X j wr o w) (p : Val)
    (hp : p.toNat < (e.cpu.regs.get .rsp).toNat - 112 ∨ (e.cpu.regs.get .rsp).toNat - 104 ≤ p.toNat) :
    mcOf S.dc w p = w.mem.read p := by
  have rm := h.room
  show (X86.step (callI S.dc) w).mem.read p = _
  rw [h.call_step_eq S w c]
  exact store_nat_outside _ _ (by omega) _ _ (by omega)

theorem mc_off {X : Address → Prop} {j wr o : Nat} (S : Site r j) (w : Cpu) (c : AtCall r e m a X j wr o w) (p : Val) (ns : ¬stack e p) :
    mcOf S.dc w p = w.mem.read p := by
  have rm := h.room
  have hp := (h.stack_iff p).not.mp ns
  exact h.mc_eq S w c p (by omega)

/-- Code bytes are as loaded in the call memory. -/
theorem mc_code {X : Address → Prop} {j wr o : Nat} (S : Site r j) (w : Cpu) (c : AtCall r e m a X j wr o w) (p : Val) (hc : code e.link p) :
    mcOf S.dc w p = e.cpu.mem.read p := by
  have ns := h.code_not_stack hc
  rw [h.mc_off S w c p ns, c.keep p ns (fun x => h.adm.dataApart p (c.xw p x) hc), h.adm.memory]

/-- The zero hash table lies in the text. -/
theorem zcode : ∀ i < 65 * 32, code e.link (nv (e.link.base.toNat + zeroHashesOffset + i)) := by
  have t := h.adm.valid.text
  have ze := zero_end
  intro i hi
  left
  have eq : nv (e.link.base.toNat + zeroHashesOffset + i) = e.link.base + BitVec.ofNat 64 (zeroHashesOffset + i) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_ofNat_lt (by omega), BitVec.toNat_add, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [eq]; show ((e.link.base + _) - e.link.base).toNat < textSize
  rw [BitVec.add_comm, BitVec.add_sub_cancel, toNat_ofNat_lt (by omega)]; omega

/-- A range on the stack is apart from a range of non-stack bytes. -/
theorem stack_apart (x n y k : Nat) (n0 : 0 < n) (k0 : 0 < k) (lo : (e.cpu.regs.get .rsp).toNat - 1832 ≤ x)
    (hi : x + n ≤ (e.cpu.regs.get .rsp).toNat + 8) (hy : y + k ≤ 2 ^ 64) (Q : Val → Prop)
    (hQ : ∀ i < k, Q (nv (y + i))) (hQs : ∀ p, Q p → ¬stack e p) : Apart x n y k := by
  have rm := h.room
  exact apart_of x n y k n0 k0 (by omega) hy (stack e) Q
    (fun i hi' => h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega))
    hQ (fun p s q => hQs p q s)

theorem nodeRec_root : nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root = rootNode m a.type := by
  obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := h.desc_valid
  simp [rootNode, Descriptor.node?, hr, nodeRec]

/-- The reference `StackSetup` at the call memory. -/
theorem stack_setup {X : Address → Prop} {j wr o : Nat} (S : Site r j) (hb : Big m a) (w : Cpu) (c : AtCall r e m a X j wr o w)
    (hw : wr = 0 ∨ wr = 1) :
    CallSite.EncodeTop.StackSetup m (mcOf S.dc w) a.type a.value a.scratch a.out a.outN (slN e) (curN e) := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  have rm := h.room
  have al := h.aligned
  have t := h.adm.valid.text
  have ze := zero_end
  have dE := h.dend
  have oF := h.outFit
  have o8 := h.outN8
  have agree : ∀ p, R p → ¬W m a p → mcOf S.dc w p = m p := fun p hp nw => by
    have ns := h.readable_not_stack hp
    rw [h.mc_off S w c p ns, c.keep p ns (fun x => nw (c.xw p x))]
  have descNW : ∀ p, descriptorBytes m a.type p → ¬W m a p := by
    intro p hp hw'
    have a1 := h.apOI.1; have a2 := h.apSI.1
    unfold Apart at a1 a2; unfold descriptorBytes Within at hp
    rcases hw' with q | q <;> (try unfold scratchBytes at q) <;> (unfold Within at q; omega)
  have valNW : ∀ p, valueBytes m a.type a.value p → ¬W m a p := by
    intro p hp hw'
    rcases hw' with q | q
    · exact h.apOI.2 p hp q
    · exact h.apSI.2 p hp q
  have cw : CtxWords e m a wr (X86.step (callI S.dc) w).mem := c.ctx.transfer (by omega) (fun p cb => by
    have ns : ¬stack e p := fun s' => h.writable_not_stack (h.ctx_w hb p cb) s'
    exact h.mc_off S w c p ns)
  have dsame (k : Nat) (hk : k + 8 ≤ (descriptorAt m a.type).size) :
      u64At (mcOf S.dc w) (a.type + k) = u64At m (a.type + k) :=
    Frame.u64At_same (fun i hi => by
      have hd : descriptorBytes m a.type (nv (a.type + k + i)) := by
        unfold descriptorBytes Within; rw [toNat_ofNat_lt (by omega)]; omega
      exact agree _ (h.hR _ (Or.inl hd)) (descNW _ hd))
  have rd (x v : Nat) (hx : x + 8 ≤ 2 ^ 64) (hv : v < 2 ^ 64) (hr : (X86.step (callI S.dc) w).mem.readSize .q (nv x) = nv v) :
      u64At (mcOf S.dc w) x = v := u64_of_read _ x v hx hv hr
  have zfit : e.link.base.toNat + zeroHashesOffset + 2080 ≤ 2 ^ 64 := by omega
  have hzero : ctxZero (mcOf S.dc w) (a.scratch + scrCtx) = e.link.base.toNat + zeroHashesOffset := by
    unfold ctxZero scrCtx; exact rd _ _ (by omega) (by omega) cw.zero
  have hsha : ctxSha (mcOf S.dc w) (a.scratch + scrCtx) = a.scratch + scrSha := by
    unfold ctxSha scrCtx scrSha; exact rd _ _ (by omega) (by omega) cw.sha
  have zt : ZeroTable (mcOf S.dc w) (e.link.base.toNat + zeroHashesOffset) :=
    zero_table e.link h.adm.valid e.cpu.mem h.adm.loaded.zero _ (fun j hj => by
      have eq : nv (e.link.base.toNat + zeroHashesOffset + j) = e.link.base + BitVec.ofNat 64 (zeroHashesOffset + j) := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_ofNat_lt (by omega), BitVec.toNat_add, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      rw [h.mc_code S w c _ (h.zcode j hj), eq])
  have sN : slN e = (e.cpu.regs.get .rsp).toNat - 104 := rfl
  have cN : curN e = (e.cpu.regs.get .rsp).toNat - 72 := rfl
  have stR : ∀ p, R p → ¬stack e p := fun p q => h.readable_not_stack q
  have stW : ∀ p, W m a p → ¬stack e p := fun p q => h.writable_not_stack q
  have scrW : ∀ i < scratchSize m a.scratch, W m a (nv (a.scratch + i)) := fun i hi => h.scr_w _ (by omega) (by omega)
  have outW : ∀ i < a.outN, W m a (nv (a.out + i)) := fun i hi => Or.inl (within_nv oF hi)
  have descR : ∀ i < (descriptorAt m a.type).size, R (nv (a.type + i)) := fun i hi => h.desc_r _ (by omega) (by omega)
  refine ⟨fun p hp => agree p (h.hR _ (Or.inl hp)) (descNW p hp), fun p hp => agree p (h.hR _ (Or.inr (Or.inl hp))) (valNW p hp),
    ?_, hsha, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- CtxFor
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold scrCtx; omega
    · unfold Fits scrCtx; omega
    · unfold ctxNodes scrCtx
      show _ = a.type + u64At (mcOf S.dc w) (a.type + 8)
      rw [dsame 8 (by omega), rd _ _ (by omega) (by simp only [descriptorAt] at *; omega) cw.nodes]; rfl
    · unfold ctxFields scrCtx
      show _ = a.type + u64At (mcOf S.dc w) (a.type + 24)
      rw [dsame 24 (by simp only [descriptorAt] at *; omega),
        rd _ _ (by omega) (by simp only [descriptorAt] at *; omega) cw.fields]; rfl
    · rw [hsha]; unfold scrSha
      refine ⟨by omega, by unfold Fits; omega, rd _ _ (by omega) (by decide) cw.s0,
        rd _ _ (by omega) (by decide) cw.s8, rd _ _ (by omega) (by decide) cw.s16⟩
    · rw [hzero]; exact zt
    · unfold ctxWrite scrCtx
      rw [rd _ _ (by omega) (by rcases hw with rfl | rfl <;> decide) cw.write]; exact hw
  · -- the slot
    have vf : a.value < 2 ^ 64 := h.adm.argFit _ (by simp [args])
    have tf : topForm m a < 2 ^ 64 := by unfold topForm formPlace formTop; split <;> omega
    have rdm : ∀ k, k ≤ 16 → (X86.step (callI S.dc) w).mem.readSize .q (nv (slN e + k)) = w.mem.readSize .q (nv (slN e + k)) := by
      intro k hk
      rw [h.call_step_eq S w c]
      exact rd_over _ (slN e + k) ((e.cpu.regs.get .rsp).toNat - 112) _ (by omega) (by omega) (by omega)
    have e0 := rdm 0 (by omega)
    have e8 := rdm 8 (by omega)
    have e16 := rdm 16 (by omega)
    rw [Nat.add_zero, show nv (slN e) = SP e from rfl] at e0
    have q8 : nv (slN e + 8) = SP e + 8 := (ofNat_add_lit _ _).symm
    have q16 : nv (slN e + 16) = SP e + 0x10 := (ofNat_add_lit _ _).symm
    unfold slotAt slotP Layout.slotB slotForm Ssz.Reference.topSlot
    rw [u64_of_read _ (slN e) _ (by omega) vf (e0.trans c.slot.p),
      u64_of_read _ _ _ (by omega) vf (e8.trans (by rw [q8]; exact c.slot.b)),
      u64_of_read _ _ _ (by omega) tf (e16.trans (by rw [q16]; exact c.slot.form)), h.nodeRec_root]
    unfold topForm
    by_cases hz : (rootNode m a.type).sszSize = 0
    · rw [if_neg (by simp [hz]), if_pos hz]
    · rw [if_pos hz, if_neg hz]
  · show ((e.cpu.regs.get .rsp).toNat - 104) % 8 = 0; omega
  · show (e.cpu.regs.get .rsp).toNat - 104 + 32 ≤ 2 ^ 64; omega
  · show ((e.cpu.regs.get .rsp).toNat - 72) % 8 = 0; omega
  · show (e.cpu.regs.get .rsp).toNat - 72 + 16 ≤ 2 ^ 64; omega
  · show (e.cpu.regs.get .rsp).toNat - 72 + 16 ≤ (e.cpu.regs.get .rsp).toNat - 104 ∨
      (e.cpu.regs.get .rsp).toNat - 104 + 32 ≤ (e.cpu.regs.get .rsp).toNat - 72
    omega
  · exact h.stack_apart _ 16 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) R descR stR
  · exact h.stack_apart _ 16 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (W m a) scrW stW
  · rw [hzero]
    exact h.stack_apart _ 16 _ _ (by omega) (by decide) (by omega) (by omega) (by omega) (code e.link) h.zcode
      (fun p q => h.code_not_stack q)
  · intro p hp q
    apply h.readable_not_stack (h.hR _ (Or.inr (Or.inl hp)))
    unfold Within at q; exact h.stack_frame p (by omega) (by omega)
  · exact h.stack_apart _ 32 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (W m a) outW stW
  · exact h.stack_apart _ 16 _ _ (by omega) (by omega) (by omega) (by omega) (by omega) (W m a) outW stW
  · rw [hzero]
    exact apart_of _ (65 * 32) a.out a.outN (by decide) (by omega) (by omega) (by omega) (code e.link) (W m a)
      h.zcode outW (fun p cd wr => h.adm.dataApart p wr cd)

end Setup

end Ssz.X86_64.SerTop
