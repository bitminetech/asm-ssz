import SszProofs.X86_64.ssz_deserialize.CallDSetup
import SszProofs.X86_64.ssz_deserialize_size.CallD
import SszProofs.Reference.CallSiteDecodeTop2

namespace Ssz.X86_64.ssz_deserialize

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 Ssz.Contract.Deserialize MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_hash_tree_root (u64_of_read zero_end)
open Ssz.Proofs.Reference.CallSite.DecodeTop
open Ssz.X86_64.DeSer (DecSite cenvD mcD slN curN callI bmachine decode_frame_admissible)

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

abbrev writeArgs (m : Bytes) (a : Args) (e : Env) (size : Nat) :=
  topArgs m a.type (a.scratch + 96) (slN e) (curN e) (topRoom (descriptorAt m a.type) size)

private theorem topGrant {m mc : Bytes} {d ctx sl c start count v nx room : Nat}
    (S : TopSetup m mc d ctx sl c start count v nx)
    (he : Ssz.Contract.DecodeValue.entry mc (topArgs m d ctx sl c room)) :
    ssz_decode_value.boundW mc (topArgs m d ctx sl c room) ≤ 3872 := by
  obtain ⟨hS, hi, hsl, -⟩ := Ssz.Proofs.Reference.CallSite.DecodeTop.top_nums (room := room) S
  have hl : Ssz.Proofs.Reference.CallSite.Measure.levelsOf (Ssz.Contract.DecodeValue.D mc (topArgs m d ctx sl c room))
      (Ssz.Contract.DecodeValue.nodeIndex mc (topArgs m d ctx sl c room)) ≤ Builder.maxLevels :=
    (Ssz.Proofs.Reference.CallSite.EncodeLevels.dec_levels he).2
  have hj : (descriptorAt m d).root < (descriptorAt m d).nodesCount := S.valid.2.2.2.2.2.2.2.1
  have hnr : Ssz.Reference.nodeRec (Ssz.Contract.DecodeValue.D mc (topArgs m d ctx sl c room))
      (Ssz.Contract.DecodeValue.nodeIndex mc (topArgs m d ctx sl c room)) =
      Ssz.Reference.nodeRec (descriptorAt m d) (descriptorAt m d).root := by
    have h1 : (Ssz.Contract.DecodeValue.D mc (topArgs m d ctx sl c room)).node?
        (Ssz.Contract.DecodeValue.nodeIndex mc (topArgs m d ctx sl c room)) =
        some (Ssz.Reference.nodeRec (descriptorAt m d) (descriptorAt m d).root) := by
      rw [hi]
      show (descriptorAt mc d).node? _ = _
      rw [hS.node, Ssz.Proofs.Reference.DecodeEntry2.node_of_lt hj]
    have h2 := Ssz.Proofs.Reference.DecodeEntry2.node_of_lt
      (D := Ssz.Contract.DecodeValue.D mc (topArgs m d ctx sl c room))
      (i := Ssz.Contract.DecodeValue.nodeIndex mc (topArgs m d ctx sl c room)) (by
        rw [hi]
        show (descriptorAt m d).root < (descriptorAt mc d).nodesCount
        rw [hS.nodesCount]; exact hj)
    rw [h1] at h2
    exact (Option.some.inj h2).symm
  have hx : Ssz.Proofs.Reference.CallSite.DecodeBounds.extra (Ssz.Contract.DecodeValue.D mc (topArgs m d ctx sl c room))
      (Ssz.Contract.DecodeValue.nodeIndex mc (topArgs m d ctx sl c room))
      (Ssz.Contract.DecodeValue.slotRef mc (topArgs m d ctx sl c room)) = 0 := by
    unfold Ssz.Proofs.Reference.CallSite.DecodeBounds.extra
    rw [if_neg]
    intro ⟨h1, h2, _⟩
    rw [hnr] at h2
    rw [hsl] at h1
    unfold deSlot at h1
    rw [if_neg (by intro h; exact h h2)] at h1
    exact absurd h1 (show formTop ≠ formPlace by decide)
  have ts := Ssz.Proofs.Reference.CallSite.DecodeBounds.top_stack .x86_64 hl
  have f1 : Ssz.Proofs.Reference.CallSite.DecodeBounds.l2Frame .x86_64 = 128 := rfl
  have f2 : Ssz.Contract.L2.deserializeStack .x86_64 = 4000 := rfl
  unfold Ssz.X86_64.ssz_decode_value.boundW
  rw [hx]
  omega

namespace Setup
variable {r : Routine} {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem write_entry {X : Address → Prop} {j form size : Nat}
    (S : DecSite r j) (hb : Big m a) (w : Cpu) (c : AtCall r e m a 1 X a.value j form w)
    (hform : form = (deSlot (descriptorAt m a.type) a.value).form)
    (extent : writtenExtent m a = size)
    (hfit : a.value + size < 2 ^ 64)
    (hmem : (rootNode m a.type).sszSize ≠ 0 → size = (rootNode m a.type).memSize)
    {st' : DState} (hwalk : deTopWalk (descriptorAt m a.type) m a.value (startOf m a) (countOf m a) = .ok (st', size)) :
    ∃ B, B = ssz_decode_value.boundW (mcD S.dc w) (writeArgs m a e size) ∧ B ≤ 3872 ∧
      Ssz.Contract.DecodeValue.entry (mcD S.dc w) (writeArgs m a e size) ∧
      bmachine.admissible (cenvD e S.dc w B) (mcD S.dc w) (writeArgs m a e size) ∧
      (∀ status m'', Ssz.Contract.DecodeValue.result (mcD S.dc w) (writeArgs m a e size) status m'' →
        Verdict (decWalk (descriptorAt m a.type) m (startOf m a + countOf m a)
          (valueFuel (descriptorAt m a.type)) (descriptorAt m a.type).root (deSlot (descriptorAt m a.type) a.value)
          (countOf m a) (deState (descriptorAt m a.type) a.value (startOf m a))) status m'' (curN e)
          (Ssz.Contract.DecodeValue.writes (mcD S.dc w) (writeArgs m a e size) = true)
          (decodeValue (descriptorAt m a.type) m (descriptorAt m a.type).root
            (deSlot (descriptorAt m a.type) a.value) (countOf m a) (startOf m a)
            (u64At (mcD S.dc w) (curN e + 8)) (startOf m a + countOf m a))) ∧
      (∀ p, Ssz.Contract.DecodeValue.readable (mcD S.dc w) (writeArgs m a e size) p →
        readable m a p ∨ writable m a p ∨ Within (slN e) 32 p ∨ Within (curN e) 16 p ∨ code e.link p) ∧
      (∀ p, Ssz.Contract.DecodeValue.writable (mcD S.dc w) (writeArgs m a e size) p →
        Within (curN e) 16 p ∨ Within a.value size p) ∧
      TopSetup m (mcD S.dc w) a.type (a.scratch + 96) (slN e) (curN e) (startOf m a) (countOf m a) a.value
        (u64At (mcD S.dc w) (curN e + 8)) := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  have rm := h.room
  have al := h.aligned
  have t := h.adm.valid.text
  have ze := zero_end
  have st := h.call_step_eq S w c
  have cN : curN e = (e.cpu.regs.get .rsp).toNat - 88 := rfl
  have sN : slN e = (e.cpu.regs.get .rsp).toNat - 120 := rfl
  have hs := h.topSetup S hb w c (Or.inr rfl) (by omega) hform (fun hz => by rw [← hmem hz]; exact hfit)
  have cw := h.mc_ctx S hb w c
  have hwc : ctxWrite (mcD S.dc w) (a.scratch + 96) = 1 := by
    unfold ctxWrite
    exact u64_of_read _ _ _ (by omega) (by decide) (by
      rw [show a.scratch + 96 + 16 = a.scratch + 112 by omega]; exact cw.write)
  have hS := Ssz.Proofs.Reference.Frame.descSame_of_agree h.desc_valid hs.desc
  have hzero : ctxZero (mcD S.dc w) (a.scratch + 96) = e.link.base.toNat + zeroHashesOffset := by
    unfold ctxZero
    exact u64_of_read _ _ _ (by omega) (by omega) (by
      rw [show a.scratch + 96 + 40 = a.scratch + 136 by omega]; exact cw.zero)
  have hsha : ctxSha (mcD S.dc w) (a.scratch + 96) = a.scratch + 8 := by
    unfold ctxSha
    exact u64_of_read _ _ _ (by omega) (by omega) (by
      rw [show a.scratch + 96 + 32 = a.scratch + 128 by omega]; exact cw.sha)
  -- the callee's readable and writable bytes, from the caller's
  have zc : ∀ p, Within (ctxZero (mcD S.dc w) (a.scratch + 96)) (65 * 32) p → code e.link p := by
    intro p hp
    rw [hzero] at hp
    unfold Within at hp
    left
    rw [BitVec.toNat_sub]
    have bl := e.link.base.isLt
    rw [show 2 ^ 64 - e.link.base.toNat + p.toNat = (p.toNat - e.link.base.toNat) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  have slotStack : ∀ p, Within (slN e) 32 p → stack e p := fun p q => by
    unfold Within at q; exact h.stack_frame p (by omega) (by omega)
  have curStack : ∀ p, Within (curN e) 16 p → stack e p := fun p q => by
    unfold Within at q; exact h.stack_frame p (by omega) (by omega)
  have apart : ∀ p, a.value ≤ p.toNat → p.toNat < a.value + size →
      ¬Within (curN e) 16 p ∧ ¬Within (slN e) 32 p ∧ ¬Within (startOf m a) (countOf m a) p ∧
        ¬Ssz.Contract.L0.sharedReads (mcD S.dc w) (a.scratch + 96) a.type p := by
    intro p lo hi
    have wp : writable m a p := Or.inl (by unfold Within; rw [extent]; exact ⟨lo, hi⟩)
    have ns := h.writable_not_stack wp
    have nw_scratch : ¬Within a.scratch (scratchSize m a.scratch) p := by
      have disj := h.entry.2.2.2.2.2.2.1
      have ext := writtenExtent_le m a
      rw [extent] at ext
      unfold Apart at disj
      intro x
      unfold Within at x
      omega
    refine ⟨fun hp => ns (curStack p hp), fun hp => ns (slotStack p hp), ?_, ?_⟩
    · intro hp
      have hd := h.hdrOk.1
      unfold Within startOf countOf at hp
      exact h.ser_nw (p := p) (by omega) wp
    · rintro (hp | hp | hp | hp)
      · unfold descriptorBytes at hp
        rw [hS.size] at hp
        exact h.desc_nw (p := p) hp wp
      · apply nw_scratch
        unfold Within at hp ⊢
        omega
      · apply nw_scratch
        rw [hsha] at hp
        unfold Within at hp ⊢
        omega
      · exact h.adm.dataApart p wp (zc p hp)
  obtain ⟨ent, res, rdb, wrb⟩ := top_write hs hwc st' size hwalk hfit h.entry.2.2.2.1 apart
  obtain ⟨B, hBd⟩ : ∃ B, B = Ssz.X86_64.ssz_decode_value.boundW (mcD S.dc w) (writeArgs m a e size) := ⟨_, rfl⟩
  have bnd' := topGrant hs ent
  have rdOk : ∀ p, Ssz.Contract.DecodeValue.readable (mcD S.dc w) (writeArgs m a e size) p →
      readable m a p ∨ writable m a p ∨ Within (slN e) 32 p ∨ Within (curN e) 16 p ∨ code e.link p := by
    intro p hp
    rcases rdb p hp with ⟨q | q | q | q⟩ | q | q | q
    · left; left; unfold descriptorBytes at q ⊢; rw [hS.size] at q; exact q
    · right; left; right; show Within a.scratch (scratchSize m a.scratch) p
      unfold Within at q ⊢; omega
    · right; left; right; show Within a.scratch (scratchSize m a.scratch) p
      rw [hsha] at q; unfold Within at q ⊢; omega
    · exact Or.inr (Or.inr (Or.inr (Or.inr (zc p q))))
    · exact Or.inr (Or.inr (Or.inl q))
    · exact Or.inr (Or.inr (Or.inr (Or.inl q)))
    · exact Or.inl (Or.inr (Or.inr (Or.inl q)))
  have wrMap : ∀ p, Ssz.Contract.DecodeValue.writable (mcD S.dc w) (writeArgs m a e size) p →
      Within (curN e) 16 p ∨ Within a.value size p := by
    intro p hp
    rcases wrb p hp with hp | hp
    · exact Or.inl hp
    · exact Or.inr hp
  have g (q : GPR) (hq : q ≠ .rsp) : (cenvD e S.dc w B).cpu.regs.get q = w.regs.get q := by
    show (X86.step (callI S.dc) w).regs.get q = _; rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hq)]
  have code_same : ∀ p, code e.link p → (X86.step (callI S.dc) w).mem.read p = e.cpu.mem.read p :=
    fun p hc => h.mc_code S w c p hc
  have B3872 : B ≤ 3872 := by rw [hBd]; exact bnd'
  have rspc := h.cenv_rsp S w c B
  have cs := h.cstack_sub S w c B3872
  have adm : Admissible Ssz.X86_64.ssz_decode_value.dv (Ssz.X86_64.ssz_decode_value.args (writeArgs m a e size))
      (Ssz.Contract.DecodeValue.readable (mcD S.dc w) (writeArgs m a e size))
      (Ssz.Contract.DecodeValue.writable (mcD S.dc w) (writeArgs m a e size)) (cenvD e S.dc w B) (mcD S.dc w) := {
      valid := h.adm.valid
      loaded := ssz_child_level.loaded_frame h.adm.loaded code_same
      live := by show (X86.step (callI S.dc) w).ms = none; rw [st]; exact c.live
      pc := by
        show (X86.step (callI S.dc) w).rip = _
        rw [st]; show pcOf Ssz.X86_64.ssz_decode_value.dv e.link 0 = _; unfold pcOf; rw [Nat.add_zero]; rfl
      memory := fun _ => rfl
      argCount := by simp [Ssz.X86_64.ssz_decode_value.args]
      argFit := by
        have rl : rootAddr m a < 2 ^ 64 := by omega
        intro x hx
        simp only [Ssz.X86_64.ssz_decode_value.args, writeArgs, topArgs, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        rcases hx with e1 | e1 | e1 | e1 <;> rw [e1] <;> omega
      argValues := by
        intro i hi
        match i, hi with
        | 0, _ => show (cenvD e S.dc w B).cpu.regs.get .rdi = nv (a.scratch + 96); rw [g _ (by decide), c.rdi]
        | 1, _ => show (cenvD e S.dc w B).cpu.regs.get .rsi = nv (rootAddr m a); rw [g _ (by decide), c.rsi]
        | 2, _ => show (cenvD e S.dc w B).cpu.regs.get .rdx = nv (slN e); rw [g _ (by decide), c.rdx]; rfl
        | 3, _ => show (cenvD e S.dc w B).cpu.regs.get .rcx = nv (curN e); rw [g _ (by decide), c.rcx]; rfl
      direction := by show (X86.step (callI S.dc) w).flags.df = false; rw [st]; exact c.df
      aligned := by rw [rspc, toNat_ofNat_lt (by omega)]; omega
      stackFits := by
        rw [rspc, toNat_ofNat_lt (by omega)]; show B ≤ _ ∧ _; omega
      returnCanonical := by
        show canonical ((X86.step (callI S.dc) w).mem.readSize .q ((X86.step (callI S.dc) w).regs.get .rsp)) = true
        rw [st]; simp only [Regs.get_set_same]; rw [load_store]
        exact pcOf_canonical r S.member e.link h.adm.valid _ S.lt
      stackApart := by
        intro p hp
        have cs' := cs p hp
        have pr := (h.cstack_iff S w c B3872 p).mp hp
        refine ⟨(h.adm.stackApart p cs').1, fun rd => ?_, fun wr => ?_⟩
        · rcases rdOk p rd with q | q | q | q | q
          · exact h.readable_not_stack q cs'
          · exact h.writable_not_stack q cs'
          · unfold Within at q; omega
          · unfold Within at q; omega
          · exact h.code_not_stack q cs'
        · rcases wrMap p wr with hc | hv
          · unfold Within at hc; omega
          · exact h.writable_not_stack (Or.inl (extent.symm ▸ hv)) cs'
      dataApart := fun p wr hc => by
        rcases wrMap p wr with hc' | hv
        · exact h.code_not_stack hc (curStack p hc')
        · exact h.adm.dataApart p (Or.inl (extent.symm ▸ hv)) hc
      codePerm := h.adm.codePerm
      stackPerm := fun p hp => h.adm.stackPerm p (cs p hp)
      readPerm := fun p rd => by
        rcases rdOk p rd with q | q | q | q | q
        · exact h.adm.readPerm p q
        · exact (h.adm.writePerm p q).1
        · exact (h.adm.stackPerm p (slotStack p q)).1
        · exact (h.adm.stackPerm p (curStack p q)).1
        · exact (h.adm.codePerm p q).1
      writePerm := fun p wp => by
        rcases wrMap p wp with hc | hv
        · exact h.adm.stackPerm p (curStack p hc)
        · exact h.adm.writePerm p (Or.inl (extent.symm ▸ hv)) }
  exact ⟨B, hBd, B3872, ent, decode_frame_admissible adm hBd, res, rdOk, wrMap, hs⟩

end Setup
end Ssz.X86_64.ssz_deserialize
