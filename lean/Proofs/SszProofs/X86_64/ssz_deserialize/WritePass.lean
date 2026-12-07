import SszProofs.X86_64.ssz_deserialize.Measure
import SszProofs.X86_64.ssz_deserialize.WriteTail
import SszProofs.X86_64.ssz_deserialize.WriteResult
import SszProofs.X86_64.ssz_deserialize.WriteHead

namespace Ssz.X86_64.ssz_deserialize

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.Deserialize Ssz.Reference MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.DeSer (dsr mcD varM topM fixM fixM1)
open Ssz.Proofs.Reference.CallSite.DecodeTop (deSlot deSlot_fixed deSlot_var)
open Ssz.Proofs.Reference.Frame (sameBytes_of_agree u64At_same)

set_option maxRecDepth 100000
set_option maxHeartbeats 2500000

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

private theorem topNoData {u : Cpu} {v : Nat} {X : Address → Prop}
    (hu : TIn dsr e m a 0x147 1 X v u) (hb : Big m a) (p : Val)
    (ns : ¬stack e p) (nc : ¬CtxBytes a p) : (topM u).read p = u.mem.read p := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  have room := h.room
  have not := (h.stack_iff p).not.mp ns
  unfold CtxBytes Within at nc
  rw [h.topM_eq hu]
  simp (disch := omega) only [store_nat_outside]

private theorem varNoData {u : Cpu} {v : Nat} {X : Address → Prop}
    (hu : TOut dsr e m a 1 X v (0x123 + 0x147) u) (p : Val)
    (ns : ¬stack e p) : (varM u).read p = u.mem.read p := by
  have room := h.room
  have not := (h.stack_iff p).not.mp ns
  unfold varM
  simp only [hu.rsp, SP, ofNat_add_lit]
  exact store_nat_outside _ _ (by omega) _ _ (by omega)

private theorem fixNoData {u : Cpu} {v : Nat} {X : Address → Prop}
    (hu : TOut dsr e m a 1 X v (0xe9 + 0x147) u) (p : Val)
    (ns : ¬stack e p) : (fixM u).read p = u.mem.read p := by
  have room := h.room
  have not := (h.stack_iff p).not.mp ns
  unfold fixM fixM1
  simp only [hu.rsp, SP, ofNat_add_lit]
  simp (disch := omega) only [store_nat_outside]

theorem outputNotCtx {p : Val} {size : Nat} (hb : Big m a) (extent : writtenExtent m a = size)
    (hp : Within a.value size p) : ¬CtxBytes a p := by
  have disj := h.entry.2.2.2.2.2.2.1
  have ext := writtenExtent_le m a
  rw [extent] at ext
  unfold Apart at disj
  unfold Within at hp
  intro hc
  obtain ⟨s256, _, _⟩ := h.scr_big hb
  rcases hc with hc | hc <;> unfold Within at hc <;> omega

theorem rootPass {st : DState} {size : Nat} (hm : measureWalk m a = .ok (st, size))
    (hz : (rootNode m a.type).sszSize ≠ 0) : FixPass m a := by
  by_contra bad
  rw [h.measure_badLength hz bad] at hm
  cases hm

private theorem writeResultOf {size : Nat} {X : Address → Prop} {j : Nat} {dc : Val} {f g w : Cpu}
    (extent : writtenExtent m a = size) (fit : a.value + size < 2 ^ 64) (hb : Big m a)
    {st' st : DState} (ok : measureWalk m a = .ok (st, size))
    (hw : deTopWalk (descriptorAt m a.type) m a.value (startOf m a) (countOf m a) = .ok (st', size))
    (room : (root m a).sszSize = 0 → size ≤ u64At m a.value)
    (R : WriteReturned dsr e m a X j size dc w f st') (ax : g.regs.get .rax = 0)
    (returnMem : ∀ p : Val, ¬stack e p → g.mem.read p = f.mem.read p)
    (zero : ∀ k, (if (root m a).sszSize = 0 then a.value + 8 else a.value) ≤ k →
      k < a.value + size → byteAt (mcD dc w) k = 0)
    (cap : (root m a).sszSize = 0 → u64At (mcD dc w) a.value = u64At m a.value) :
    result m a (g.regs.get .rax).toNat g.mem.read := by
  have keep := R.result
  rw [R.status] at keep
  have scr : ¬scratchSize m a.scratch < (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).scratch := by
    rw [h.nodeRec_root]; exact hb
  have min : (root m a).sszSize = 0 → 8 ≤ size := fun z => h.measuredSize_min h z ok
  have agree : ∀ p, Within a.value size p → g.mem.read p = f.mem.read p :=
    fun p hv => returnMem p (h.writable_not_stack (Or.inl (extent.symm ▸ hv)))
  rw [ax, show (0 : Val).toNat = 0 from rfl]
  exact writeResult h.entry scr min R.top fit room ok hw R.entry R.mode keep zero cap agree

/-- Run the native zero fill and the writing decoder on an accepted measured extent. -/
theorem writePass {u : Cpu} {st : DState} {size : Nat} (hb : Big m a)
    (ok : measureWalk m a = .ok (st, size))
    (room : (root m a).sszSize = 0 → size ≤ u64At m a.value)
    (hu : ZE e m a (CtxBytes a)
      (if (root m a).sszSize = 0 then a.value + 8 else a.value) size u) :
    ∃ tr g n, n ≤ 7 * valueExtent m a + 60 + 2 ^ (72 * 23) ∧
      SPiece e m a u g tr n ∧ Exit e 0x2c1 g ∧
      result m a (g.regs.get .rax).toNat g.mem.read ∧
      (∀ p, ¬stack e p → ¬writable m a p → g.mem.read p = m p) := by
  obtain ⟨extent, leSize⟩ := measuredSize_fits h.entry ok room
  obtain ⟨_, st', _, hw⟩ := measureToWrite h.entry ok
  have fit : a.value + size < 2 ^ 64 := by
    have := h.entry.2.2.2.2.2.1
    omega
  let s0 := if (root m a).sszSize = 0 then a.value + 8 else a.value
  let X := fun p => CtxBytes a p ∨ Within a.value size p
  have hs0lo : a.value ≤ s0 := by dsimp [s0]; split <;> omega
  have hs0hi : s0 ≤ a.value + size := by
    dsimp [s0]
    split
    next hz => have := h.measuredSize_min h hz ok; omega
    next => omega
  have wX : ∀ p, X p → writable m a p := by
    intro p hp
    rcases hp with cb | vw
    · exact hu.mm.xw p cb
    · exact Or.inl (extent.symm ▸ vw)
  have output : ∀ p : Val, s0 ≤ p.toNat → p.toNat < a.value + size → Within a.value size p :=
    fun p lo hi => ⟨Nat.le_trans hs0lo lo, hi⟩
  have noCtx : ∀ p : Val, s0 ≤ p.toNat → p.toNat < a.value + size → ¬CtxBytes a p :=
    fun p lo hi => h.outputNotCtx hb extent (output p lo hi)
  obtain ⟨_, z, nZ, zrun, nZb, hz⟩ :=
    h.zfill hb hu fit hs0hi (X' := X) (fun _ cb => Or.inl cb) wX
      (fun p lo hi => Or.inr (output p lo hi)) noCtx
  obtain ⟨_, t, trun, ht, zero, tmem⟩ := h.writeHead hb hz noCtx
  obtain ⟨_, w, wrun, fixed, varRoot, wmem⟩ := h.top_pieceMem topSite2 ht hb
  have old : ∀ p : Val, ¬stack e p → ¬CtxBytes a p → w.mem.read p = z.mem.read p := by
    intro p ns nc
    rw [wmem, h.topNoData ht hb p ns nc, tmem p nc]
  have keep {g f : Cpu} {j : Nat} {dc : Val} {c : Cpu}
      (R : WriteReturned dsr e m a X j size dc c f st')
      (fm : ∀ p : Val, ¬stack e p → g.mem.read p = f.mem.read p) :
      ∀ p, ¬stack e p → ¬writable m a p → g.mem.read p = m p := by
    intro p ns nw
    exact (fm p ns).trans (R.mm.keep p ns (fun hp => nw (wX p hp)))
  have minBound : nZ ≤ 7 * valueExtent m a + 8 := by
    have cut : a.value + size - s0 ≤ valueExtent m a := by omega
    omega
  have hmem : (rootNode m a.type).sszSize ≠ 0 → size = (rootNode m a.type).memSize := by
    intro hf
    rw [← extent]
    unfold writtenExtent root
    rw [if_neg hf]
  by_cases hv : (rootNode m a.type).sszSize = 0
  · obtain ⟨_, c, crun, hc, cmem⟩ := h.var_preMem preSite2 (varRoot hv) hb hv
    have form := (deSlot_var (descriptorAt m a.type) a.value (startOf m a) (by rw [h.nodeRec_root]; exact hv)).1
    have siteForm : 2 = (deSlot (descriptorAt m a.type) a.value).form := by rw [form]; rfl
    obtain ⟨_, f, k, kb, frun, hf⟩ := h.write_call writeVariableSite hb c hc siteForm extent
      (fun _ hp => Or.inr hp) fit hmem hw
    have ends (std : (rootNode m a.type).kind ≠ kindByteList ∧ (rootNode m a.type).kind ≠ kindBitList) :
        st'.pos = startOf m a + countOf m a := by
      apply topPosition hw
      right
      rwa [h.nodeRec_root]
    obtain ⟨_, g, n, nb, grun, out, ax, gm⟩ := h.write_variable_tail hb hv hc hf ends
    have same (p : Val) (ns : ¬stack e p) (nc : ¬CtxBytes a p) :
        mcD writeVariableSite.dc c p = z.mem.read p := by
      rw [h.mc_off writeVariableSite c hc p ns, cmem, h.varNoData (varRoot hv) p ns, old p ns nc]
    have zIn (j : Nat) (lo : s0 ≤ j) (hi : j < a.value + size) :
        byteAt (mcD writeVariableSite.dc c) j = 0 := by
      have jn := Ssz.Proofs.Reference.DecodePadding.toNat_addr_lt (show j < 2 ^ 64 by omega)
      have inFill : s0 ≤ (addr j).toNat ∧ (addr j).toNat < a.value + size := jn.symm ▸ ⟨lo, hi⟩
      have I : Within a.value size (addr j) := output (addr j) inFill.1 inFill.2
      have ns : ¬stack e (addr j) := h.writable_not_stack (Or.inl (extent.symm ▸ I))
      unfold byteAt
      rw [same _ ns (h.outputNotCtx hb extent I)]
      rw [(hz.zf (addr j)).1 inFill]
      rfl
    have cap (_ : (root m a).sszSize = 0) : u64At (mcD writeVariableSite.dc c) a.value = u64At m a.value := by
      have v8 := (h.val8 hv).1
      refine u64At_same (sameBytes_of_agree ?_ v8)
      intro p hp
      symm
      have min := h.measuredSize_min h hv ok
      have I : Within a.value size p := ⟨hp.1, by have := hp.2; omega⟩
      have nc := h.outputNotCtx hb extent I
      have ns : ¬stack e p := h.writable_not_stack (Or.inl (extent.symm ▸ I))
      rw [same _ ns nc, (hz.zf p).2 ?_, hu.mm.keep p ns nc]
      have high := hp.2
      change ¬(s0 ≤ p.toNat ∧ p.toNat < a.value + size)
      have startEq : s0 = a.value + 8 := if_pos hv
      rw [startEq]
      omega
    refine ⟨_, g, _, ?_, ((((zrun.append trun).append wrun).append crun).append frun).append grun,
      out, h.writeResultOf extent fit hb ok hw room hf ax gm zIn cap, keep hf gm⟩
    omega
  · have pass := h.rootPass ok hv
    obtain ⟨_, b, nb, nbb, brun, checked, _, _, bm⟩ := h.chk_pieceMem checkSite2 (fixed hv)
    obtain ⟨_, c, crun, hc, cmem⟩ := h.fix_preMem preSite2 (checked pass) hb hv
    have form := (deSlot_fixed (descriptorAt m a.type) a.value (startOf m a) (by rw [h.nodeRec_root]; exact hv)).1
    have siteForm : 0 = (deSlot (descriptorAt m a.type) a.value).form := by rw [form]; rfl
    obtain ⟨_, f, k, kb, frun, hf⟩ := h.write_call writeFixedSite hb c hc siteForm extent
      (fun _ hp => Or.inr hp) fit hmem hw
    have ends : st'.pos = startOf m a + countOf m a :=
      topPosition hw (Or.inl (by rw [h.nodeRec_root]; exact hv))
    obtain ⟨_, g, grun, out, ax, gm⟩ := h.write_fixed_tail hb hv hc hf ends
    have zIn (j : Nat) (lo : s0 ≤ j) (hi : j < a.value + size) :
        byteAt (mcD writeFixedSite.dc c) j = 0 := by
      have jn := Ssz.Proofs.Reference.DecodePadding.toNat_addr_lt (show j < 2 ^ 64 by omega)
      have inFill : s0 ≤ (addr j).toNat ∧ (addr j).toNat < a.value + size := jn.symm ▸ ⟨lo, hi⟩
      have I : Within a.value size (addr j) := output (addr j) inFill.1 inFill.2
      have ns : ¬stack e (addr j) := h.writable_not_stack (Or.inl (extent.symm ▸ I))
      unfold byteAt
      rw [h.mc_off writeFixedSite c hc _ ns, cmem, h.fixNoData (checked pass) _ ns, bm pass,
        old _ ns (h.outputNotCtx hb extent I)]
      rw [(hz.zf (addr j)).1 inFill]
      rfl
    refine ⟨_, g, _, ?_, (((((zrun.append trun).append wrun).append brun).append crun).append frun).append grun,
      out, h.writeResultOf extent fit hb ok hw room hf ax gm zIn (fun z => (hv z).elim), keep hf gm⟩
    omega

end Setup
end Ssz.X86_64.ssz_deserialize
