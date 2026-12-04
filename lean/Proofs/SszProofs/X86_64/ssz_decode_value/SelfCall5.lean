import SszProofs.X86_64.ssz_decode_value.SelfCall4

/-! The self call of `ssz_decode_value` on x86-64, part 5: the call as a piece through
`MerkleRec.call_piece` with the induction hypothesis (`Setup.self_call`), and
**`selfCallOK : SelfCallOK SB`** for every step bound `SB`. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall ChildSetup childArgs childFuel)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 8000000 in
/-- **One self call**: from the `call` at a call site to the state after it. -/
theorem self_call {SB : Bytes → Args → Nat} (rs : RegionOffStack e m a) (ih : IH SB m a) {K : Nat}
    (hK : ∀ m' a', rank m' a' < rank m a → SB m' a' ≤ K) {J : Nat} (hJ : CallSite J)
    {u : Cpu} {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState} (c : CallAt e m a u J j t sc st')
    (ci : ChildIn m a j t sc st') :
    ∃ tr v k, DPiece e m a u v tr k ∧ k ≤ K + 1 ∧ AfterCall e m a u v J j t sc st' := by
  have he := h.entry
  have fr := c.core.fr
  obtain ⟨r1, r2, r3, al⟩ := h.rE_facts
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  have b2 : 184 ≤ e.bound := by
    have := rank_two he c.top; rw [h.bound, boundW_eq]; omega
  have hs := h.child_setup b2 c rs
  obtain ⟨room, ent⟩ := child_entry' he hs c.top
  have hlt := child_rank (room := room) he hs c.top
  have hBc := child_bound (room := room) he hs c.top
  rw [← h.bound] at hBc
  have crd := fun p hp => child_rd (room := room) he hs c.top p hp
  have cwr := fun p hp => child_wr (room := room) he hs c.top ci p hp
  have hj : (D m a).nodeAddr j < 2 ^ 64 := by
    have hjl := (Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk he c.top).1.1.1.1
    obtain ⟨_, h2, h3⟩ := node_fit he.1.1 j hjl
    have h2' : (D m a).nodeAddr j + 72 ≤ a.desc + (D m a).size := h2
    have h3' : a.desc + (D m a).size ≤ 2 ^ 64 := h3
    omega
  have adm := h.call_adm hJ c b2 room hBc crd cwr (h.code_mem c ci) hj
  have eq := ih _ _ (by omega) ent
  obtain ⟨lJ, tgt, hJ5, i5, li5, ri5⟩ := call_facts hJ
  have fetched := fetch_listed dv member e.link J (callI J) lJ u c.rip fr.live fr.text
  have st := h.call_step_eq hJ fr.live c.rip fr.rsp b2
  have rspc : ∀ B, (cenv e u J B).cpu.regs.get .rsp = nv (rE e - 176) := by
    intro B; show (X86.step (callI J) u).regs.get .rsp = _; rw [st]; simp
  have memc : ∀ B, (cenv e u J B).cpu.mem = mcall e u J := by
    intro B; show (X86.step (callI J) u).mem = _; rw [st]
  have reg : ∀ B g, g ≠ .rsp → (cenv e u J B).cpu.regs.get g = u.regs.get g := by
    intro B g hg; show (X86.step (callI J) u).regs.get g = _; rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have ra : ∀ B, (cenv e u J B).cpu.mem.readSize .q ((cenv e u J B).cpu.regs.get .rsp) =
      pcOf dv e.link (J + 5) := by
    intro B; rw [memc, rspc]; exact mcall_ret e u J
  have notRet : ∀ t' : Cpu, t'.rip = (cenv e u J (boundW (mcall e u J).read (childArgs m a j (rE e - 168) room))).cpu.mem.readSize .q
      ((cenv e u J (boundW (mcall e u J).read (childArgs m a j (rE e - 168) room))).cpu.regs.get .rsp) →
      TextLoaded e.link t'.mem → ∀ i, fetchLinked e.link t' = some i → Crypto.X86_64.isReturn i = false := by
    intro t' tr' tt i fi
    have f2 := fetch_listed dv member e.link (J + 5) i5 li5 {t' with ms := none}
      (by show t'.rip = _; rw [tr', ra]) rfl tt
    have e2 : fetchLinked e.link t' = fetchLinked e.link {t' with ms := none} := rfl
    rw [e2, f2] at fi
    cases fi; exact ri5
  have pushStack : ∀ k < 8, stack e (u.regs.get .rsp - 8 + BitVec.ofNat 64 k) := by
    intro k hk
    have : u.regs.get .rsp - 8 + BitVec.ofNat 64 k = nv (rE e - 176 + k) := by
      rw [fr.rsp, SP]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, BitVec.toNat_sub, toNat_ofNat_lt (show (e.cpu.regs.get .rsp).toNat - 168 < 2 ^ 64 by omega),
        toNat_ofNat_lt (show k < 2 ^ 64 by omega), toNat_ofNat_lt (show rE e - 176 + k < 2 ^ 64 by omega),
        show (8 : Val).toNat = 8 from rfl]
      omega
    rw [this]; exact h.stack_nat _ (by omega) (by omega)
  have cstack := fun p hp => (h.cstack_sub hJ fr.live c.rip fr.rsp b2 _ hBc p hp).1
  have depC := depC_of (R := e.cpu.regs.get .rsp)
    (R' := (cenv e u J (boundW (mcall e u J).read (childArgs m a j (rE e - 168) room))).cpu.regs.get .rsp)
    (b := boundW (mcall e u J).read (childArgs m a j (rE e - 168) room)) (d := 176) (N := e.bound)
    (by rw [rspc, toNat_ofNat_lt (by omega)]; omega) (by rw [rspc, toNat_ofNat_lt (by omega)]; omega)
    (by omega) r2
  have rd : ∀ p, specW.readable (mcall e u J).read (childArgs m a j (rE e - 168) room) p → ¬stack e p →
      Allowed m a false p := by
    intro p hp ns
    rcases crd p hp with r | r
    · exact allowed_rd (Or.inl r)
    · exfalso; apply ns
      unfold Within at r
      have : p = nv (rE e - 168 + (p.toNat - (rE e - 168))) := by
        apply BitVec.eq_of_toNat_eq; rw [toNat_ofNat_lt (by omega)]; omega
      rw [this]; exact h.stack_nat _ (by omega) (by omega)
  have wr : ∀ p, specW.writable (mcall e u J).read (childArgs m a j (rE e - 168) room) p → ¬stack e p →
      Allowed m a true p ∧ Allowed m a false p := by
    intro p hp _
    have := cwr p hp
    exact ⟨allowed_wr this, allowed_rd (Or.inr this)⟩
  have cn : callName e.link u (callI J) = some "ssz_decode_value" := by
    simp only [callName, callI]
    rw [c.rip, call_target e.link J (callD J) tgt, calleeName_dv e.link h.adm.valid]
  have hname : ∀ c', callName e.link u (callI J) = some c' → CallOk c' := by
    intro c' hc; rw [cn] at hc; cases hc; rfl
  have hcallees : ∀ c' ∈ specW.callees, CallOk c' := by
    intro c' hc; rw [specW_callees] at hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    exact hc
  obtain ⟨trace, f, run, P, hr, _, G, Rt, fl, ft⟩ :=
    call_piece (spec := specW) (stepBound := SB) (r := dv) (argsOf := args) (boundOf := boundW)
      (N := e.bound) (Al := Allowed m a) (C := CallOk) eq fr.live fetched rfl
      (cenv e u J (boundW (mcall e u J).read (childArgs m a j (rE e - 168) room))) rfl rfl adm notRet
      (accessOf_call _) pushStack (by rw [fr.rsp]; exact h.dsp) cstack (Nat.le_refl _) depC rd wr hname hcallees
  subst hr
  have hres : resultW (mcall e u J).read (childArgs m a j (rE e - 168) room) (f.regs.get .rax).toNat
      f.mem.read := G.result
  have hsteps : trace.length ≤ SB (mcall e u J).read (childArgs m a j (rE e - 168) room) := G.steps
  have hun : ∀ p, ¬writableW (mcall e u J).read (childArgs m a j (rE e - 168) room) p →
      (¬stack e p ∨ rE e - 168 ≤ p.toNat) → f.mem.read p = (mcall e u J).read p := by
    intro p nw hp
    have nsc : ¬stack (cenv e u J (boundW (mcall e u J).read (childArgs m a j (rE e - 168) room))) p := by
      intro sc'
      obtain ⟨s1, s2⟩ := h.cstack_sub hJ fr.live c.rip fr.rsp b2 _ hBc p sc'
      rcases hp with hp | hp
      · exact hp s1
      · omega
    exact G.unchanged p nw nsc
  obtain ⟨Rrip, Rrsp, Rregs, Rdf⟩ := Rt
  have aft := h.after_call (room := room) c ci b2 hs hun hres fl ft Rdf
    (by
      rw [Rrsp, rspc, SP]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), show (8 : Val).toNat = 8 from rfl]
      omega)
    (by rw [Rrip, ra])
    (fun g hg => by rw [Rregs g hg, reg _ g (by rintro rfl; simp [calleeSaved] at hg)])
  have hKc := hK _ _ (by omega)
  exact ⟨_, f, 1 + trace.length, P, by omega, aft⟩

end Setup

/-- **The self call**, for every step bound. -/
theorem selfCallOK {SB : Bytes → Args → Nat} : SelfCallOK SB := by
  intro e m a h rs ih K hK J hJ u j t sc st' c ci
  exact h.self_call rs ih hK (callSite_of_mem hJ) c ci

end Ssz.X86_64.ssz_decode_value
