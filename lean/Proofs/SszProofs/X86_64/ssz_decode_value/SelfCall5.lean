import SszProofs.X86_64.ssz_decode_value.SelfCall4
import SszProofs.X86_64.MerkleRecCall

/-! The self call of `ssz_decode_value` on x86-64, part 5: the call as a piece through
`MerkleRec.call_piece` with the induction hypothesis (`Setup.self_call`), and
**`selfCallOK : SelfCallOK SB`** for every step bound `SB`. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall ChildSetup childArgs childFuel)

/-- The actual recursive execution within a self-call piece, with a smaller rank. -/
def ObservedSelfCall (e : Env) (m : Bytes) (a : Args) (u v : Cpu) (J j : Nat)
    (tr : List (Val × Instr)) : Prop :=
  ∃ room trace,
    let memory := (mcall e u J).read
    let child := childArgs m a j (rE e - 168) room
    let callee := cenv e u J (boundW memory child)
    tr = (u.rip, callI J) :: trace ∧ entry memory child ∧ rank memory child < rank m a ∧
      machineW.admissible callee memory child ∧ (writes m a = false → room = 0) ∧
      (∀ p, stack callee p → stack e p) ∧ Exec callee v (project callee v trace)

private structure ChildReady (e : Env) (m : Bytes) (a : Args) (u : Cpu) (J j room : Nat) (t : SlotRef)
    (sc : Nat) (st' : DState) : Prop where
  ent : entry (mcall e u J).read (childArgs m a j (rE e - 168) room)
  rank_lt : rank (mcall e u J).read (childArgs m a j (rE e - 168) room) + 1 ≤ rank m a
  rd : ∀ p, readableW (mcall e u J).read (childArgs m a j (rE e - 168) room) p →
    readableW m a p ∨ Within (rE e - 168) 32 p
  wr : ∀ p, writableW (mcall e u J).read (childArgs m a j (rE e - 168) room) p → writableW m a p
  measure_room : writes m a = false → room = 0
  finish : ∀ f : Cpu,
    (∀ p, ¬writableW (mcall e u J).read (childArgs m a j (rE e - 168) room) p →
      (¬stack e p ∨ rE e - 168 ≤ p.toNat) → f.mem.read p = (mcall e u J).read p) →
    resultW (mcall e u J).read (childArgs m a j (rE e - 168) room) (f.regs.get .rax).toNat f.mem.read →
    f.ms = none → TextLoaded e.link f.mem → f.flags.df = false →
    f.regs.get .rsp = SP e → f.rip = pcOf dv e.link (J + 5) →
    (∀ g ∈ calleeSaved, f.regs.get g = u.regs.get g) → AfterCall e m a u f J j t sc st'

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 6000000 in
private theorem child_ready (rs : RegionOffStack e m a) {J j : Nat}
    {u : Cpu} {t : SlotRef} {sc : Nat} {st' : DState} (c : CallAt e m a u J j t sc st')
    (ci : ChildIn m a j t sc st') (b2 : 184 ≤ e.bound) :
    ∃ room, ChildReady e m a u J j room t sc st' := by
  have he := h.entry
  by_cases hfit : writes m a = true ∨ (nodeRec (D m a) j).sszSize = 0
  · have hf := (Ssz.Proofs.Reference.DecodeRequests2.top_fit m a he c.top).2.2 hfit
    have hs := h.child_setup b2 c rs hf
    obtain ⟨room, ent, hwc, roomEq⟩ :
        ∃ room, Ssz.Contract.DecodeValue.entry (mcall e u J).read (childArgs m a j (rE e - 168) room) ∧
          (writes m a = true → ∀ p,
            writable (mcall e u J).read (childArgs m a j (rE e - 168) room) p → writable m a p) ∧
          (writes m a = false → room = 0) := by
      by_cases hw : writes m a = false
      · refine ⟨0, (Ssz.Proofs.Reference.CallSite.DecodeChild.measure_call he hw hs c.top 0).1,
          fun yes => ?_, fun _ => rfl⟩
        rw [hw] at yes
        cases yes
      · obtain ⟨room, ent, hwc⟩ := child_entry' he hs c.top
        exact ⟨room, ent, hwc, fun no => absurd no hw⟩
    exact ⟨room, ent, child_rank he hs c.top, fun p hp => child_rdW he hs c.top hwc p hp,
      fun p hp => child_wr he hs c.top ci p hp, roomEq, fun _ => h.after_call c ci b2 hs⟩
  have hw0 : writes m a = false := Bool.eq_false_iff.2 (fun h => hfit (Or.inl h))
  have hv : (nodeRec (D m a) j).sszSize ≠ 0 := fun h => hfit (Or.inr h)
  have hs := h.child_setup_mod b2 c rs
  obtain ⟨hc, hl⟩ := Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk he c.top
  obtain ⟨ent, hres, hrd, _⟩ := Ssz.Proofs.Reference.DecodeMeasureWrap.wrap_call (room := 0) he hw0 hs hc hl hv
  obtain ⟨_, _, _, _, _, _, _, hwr⟩ :=
    Ssz.Proofs.Reference.CallSite.DecodeChild.child_nums (j := j) (room := 0) he.1 hs
  let child := childArgs m a j (rE e - 168) 0
  let mc := (mcall e u J).read
  have hwc : writes mc child = false := hwr.trans hw0
  have rd : ∀ p, readableW mc child p → readableW m a p ∨ Within (rE e - 168) 32 p := by
    rintro p (r | ⟨hw', _⟩)
    · exact (hrd p r).imp Or.inl id
    · rw [hwc] at hw'; cases hw'
  have wr : ∀ p, writableW mc child p → Within a.cursor 16 p := by
    rintro p (r | ⟨hw', _⟩)
    · exact r
    · rw [hwc] at hw'; cases hw'
  have wr' : ∀ p, writableW mc child p → writableW m a p := fun p hp => Or.inl (wr p hp)
  refine ⟨0, ent, child_rank_of_form (t := t) he hs rfl c.top, rd, wr', fun _ => rfl, ?_⟩
  intro f keep result live text df rsp rip regs
  refine h.after_call_frame c b2 wr' keep ?_ live text df rsp rip regs
  have result' := hres _ _ (result_of_W ent _ _ result)
  change (match kid m a j t sc st' with
    | .error status => (f.regs.get .rax).toNat = status
    | .ok st => (f.regs.get .rax).toNat = Status.OK ∧ HoldsU64 f.mem.read a.cursor st.pos ∧
      HoldsU64 f.mem.read (a.cursor + 8) (st'.next % 2 ^ 64) ∧ st.next = st'.next) at result'
  have off : KeepM e m a f.mem := by
    intro p ns nc
    rw [keep p (fun w => nc (wr p w)) (Or.inl ns), h.mcall_other b2 u J p ns]
    exact c.cur.keepM hw0 p ns nc
  unfold AfterResult
  cases hk : kid m a j t sc st' with
  | error status =>
    rw [hk] at result'
    have hstatus : status < 2 ^ 64 := by rw [← result']; exact (f.regs.get .rax).isLt
    exact ⟨BitVec.eq_of_toNat_eq (by rw [result', toNat_ofNat_lt hstatus]), hstatus, fun _ => off⟩
  | ok st =>
    rw [hk] at result'
    obtain ⟨status, pos, next, same⟩ := result'
    refine ⟨BitVec.eq_of_toNat_eq (by rw [status]; rfl),
      ⟨pos.2, by rw [same]; exact next.2, ?_, fun p ns nc _ => off p ns nc, ?_⟩⟩
    all_goals intro hw'; rw [hw0] at hw'; cases hw'

set_option maxHeartbeats 8000000 in
/-- A self call with its actual recursive execution. -/
theorem self_call_observed {SB : Bytes → Args → Nat} (rs : RegionOffStack e m a) (ih : IH SB m a) {K : Nat}
    (hK : ∀ m' a', rank m' a' < rank m a → SB m' a' ≤ K) {J : Nat} (hJ : CallSite J)
    {u : Cpu} {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState} (c : CallAt e m a u J j t sc st')
    (ci : ChildIn m a j t sc st') :
    ∃ tr v k, DPiece e m a u v tr k ∧ k ≤ K + 1 ∧ AfterCall e m a u v J j t sc st' ∧
      ObservedSelfCall e m a u v J j tr := by
  have he := h.entry
  have fr := c.core.fr
  obtain ⟨r1, r2, r3, al⟩ := h.rE_facts
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  have b2 : 184 ≤ e.bound := by
    have := rank_two he c.top; rw [h.bound, boundW_eq]; omega
  obtain ⟨room, ready⟩ := h.child_ready rs c ci b2
  have hlt := ready.rank_lt
  have hBc : boundW (mcall e u J).read (childArgs m a j (rE e - 168) room) + 176 ≤ e.bound := by
    rw [h.bound, boundW_eq, boundW_eq]
    omega
  have crd := ready.rd
  have cwr := ready.wr
  have hj : (D m a).nodeAddr j < 2 ^ 64 := by
    have hjl := (Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk he c.top).1.1.1.1
    obtain ⟨_, h2, h3⟩ := node_fit he.1.1 j hjl
    have h2' : (D m a).nodeAddr j + 72 ≤ a.desc + (D m a).size := h2
    have h3' : a.desc + (D m a).size ≤ 2 ^ 64 := h3
    omega
  have adm := h.call_adm hJ c b2 room hBc crd cwr (h.code_mem c ci) hj
  have eq := ih _ _ (by omega) ready.ent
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
    · exact allowed_rdW (Or.inl r)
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
  obtain ⟨trace, f, run, P, hr, ex, G, Rt, fl, ft⟩ :=
    call_piece (spec := specW) (stepBound := SB) (r := dv) (argsOf := args) (boundOf := boundW)
      (N := e.bound) (Al := Allowed m a) (C := CallOk) eq fr.live fetched rfl
      (cenv e u J (boundW (mcall e u J).read (childArgs m a j (rE e - 168) room))) rfl rfl adm notRet
      (accessOf_call u 5 (callD J)) pushStack (by rw [fr.rsp]; have := h.big; rw [h.depth_sp]; omega) cstack (Nat.le_refl _) depC rd wr hname hcallees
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
  have aft := ready.finish f hun hres fl ft Rdf
    (by
      rw [Rrsp, rspc, SP]; apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_add, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega), show (8 : Val).toNat = 8 from rfl]
      omega)
    (by rw [Rrip, ra])
    (fun g hg => by rw [Rregs g hg, reg _ g (by rintro rfl; simp [calleeSaved] at hg)])
  have hKc := hK (mcall e u J).read (childArgs m a j (rE e - 168) room) (by omega)
  exact ⟨_, f, 1 + trace.length, P, by omega, aft,
    ⟨room, trace, rfl, ready.ent, by omega, adm, ready.measure_room, cstack, ex⟩⟩

/-- One self call, from the call site to the state after the return. -/
theorem self_call {SB : Bytes → Args → Nat} (rs : RegionOffStack e m a) (ih : IH SB m a) {K : Nat}
    (hK : ∀ m' a', rank m' a' < rank m a → SB m' a' ≤ K) {J : Nat} (hJ : CallSite J)
    {u : Cpu} {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState} (c : CallAt e m a u J j t sc st')
    (ci : ChildIn m a j t sc st') :
    ∃ tr v k, DPiece e m a u v tr k ∧ k ≤ K + 1 ∧ AfterCall e m a u v J j t sc st' := by
  obtain ⟨tr, v, k, p, hk, after, _⟩ := h.self_call_observed rs ih hK hJ c ci
  exact ⟨tr, v, k, p, hk, after⟩

end Setup

/-- **The self call**, for every step bound. -/
theorem selfCallOK {SB : Bytes → Args → Nat} : SelfCallOK SB := by
  intro e m a h rs ih K hK J hJ u j t sc st' c ci
  exact h.self_call rs ih hK (callSite_of_mem hJ) c ci

end Ssz.X86_64.ssz_decode_value
