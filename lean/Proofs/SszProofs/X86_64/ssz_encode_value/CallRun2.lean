import SszProofs.X86_64.ssz_encode_value.CallRun

/-! The recursive call as a piece, with the state after it. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- The state after a recursive call returns. -/
structure AfterCall (e : Env) (m : Bytes) (a : Args) (u f : Cpu) (J : Nat) (o : ByteArray) (H : Nat → Prop) : Prop where
  base : Base e m a f
  rip : f.rip = pcAt e.link (J + 5)
  saved : ∀ g ∈ calleeSaved, f.regs.get g = u.regs.get g
  locals : ∀ d, d + 8 ≤ 144 → u64At f.mem.read (R e - 136 + d) = u64At u.mem.read (R e - 136 + d)
  out : OutH m a f.mem o H

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 8000000 in
theorem call_run {SB : Bytes → Args → Nat} (ih : IH SB m a) {u : Cpu} {J j : Nat} (hJ : CallSite J)
    {t : SlotRef} {pre : ByteArray} {H : Nat → Prop} (c : AtCall e m a u J j t pre H) (hc : PCall m a j t pre) :
    ∃ tr f k cb, Piece e m a u f tr (1 + k) ∧ k ≤ SB (mcall e u J).read (cargs e m a j) ∧
      encodeValue (D m a) m j t = .ok cb ∧ cb.size < 2 ^ 32 ∧
      encWalk (D m a) m (fuelW m a) j t pre = pre ++ cb ∧ pre.size + cb.size ≤ encodedLength m a ∧
      lv (mcall e u J).read (cargs e m a j) + 1 ≤ lv m a ∧
      encodedLength (mcall e u J).read (cargs e m a j) = cb.size ∧ AfterCall e m a u f J (pre ++ cb) H := by
  have r := h.rR
  have r2 := h.room
  have hR : R e = (e.cpu.regs.get .rsp).toNat := rfl
  have hb := c.base
  obtain ⟨b2, cb, hcb, h32, hwalk, hroom, hlv, lj, cf⟩ := h.call_ref c hc
  obtain ⟨_, _, _, _, hsv, _, _, _, _, _, ⟨pb, hpb, _⟩, _⟩ := id h.entry
  have hj : j < (D m a).nodesCount :=
    (Ssz.Proofs.Reference.CallSite.EncodeChild.call_slot h.dv hsv hpb hc).1.1
  have adm := h.call_admissible hJ c b2 hj lj hlv cf
  have lvc := h.lv_child b2 u J j hb.mem
  have eq := ih _ _ (by rw [lvc]; omega) cf.1
  obtain ⟨lJ, _, hJ5, i5, li5, ri5⟩ := call_facts hJ
  have fetched := fetch_listed e.link J (callI J) lJ u c.rip hb.live (h.text_of hb.mem)
  have st := h.cstep hJ hb c.rip b2
  have ra : (cenvL e m a u J j).cpu.mem.readSize .q ((cenvL e m a u J j).cpu.regs.get .rsp) = pcAt e.link (J + 5) := by
    show (X86.step (callI J) u).mem.readSize .q ((X86.step (callI J) u).regs.get .rsp) = _
    rw [st]; simp only [Regs.get_set_same]; unfold mcall; exact load_store _ _ _
  have notRet : ∀ t : Cpu, t.rip = (cenvL e m a u J j).cpu.mem.readSize .q ((cenvL e m a u J j).cpu.regs.get .rsp) →
      TextLoaded e.link t.mem → ∀ i, fetchLinked e.link t = some i → Crypto.X86_64.isReturn i = false := by
    intro t tr tt i fi
    have f2 := fetch_listed e.link (J + 5) i5 li5 {t with ms := none} (by rw [← ra]; exact tr) rfl tt
    have e2 : fetchLinked e.link t = fetchLinked e.link {t with ms := none} := rfl
    rw [e2, f2] at fi
    cases fi; exact ri5
  obtain ⟨trace, f, run, full, bal, rn, hcl, hr, ex, G, Rt, fl, ft⟩ :=
    LocalCall.call (r := ev) (argsOf := args) (boundOf := boundL) eq hb.live fetched rfl (cenvL e m a u J j) rfl
      rfl adm notRet
  obtain ⟨_, crd, cwr⟩ := cf.2
  have hB : 144 * Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D m a) j + 144 ≤ e.bound := by
    rw [h.bound]; unfold boundL; omega
  have cst := h.cstack_iff hJ hb c.rip _ hB (by omega)
  have csub : ∀ p, stack (cenvL e m a u J j) p → stack e p := by
    intro p hp
    have := (cst p).mp hp
    rw [h.stack_iff]; omega
  have rspc : (cenvL e m a u J j).cpu.regs.get .rsp = nv (R e - 144) := by
    show (X86.step (callI J) u).regs.get .rsp = _; rw [st]; simp
  have memc : (cenvL e m a u J j).cpu.mem = mcall e u J := by
    show (X86.step (callI J) u).mem = _; rw [st]
  have regc : ∀ g, g ≠ .rsp → (cenvL e m a u J j).cpu.regs.get g = u.regs.get g := by
    intro g hg; show (X86.step (callI J) u).regs.get g = _; rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  -- the memory after the callee
  have after_eq : ∀ p, ¬writable (mcall e u J).read (cargs e m a j) p → ¬stack (cenvL e m a u J j) p →
      f.mem.read p = (mcall e u J).read p := by
    intro p n1 n2
    have := G.unchanged p n1 n2
    rw [hr] at this; exact this
  have off : ∀ p, ¬stack e p → f.mem.read p = u.mem.read p ∨ writable m a p := by
    intro p ns
    by_cases w : writable (mcall e u J).read (cargs e m a j) p
    · exact Or.inr (cwr p w)
    · left; rw [after_eq p w (fun s' => ns (csub p s')), h.mcall_other b2 u J p ns]
  have frame_same : ∀ x, R e - 136 ≤ x → x < R e + 8 → f.mem.read (nv x) = u.mem.read (nv x) := by
    intro x lo hi
    have se : stack e (nv x) := by
      have := h.frame_stack (x - (R e - 136)) (by omega)
      rwa [show R e - 136 + (x - (R e - 136)) = x by omega] at this
    have nw : ¬writable (mcall e u J).read (cargs e m a j) (nv x) := fun w => h.writable_not_stack (cwr _ w) se
    have nc : ¬stack (cenvL e m a u J j) (nv x) := fun s' => by
      have := (cst _).mp s'; rw [nv_toNat (by omega)] at this; omega
    rw [after_eq _ nw nc]
    unfold mcall
    rw [store_nat_outside _ _ (by omega) _ _ (by rw [nv_toNat (by omega)]; omega)]
  have locals : ∀ d, d + 8 ≤ 144 → u64At f.mem.read (R e - 136 + d) = u64At u.mem.read (R e - 136 + d) := by
    intro d hd
    exact ssz_child_level.u64_congr _ _ _ (fun i hi => frame_same _ (by omega) (by omega))
  -- the child's output: its result in the caller's terms
  have gres := G.result
  rw [hr] at gres
  obtain ⟨hu, hbytes⟩ := (cf.2.1 _ _ gres).2
  -- the callee's length is `cb.size`
  have cur_m : u64At (mcall e u J).read a.cursor = out m a + pre.size := by
    have cuf := h.cursorFits
    have cns : ∀ k < 8, ¬stack e (nv (a.cursor + k)) := fun k hk =>
      h.writable_not_stack (h.cursor_writable k hk)
    have ap := h.apart_of_stack a.cursor 8 (by omega) cns (R e - 144) 8
      (fun x lo hi => h.low_stack b2 x (by unfold R at *; omega) (by omega)) (by omega)
    unfold mcall
    rw [ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _, c.out.1]
  have elen : encodedLength (mcall e u J).read (cargs e m a j) = cb.size := by
    have gr2 : Ssz.Contract.EncodeValue.result (mcall e u J).read (cargs e m a j) run.status run.after := G.result
    rw [hr] at gr2
    unfold Ssz.Contract.EncodeValue.result at gr2
    obtain ⟨bytes, hbe, _, hu2, _⟩ := gr2
    have e1 : encodedLength (mcall e u J).read (cargs e m a j) = bytes.size := by
      unfold encodedLength; rw [hbe]
    have o1 : out (mcall e u J).read (cargs e m a j) = out m a + pre.size := cur_m
    have x1 := hu2.2
    have x2 := hu.2
    rw [o1] at x1
    simp only [project] at x1 x2
    have x3 : (cargs e m a j).cursor = a.cursor := rfl
    rw [x3] at x1
    rw [e1]; omega
  have stepsle : trace.length ≤ SB (mcall e u J).read (cargs e m a j) := by
    have := G.steps; rw [hr] at this; exact this
  have useb : stackUse (cenvL e m a u J j) (observe (cenvL e m a u J j).cpu (trace.map Prod.snd)) ≤
      144 * Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D m a) j := by
    have := G.stack; rw [hr] at this
    simp only [project, specL] at this
    unfold boundL at this; rw [lvc] at this; exact this
  have dsp := h.depth_sp
  -- the output
  have outf : OutH m a f.mem (pre ++ cb) H := by
    refine ⟨?_, fun hw => ?_⟩
    · have := hu.2; simp only [project] at this; rw [this, ByteArray.size_append]; omega
    · intro i hni
      have sa : (pre ++ cb).size = pre.size + cb.size := ByteArray.size_append
      have hi : i.val < pre.size + cb.size := by have := i.isLt; omega
      have room := h.outRoom
      show byteAt _ _ = _
      simp only [Fin.getElem_fin]
      by_cases ci : i.val < pre.size
      · rw [ByteArray.getElem_append_left ci]
        have hp := (c.out.2 hw) ⟨i.val, ci⟩ hni
        simp only [Fin.getElem_fin] at hp
        rw [← hp]
        have wr := h.out_writable hw i.val (by omega)
        have ns := h.writable_not_stack wr
        have hrd : f.mem.read (nv (out m a + i.val)) = u.mem.read (nv (out m a + i.val)) := by
          rcases off _ ns with e1 | w
          · exact e1
          · rw [after_eq _ ?_ (fun s' => ns (csub _ s')), h.mcall_other b2 u J _ ns]
            rintro (cw | ⟨_, cw⟩)
            · have oc := h.out_cursor hw; unfold Apart at oc; unfold Within at cw
              have x3 : (cargs e m a j).cursor = a.cursor := rfl
              rw [x3, nv_toNat (by omega)] at cw; omega
            · unfold Within at cw
              rw [nv_toNat (by omega), elen, show out (mcall e u J).read (cargs e m a j) = out m a + pre.size from cur_m] at cw
              omega
        unfold byteAt
        exact congrArg (fun x => (⟨x⟩ : UInt8)) hrd
      · rw [ByteArray.getElem_append_right (by omega)]
        have := hbytes hw ⟨i.val - pre.size, by omega⟩
        simp only [project, Fin.getElem_fin] at this
        rw [← this, show out m a + pre.size + (i.val - pre.size) = out m a + i.val by omega]
  refine ⟨(u.rip, callI J) :: trace, f, trace.length, cb, ⟨full, by simp [Nat.add_comm], bal, ?dep, ?safe, ?calls⟩,
    stepsle, hcb, h32, hwalk, hroom, by rw [lvc]; exact hlv, elen, ⟨⟨fl, Rt.2.2.2, ?rsp, ?rbx, ?r12, ?r13, ?mok, ?kind⟩,
      by rw [Rt.1, ra], fun g hg => by rw [Rt.2.2.1 g hg, regc g (by rintro rfl; simp [calleeSaved] at hg)], locals, outf⟩⟩
  case rsp =>
    rw [Rt.2.1, rspc, SP]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, nv_toNat (by omega), nv_toNat (by omega)]
    rw [show (8 : Val).toNat = 8 from rfl, Nat.mod_eq_of_lt (by omega)]; omega
  case rbx => rw [Rt.2.2.1 .rbx (by simp [calleeSaved]), regc _ (by decide)]; exact hb.rbx
  case r12 => rw [Rt.2.2.1 .r12 (by simp [calleeSaved]), regc _ (by decide)]; exact hb.r12
  case r13 => rw [Rt.2.2.1 .r13 (by simp [calleeSaved]), regc _ (by decide)]; exact hb.r13
  case kind => rw [locals 32 (by omega)]; exact hb.kind
  case mok =>
    refine ⟨fun p ns nw => ?_, fun p lo hi => ?_⟩
    · rcases off p ns with e1 | w
      · rw [e1]; exact hb.mem.keep p ns nw
      · exact absurd w nw
    · have hp : p = nv p.toNat := by simp
      rw [hp, frame_same _ (by omega) hi, ← hp]; exact hb.mem.saved p lo hi
  case dep =>
    intro x hx
    simp only [List.map_cons, observe, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rw [hb.rsp]; exact dsp
    · have l := LocalCall.le_stackUse (cenvL e m a u J j) (observe (cenvL e m a u J j).cpu (trace.map Prod.snd)) x hx
      have z := Nat.le_trans l useb
      rw [rspc] at z
      rw [h.rspR]
      have eq1 : nv (R e) + 8 - x.1.regs.get .rsp = (nv (R e - 144) + 8 - x.1.regs.get .rsp) + 144#64 := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_sub, nv_toNat (show R e < 2 ^ 64 by omega),
          nv_toNat (show R e - 144 < 2 ^ 64 by omega)]
        have := (x.1.regs.get .rsp).isLt
        have e8 : (8 : Val).toNat = 8 := rfl
        have e144 : (144#64 : Val).toNat = 144 := rfl
        rw [e8, e144]
        omega
      rw [eq1, BitVec.toNat_add, show (144#64 : Val).toNat = 144 from rfl, Nat.mod_eq_of_lt (by omega)]
      omega
  case safe =>
    intro w p hp
    have obs : observe u (((u.rip, callI J) :: trace).map Prod.snd) =
        [(u, callI J)] ++ observe (X86.step (callI J) u) (trace.map Prod.snd) := rfl
    rw [obs, dataBytes_append] at hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨⟨acc, ha, _, k, hk, rfl⟩, ns, _⟩ := mem_dataBytes hp
      simp only [accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil, callI, accessOf_call,
        List.mem_cons, List.not_mem_nil, or_false] at ha
      subst ha
      simp only at ns hk
      exfalso; apply ns
      rw [hb.rsp, SP]
      have : nv (R e - 136) - 8 + BitVec.ofNat 64 k = nv (R e - 144 + k) := by
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_sub, nv_toNat (show R e - 136 < 2 ^ 64 by omega),
          nv_toNat (show R e - 144 + k < 2 ^ 64 by omega), nv_toNat (show k < 2 ^ 64 by omega)]
        rw [show (8 : Val).toNat = 8 from rfl]; omega
      rw [this]; exact h.low_stack b2 _ (by unfold R at *; omega) (by omega)
    · obtain ⟨⟨acc, ha, hw, k, hk, rfl⟩, ns, nc⟩ := mem_dataBytes hp
      rcases LocalCall.byte_cases (cenvL e m a u J j) w _ acc ha hw k hk with s1 | s1 | s1
      · exact absurd (csub _ s1) ns
      · exact absurd s1 nc
      · cases w <;> simp only [Allowed, if_true, Bool.false_eq_true, if_false]
        · have gr := G.reads _ (by rw [hr]; exact s1)
          rcases gr with rd | wr
          · rcases crd _ rd with r1 | r2
            · exact Or.inl r1
            · exfalso; apply ns
              have hp' : acc.address + BitVec.ofNat 64 k =
                  nv (R e - 136 + ((acc.address + BitVec.ofNat 64 k).toNat - (R e - 136))) := by
                apply BitVec.eq_of_toNat_eq; unfold Within at r2; rw [nv_toNat (by omega)]; omega
              rw [hp']; unfold Within at r2; exact h.frame_stack _ (by omega)
          · exact Or.inr (cwr _ wr)
        · exact cwr _ (G.writes _ (by rw [hr]; exact s1))
  case calls =>
    intro nm hn
    have obs : observe u (((u.rip, callI J) :: trace).map Prod.snd) =
        (u, callI J) :: observe (X86.step (callI J) u) (trace.map Prod.snd) := rfl
    rw [obs] at hn
    simp only [Machine.calls, List.filterMap_cons] at hn
    have cn : callName e.link u (callI J) = some "ssz_encode_value" := by
      simp only [callName, callI]
      rw [c.rip, pc_jump e.link J 5 0 (callD J) (call_facts hJ).2.1, calleeName_ev e.link h.adm.valid]
    rw [cn] at hn
    simp only [List.mem_cons] at hn
    rcases hn with rfl | hn
    · rfl
    · have gc := G.calls nm (by rw [hr]; exact hn)
      simpa [specL, spec] using gc

end Setup

end Ssz.X86_64.ssz_encode_value
