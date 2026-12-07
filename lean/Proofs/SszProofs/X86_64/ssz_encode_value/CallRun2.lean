import SszProofs.X86_64.ssz_encode_value.CallRun

/-! The recursive call as a piece, with the state after it. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- The state right after a recursive call returns (before the status test). -/
structure AfterRet (e : Env) (m : Bytes) (a : Args) (u f : Cpu) (J : Nat) : Prop where
  base : Base e m a f
  rip : f.rip = pcAt e.link (J + 5)
  saved : ∀ g ∈ calleeSaved, f.regs.get g = u.regs.get g
  locals : ∀ d, d + 8 ≤ 144 → u64At f.mem.read (R e - 136 + d) = u64At u.mem.read (R e - 136 + d)

/-- The state after a recursive call returned status 0 and the status check fell through. -/
structure AfterCall (e : Env) (m : Bytes) (a : Args) (u f : Cpu) (J : Nat) (o : ByteArray) (H : Nat → Prop) : Prop where
  base : Base e m a f
  rip : f.rip = pcAt e.link (J + chk J)
  saved : ∀ g ∈ calleeSaved, f.regs.get g = u.regs.get g
  locals : ∀ d, d + 8 ≤ 144 → u64At f.mem.read (R e - 136 + d) = u64At u.mem.read (R e - 136 + d)
  out : OutH m a f.mem o H

/-- A refusal in flight: at label 280 with the status in `rax`. -/
structure Refused (e : Env) (m : Bytes) (a : Args) (t : Cpu) (c : Nat) : Prop where
  base : Base e m a t
  rip : t.rip = pcAt e.link 952
  rax : t.regs.get .rax = nv c
  ne : c ≠ 0
  lt : c < 2 ^ 64

theorem ne_logic_q (v : Val) (af : Bool) (f : Flags) :
    Cc.ne.eval (Flags.logic .q v af f) = !decide (v = 0) := by
  have := ssz_get_generalized_index.e_logic v af f
  simp only [Cc.eval] at this ⊢
  rw [this]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 8000000 in
/-- The call piece together with the actual callee execution and its entry facts. -/
theorem call_ret_observed {SB : Bytes → Args → Nat} (ih : IH SB m a) {u : Cpu} {J j : Nat} (hJ : CallSite J)
    {t : SlotRef} {pre : ByteArray} {H : Nat → Prop} (c : AtCall e m a u J j t pre H) (hc : PCall m a j t pre) :
    ∃ tr f cb ok, Piece e m a u f ((u.rip, callI J) :: tr) (1 + tr.length) ∧
      tr.length ≤ SB (mcall e u J).read (cargs e m a j) ∧
      Ssz.Proofs.Reference.CallSite.EncodeChild.ChildOk (D m a) m j t cb ok ∧
      (writes m a = true → ok = true) ∧ ((nodeRec (D m a) j).sszSize ≠ 0 → ok = true) ∧
      encWalk (D m a) m (fuelW m a) j t pre = pre ++ cb ∧ pre.size + cb.size ≤ encodedLength m a ∧
      lv (mcall e u J).read (cargs e m a j) + 1 ≤ lv m a ∧
      encodedLength (mcall e u J).read (cargs e m a j) = cb.size ∧ AfterRet e m a u f J ∧
      (ok = true → f.regs.get .rax = 0 ∧ OutH m a f.mem (pre ++ cb) H) ∧
      (ok = false → f.regs.get .rax = nv 31) ∧
      Ssz.Contract.EncodeValue.entry (mcall e u J).read (cargs e m a j) ∧
      machineL.admissible (cenvL e m a u J j) (mcall e u J).read (cargs e m a j) ∧
      Exec (cenvL e m a u J j) f (project (cenvL e m a u J j) f tr) ∧
      (∀ p, stack (cenvL e m a u J j) p → stack e p) := by
  have r := h.rR
  have r2 := h.room
  have hR : R e = (e.cpu.regs.get .rsp).toNat := rfl
  have hb := c.base
  obtain ⟨b2, cb, ok, hcb, hwo, hfx, hwalk, hroom, hlv, lj, cf⟩ := h.call_ref c hc
  have hj : j < (D m a).nodesCount :=
    (Ssz.Proofs.Reference.CallSite.EncodeChild.child_slot h.entry hc).1.1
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
  have gres' := cf.2.1 _ _ gres
  have cur_m : u64At (mcall e u J).read a.cursor = out m a + pre.size := by
    have cuf := h.cursorFits
    have cns : ∀ k < 8, ¬stack e (nv (a.cursor + k)) := fun k hk =>
      h.writable_not_stack (h.cursor_writable k hk)
    have ap := h.apart_of_stack a.cursor 8 (by omega) cns (R e - 144) 8
      (fun x lo hi => h.low_stack b2 x (by unfold R at *; omega) (by omega)) (by omega)
    unfold mcall
    rw [ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _, c.out.1]
  have elen : encodedLength (mcall e u J).read (cargs e m a j) = cb.size := by
    have hpos := Ssz.Proofs.Reference.CallSite.EncodeChild.call_len_pos h.entry hc
    obtain ⟨hcv, hsub⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.child_slot h.entry hc
    exact child_len h.entry (h.child_setup b2 hpos c) hcv hsub hcb.2.2.2
  have stepsle : trace.length ≤ SB (mcall e u J).read (cargs e m a j) := by
    have := G.steps; rw [hr] at this; exact this
  have useb : stackUse (cenvL e m a u J j) (observe (cenvL e m a u J j).cpu (trace.map Prod.snd)) ≤
      144 * Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D m a) j := by
    have := G.stack; rw [hr] at this
    simp only [project, specL] at this
    unfold boundL at this; rw [lvc] at this; exact this
  have dsp := h.depth_sp
  -- the output
  have outf : ok = true → OutH m a f.mem (pre ++ cb) H := by
    intro hok
    obtain ⟨_, hu, hbytes⟩ := gres'.1 hok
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
  have rax0 : ok = true → f.regs.get .rax = 0 := fun hok => by
    have hs0 : (f.regs.get .rax).toNat = 0 := (gres'.1 hok).1
    exact BitVec.eq_of_toNat_eq hs0
  have rax1 : ok = false → f.regs.get .rax = nv 31 := fun hok => by
    have hs1 : (f.regs.get .rax).toNat = 31 := (gres'.2 hok)
    exact BitVec.eq_of_toNat_eq (by rw [hs1, nv_toNat (by decide)])
  refine ⟨trace, f, cb, ok, ⟨full, by simp [Nat.add_comm], bal, ?dep, ?safe, ?calls⟩,
    stepsle, hcb, hwo, hfx, hwalk, hroom, by rw [lvc]; exact hlv, elen, ⟨⟨fl, Rt.2.2.2, ?rsp, ?rbx, ?r12, ?r13, ?mok, ?kind, ?saved⟩,
      by rw [Rt.1, ra], fun g hg => by rw [Rt.2.2.1 g hg, regc g (by rintro rfl; simp [calleeSaved] at hg)], locals⟩,
    fun hok => ⟨rax0 hok, outf hok⟩, rax1, cf.1, adm, hr ▸ ex, csub⟩
  case saved => rw [locals 72 (by omega)]; exact hb.saved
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

theorem call_ret {SB : Bytes → Args → Nat} (ih : IH SB m a) {u : Cpu} {J j : Nat} (hJ : CallSite J)
    {t : SlotRef} {pre : ByteArray} {H : Nat → Prop} (c : AtCall e m a u J j t pre H) (hc : PCall m a j t pre) :
    ∃ tr f k cb ok, Piece e m a u f tr (1 + k) ∧ k ≤ SB (mcall e u J).read (cargs e m a j) ∧
      Ssz.Proofs.Reference.CallSite.EncodeChild.ChildOk (D m a) m j t cb ok ∧
      (writes m a = true → ok = true) ∧ ((nodeRec (D m a) j).sszSize ≠ 0 → ok = true) ∧
      encWalk (D m a) m (fuelW m a) j t pre = pre ++ cb ∧ pre.size + cb.size ≤ encodedLength m a ∧
      lv (mcall e u J).read (cargs e m a j) + 1 ≤ lv m a ∧
      encodedLength (mcall e u J).read (cargs e m a j) = cb.size ∧ AfterRet e m a u f J ∧
      (ok = true → f.regs.get .rax = 0 ∧ OutH m a f.mem (pre ++ cb) H) ∧
      (ok = false → f.regs.get .rax = nv 31) := by
  obtain ⟨tr, f, cb, ok, piece, steps, child, writes_ok, fixed_ok, walk, room, levels, len, after,
    success, refused, _⟩ := h.call_ret_observed ih hJ c hc
  exact ⟨_, f, tr.length, cb, ok, piece, steps, child, writes_ok, fixed_ok, walk, room, levels, len,
    after, success, refused⟩

theorem call_check_gen {f : Cpu} (hb : Base e m a f) (tj : Nat) (lt : listed ev tj [i501] = true)
    (pc : f.rip = pcAt e.link tj) (len : Nat) (d : Val)
    (lj : listed ev (tj + 3) [⟨.jcc .ne d, len⟩] = true) (T : Nat) (hT : T < 976)
    (target : BitVec.ofNat 64 (ev.offset + (tj + 3)) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (ev.offset + T)) :
    ∃ tr g, Piece e m a f g tr 2 ∧ Base e m a g ∧ g.mem = f.mem ∧ g.regs = f.regs ∧
      g.rip = pcAt e.link (if f.regs.get .rax = 0 then tj + 3 + len else T) := by
  have dsp := h.depth_sp
  have p1 := one_piece (m := m) (a := a) tj i501 lt f pc hb.live (h.text_of hb.mem) rfl rfl
    (by simp [accessOf_binRegReg, safeAcc_nil]) (by rw [hb.rsp]; exact dsp)
  have st := Ssz.X86_64.testRR_step f hb.live .rax 3
  set Z := X86.step i501 f with hZ
  have lZ : Z.ms = none := by rw [st]; exact hb.live
  have pZ : Z.rip = pcAt e.link (tj + 3) := by rw [st]; show f.rip + _ = _; rw [pc, pc_next]
  have mZ : Z.mem = f.mem := by rw [st]
  have rZ : Z.regs = f.regs := by rw [st]
  have dZ : Z.flags.df = false := by rw [st]; simp [Ssz.X86_64.df_logic, hb.df]
  have bZ : Base e m a Z := ⟨lZ, dZ, by rw [rZ]; exact hb.rsp, by rw [rZ]; exact hb.rbx, by rw [rZ]; exact hb.r12,
    by rw [rZ]; exact hb.r13, by rw [mZ]; exact hb.mem, by rw [mZ]; exact hb.kind,
      by rw [mZ]; exact hb.saved⟩
  have p2 := h.jcc_base bZ (tj + 3) .ne d len lj T hT target pZ
  have ne : Cc.ne.eval Z.flags = !decide (f.regs.get .rax = 0) := by rw [st]; exact ne_logic_q _ _ _
  rw [ne] at p2
  refine ⟨_, _, p1.append p2, (bZ.rip _), mZ, rZ, ?_⟩
  by_cases hc : f.regs.get .rax = 0 <;> simp [hc]

/-- The status check after the call at site `J`. -/
theorem call_check {J : Nat} (hJ : CallSite J) {f : Cpu} (hb : Base e m a f) (pc : f.rip = pcAt e.link (J + 5)) :
    ∃ tr g, Piece e m a f g tr 2 ∧ Base e m a g ∧ g.mem = f.mem ∧ g.regs = f.regs ∧
      g.rip = pcAt e.link (if f.regs.get .rax = 0 then J + chk J else 952) := by
  rcases hJ with rfl | rfl | rfl | rfl
  · obtain ⟨tr, g, p, bg, mg, rg, pg⟩ := h.call_check_gen hb 501 (by decide +kernel) pc 6 0x1ba#64
      (by decide +kernel) 952 (by decide) (by rw [ev_offset]; decide)
    exact ⟨tr, g, p, bg, mg, rg, by rw [pg]; rfl⟩
  · obtain ⟨tr, g, p, bg, mg, rg, pg⟩ := h.call_check_gen hb 652 (by decide +kernel) pc 6 0x123#64
      (by decide +kernel) 952 (by decide) (by rw [ev_offset]; decide)
    exact ⟨tr, g, p, bg, mg, rg, by rw [pg]; rfl⟩
  · obtain ⟨tr, g, p, bg, mg, rg, pg⟩ := h.call_check_gen hb 779 (by decide +kernel) pc 6 0xa4#64
      (by decide +kernel) 952 (by decide) (by rw [ev_offset]; decide)
    exact ⟨tr, g, p, bg, mg, rg, by rw [pg]; rfl⟩
  · obtain ⟨tr, g, p, bg, mg, rg, pg⟩ := h.call_check_gen hb 918 (by decide +kernel) pc 2 0x1d#64
      (by decide +kernel) 952 (by decide) (by rw [ev_offset]; decide)
    exact ⟨tr, g, p, bg, mg, rg, by rw [pg]; rfl⟩

/-- A recursive call with its status check: the child's verdict `ok` decides whether the
check falls through (the child accepted) or jumps to label 280 (the child refused with `RANGE`). -/
theorem call_run {SB : Bytes → Args → Nat} (ih : IH SB m a) {u : Cpu} {J j : Nat} (hJ : CallSite J)
    {t : SlotRef} {pre : ByteArray} {H : Nat → Prop} (c : AtCall e m a u J j t pre H) (hc : PCall m a j t pre) :
    ∃ tr f k cb ok, Piece e m a u f tr (3 + k) ∧ k ≤ SB (mcall e u J).read (cargs e m a j) ∧
      Ssz.Proofs.Reference.CallSite.EncodeChild.ChildOk (D m a) m j t cb ok ∧
      (writes m a = true → ok = true) ∧ ((nodeRec (D m a) j).sszSize ≠ 0 → ok = true) ∧
      encWalk (D m a) m (fuelW m a) j t pre = pre ++ cb ∧ pre.size + cb.size ≤ encodedLength m a ∧
      lv (mcall e u J).read (cargs e m a j) + 1 ≤ lv m a ∧
      encodedLength (mcall e u J).read (cargs e m a j) = cb.size ∧
      (ok = true ∧ AfterCall e m a u f J (pre ++ cb) H ∨ ok = false ∧ Refused e m a f 31) := by
  obtain ⟨tr, f, k, cb, ok, P, kle, hcb, hwo, hfx, hwalk, hroom, hlv, elen, aft, okc, rfc⟩ := h.call_ret ih hJ c hc
  obtain ⟨tr2, g, P2, bg, mg, rg, pg⟩ := h.call_check hJ aft.base aft.rip
  refine ⟨_, g, k, cb, ok, (P.append P2).congr rfl (by omega), kle, hcb, hwo, hfx, hwalk, hroom, hlv, elen, ?_⟩
  cases ok
  · right
    refine ⟨rfl, bg, ?_, ?_, by decide, by decide⟩
    · rw [pg, rfc rfl, if_neg (by decide)]
    · rw [rg]; exact rfc rfl
  · left
    refine ⟨rfl, ⟨bg, ?_, ?_, ?_, ?_⟩⟩
    · rw [pg, (okc rfl).1, if_pos rfl]
    · intro x hx; rw [rg]; exact aft.saved x hx
    · intro d hd; rw [mg]; exact aft.locals d hd
    · rw [mg]; exact (okc rfl).2

end Setup

end Ssz.X86_64.ssz_encode_value
