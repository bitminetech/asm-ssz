import SszProofs.X86_64.ssz_build_proof.CallS

/-! `call_sub`: a `call` of `ssz_subtree_root` at `j` in pass 1 as a piece, with the callee at
its tight bound `MerkleTight.bS` (`MerkleTight.sub`); after it the in-level state holds with
node `k` written: the subtree root of the range. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (ctxOf stArgs RangeOut LevelState)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem call_sub (hb : Big m a) {lv w i : Nat} {s : SlotRef} {k : Nat} {acc : List ByteArray} {lo dp j : Nat}
    {d d' : Val} (l : listed bp j [⟨.call (.rel d), 5⟩] = true)
    (tgt : pcAt e.link j + BitVec.ofNat 64 5 + d = e.link.base + BitVec.ofNat 64 subtree_root.offset)
    (ln : listed bp (j + 5) [⟨.jmp (.rel d'), 5⟩] = true) (hj : j + 5 < 830)
    (u : Cpu) (c : AtS e m a lv w i s k acc lo dp j u) :
    ∃ tr f n, n ≤ subS (levelsOf (descriptorAt m a.type) i) ∧ BPiece e m a u f tr (1 + n) ∧
      Cr e m a 1 lv w i s (k + 1) (acc ++ [sibRoot m a i s lo dp]) f ∧ f.rip = pcAt e.link (j + 5) ∧
      TextLoaded e.link f.mem ∧ SameOff (SubMod e m a (nodeAt m a k)) u.mem f.mem ∧
      ∃ trace, tr = (u.rip, (⟨.call (.rel d), 5⟩ : Instr)) :: trace ∧ trace.length = n ∧
        Exec (cenvS e ⟨.call (.rel d), 5⟩ u (MerkleTight.bS (mcS ⟨.call (.rel d), 5⟩ u) (stArgs a lv w (rgN e) (nodeAt m a k) i s)))
          f (project (cenvS e ⟨.call (.rel d), 5⟩ u (MerkleTight.bS (mcS ⟨.call (.rel d), 5⟩ u) (stArgs a lv w (rgN e) (nodeAt m a k) i s)))
            f trace) ∧
        (Machine.machine subtree_root Sub.args MerkleTight.bS Ssz.Contract.SubtreeRoot.readable
          Ssz.Contract.SubtreeRoot.writable).admissible
          (cenvS e ⟨.call (.rel d), 5⟩ u (MerkleTight.bS (mcS ⟨.call (.rel d), 5⟩ u) (stArgs a lv w (rgN e) (nodeAt m a k) i s)))
          (mcS ⟨.call (.rel d), 5⟩ u) (stArgs a lv w (rgN e) (nodeAt m a k) i s) ∧
        Ssz.Contract.SubtreeRoot.entry (mcS ⟨.call (.rel d), 5⟩ u) (stArgs a lv w (rgN e) (nodeAt m a k) i s) ∧
        MerkleTight.bS (mcS ⟨.call (.rel d), 5⟩ u) (stArgs a lv w (rgN e) (nodeAt m a k) i s) ≤ 4048 ∧
        Inv e m a (X86.step ⟨.call (.rel d), 5⟩ u).mem ∧
        Frame.SlotAgree m (mcS ⟨.call (.rel d), 5⟩ u) a.type i s ∧
        (X86.step ⟨.call (.rel d), 5⟩ u).mem.readSize .q (nv (rgN e)) = nv lo ∧
        (X86.step ⟨.call (.rel d), 5⟩ u).mem.readSize .q (nv (rgN e + 8)) = nv dp := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have r := h.room
  have sp := h.sp_toNat
  have al := h.aligned
  have st := h.callS_step_eq u c tgt
  obtain ⟨_, _, _, ⟨b8, b24, bF⟩, apBS, _⟩ := h.entry
  unfold Fits at bF
  have bg := c.big
  have kl := c.kLt
  obtain ⟨lo', wq, we⟩ := st_fit c.st
  have hn : nodeAt m a k = a.branch + 24 + 32 * (dOf m a - 1 - k) := rfl
  have oLo : a.branch + 24 ≤ nodeAt m a k := by omega
  have oHi : nodeAt m a k + 32 ≤ a.branch + branchSize m a.branch := by
    rw [hn]
    have : 32 * (dOf m a - 1 - k) + 32 ≤ 32 * dOf m a := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ (by omega)
    omega
  have mod_w : SameOff (ScrMod e m a) u.mem (X86.step ⟨.call (.rel d), 5⟩ u).mem := fun p hp => by
    by_cases q' : (e.cpu.regs.get .rsp).toNat - 192 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 184
    · exact absurd (Or.inr ⟨h.stack_frame p (by omega) (by omega), by omega⟩) hp
    · exact h.mcS_eq u c tgt p (by omega)
  have inv1 : Inv e m a (X86.step ⟨.call (.rel d), 5⟩ u).mem := h.inv_frame hb c.inv mod_w
  have hs := h.bp_setup hb inv1
  have offS : ∀ x n, x + n ≤ 2 ^ 64 → (∀ t < n, writable m a (nv (x + t))) →
      SameBytes (fun p => u.mem.read p) (mcS ⟨.call (.rel d), 5⟩ u) x n := fun x n hx hw t ht =>
    h.mcS_off u c tgt _ (h.writable_not_stack (hw t ht))
  have lvSame : SameBytes (fun p => u.mem.read p) (mcS ⟨.call (.rel d), 5⟩ u) lv 80 :=
    offS lv 80 (by omega) (fun t ht => h.scr_w _ (by omega) (by omega))
  have wg := LevelState.work_ge h.entry c.st
  have st1 : LevelState m (mcS ⟨.call (.rel d), 5⟩ u) a lv w i s := state_same c.st lvSame
    (offS w 8 (by omega) (fun t ht => h.scr_w _ (by omega) (by omega)))
  obtain ⟨_, _, _, _, fd, _, _⟩ := SubtreeContract.walkOf_same _ _ _ st1.level.2
  have dpl : dp < 2 ^ 64 := by
    have : (levelAt (mcS ⟨.call (.rel d), 5⟩ u) lv).depth < 2 ^ 64 :=
      Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
    calc dp ≤ (refL m a i s).depth := c.dpLe
      _ = (levelAt (mcS ⟨.call (.rel d), 5⟩ u) lv).depth := fd.symm
      _ < 2 ^ 64 := this
  have rg : rgN e = (e.cpu.regs.get .rsp).toNat - 184 + 32 := rfl
  have wordAt (t : Nat) (ht : t + 8 ≤ 184) :
      (X86.step ⟨.call (.rel d), 5⟩ u).mem.readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 184 + t)) =
        u.mem.readSize .q (nv ((e.cpu.regs.get .rsp).toNat - 184 + t)) := by
    rw [← h.sp_add t (by omega)]; exact h.frame_word mod_w t ht
  have loR : (X86.step ⟨.call (.rel d), 5⟩ u).mem.readSize .q (nv (rgN e)) = nv lo := by
    rw [rg, wordAt 32 (by omega)]; exact c.loW
  have dpR : (X86.step ⟨.call (.rel d), 5⟩ u).mem.readSize .q (nv (rgN e + 8)) = nv dp := by
    rw [rg, show (e.cpu.regs.get .rsp).toNat - 184 + 32 + 8 = (e.cpu.regs.get .rsp).toNat - 184 + 40 by omega,
      wordAt 40 (by omega), show (e.cpu.regs.get .rsp).toNat - 184 + 40 = rgN e + 8 by omega]
    exact c.dpW
  have rStack : ∀ t < 16, stack e (nv (rgN e + t)) := fun t ht =>
    h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega)
  have ro : RangeOut m (mcS ⟨.call (.rel d), 5⟩ u) a lv (rgN e) (nodeAt m a k) lo dp := {
    r8 := by omega
    rFits := by unfold Fits; omega
    rScratch := ssz_hash_tree_root.apart_of _ 16 _ _ (by decide) (by omega) (by omega) (by omega) (stack e) (writable m a)
      rStack (fun t ht => h.scr_w _ (by omega) (by omega)) (fun p st w => h.writable_not_stack w st)
    rBranch := ssz_hash_tree_root.apart_of _ 16 _ _ (by decide) (by omega) (by omega) (by omega) (stack e) (writable m a)
      rStack (fun t ht => Or.inl (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega))
      (fun p st w => h.writable_not_stack w st)
    loH := ⟨c.lof, ssz_hash_tree_root.u64_of_read _ _ _ (by omega) c.lof loR⟩
    dpH := ⟨dpl, ssz_hash_tree_root.u64_of_read _ _ _ (by omega) dpl dpR⟩
    dpLe := by rw [fd]; exact c.dpLe
    loAligned := c.loAl
    o8 := by omega
    oLo := oLo
    oHi := oHi }
  have zal := h.zero_aligned hb inv1
  obtain ⟨ent, res, incl, inclW⟩ := CallSite.BuildProofCall.subtreeRoot_call h.entry hs hb st1 ro zal
  have F := CallSite.BuildProofCall.facts h.entry hs
  generalize hB : MerkleTight.bS (mcS ⟨.call (.rel d), 5⟩ u) (stArgs a lv w (rgN e) (nodeAt m a k) i s) = b
  have bl : b ≤ 4048 := by
    have q := (Ssz.Proofs.Reference.CallSite.Bounds.sub_extra ent).2.2.2
    have h12 : Builder.maxLevels = 12 := rfl
    have q' : lvS (mcS ⟨.call (.rel d), 5⟩ u) (stArgs a lv w (rgN e) (nodeAt m a k) i s) ≤ 12 := by
      unfold lvS; rw [← h12]; exact q
    rw [← hB]; unfold MerkleTight.bS; omega
  have eq := MerkleTight.sub _ _ ent
  have hzero := h.zero_word hb inv1
  have ze := ssz_hash_tree_root.zero_end
  have zcode : ∀ p, Within (ctxZero (mcS ⟨.call (.rel d), 5⟩ u) (ctxOf a)) (65 * 32) p → code e.link p := by
    intro p hp
    rw [hzero] at hp
    unfold Within at hp
    left
    rw [BitVec.toNat_sub]
    have bl := e.link.base.isLt
    rw [show 2 ^ 64 - e.link.base.toNat + p.toNat = (p.toNat - e.link.base.toNat) + 2 ^ 64 by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  have rgStack : ∀ p, Within (rgN e) 16 p → stack e p := fun p q' => by
    unfold Within at q'; exact h.stack_frame p (by omega) (by omega)
  have rdOk : ∀ p, Ssz.Contract.SubtreeRoot.readable (mcS ⟨.call (.rel d), 5⟩ u)
      (stArgs a lv w (rgN e) (nodeAt m a k) i s) p →
      readable m a p ∨ writable m a p ∨ Within (rgN e) 16 p ∨ code e.link p := by
    intro p hp
    rcases incl p hp with q' | q' | q' | q'
    · exact Or.inl q'
    · exact Or.inr (Or.inl q')
    · exact Or.inr (Or.inr (Or.inl q'))
    · exact Or.inr (Or.inr (Or.inr (zcode p q')))
  have g (r' : GPR) (hq : r' ≠ .rsp) : (cenvS e ⟨.call (.rel d), 5⟩ u b).cpu.regs.get r' = u.regs.get r' := by
    show (X86.step _ u).regs.get r' = _; rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hq)]
  have code_same : ∀ p, code e.link p → (X86.step ⟨.call (.rel d), 5⟩ u).mem.read p = e.cpu.mem.read p :=
    fun p hc => h.code_same inv1 p hc
  have adm : Admissible subtree_root (Sub.args (stArgs a lv w (rgN e) (nodeAt m a k) i s))
      (Ssz.Contract.SubtreeRoot.readable (mcS ⟨.call (.rel d), 5⟩ u) (stArgs a lv w (rgN e) (nodeAt m a k) i s))
      (Ssz.Contract.SubtreeRoot.writable (mcS ⟨.call (.rel d), 5⟩ u) (stArgs a lv w (rgN e) (nodeAt m a k) i s))
      (cenvS e ⟨.call (.rel d), 5⟩ u b) (mcS ⟨.call (.rel d), 5⟩ u) := by
    exact {
      valid := h.adm.valid
      loaded := ssz_child_level.loaded_frame h.adm.loaded code_same
      live := by show (X86.step _ u).ms = none; rw [st]; exact c.live
      pc := by show (X86.step _ u).rip = _; rw [st]; rfl
      memory := fun _ => rfl
      argCount := by simp [Sub.args]
      argFit := by
        have sc : scrCtx = 96 := rfl
        intro x hx
        simp only [Sub.args, stArgs, ctxOf, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with q' | q' | q' | q' | q' <;> rw [q'] <;> omega
      argValues := by
        intro t ht
        match t, ht with
        | 0, _ => show (cenvS e _ u b).cpu.regs.get .rdi = nv (a.scratch + scrCtx); rw [g _ (by decide), c.rdi]; rfl
        | 1, _ => show (cenvS e _ u b).cpu.regs.get .rsi = nv lv; rw [g _ (by decide), c.rsi]
        | 2, _ => show (cenvS e _ u b).cpu.regs.get .rdx = nv (rgN e); rw [g _ (by decide), c.rdx]
        | 3, _ => show (cenvS e _ u b).cpu.regs.get .rcx = nv w; rw [g _ (by decide), c.rcx]
        | 4, _ => show (cenvS e _ u b).cpu.regs.get .r8 = nv (nodeAt m a k); rw [g _ (by decide), c.r8]
      direction := by show (X86.step _ u).flags.df = false; rw [st]; exact c.df
      aligned := by rw [h.cenvS_rsp u c tgt, toNat_ofNat_lt (by omega)]; omega
      stackFits := by rw [h.cenvS_rsp u c tgt, toNat_ofNat_lt (by omega)]; show b ≤ _ ∧ _; omega
      returnCanonical := by
        show canonical ((X86.step _ u).mem.readSize .q ((X86.step _ u).regs.get .rsp)) = true
        rw [st]; simp only [Regs.get_set_same]; rw [load_store]
        exact pcOf_canonical bp member e.link h.adm.valid _ (by rw [size_eq]; omega)
      stackApart := by
        intro p hp
        have cs' := h.cstackS_sub u c tgt b bl p hp
        have pr := (h.cstackS_iff u c tgt b bl p).mp hp
        refine ⟨(h.adm.stackApart p cs').1, fun rd => ?_, fun wr => h.writable_not_stack (inclW p wr) cs'⟩
        rcases rdOk p rd with q' | q' | q' | q'
        · exact h.readable_not_stack q' cs'
        · exact h.writable_not_stack q' cs'
        · unfold Within at q'; omega
        · exact h.code_not_stack q' cs'
      dataApart := fun p wr hc => h.adm.dataApart p (inclW p wr) hc
      codePerm := h.adm.codePerm
      stackPerm := fun p hp => h.adm.stackPerm p (h.cstackS_sub u c tgt b bl p hp)
      readPerm := fun p rd => by
        rcases rdOk p rd with q' | q' | q' | q'
        · exact h.adm.readPerm p q'
        · exact (h.adm.writePerm p q').1
        · exact (h.adm.stackPerm p (rgStack p q')).1
        · exact (h.adm.codePerm p q').1
      writePerm := fun p hp => h.adm.writePerm p (inclW p hp) }
  have text0 : TextLoaded e.link u.mem := h.inv_text c.inv
  have fetched := fetch_listed bp member e.link j _ l u c.rip c.live text0
  have ra : (cenvS e ⟨.call (.rel d), 5⟩ u b).cpu.mem.readSize .q ((cenvS e ⟨.call (.rel d), 5⟩ u b).cpu.regs.get .rsp) =
      pcAt e.link (j + 5) := by
    show (X86.step _ u).mem.readSize .q ((X86.step _ u).regs.get .rsp) = _
    rw [st]; simp only [Regs.get_set_same]; exact load_store _ _ _
  have notRet : ∀ t : Cpu, t.rip = (cenvS e ⟨.call (.rel d), 5⟩ u b).cpu.mem.readSize .q
      ((cenvS e ⟨.call (.rel d), 5⟩ u b).cpu.regs.get .rsp) →
      TextLoaded e.link t.mem → ∀ j', fetchLinked e.link t = some j' → Crypto.X86_64.isReturn j' = false := by
    intro t tr tt j' fj
    have f2 := fetch_listed bp member e.link (j + 5) _ ln {t with ms := none} (tr.trans ra) rfl tt
    have e2 : fetchLinked e.link t = fetchLinked e.link {t with ms := none} := rfl
    rw [e2, f2] at fj
    cases fj; rfl
  have sp192 : SP e - 8 = nv ((e.cpu.regs.get .rsp).toNat - 192) := by
    unfold SP; rw [← h.rsp_sub 184 (by omega), ← h.rsp_sub 192 (by omega)]; bv_omega
  have hR : ((cenvS e ⟨.call (.rel d), 5⟩ u b).cpu.regs.get .rsp).toNat + 8 + 192 = (e.cpu.regs.get .rsp).toNat + 8 := by
    rw [h.cenvS_rsp u c tgt, toNat_ofNat_lt (by omega)]; omega
  have hcn : callName e.link u ⟨.call (.rel d), 5⟩ = some "ssz_subtree_root" := by
    simp only [callName]
    rw [c.rip, tgt, ssz_level_root.calleeName_st e.link h.adm.valid]
  obtain ⟨trace, f, run, Pc, hr, ex, G, R, fl', ft⟩ := call_piece (N := 4240) (Al := Allowed e m a) (C := CallOk)
    (spec := withBound Ssz.Contract.SubtreeRoot.spec MerkleTight.bS) eq c.live fetched rfl
    (cenvS e ⟨.call (.rel d), 5⟩ u b) rfl rfl ⟨adm, hB.symm⟩ notRet
    (by rw [accessOf_call])
    (fun t ht => by
      rw [c.rsp, sp192, nv_add, toNat_ofNat_lt (by omega)]
      exact h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega))
    (by rw [c.rsp, h.depth_sp]; omega)
    (h.cstackS_sub u c tgt b bl) (by show MerkleTight.bS _ _ ≤ b; rw [hB])
    (depC_of hR (by rw [h.cenvS_rsp u c tgt, toNat_ofNat_lt (by omega)]; show b ≤ _; omega)
      (by show 192 + b ≤ 4240; omega) r.2)
    (fun p hp ns => by
      show readable m a p ∨ writable m a p ∨ code e.link p
      rcases rdOk p hp with q' | q' | q' | q'
      · exact Or.inl q'
      · exact Or.inr (Or.inl q')
      · exact absurd (rgStack p q') ns
      · exact Or.inr (Or.inr q'))
    (fun p hp _ => ⟨inclW p hp, Or.inr (Or.inl (inclW p hp))⟩)
    (fun c' hc => by rw [hcn] at hc; cases hc; show _ ∈ spec.callees; simp [spec])
    (fun c' hc => (show (withBound Ssz.Contract.SubtreeRoot.spec MerkleTight.bS).callees ⊆ spec.callees by decide) hc)
  have stepsle : trace.length ≤ subS (levelsOf (descriptorAt m a.type) i) := by
    have := G.steps; rw [hr] at this
    have e1 : sbS (mcS ⟨.call (.rel d), 5⟩ u) (stArgs a lv w (rgN e) (nodeAt m a k) i s) =
        subS (levelsOf (descriptorAt m a.type) i) := by
      unfold sbS lvS
      rw [show Ssz.Contract.SubtreeRoot.D (mcS ⟨.call (.rel d), 5⟩ u) (stArgs a lv w (rgN e) (nodeAt m a k) i s) =
        descriptorAt (mcS ⟨.call (.rel d), 5⟩ u) a.type from rfl,
        show (stArgs a lv w (rgN e) (nodeAt m a k) i s).node = i from rfl, levelsOf_same F.same]
    rw [← e1]; exact this
  have unch : ∀ p, ¬Ssz.Contract.SubtreeRoot.writable (mcS ⟨.call (.rel d), 5⟩ u)
      (stArgs a lv w (rgN e) (nodeAt m a k) i s) p → ¬(stack e p ∧ p.toNat < (SP e).toNat) →
      f.mem.read p = u.mem.read p := by
    intro p n1 n3
    have := G.unchanged p n1 (fun q' => n3 (by
      have := (h.cstackS_iff u c tgt b bl p).mp q'
      exact ⟨h.cstackS_sub u c tgt b bl p q', by omega⟩))
    rw [hr] at this
    refine this.trans (h.mcS_eq u c tgt p ?_)
    exact (by
      by_contra q'
      exact n3 ⟨h.stack_frame p (by omega) (by omega), by omega⟩)
  have shaEq : ctxSha (mcS ⟨.call (.rel d), 5⟩ u) (ctxOf a) = a.scratch + scrSha := hs.sha
  have mod : SameOff (SubMod e m a (nodeAt m a k)) u.mem f.mem := by
    intro p hp
    apply unch
    · intro q'
      rcases q' with q' | q' | q' | q'
      · exact hp (Or.inr (Or.inl q'))
      · have := st1.wEnd
        have q2 : Within w (workSize (mcS ⟨.call (.rel d), 5⟩ u) w) p := q'
        exact hp (Or.inl (Or.inl (by unfold Within at q2 ⊢; omega)))
      · have q2 : Within (lv + 64) 16 p := q'
        exact hp (Or.inl (Or.inl (by unfold Within at q2 ⊢; omega)))
      · unfold Ssz.Contract.L0.shaInput at q'
        rw [show Ssz.Contract.SubtreeRoot.Args.ctx (stArgs a lv w (rgN e) (nodeAt m a k) i s) = ctxOf a from rfl,
          shaEq] at q'
        exact hp (Or.inr (Or.inr (by unfold Within at q' ⊢; unfold scrSha at q'; omega)))
    · exact fun q' => hp (Or.inl (Or.inr q'))
  have gr (r' : GPR) (hq : r' ∈ calleeSaved) (v : Val) (hv : u.regs.get r' = v) : f.regs.get r' = v := by
    rw [R.2.2.1 r' hq]
    have : r' ≠ .rsp := by intro c'; subst c'; simp [calleeSaved] at hq
    rw [g r' this, hv]
  have gres := G.result
  rw [hr] at gres
  obtain ⟨_, hroot, hwalk, hws⟩ := res _ _ gres
  have hws' : workSize (fun p => f.mem.read p) w = workSize (mcS ⟨.call (.rel d), 5⟩ u) w := hws
  have hroot' : rootAt (fun p => f.mem.read p) (nodeAt m a k) = sibRoot m a i s lo dp := hroot
  have st2 : LevelState m (fun p => f.mem.read p) a lv w i s :=
    ⟨st1.lvLo, st1.wEq, st1.w8, by rw [hws']; exact st1.wEnd, by rw [hws']; exact st1.need, ⟨st1.level.1, hwalk⟩,
      st1.sub, st1.lev⟩
  have inv2 : Inv e m a f.mem := h.inv_sub hb _ oLo oHi c.inv mod
  have hA := CallSite.BuildProofCall.slotAgree h.entry hs st1.level.1 st1.sub
  refine ⟨_, f, trace.length, stepsle, Pc, ⟨fl', R.2.2.2, ?_,
    gr .rbx (by simp [calleeSaved]) _ c.rbx, gr .rbp (by simp [calleeSaved]) _ c.rbp,
    gr .r15 (by simp [calleeSaved]) _ c.r15, gr .r12 (by simp [calleeSaved]) _ c.r12,
    gr .r13 (by simp [calleeSaved]) _ c.r13, gr .r14 (by simp [calleeSaved]) _ c.r14, inv2,
    by rw [show (0x38 : Val) = BitVec.ofNat 64 56 from rfl, h.sub_word hb _ oLo oHi mod 56 (by omega)]; exact c.pass,
    fun _ => ⟨(h.sub_branch_word hb _ mod _ (by omega) (Or.inl (by omega)) (by omega)).trans c.head.1,
      (h.sub_branch_word hb _ mod _ (by omega) (Or.inl (by omega)) (by omega)).trans c.head.2⟩,
    st2, by omega, fun _ => by simp [c.len],
    fun _ => h.sub_written hb c.kLt c.big mod c.len c.nodes _ hroot'⟩, by rw [R.1, ra], ft, mod,
    trace, rfl, rfl, by rw [hr] at ex; exact ex, ⟨adm, hB.symm⟩, ent, bl, inv1, hA, loR, dpR⟩
  rw [R.2.1, h.cenvS_rsp u c tgt]; unfold SP; rw [nv_add]
  exact congrArg nv (by show (e.cpu.regs.get .rsp).toNat - 192 + 8 = _; omega)

end Setup

end Ssz.X86_64.ssz_build_proof
