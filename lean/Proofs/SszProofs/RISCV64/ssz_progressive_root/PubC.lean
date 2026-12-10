import SszProofs.RISCV64.ssz_progressive_root.PubB

/-! `ssz_progressive_root`, one turn of the second loop for the two-run proof: `afterSubT` (setup
and the call of `ssz_subtree_root`, with the callee's entry, run and trace) and `hashStepT` (the
moves and the call of `ssz_hash_pair`, with the callee's run and trace). Copies of `afterSub` and
`hashStep` that keep the traces. -/

set_option maxRecDepth 100000

namespace Ssz.RISCV64.ssz_progressive_root

open Crypto.RISCV64
open Ssz.Contract.ProgressiveRoot
open Ssz.Layout
open Ssz.Contract.L0 (SpineStart)
open Ssz.Reference (spineLo subtreeWith hashPair)
open Ssz.RISCV64 (localAt routineBase Event runCall)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_progressive_root.Listed
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.MachineL (EqualAt Admissible)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg)
open Ssz.Proofs.Reference.Frame (AgreeOn within_addr ctx_fields_frame)
open Ssz.Proofs.Reference.CallSite.ProgressiveCall (stArgs subtreeRoot_call HashSetup hpArgs hashPair_call)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

set_option maxHeartbeats 3200000 in
/-- **Setup and sub call of a turn**, with the callee's data. -/
theorem afterSubT (ent : entry m a) (adm : Adm b e m a) (hb : 144 ≤ b) {bS : Nat} (hbS : bS + 144 ≤ b)
    {sbS : Bytes → Ssz.Contract.SubtreeRoot.Args → Nat}
    (eqS : ∀ mc r t, Ssz.Contract.SubtreeRoot.entry mc (stArgs a r t) → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbS (Sub.machine bS) mc (stArgs a r t))
    {lo d k : Nat} {acc : ByteArray} {u : CPU} (h : AtF b e m a lo d k acc u) :
    ∃ (s v : CPU) (ec : Env) (tr : List Event),
      Seg e.base e.cpu.mem u 0 s 0 (foldSetup_x_A (e := e)) 7 [] ∧ AtJ b e m a lo d s ∧
      (∀ p, ¬Machine.stack b e p → s.mem.read8 p = u.mem.read8 p) ∧
      ec.base = e.base ∧ ec.cpu.reg 2 = sp1 e ∧
      Admissible Image.ssz_subtree_root (Sub.args (subArgs e a)) bS
        (Ssz.Contract.SubtreeRoot.spec.readable (fun p => s.mem.read8 p) (subArgs e a))
        (Ssz.Contract.SubtreeRoot.spec.writable (fun p => s.mem.read8 p) (subArgs e a)) ec (fun p => s.mem.read8 p) ∧
      Ssz.Contract.SubtreeRoot.entry (fun p => s.mem.read8 p) (subArgs e a) ∧
      AgreeOn (descriptorBytes m a.desc) m (fun p => s.mem.read8 p) ∧
      runCall e.base ec.cpu 0 tr.length = some (v, tr) ∧
      Seg e.base e.cpu.mem s 0 v 0 ([.fetch s.pc 4] ++ Machine.accesses tr) (1 + tr.length)
        (Machine.calleeName e.base (routineBase e.base Image.ssz_subtree_root) :: Machine.calls e.base tr) ∧
      AtR b e m a lo d acc v := by
  have F := facts ent adm
  have big : 144 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  obtain ⟨s, g1, -, hJ, hkp⟩ := foldSetup_x ent adm hb h
  have lo64 : lo < 2 ^ 64 := by have := h.inv.2.2.1; have := F.cntLt; omega
  have k32 := Ssz.Reference.level_le_32 F.cntLt (show spineLo k < cnt m a by rw [← h.inv.2.1]; exact h.inv.2.2.1)
  have d64 : d < 2 ^ 64 := by have := h.inv.1; omega
  have hsp : SpineStart lo d := ⟨k, k32, h.inv.1, h.inv.2.1⟩
  have hS := subSetup ent adm hb hJ hsp lo64 d64
  obtain ⟨entL, resL, hRd, hWr⟩ := subtreeRoot_call ent hS
  have hag : AgreeOn (descriptorBytes m a.desc) m (fun p => s.mem.read8 p) :=
    agreeOf adm hJ.mem.chg _ (fun p hp => Or.inl (Or.inl hp)) (fun p hp => notW ent (Or.inl hp))
  have eqS' := eqS (fun p => s.mem.read8 p) _ _ entL hag
  obtain ⟨sf1, sf2, sf3⟩ := sp_facts ent adm hb
  have e16 : ofN ((sp1 e).toNat + 16) = sp1 e + 0x10 := by rw [BitVec.ofNat_add, sp1_v]; rfl
  obtain ⟨out, ec, trace, hec, heb, admc, hrun, seg, -, -, -, P⟩ := callStepF eqS' adm hJ.mem.auth hJ.pc at_7e (by imgP)
    (by decide) (by decide) (fun _ => rfl) hJ.mem.chg (hJ.regs.sp.trans sp1_eq) hbS (by decide)
    (argRegs5 hJ.r10 hJ.r11 (hJ.r12.trans sp1_v.symm) hJ.r13 (hJ.r14.trans e16.symm))
    (fit_sub ent adm hb) (by simp only [Sub.args, List.length_cons, List.length_nil]; omega)
    (fun p hp => by
      rcases hRd p hp with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr (frameT adm hb (T := (sp1 e).toNat) (n := 16) (by omega) (by omega) h')))
    (fun p hp => by
      rcases hWr p hp with h' | h'
      · exact Or.inl h'
      · exact Or.inr (frameT adm hb (T := (sp1 e).toNat + 16) (n := 32) (by omega) (by omega) h'))
  have nsOut : ∀ p, Within a.out 32 p →
      ¬Ssz.Contract.SubtreeRoot.writable (fun q => s.mem.read8 q) (subArgs e a) p :=
    fun p hp => sub_nw_out ent adm hb hJ.mem hp
  have sb : SameBytes (fun p => u.mem.read8 p) (fun p => out.mem.read8 p) a.out 32 := by
    intro i hi
    have hp : Within a.out 32 (addr (a.out + i)) := within_addr _ _ _ hi (by have := F.oF; omega)
    have ns : ¬Machine.stack b e (addr (a.out + i)) := wr_notStack adm (Or.inl hp)
    show out.mem.read8 _ = u.mem.read8 _
    rw [P.keep _ (nsOut _ hp) (fun hcs => ns (cstack_stack hbS hcs))]
    show s.mem.read8 _ = _
    exact hkp _ ns
  refine ⟨s, out, ec, trace, g1, hJ, hkp, heb, ?_, admc, entL, hag, hrun, seg, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hec, jal_reg' _ _ (by decide) (by decide)]; exact hJ.regs.sp
  · rw [P.pc, hJ.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  · exact Regs8.post hJ.regs P.sp P.saved
  · rw [P.saved 19 (by decide)]; exact hJ.s3
  · rw [P.saved 20 (by decide)]; exact hJ.s4
  · refine memOk_fr adm hb hJ.mem P.auth P.chg ?_ (resL _ _ P.res).2.2.1 (resL _ _ P.res).2.2.2
    intro k hk' i hi
    exact P.fkeep _ (slot_frame big hk' hi) (fun hw => by
      rcases hWr _ hw with h' | h'
      · exact wr_notStack adm h' (frame_stack' hb (slot_frame big hk' hi))
      · exact slot_not_t adm hb hk' hi h')
  · exact (resL _ _ P.res).2.1
  · exact (Ssz.Proofs.Reference.Frame.rootAt_same sb).trans h.out

set_option maxHeartbeats 3200000 in
/-- **Moves and hash call of a turn**, with the callee's data. -/
theorem hashStepT (ent : entry m a) (adm : Adm b e m a) (hb : 144 ≤ b) (hbh : ssz_hash_pair.bound + 144 ≤ b)
    {lo d : Nat} {acc : ByteArray} {u : CPU} (h : AtR b e m a lo d acc u) :
    ∃ (s3 w : CPU) (ec : Env) (tr : List Event),
      ec.base = e.base ∧ ec.cpu.reg 2 = sp1 e ∧
      ssz_hash_pair.Adm ec (fun p => s3.mem.read8 p) (hpArgs a ((sp1 e).toNat + 16)) ∧
      Ssz.Contract.HashPair.entry (fun p => s3.mem.read8 p) (hpArgs a ((sp1 e).toNat + 16)) ∧
      ctxSha (fun p => s3.mem.read8 p) a.ctx = ctxSha m a.ctx ∧
      runCall e.base ec.cpu 0 tr.length = some (w, tr) ∧
      Seg e.base e.cpu.mem u 0 w 0 (hashMoves_x_A (e := e) ++ ([.fetch (e.base + ofN 0x70a) 4] ++ Machine.accesses tr))
        (4 + (1 + tr.length))
        ([] ++ (Machine.calleeName e.base (routineBase e.base Image.ssz_hash_pair) :: Machine.calls e.base tr)) ∧
      (∀ p, Within a.level 96 p → w.mem.read8 p = u.mem.read8 p) ∧
      AtB b e m a lo d (hashPair (subtreeWith (leafF m a) (cnt m a) lo d) acc) w := by
  have F := facts ent adm
  have big : 144 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  obtain ⟨sf1, sf2, sf3⟩ := sp_facts ent adm hb
  have R := hashMoves_x (u := u) (lo := lo) (d := d) adm hb
  have pl := placed_of_chg adm h.mem.auth h.mem.chg
  obtain ⟨s3, g3, st3⟩ := R.1 pl u (stOf h.pc (vF_holds h.regs h.s3 h.s4))
  have e3 : s3.mem = u.mem := by rw [st3.mem]; rfl
  have hm' : (fun p => s3.mem.read8 p) = fun p => u.mem.read8 p := by rw [e3]
  have L0 := l0agree ent adm h.mem.chg
  have hsha : ctxSha (fun p => u.mem.read8 p) a.ctx = ctxSha m a.ctx := (ctx_fields_frame L0.ctx).2.2.2.2.1
  have shF := ent.1.2.2.2.2.2.1.2.1
  unfold Fits at shF
  have HS : HashSetup m (fun p => s3.mem.read8 p) a ((sp1 e).toNat + 16) := by
    rw [hm']
    refine ⟨L0.ctx, L0.sha, ⟨by omega, by unfold Fits; omega⟩, ?_⟩
    exact rd_apartT adm hb (T := (sp1 e).toNat + 16) (n := 32) (X := ctxSha m a.ctx) (k := 88) (by omega) (by omega)
      (by omega) (by omega) (by omega) (fun p hp => Or.inl (Or.inl (Or.inr (Or.inr (Or.inl hp)))))
  obtain ⟨hE2, hres2, hRd2, hWr2⟩ := hashPair_call ent HS
  have eqH : EqualAt Ssz.Contract.HashPair.spec .riscv64 ssz_hash_pair.stepBound
      (MachineL.machine Image.ssz_hash_pair ssz_hash_pair.args ssz_hash_pair.bound
        Ssz.Contract.HashPair.spec.readable Ssz.Contract.HashPair.spec.writable)
      (fun p => s3.mem.read8 p) (hpArgs a ((sp1 e).toNat + 16)) :=
    (MachineL.equal_iff _ _ _ _).mp ssz_hash_pair.equal _ _ hE2
  have k10 : s3.reg 10 = ofN a.ctx := st3.known 10 _ rfl
  have k11 : s3.reg 11 = sp1 e + 0x10 := st3.known 11 _ rfl
  have k12 : s3.reg 12 = ofN a.out := st3.known 12 _ rfl
  have k13 : s3.reg 13 = ofN a.out := st3.known 13 _ rfl
  have k2 : s3.reg 2 = sp1 e := st3.known 2 _ rfl
  have e16 : ofN ((sp1 e).toNat + 16) = sp1 e + 0x10 := by rw [BitVec.ofNat_add, sp1_v]; rfl
  have cF := F.cF
  have oF := F.oF
  obtain ⟨out2, ec, trace, hec, heb, admc, hrun, seg, P2⟩ := callTrace eqH adm (LocalCallL.Auth.trans h.mem.auth st3.auth)
    st3.pc at_8a (by imgP) (by decide) (by decide) (fun _ => rfl)
    (by rw [e3]; exact h.mem.chg) (by rw [k2]; exact sp1_eq) hbh (by decide)
    (argRegs4 k10 (k11.trans e16.symm) k12 k13)
    (by
      intro y hy
      simp only [ssz_hash_pair.args, hpArgs, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with h' | h' | h' | h' <;> rw [h'] <;> omega)
    (by simp only [ssz_hash_pair.args, List.length_cons, List.length_nil]; omega)
    (fun p hp => by
      rcases hRd2 p hp with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (frameT adm hb (T := (sp1 e).toNat + 16) (n := 32) (by omega) (by omega) h')))
    hWr2
  have ent0 := ent
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11, h12, h13, -, -, h16, h17, h18, -, -, -, h22, -, -, -, -, -, -⟩ := ent
  obtain ⟨-, -, w3, -⟩ := h16
  obtain ⟨-, -, l3, -⟩ := h18
  have hsha' : ctxSha (fun p => s3.mem.read8 p) a.ctx = ctxSha m a.ctx := by rw [hm']; exact hsha
  have nsK : ∀ p, ¬Machine.stack b e p → ¬CStack e 144 ssz_hash_pair.bound p := fun p ns hcs =>
    ns (cstack_stack hbh hcs)
  have kp : ∀ p, ¬Ssz.Contract.HashPair.writable (fun p => s3.mem.read8 p) (hpArgs a ((sp1 e).toNat + 16)) p →
      ¬Machine.stack b e p → out2.mem.read8 p = u.mem.read8 p := by
    intro p hw hs
    rw [P2.keep p hw (nsK p hs)]
    show s3.mem.read8 p = _
    rw [e3]
  have lvK : ∀ p, Within a.level 96 p → out2.mem.read8 p = u.mem.read8 p := fun p hp =>
    kp p (hash_nw hsha' hp h13 l3) (rd_notStack adm (Or.inr (Or.inl hp)))
  refine ⟨s3, out2, ec, trace, heb, ?_, admc, hE2, hsha', hrun, ?_, lvK, ?_⟩
  · rw [hec, jal_reg' _ _ (by decide) (by decide)]; exact k2
  · have := (Seg.lift h.mem.auth g3).trans seg
    rw [st3.pc] at this
    exact this
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [P2.pc, st3.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
    · exact Regs8.post (u := s3) (Regs8.ofSt (l := [(19, ofN lo), (20, ofN d), (10, ofN a.ctx), (11, sp1 e + 0x10),
        (12, ofN a.out), (13, ofN a.out)]) st3 (by decide) (by decide) h.regs) P2.sp P2.saved
    · rw [P2.saved 19 (by decide)]; exact st3.known 19 _ rfl
    · rw [P2.saved 20 (by decide)]; exact st3.known 20 _ rfl
    · refine memOk_keep ent0 adm hb h.mem P2.auth P2.chg ?_ lvK ?_
      · intro k hk i hi
        refine (P2.fkeep _ (slot_frame big hk hi)).trans ?_
        show s3.mem.read8 _ = _
        rw [e3]
      · intro i hi
        have hw := work_in ent0 adm hi
        exact kp _ (hash_nw hsha' hw (apart_symm h11) w3) (wr_notStack adm (Or.inr (Or.inl hw)))
    · rw [(hres2 _ _ P2.res).2, hm', h.t, h.out]

end

end Ssz.RISCV64.ssz_progressive_root
