import SszProofs.RISCV64.ssz_progressive_root.HashCall

/-! `ssz_progressive_root` loop 2, one turn up to the branch: the setup, the call of
`ssz_subtree_root` (`afterSub`, from its `EqualAt`) and the call of `ssz_hash_pair`. -/

set_option maxRecDepth 100000

namespace Ssz.RISCV64.ssz_progressive_root

open Crypto.RISCV64
open Ssz.Contract.ProgressiveRoot
open Ssz.Layout
open Ssz.Contract.L0 (SpineStart)
open Ssz.Reference (spineLo subtreeWith hashPair)
open Ssz.RISCV64 (localAt routineBase)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_progressive_root.Listed
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg)
open Ssz.Proofs.Reference.Frame (AgreeOn within_addr)
open Ssz.Proofs.Reference.CallSite.ProgressiveCall (stArgs subtreeRoot_call)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

set_option maxHeartbeats 3200000 in
/-- **The sub call of a turn**: from the loop head to the state after the call. -/
theorem afterSub (ent : entry m a) (adm : Adm b e m a) (hb : 144 ≤ b) {bS : Nat} (hbS : bS + 144 ≤ b)
    {sbS : Bytes → Ssz.Contract.SubtreeRoot.Args → Nat} {KS : Nat}
    (hKS : ∀ mc r t, AgreeOn (descriptorBytes m a.desc) m mc → sbS mc (stArgs a r t) ≤ KS)
    (eqS : ∀ mc r t, Ssz.Contract.SubtreeRoot.entry mc (stArgs a r t) → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbS (Sub.machine bS) mc (stArgs a r t))
    {lo d k : Nat} {acc : ByteArray} {u : CPU} (h : AtF b e m a lo d k acc u) :
    ∃ v A n cs, Seg e.base e.cpu.mem u 0 v 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧ n ≤ 8 + KS ∧
      (∀ c ∈ cs, c ∈ spec.callees) ∧ AtR b e m a lo d acc v := by
  have F := facts ent adm
  have big : 144 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  obtain ⟨s, A1, g1, q1, hJ, hkp⟩ := foldSetup ent adm hb h
  have lo64 : lo < 2 ^ 64 := by have := h.inv.2.2.1; have := F.cntLt; omega
  have k32 := Ssz.Reference.level_le_32 F.cntLt (show spineLo k < cnt m a by rw [← h.inv.2.1]; exact h.inv.2.2.1)
  have d64 : d < 2 ^ 64 := by have := h.inv.1; omega
  have hsp : SpineStart lo d := ⟨k, k32, h.inv.1, h.inv.2.1⟩
  have hS := subSetup ent adm hb hJ hsp lo64 d64
  obtain ⟨entL, resL, -, hWr⟩ := subtreeRoot_call ent hS
  have hag : AgreeOn (descriptorBytes m a.desc) m (fun p => s.mem.read8 p) :=
    agreeOf adm hJ.mem.chg _ (fun p hp => Or.inl (Or.inl hp)) (fun p hp => notW ent (Or.inl hp))
  have eqS' := eqS (fun p => s.mem.read8 p) _ _ entL hag
  obtain ⟨out, A2, n2, cs2, g2, q2, hn2, hc2, P⟩ := callSub ent adm hb hbS hJ hsp lo64 d64 eqS'
  have hk : sbS (fun p => s.mem.read8 p) (subArgs e a) ≤ KS :=
    hKS (fun p => s.mem.read8 p) (sp1 e).toNat ((sp1 e).toNat + 16) hag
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
  refine ⟨out, A1 ++ A2, 7 + n2, [] ++ cs2, g1.trans g2,
    fun y hy => (List.mem_append.mp hy).elim (q1 y) (q2 y), by omega, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro c hc; rw [List.nil_append] at hc; exact hc2 c hc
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

/-- **One turn up to the branch**: sub call and hash. -/
theorem iter (ent : entry m a) (adm : Adm b e m a) (hb : 144 ≤ b) {bS : Nat} (hbS : bS + 144 ≤ b)
    (hbh : ssz_hash_pair.bound + 144 ≤ b)
    {sbS : Bytes → Ssz.Contract.SubtreeRoot.Args → Nat} {KS : Nat}
    (hKS : ∀ mc r t, AgreeOn (descriptorBytes m a.desc) m mc → sbS mc (stArgs a r t) ≤ KS)
    (eqS : ∀ mc r t, Ssz.Contract.SubtreeRoot.entry mc (stArgs a r t) → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbS (Sub.machine bS) mc (stArgs a r t))
    {lo d k : Nat} {acc : ByteArray} {u : CPU} (h : AtF b e m a lo d k acc u) :
    ∃ v A n cs, Seg e.base e.cpu.mem u 0 v 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      n ≤ 13 + KS + ssz_hash_pair.steps ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧
      AtB b e m a lo d (hashPair (subtreeWith (leafF m a) (cnt m a) lo d) acc) v := by
  obtain ⟨v, A1, n1, cs1, g1, q1, hn1, hc1, h1⟩ := afterSub ent adm hb hbS hKS eqS h
  obtain ⟨w, A2, n2, cs2, g2, q2, hn2, hc2, h2⟩ := hashStep ent adm hb hbh h1
  exact ⟨w, A1 ++ A2, n1 + n2, cs1 ++ cs2, g1.trans g2,
    fun y hy => (List.mem_append.mp hy).elim (q1 y) (q2 y), by omega,
    fun c hc => (List.mem_append.mp hc).elim (hc1 c) (hc2 c), h2⟩

end

end Ssz.RISCV64.ssz_progressive_root
