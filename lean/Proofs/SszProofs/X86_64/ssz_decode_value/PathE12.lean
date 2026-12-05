import SszProofs.X86_64.ssz_decode_value.PathE11

/-! Group (e) on x86-64, loop 52 after the call (offsets 1557 to 1585), the exit at 1491, and `ChildIn`.

- `childIn52`: in write mode the stores of every child result are stores of the walk.
- `Setup.l52_next`: 1557 `test %rax, %rax`, 1560 `jne 2131` (not taken), 1566 to 1585: the next
  entry (`L52` at `k + 1`).
- `Setup.l52_exit`: 1491 with no entry left: `cmpq $0`, `je 1994`: the continuation `J1967`. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_get_generalized_index (e_sub ne_logic imul_eq addRR_step stImm_step cmpMI_step testRR_step)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall elemStart)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall childFuel)

-- In write mode the stores of the child result of entry `k` are stores of the walk.
set_option maxHeartbeats 8000000 in
theorem childIn52 {m : Bytes} {a : Args} (he : entry m a) {r b : Nat} {stp : DState}
    (hP : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp)
    (hs : (nd m a).kind = kindVector ∨ (nd m a).kind = kindList)
    (hes : (el m a).sszSize ≠ 0) (h0 : scope m a ≠ 0) (hdiv : scope m a % (el m a).sszSize = 0)
    (hlen : cnt m a ≤ (nd m a).length) (hpw : peWalk m a r b stp) (k : Nat) (hk : k < cnt m a) (st : DState)
    (hpre : decFixedEntries (kid m a) (nd m a).element k stp.next (el m a).memSize b (el m a).sszSize
      (stF m a r b stp) = .ok st) :
    ChildIn m a (nd m a).element (tE m a b stp k) (el m a).sszSize st := by
  intro hw r' hkid p hp
  obtain ⟨fin, hfin, _⟩ := Ssz.Proofs.Reference.DecodeEntry3.walk_of_write m a he hw
  rw [← walk_eq] at hfin
  have hfin' := hfin
  rw [walk_step, hpw, pe_elems_fixed hes h0 hdiv hlen] at hfin'
  obtain ⟨stf, hstf, _, _⟩ := Ssz.Proofs.Reference.DecodeEntry2.finish_inv _ _ _ hfin'
  have hd : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok stf) := by rw [hpw, pe_elems_fixed hes h0 hdiv hlen]; exact congrArg _ hstf
  have hk1 : decFixedEntries (kid m a) (nd m a).element (k + 1) stp.next (el m a).memSize b (el m a).sszSize
      (stF m a r b stp) = .ok r' := by
    rw [Ssz.Proofs.Reference.DecodeWalk.fixedEntries_succ, hpre]; exact hkid
  have hg : ∀ s x s', (fun (st : DState) (k : Nat) => kid m a (nd m a).element
      ⟨stp.next + k * (el m a).memSize, b, formPlace⟩ (el m a).sszSize st) s x = .ok s' →
      ∃ ws, s'.writes = s.writes ++ ws := fun s x s' h' => kid_prefix h'
  have hfull : (List.range ((k + 1) + (cnt m a - (k + 1)))).foldlM (fun (st : DState) (k : Nat) => kid m a (nd m a).element
      ⟨stp.next + k * (el m a).memSize, b, formPlace⟩ (el m a).sszSize st) (stF m a r b stp) = .ok stf := by
    rw [show (k + 1) + (cnt m a - (k + 1)) = cnt m a by omega]; exact hstf
  obtain ⟨ws, hws⟩ := fold_tail hg (cnt m a - (k + 1)) (k + 1) r' hk1 hfull
  obtain ⟨w, hwm, h1, h2⟩ := hp
  right
  refine ⟨hw, fin, hfin, ?_⟩
  exact ⟨w, walk_mem hd hfin w (by rw [hws]; exact List.mem_append_left _ hwm), h1, h2⟩

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 8000000 in
theorem l52_next {f : Cpu} {n r b : Nat} {stp : DState} {k : Nat} {st'' : DState}
    (g : Gd e m a f n 1557 st'') (rax : f.regs.get .rax = 0) (hel : (nd m a).element < (D m a).nodesCount)
    (rs : RegionOffStack e m a) (hk : k < cnt m a) (r15 : f.regs.get .r15 = nv b)
    (l48 : lw e f 0x48 = nv ((D m a).nodeAddr (nd m a).element)) (l50 : lw e f 0x50 = nv (cnt m a - k))
    (l58 : lw e f 0x58 = nv (stp.next + k * (el m a).memSize))
    (pre : decFixedEntries (kid m a) (nd m a).element (k + 1) stp.next (el m a).memSize b (el m a).sszSize
      (stF m a r b stp) = .ok st'') :
    ∃ v, L52 e m a v (n + 7) r b stp (k + 1) st'' := by
  have co0 := g.core
  have l0 := co0.fr.live
  have hcnt : cnt m a < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (sc_lt m a)
  have ⟨hs64, hm64⟩ := el_lt m a
  -- 1557: test rax, rax
  obtain ⟨s1, g1, rg1, mm1, ff1⟩ := h.adv g i1557_l rfl rfl
    (by rw [show accessOf i1557 f = [] from accessOf_binRegReg f 3 .test .q .rax .rax]; exact safeAcc_nil _ _)
    (testRR_step f l0 .rax 3) (keepR0 _) (df_logic _ _ _ _)
  have l1 := g1.core.fr.live
  have fz : Cc.ne.eval s1.flags = false := by
    rw [ff1, ne_logic, rax]; rfl
  have g2 := h.jf g1 i1560_l fz
  generalize hs2 : ({s1 with rip := pcOf dv e.link (1560 + 6)} : Cpu) = s2 at g2
  have l2 := g2.core.fr.live
  have co2 := g2.core
  have rs2 : ∀ x, s2.regs.get x = f.regs.get x := by intro x; rw [← hs2]; show s1.regs.get x = _; rw [rg1]
  have ms2 : s2.mem = f.mem := by rw [← hs2]; show s1.mem = _; rw [mm1]
  -- 1566: rsi := [SP + 0x48]
  obtain ⟨sf3, v3⟩ := h.rdS co2 0x48 (by omega)
  obtain ⟨s3, g3, rg3, mm3, ff3⟩ := h.adv g2 i1566_l rfl rfl
    (by rw [accessOf_load s2 5 .rsi .rsp 0x48#64]; exact sf3)
    (movLoad_step s2 l2 .rsi .rsp 0x48#64 5) (keepR .rsi (by decide) _ _) rfl
  have l3 := g3.core.fr.live
  have x3 : s3.regs.get .rsi = nv ((D m a).nodeAddr (nd m a).element) := by
    rw [rg3, Regs.get_set_same, v3]; show s2.mem.readSize .q _ = _; rw [ms2]; exact l48
  -- 1571: rax := [rsi + 0x20]
  obtain ⟨sf4, v4⟩ := h.rdN g3 hel x3 32 (by omega)
  obtain ⟨s4, g4, rg4, mm4, ff4⟩ := h.adv g3 i1571_l rfl rfl
    (by rw [accessOf_load s3 4 .rax .rsi 0x20#64]; exact sf4)
    (movLoad_step s3 l3 .rax .rsi 0x20#64 4) (keepR .rax (by decide) _ _) rfl
  have l4 := g4.core.fr.live
  have x4 : s4.regs.get .rax = nv (el m a).memSize := by rw [rg4, Regs.get_set_same]; exact v4
  have co4 := g4.core
  -- 1575: [SP + 0x58] += rax
  obtain ⟨sf5, v5⟩ := h.rdS co4 0x58 (by omega)
  have l58' : lw e s4 0x58 = nv (stp.next + k * (el m a).memSize) := by
    show s4.mem.readSize .q _ = _; rw [mm4, mm3, ms2]; exact l58
  obtain ⟨s5, g5, rg5, ff5, w5, fr5⟩ := h.advS g4 rs i1575_l rfl rfl 0x58 (Or.inr ⟨by omega, by omega⟩)
    (h.rsp_add co4 0x58) (by rw [Acc.addMR s4 5 .rsp .rax 0x58#64]; simp)
    (addMR_step s4 l4 .rsp .rax 0x58#64 5) (df_add _ _ _ _)
  have l5 := g5.core.fr.live
  have co5 := g5.core
  have w5' : lw e s5 0x58 = nv (stp.next + (k + 1) * (el m a).memSize) := by
    rw [w5, v5, l58', x4, ← BitVec.ofNat_add]
    congr 1
    rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  -- 1580: [SP + 0x50] -= 1
  obtain ⟨sf6, v6⟩ := h.rdS co5 0x50 (by omega)
  have l50' : lw e s5 0x50 = nv (cnt m a - k) := by
    rw [fr5 0x50 (by omega) (Or.inl (by omega))]; show s4.mem.readSize .q _ = _; rw [mm4, mm3, ms2]; exact l50
  obtain ⟨s6, g6, rg6, ff6, w6, fr6⟩ := h.advS g5 rs i1580_l rfl rfl 0x50 (Or.inr ⟨by omega, by omega⟩)
    (h.rsp_add co5 0x50) (by rw [Acc.decM s5 5 .rsp 0x50#64]; simp)
    (decM_step s5 l5 .rsp 0x50#64 5) (df_dec _ _ _)
  have l6 := g6.core.fr.live
  have w6' : lw e s6 0x50 = nv (cnt m a - (k + 1)) := by
    rw [w6, v6, l50']
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  -- 1585: jmp 1491
  have g7 := h.jm g6 i1585_l 1491 (by decide) (by rw [offset_eq]; decide)
  have rs6 : ∀ x, s6.regs.get x = f.regs.get x ∨ x = .rsi ∨ x = .rax := by
    intro x
    by_cases h1 : x = .rsi
    · exact Or.inr (Or.inl h1)
    by_cases h2 : x = .rax
    · exact Or.inr (Or.inr h2)
    left
    rw [rg6, rg5, rg4, Regs.get_set_ne _ _ _ _ (Ne.symm h2), rg3, Regs.get_set_ne _ _ _ _ (Ne.symm h1), rs2]
  refine ⟨{s6 with rip := pcOf dv e.link 1491}, ⟨g7.cast (by omega) rfl, ?_, ?_, ?_, ?_, by omega, pre⟩⟩
  · show s6.regs.get .r15 = _
    rcases rs6 .r15 with h1 | h1 | h1
    · rw [h1]; exact r15
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
  · show lw e s6 0x48 = _
    rw [fr6 0x48 (by omega) (Or.inl (by omega)), fr5 0x48 (by omega) (Or.inl (by omega))]
    show s4.mem.readSize .q _ = _; rw [mm4, mm3, ms2]; exact l48
  · exact w6'
  · show lw e s6 0x58 = _
    rw [fr6 0x58 (by omega) (Or.inr (by omega))]; exact w5'

end Setup

end Ssz.X86_64.ssz_decode_value
