import SszProofs.X86_64.ssz_decode_value.PathEN2

/-! Group (e) on x86-64, the nested loop at label 68: after the call, one entry, the loop.

- `Setup.n_next`: 1978 `test %rax, %rax`, 1981 `jne 2131` (not taken), 1987 `incq 0x60(%rsp)`, 1992
  `jmp 1888`: the state at 1888 with one more entry.
- `Setup.n_iter`: one entry of the loop (head, setup, `call`, next) or the refusal.
- `Setup.n_loop`: the loop by induction on the entries left. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_get_generalized_index (e_sub ne_sub a_sub ae_sub ne_logic e_logic imulRI_step testRR_step
  addRR_step cmpMI_step stImm_step zeroD_step movImmD_step imul_eq)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall varTable nestedStep nestedStart nestedStop)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall childFuel)

set_option maxRecDepth 100000

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 8000000 in
theorem n_next (rs : RegionOffStack e m a) {f : Cpu} {n r b : Nat} {stp stk : DState} {count k : Nat}
    (g : Gd e m a f n 1978 stk) (rax : f.regs.get .rax = 0) (hk : k < count)
    (rbp : f.regs.get .rbp = nv (scope m a))
    (l48 : lw e f 0x48 = nv ((D m a).nodeAddr (nd m a).element)) (l50 : lw e f 0x50 = nv count)
    (l58 : lw e f 0x58 = nv (pos m a)) (l60 : lw e f 0x60 = nv k)
    (pre : (List.range (k + 1)).foldlM (nestedStep m (kid m a) (nd m a).element (pos m a) (scope m a) count)
      (nestedStart r b stp count) = .ok stk) :
    ∃ v, NestI e m a v (n + 4) r b stp count (k + 1) stk := by
  have co0 := g.core
  have l0 := co0.fr.live
  -- 1978: test rax, rax
  obtain ⟨s1, g1, rg1, mm1, ff1⟩ := h.adv g i1978_l rfl rfl
    (by rw [show accessOf i1978 f = [] from accessOf_binRegReg f 3 .test .q .rax .rax]; exact safeAcc_nil _ _)
    (testRR_step f l0 .rax 3) (keepR0 _) (df_logic _ _ _ _)
  have l1 := g1.core.fr.live
  have fz : Cc.ne.eval s1.flags = false := by
    rw [ff1, ne_logic, rax]; rfl
  have g2 := h.jf g1 i1981_l fz
  generalize hs2 : ({s1 with rip := pcOf dv e.link (1981 + 6)} : Cpu) = s2 at g2
  have l2 := g2.core.fr.live
  have co2 := g2.core
  have rs2 : ∀ x, s2.regs.get x = f.regs.get x := by intro x; rw [← hs2]; show s1.regs.get x = _; rw [rg1]
  have ms2 : s2.mem = f.mem := by rw [← hs2]; show s1.mem = _; rw [mm1]
  -- 1987: incq 0x60(%rsp)
  obtain ⟨sf3, v3⟩ := h.rdS co2 0x60 (by omega)
  have l60' : lw e s2 0x60 = nv k := by show s2.mem.readSize .q _ = _; rw [ms2]; exact l60
  obtain ⟨s3, g3, rg3, ff3, w3, fr3⟩ := h.advS g2 rs i1987_l rfl rfl 0x60 (Or.inr ⟨by omega, by omega⟩)
    (h.rsp_add co2 0x60) (by rw [Acc2.incM s2 5 .rsp 0x60#64]; simp)
    (incM_step s2 l2 .rsp 0x60#64 5) (df_inc _ _ _)
  have w3' : lw e s3 0x60 = nv (k + 1) := by
    rw [w3, v3, l60', ← BitVec.ofNat_add]
  -- 1992: jmp 1888
  have g4 := h.jm g3 i1992_l 1888 (by decide) (by rw [offset_eq]; decide)
  have lm : ∀ c, c + 8 ≤ 176 → (c + 8 ≤ 0x60 ∨ 0x60 + 8 ≤ c) → lw e s3 c = lw e f c := by
    intro c hc hd
    rw [fr3 c hc hd]; show s2.mem.readSize .q _ = f.mem.readSize .q _; rw [ms2]
  refine ⟨{s3 with rip := pcOf dv e.link 1888}, ⟨g4.cast (by omega) rfl, by omega, ?_, ?_, ?_, ?_, ?_, pre⟩⟩
  · show s3.regs.get .rbp = _
    rw [rg3, rs2]; exact rbp
  · show lw e s3 0x48 = _
    rw [lm 0x48 (by omega) (Or.inl (by omega))]; exact l48
  · show lw e s3 0x50 = _
    rw [lm 0x50 (by omega) (Or.inl (by omega))]; exact l50
  · show lw e s3 0x58 = _
    rw [lm 0x58 (by omega) (Or.inl (by omega))]; exact l58
  · exact w3'

end Setup

end Ssz.X86_64.ssz_decode_value
