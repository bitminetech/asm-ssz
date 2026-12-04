import SszProofs.X86_64.ssz_decode_value.PathC3
import SszProofs.X86_64.ssz_encode_value.Steps

/-! Group (c) on x86-64, label 21 after the child accepted (offsets 360 to 380).

360 `mov 0x48(%rsp), %rsi`, 365 `mov 0x20(%rsi), %rax` (the element's `mem_size`), 369
`add %rax, 0x58(%rsp)` (next entry), 374 `decq 0x50(%rsp)` (count), 379 `jmp 285`.
`Setup.c_next`: 5 steps to `LoopC` after `k + 1` entries. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 8000000 in
/-- 360 to 380: the next entry. -/
theorem c_next (rs : RegionOffStack e m a) (F : CFacts m a) {s : Cpu} {k : Nat} {st'' : DState}
    (hc : Core e m a s) (pc : s.rip = pcOf dv e.link 360) (cur : CurAt e m a s st'')
    (r15 : s.regs.get .r15 = nv (slotRef m a).b) (hk : k < (nd m a).length)
    (l48 : s.mem.readSize .q (nv (rE e - 168 + 0x48)) = nv ((D m a).nodeAddr (nd m a).element))
    (l50 : s.mem.readSize .q (nv (rE e - 168 + 0x50)) = nv ((nd m a).length - k))
    (l58 : s.mem.readSize .q (nv (rE e - 168 + 0x58)) = nv ((slotRef m a).p + k * (el m a).memSize))
    (pre : decFixedEntries (kid m a) (nd m a).element (k + 1) (slotRef m a).p (el m a).memSize (slotRef m a).b
      (el m a).sszSize (st0 m a) = .ok st'') :
    ∃ tr v, DPiece e m a s v tr 5 ∧ LoopC e m a v (k + 1) st'' := by
  have ds := h.dsp
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  have hc' := hc
  obtain ⟨⟨live, text, df, rsp, r13, _, _, _⟩, rbx, r12, _, _, _⟩ := hc'
  have hlen64 : (nd m a).length < 2 ^ 64 := by have := F.lenlt; omega
  -- 360: rsi := [SP + 0x48]
  have st1 := movLoad_step s live .rsi .rsp 0x48#64 5
  have p1 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 360 i360 i360_l s pc
    live text rfl rfl (by
      rw [show accessOf i360 s = _ from accessOf_load s 5 .rsi .rsp 0x48#64]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left; rw [rsp]; exact h.stack_local 0x48 (by omega) j hj)
    (by rw [rsp]; exact ds)
  generalize hs1 : X86.step i360 s = s1 at p1 st1
  have l1 : s1.ms = none := by rw [st1]; exact live
  have rp1 : s1.rip = pcOf dv e.link 365 := by rw [st1]; show s.rip + _ = _; rw [pc, pcOf_next]
  have m1 : s1.mem = s.mem := by rw [st1]
  have g1 : ∀ g, g ≠ .rsi → s1.regs.get g = s.regs.get g := by
    intro g hg; rw [st1]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have x1 : s1.regs.get .rsi = nv ((D m a).nodeAddr (nd m a).element) := by
    rw [st1]; simp only [Regs.get_set_same]; rw [rsp, h.sp_add]; exact l48
  have sp1 : s1.regs.get .rsp = SP e := by rw [g1 .rsp (by decide)]; exact rsp
  -- 365: rax := element.mem_size
  have st2 := movLoad_step s1 l1 .rax .rsi 0x20#64 4
  have p2 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 365 i365 i365_l s1 rp1
    l1 (by rw [m1]; exact text) rfl rfl (by
      rw [show accessOf i365 s1 = _ from accessOf_load s1 4 .rax .rsi 0x20#64]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      right; right
      apply allowed_rd; left
      rw [x1, ← BitVec.ofNat_add]
      exact h.node_safe F.hel 32 (by omega) j hj)
    (by rw [sp1]; exact ds)
  generalize hs2 : X86.step i365 s1 = s2 at p2 st2
  have l2 : s2.ms = none := by rw [st2]; exact l1
  have rp2 : s2.rip = pcOf dv e.link 369 := by rw [st2]; show s1.rip + _ = _; rw [rp1, pcOf_next]
  have m2 : s2.mem = s.mem := by rw [st2]; exact m1
  have g2 : ∀ g, g ≠ .rsi → g ≠ .rax → s2.regs.get g = s.regs.get g := by
    intro g h1 h2; rw [st2]; simp only [Regs.get_set_ne _ _ _ _ (Ne.symm h2)]; exact g1 g h1
  have x2 : s2.regs.get .rax = nv (el m a).memSize := by
    rw [st2]; simp only [Regs.get_set_same]; rw [x1, ← BitVec.ofNat_add, m1]
    exact h.node_word cur F.hel 32 (by omega)
  have sp2 : s2.regs.get .rsp = SP e := by rw [g2 .rsp (by decide) (by decide)]; exact rsp
  -- 369: [SP + 0x58] += rax
  have st3 := Ssz.X86_64.ssz_encode_value.addMR_step s2 l2 .rsp .rax 0x58#64 5
  have p3 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 369 i369 i369_l s2 rp2
    l2 (by rw [m2]; exact text) rfl rfl (by
      rw [show accessOf i369 s2 = _ from Ssz.X86_64.ssz_encode_value.Acc.addMR s2 5 .rsp .rax 0x58#64]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> (left; rw [sp2]; exact h.stack_local 0x58 (by omega) j hj))
    (by rw [sp2]; exact ds)
  generalize hs3 : X86.step i369 s2 = s3 at p3 st3
  have l3 : s3.ms = none := by rw [st3]; exact l2
  have rp3 : s3.rip = pcOf dv e.link 374 := by rw [st3]; show s2.rip + _ = _; rw [rp2, pcOf_next]
  have g3 : ∀ g, s3.regs.get g = s2.regs.get g := by intro g; rw [st3]
  have m3 : s3.mem = s.mem.writeSize .q (nv (rE e - 168 + 0x58))
      (nv ((slotRef m a).p + (k + 1) * (el m a).memSize)) := by
    rw [st3]
    show s2.mem.writeSize .q (s2.regs.get .rsp + 0x58#64) (s2.mem.readSize .q (s2.regs.get .rsp + 0x58#64) +
      s2.regs.get .rax) = _
    rw [sp2, h.sp_add, m2, l58, x2, ← BitVec.ofNat_add]
    congr 1
    rw [Nat.add_mul, Nat.one_mul]; omega
  have F3 := h.frame_store 0x58 (Or.inr ⟨by omega, by omega⟩) _ m3
  have t3 : TextLoaded e.link s3.mem := by
    rw [m3]; exact (textLoaded_store (h.textApart_stack _ (by omega) (by omega))).mpr text
  have sp3 : s3.regs.get .rsp = SP e := by rw [g3]; exact sp2
  -- 374: [SP + 0x50] -= 1
  have st4 := Ssz.X86_64.ssz_encode_value.decM_step s3 l3 .rsp 0x50#64 5
  have p4 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 374 i374 i374_l s3 rp3
    l3 t3 rfl rfl (by
      rw [show accessOf i374 s3 = _ from Ssz.X86_64.ssz_encode_value.Acc.decM s3 5 .rsp 0x50#64]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl <;> (left; rw [sp3]; exact h.stack_local 0x50 (by omega) j hj))
    (by rw [sp3]; exact ds)
  generalize hs4 : X86.step i374 s3 = s4 at p4 st4
  have l4 : s4.ms = none := by rw [st4]; exact l3
  have rp4 : s4.rip = pcOf dv e.link 379 := by rw [st4]; show s3.rip + _ = _; rw [rp3, pcOf_next]
  have g4 : ∀ g, s4.regs.get g = s2.regs.get g := by intro g; rw [st4]; exact g3 g
  have m4 : s4.mem = s3.mem.writeSize .q (nv (rE e - 168 + 0x50)) (nv ((nd m a).length - (k + 1))) := by
    rw [st4]
    show s3.mem.writeSize .q (s3.regs.get .rsp + 0x50#64) (s3.mem.readSize .q (s3.regs.get .rsp + 0x50#64) - 1#64) = _
    rw [sp3, h.sp_add, F3.2.1 0x50 (by omega) (by omega), l50]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  have F4 := h.frame_store 0x50 (Or.inr ⟨by omega, by omega⟩) _ m4
  have t4 : TextLoaded e.link s4.mem := by
    rw [m4]; exact (textLoaded_store (h.textApart_stack _ (by omega) (by omega))).mpr t3
  have sp4 : s4.regs.get .rsp = SP e := by rw [g4]; exact sp2
  -- 379: jmp 285
  have p5 := jmp_piece (m := m) (a := a) 379 0xffffffffffffffa0#64 2 i379_l 285 (by decide)
    (by rw [offset_eq]; decide) s4 rp4 l4 t4 (by rw [sp4]; exact ds) h.adm.valid
  have P := (((p1.append p2).append p3).append p4).append p5
  have off : ∀ q, ¬stack e q → s4.mem.read q = s.mem.read q := by
    intro q ns; rw [F4.1 q ns, F3.1 q ns]
  have hi : ∀ q : Address, rE e - 48 ≤ q.toNat → q.toNat < rE e + 8 → s4.mem.read q = s.mem.read q := by
    intro q hq _; rw [F4.2.2.2 q hq, F3.2.2.2 q hq]
  have GU : ∀ g, g ≠ .rsi → g ≠ .rax → s4.regs.get g = s.regs.get g := by
    intro g h1 h2; rw [g4, g2 g h1 h2]
  have core : Core e m a ({s4 with rip := pcOf dv e.link 285} : Cpu) :=
    h.core_keep hc l4 (by rw [P.run.df]; exact df) (GU _ (by decide) (by decide)) (GU _ (by decide) (by decide))
      (GU _ (by decide) (by decide)) (GU _ (by decide) (by decide)) t4
      (fun c hc' => by
        show s4.mem.readSize .q (nv (rE e - 168 + c)) = s.mem.readSize .q (nv (rE e - 168 + c))
        rw [F4.2.1 c (by rcases hc' with rfl | rfl | rfl | rfl | rfl <;> omega)
          (by rcases hc' with rfl | rfl | rfl | rfl | rfl <;> omega),
          F3.2.1 c (by rcases hc' with rfl | rfl | rfl | rfl | rfl <;> omega)
          (by rcases hc' with rfl | rfl | rfl | rfl | rfl <;> omega)])
      hi
  refine ⟨_, _, P, ⟨core, rfl, h.curAt_stack rs cur off, by rw [GU .r15 (by decide) (by decide)]; exact r15,
    ?_, F4.2.2.1, ?_, by omega, pre⟩⟩
  · show s4.mem.readSize .q _ = _
    rw [F4.2.1 0x48 (by omega) (by omega), F3.2.1 0x48 (by omega) (by omega)]; exact l48
  · show s4.mem.readSize .q _ = _
    rw [F4.2.1 0x58 (by omega) (by omega)]; exact F3.2.2.1

end Setup

end Ssz.X86_64.ssz_decode_value
