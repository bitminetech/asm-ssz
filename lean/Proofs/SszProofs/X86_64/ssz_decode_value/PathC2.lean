import SszProofs.X86_64.ssz_decode_value.PathC1

/-! Group (c) on x86-64, label 20 (offsets 244 to 284).

- `LoopC u k st`: the state at 285 (label 21) after `k` entries: the element's node address
  (local 0x48), the count left (0x50), the next entry's address (0x58), R15 = `slot.b`, and
  the walk of the first `k` entries (`decFixedEntries`) at `st`.
- `Setup.c_head`: 244 `cmp %rdx, %rbp`; a scope other than `ssz_size` refuses (`SCOPE`);
  otherwise 253 to 280 set the locals: `LoopC` at 0 entries. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_get_generalized_index (ne_sub imul_eq imulRI_step)
open Ssz.Proofs.Reference.DecodeWalk (finish_ok)
open Crypto.ARM64.Imported (DataAccess)

theorem Reach.cast {e : Env} {m : Bytes} {a : Args} {v : Cpu} {n n' : Nat} (R : Reach e m a v n) (hn : n = n') :
    Reach e m a v n' := by subst hn; exact R

/-- The state at 285 after `k` entries. -/
structure LoopC (e : Env) (m : Bytes) (a : Args) (u : Cpu) (k : Nat) (st : DState) : Prop where
  core : Core e m a u
  rip : u.rip = pcOf dv e.link 291
  cur : CurAt e m a u st
  r15 : u.regs.get .r15 = nv (slotRef m a).b
  l48 : u.mem.readSize .q (nv (rE e - 168 + 0x48)) = nv ((D m a).nodeAddr (nd m a).element)
  l50 : u.mem.readSize .q (nv (rE e - 168 + 0x50)) = nv ((nd m a).length - k)
  l58 : u.mem.readSize .q (nv (rE e - 168 + 0x58)) = nv ((slotRef m a).p + k * (el m a).memSize)
  kle : k ≤ (nd m a).length
  pre : decFixedEntries (kid m a) (nd m a).element k (slotRef m a).p (el m a).memSize (slotRef m a).b
    (el m a).sszSize (st0 m a) = .ok st

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem scope_lt : scope m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _

set_option maxHeartbeats 4000000 in
/-- 253 to 284: the locals of the loop. -/
theorem c_locals_observed (rs : RegionOffStack e m a) {u s : Cpu} (F : CFacts m a)
    (sdf : s.flags.df = false)
    (hc : Core e m a u) (live : s.ms = none) (pc : s.rip = pcOf dv e.link 259) (hm : s.mem = u.mem)
    (hg : ∀ g, s.regs.get g = u.regs.get g) (r14 : u.regs.get .r14 = nv (slotRef m a).p)
    (r15 : u.regs.get .r15 = nv (slotRef m a).b) (cur : CurAt e m a u (st0 m a)) :
    ∃ trace v, DPiece e m a s v trace 7 ∧ LoopC e m a v 0 (st0 m a) ∧
      trace.map Prod.snd = [i259, i264, i268, i271, i276, i281, i286] ∧
      accessList (observe s (trace.map Prod.snd)) =
        [⟨false, nv a.node + 16, 8⟩, ⟨false, nv a.ctx + 0, 8⟩, ⟨true, SP e + 0x48, 8⟩,
          ⟨false, nv a.node + 8, 8⟩, ⟨true, SP e + 0x50, 8⟩, ⟨true, SP e + 0x58, 8⟩] := by
  have ds := h.dsp
  have he := h.entry
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  have hc' := hc
  obtain ⟨⟨_, text, df, rsp, r13, _, _, _⟩, rbx, r12, _, _, _⟩ := hc'
  have hi := Ssz.Proofs.Reference.DecodeEntry3.nodeIndex_lt_of_entry m a he
  have hnode : nv a.node = nv ((D m a).nodeAddr (nodeIndex m a)) := by rw [node_self he]
  have tx : TextLoaded e.link s.mem := by rw [hm]; exact text
  have sp0 : s.regs.get .rsp = SP e := by rw [hg]; exact rsp
  -- 253: rax := node.element
  have st1 := movLoad_step s live .rax .r12 0x10#64 5
  have p1 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 259 i259 i259_l s pc
    live tx rfl rfl (by
      rw [show accessOf i259 s = _ from accessOf_load s 5 .rax .r12 0x10#64]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      right; right
      apply allowed_rd; left
      rw [hg, r12, hnode, ← BitVec.ofNat_add]
      exact h.node_safe hi 16 (by omega) j hj)
    (by rw [sp0]; exact ds)
  generalize hs1 : X86.step i259 s = s1 at p1 st1
  have l1 : s1.ms = none := by rw [st1]; exact live
  have rp1 : s1.rip = pcOf dv e.link 264 := by rw [st1]; show s.rip + _ = _; rw [pc, pcOf_next]
  have m1 : s1.mem = u.mem := by rw [st1]; exact hm
  have g1 : ∀ g, g ≠ .rax → s1.regs.get g = u.regs.get g := by
    intro g hg'; rw [st1]; simp only [Regs.get_set_ne _ _ _ _ (Ne.symm hg')]; exact hg g
  have x1 : s1.regs.get .rax = nv (nd m a).element := by
    rw [st1]; simp only [Regs.get_set_same]
    rw [hg, r12, hnode, ← BitVec.ofNat_add, hm]
    exact h.node_word cur hi 16 (by omega)
  have sp1 : s1.regs.get .rsp = SP e := by rw [g1 .rsp (by decide)]; exact rsp
  -- 258: rax := rax * 72
  have st2 := imulRI_step s1 l1 .rax .rax 0x48#64 4
  have p2 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 264 i264 i264_l s1 rp1
    l1 (by rw [m1]; exact text) rfl rfl (by
      rw [show accessOf i264 s1 = _ from Ssz.X86_64.Machine.accessOf_imulr s1 4 .rax .rax (some 0x48#64)]
      exact safeAcc_nil _ _)
    (by rw [sp1]; exact ds)
  generalize hs2 : X86.step i264 s1 = s2 at p2 st2
  have l2 : s2.ms = none := by rw [st2]; exact l1
  have rp2 : s2.rip = pcOf dv e.link 268 := by rw [st2]; show s1.rip + _ = _; rw [rp1, pcOf_next]
  have m2 : s2.mem = u.mem := by rw [st2]; exact m1
  have g2 : ∀ g, g ≠ .rax → s2.regs.get g = u.regs.get g := by
    intro g hg'; rw [st2]; simp only [Regs.get_set_ne _ _ _ _ (Ne.symm hg')]; exact g1 g hg'
  have x2 : s2.regs.get .rax = nv ((nd m a).element * 72) := by
    rw [st2]; simp only [Regs.get_set_same]
    rw [imul_eq, x1, ← BitVec.ofNat_mul]
  have sp2 : s2.regs.get .rsp = SP e := by rw [g2 .rsp (by decide)]; exact rsp
  -- 262: rax := rax + ctx.nodes
  have hc64 : a.ctx + 64 ≤ 2 ^ 64 := ctxFits_of_entry h.entry
  have hnodes : ctxNodes m a.ctx = a.desc + (D m a).nodesOffset := ctxNodes_of_entry h.entry
  have st3 := Ssz.X86_64.addRM_step s2 l2 .rax .rbx 3
  have p3 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 268 i268 i268_l s2 rp2
    l2 (by rw [m2]; exact text) rfl rfl (by
      rw [show accessOf i268 s2 = _ from Ssz.X86_64.Machine.accessOf_addRM s2 3 .rax .rbx]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      right; right
      apply allowed_rd; left; left; right; left
      simp only at hj ⊢
      rw [g2 .rbx (by decide), rbx]
      rw [show nv a.ctx + 0 + BitVec.ofNat 64 j = nv (a.ctx + j) by bv_omega]
      unfold Within; rw [toNat_ofNat_lt (by omega)]; omega)
    (by rw [sp2]; exact ds)
  generalize hs3 : X86.step i268 s2 = s3 at p3 st3
  have l3 : s3.ms = none := by rw [st3]; exact l2
  have rp3 : s3.rip = pcOf dv e.link 271 := by rw [st3]; show s2.rip + _ = _; rw [rp2, pcOf_next]
  have m3 : s3.mem = u.mem := by rw [st3]; exact m2
  have g3 : ∀ g, g ≠ .rax → s3.regs.get g = u.regs.get g := by
    intro g hg'; rw [st3]; simp only [Regs.get_set_ne _ _ _ _ (Ne.symm hg')]; exact g2 g hg'
  have x3 : s3.regs.get .rax = nv ((D m a).nodeAddr (nd m a).element) := by
    rw [st3]; simp only [Regs.get_set_same]
    rw [x2, g2 .rbx (by decide), rbx, m2, h.shared_word cur a.ctx (by omega) (fun q hq => by
      right; left; unfold Within at hq ⊢; omega), ← BitVec.ofNat_add]
    refine congrArg nv ?_
    show (nd m a).element * 72 + ctxNodes m a.ctx = (D m a).base + (D m a).nodesOffset + nodeStride * (nd m a).element
    rw [hnodes, show (D m a).base = a.desc from rfl, show nodeStride = 72 from rfl]
    omega
  have sp3 : s3.regs.get .rsp = SP e := by rw [g3 .rsp (by decide)]; exact rsp
  -- 265: [SP + 0x48] := rax
  have st4 := movStore_step s3 l3 .rax .rsp 0x48#64 5
  have p4 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 271 i271 i271_l s3 rp3
    l3 (by rw [m3]; exact text) rfl rfl (by
      rw [show accessOf i271 s3 = _ from accessOf_store s3 5 .rsp .rax 0x48#64]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left; rw [sp3]; exact h.stack_local 0x48 (by omega) j hj)
    (by rw [sp3]; exact ds)
  generalize hs4 : X86.step i271 s3 = s4 at p4 st4
  have l4 : s4.ms = none := by rw [st4]; exact l3
  have rp4 : s4.rip = pcOf dv e.link 276 := by rw [st4]; show s3.rip + _ = _; rw [rp3, pcOf_next]
  have g4 : ∀ g, s4.regs.get g = s3.regs.get g := by intro g; rw [st4]
  have m4 : s4.mem = u.mem.writeSize .q (nv (rE e - 168 + 0x48)) (nv ((D m a).nodeAddr (nd m a).element)) := by
    rw [st4]; show s3.mem.writeSize .q (s3.regs.get .rsp + 0x48#64) (s3.regs.get .rax) = _
    rw [sp3, x3, m3, h.sp_add]
  have F4 := h.frame_store 0x48 (Or.inr ⟨by omega, by omega⟩) _ m4
  have t4 : TextLoaded e.link s4.mem := by
    rw [m4]; exact (textLoaded_store (h.textApart_stack _ (by omega) (by omega))).mpr text
  have sp4 : s4.regs.get .rsp = SP e := by rw [g4]; exact sp3
  -- 270: rax := node.length
  have st5 := movLoad_step s4 l4 .rax .r12 0x8#64 5
  have p5 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 276 i276 i276_l s4 rp4
    l4 t4 rfl rfl (by
      rw [show accessOf i276 s4 = _ from accessOf_load s4 5 .rax .r12 0x8#64]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      right; right
      apply allowed_rd; left
      rw [g4, g3 .r12 (by decide), r12, hnode, ← BitVec.ofNat_add]
      exact h.node_safe hi 8 (by omega) j hj)
    (by rw [sp4]; exact ds)
  generalize hs5 : X86.step i276 s4 = s5 at p5 st5
  have l5 : s5.ms = none := by rw [st5]; exact l4
  have rp5 : s5.rip = pcOf dv e.link 281 := by rw [st5]; show s4.rip + _ = _; rw [rp4, pcOf_next]
  have m5 : s5.mem = s4.mem := by rw [st5]
  have g5 : ∀ g, g ≠ .rax → s5.regs.get g = s4.regs.get g := by
    intro g hg'; rw [st5]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg')]
  have x5 : s5.regs.get .rax = nv (nd m a).length := by
    rw [st5]; simp only [Regs.get_set_same]
    rw [g4, g3 .r12 (by decide), r12, hnode, ← BitVec.ofNat_add,
      load_congr _ _ _ (fun k hk => F4.1 _ (h.readable_not_stack (h.node_safe hi 8 (by omega) k hk)))]
    exact h.node_word cur hi 8 (by omega)
  have sp5 : s5.regs.get .rsp = SP e := by rw [g5 .rsp (by decide), g4]; exact sp3
  -- 275: [SP + 0x50] := rax
  have st6 := movStore_step s5 l5 .rax .rsp 0x50#64 5
  have p6 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 281 i281 i281_l s5 rp5
    l5 (by rw [m5]; exact t4) rfl rfl (by
      rw [show accessOf i281 s5 = _ from accessOf_store s5 5 .rsp .rax 0x50#64]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left; rw [sp5]; exact h.stack_local 0x50 (by omega) j hj)
    (by rw [sp5]; exact ds)
  generalize hs6 : X86.step i281 s5 = s6 at p6 st6
  have l6 : s6.ms = none := by rw [st6]; exact l5
  have rp6 : s6.rip = pcOf dv e.link 286 := by rw [st6]; show s5.rip + _ = _; rw [rp5, pcOf_next]
  have g6 : ∀ g, s6.regs.get g = s5.regs.get g := by intro g; rw [st6]
  have m6 : s6.mem = s4.mem.writeSize .q (nv (rE e - 168 + 0x50)) (nv (nd m a).length) := by
    rw [st6]; show s5.mem.writeSize .q (s5.regs.get .rsp + 0x50#64) (s5.regs.get .rax) = _
    rw [sp5, x5, m5, h.sp_add]
  have F6 := h.frame_store 0x50 (Or.inr ⟨by omega, by omega⟩) _ m6
  have t6 : TextLoaded e.link s6.mem := by
    rw [m6]; exact (textLoaded_store (h.textApart_stack _ (by omega) (by omega))).mpr t4
  have sp6 : s6.regs.get .rsp = SP e := by rw [g6]; exact sp5
  -- 280: [SP + 0x58] := r14
  have st7 := movStore_step s6 l6 .r14 .rsp 0x58#64 5
  have p7 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 286 i286 i286_l s6 rp6
    l6 t6 rfl rfl (by
      rw [show accessOf i286 s6 = _ from accessOf_store s6 5 .rsp .r14 0x58#64]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      left; rw [sp6]; exact h.stack_local 0x58 (by omega) j hj)
    (by rw [sp6]; exact ds)
  generalize hs7 : X86.step i286 s6 = v at p7 st7
  have rp7 : v.rip = pcOf dv e.link 291 := by rw [st7]; show s6.rip + _ = _; rw [rp6, pcOf_next]
  have g7 : ∀ g, g ≠ .rax → v.regs.get g = u.regs.get g := by
    intro g hg'; rw [st7]; show s6.regs.get g = _; rw [g6, g5 g hg', g4, g3 g hg']
  have m7 : v.mem = s6.mem.writeSize .q (nv (rE e - 168 + 0x58)) (nv (slotRef m a).p) := by
    rw [st7]; show s6.mem.writeSize .q (s6.regs.get .rsp + 0x58#64) (s6.regs.get .r14) = _
    rw [sp6, g6, g5 .r14 (by decide), g4, g3 .r14 (by decide), r14, h.sp_add]
  have F7 := h.frame_store 0x58 (Or.inr ⟨by omega, by omega⟩) _ m7
  have t7 : TextLoaded e.link v.mem := by
    rw [m7]; exact (textLoaded_store (h.textApart_stack _ (by omega) (by omega))).mpr t6
  have P := (((((p1.append p2).append p3).append p4).append p5).append p6).append p7
  have off : ∀ q, ¬stack e q → v.mem.read q = u.mem.read q := by
    intro q ns; rw [F7.1 q ns, F6.1 q ns, F4.1 q ns]
  have rd : ∀ c, c + 8 ≤ 176 → 0x20 ≤ c → c + 8 ≤ 0x48 →
      v.mem.readSize .q (nv (rE e - 168 + c)) = u.mem.readSize .q (nv (rE e - 168 + c)) := by
    intro c hc1 hc2 hc3
    rw [F7.2.1 c hc1 (by omega), F6.2.1 c hc1 (by omega), F4.2.1 c hc1 (by omega)]
  have hi' : ∀ q : Address, rE e - 48 ≤ q.toNat → q.toNat < rE e + 8 → v.mem.read q = u.mem.read q := by
    intro q hq _; rw [F7.2.2.2 q hq, F6.2.2.2 q hq, F4.2.2.2 q hq]
  have core : Core e m a v :=
    h.core_keep hc (by rw [st7]; exact l6)
      (by rw [P.run.df]; exact sdf) (g7 _ (by decide)) (g7 _ (by decide)) (g7 _ (by decide))
      (g7 _ (by decide)) t7
      (fun c hc => by rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact rd _ (by omega) (by omega) (by omega)) hi'
  have o1 : accessList (observe s [i259]) = [⟨false, nv a.node + 16, 8⟩] := by
    simp [observe, accessList, accessOf_load, hg, r12]
  have o2 : accessList (observe s1 [i264]) = [] := by
    simp [observe, accessList, Ssz.X86_64.Machine.accessOf_imulr]
  have o3 : accessList (observe s2 [i268]) = [⟨false, nv a.ctx + 0, 8⟩] := by
    change accessOf i268 s2 = _
    rw [show accessOf i268 s2 = _ from Ssz.X86_64.Machine.accessOf_addRM s2 3 .rax .rbx,
      g2 .rbx (by decide), rbx]
  have o4 : accessList (observe s3 [i271]) = [⟨true, SP e + 0x48, 8⟩] := by
    simp [observe, accessList, accessOf_store, sp3]
  have o5 : accessList (observe s4 [i276]) = [⟨false, nv a.node + 8, 8⟩] := by
    simp [observe, accessList, accessOf_load, g4, g3 .r12 (by decide), r12]
  have o6 : accessList (observe s5 [i281]) = [⟨true, SP e + 0x50, 8⟩] := by
    simp [observe, accessList, accessOf_store, sp5]
  have o7 : accessList (observe s6 [i286]) = [⟨true, SP e + 0x58, 8⟩] := by
    simp [observe, accessList, accessOf_store, sp6]
  have obs2 := piece_access_append p1 p2 o1 o2
  have prefix2 := p1.append p2
  have obs3 := piece_access_append prefix2 p3 obs2 o3
  have prefix3 := prefix2.append p3
  have obs4 := piece_access_append prefix3 p4 obs3 o4
  have prefix4 := prefix3.append p4
  have obs5 := piece_access_append prefix4 p5 obs4 o5
  have prefix5 := prefix4.append p5
  have obs6 := piece_access_append prefix5 p6 obs5 o6
  have prefix6 := prefix5.append p6
  have obs7 := piece_access_append prefix6 p7 obs6 o7
  refine ⟨_, v, P, ⟨core, rp7, h.curAt_stack rs cur off, by rw [g7 _ (by decide)]; exact r15,
    ?_, ?_, ?_, Nat.zero_le _, rfl⟩, rfl, obs7⟩
  · rw [F7.2.1 0x48 (by omega) (by omega), F6.2.1 0x48 (by omega) (by omega), F4.2.2.1]
  · rw [F7.2.1 0x50 (by omega) (by omega), F6.2.2.1, Nat.sub_zero]
  · rw [F7.2.2.1, Nat.zero_mul, Nat.add_zero]

theorem c_locals {SB : Bytes → Args → Nat} (rs : RegionOffStack e m a) {u s : Cpu} {n : Nat} (F : CFacts m a)
    (hr : Reach e m a s (n + 2))
    (hc : Core e m a u) (live : s.ms = none) (pc : s.rip = pcOf dv e.link 259) (hm : s.mem = u.mem)
    (hg : ∀ g, s.regs.get g = u.regs.get g) (r14 : u.regs.get .r14 = nv (slotRef m a).p)
    (r15 : u.regs.get .r15 = nv (slotRef m a).b) (cur : CurAt e m a u (st0 m a))
    (go : ∀ v, Reach e m a v (n + 9) → LoopC e m a v 0 (st0 m a) → Fin SB e m a) : Fin SB e m a := by
  obtain ⟨trace, v, p, L, _, _⟩ := h.c_locals_observed rs F (h.reach_df hr) hc live pc hm hg r14 r15 cur
  exact go v ((hr.append p).cast (by omega)) L

set_option maxHeartbeats 4000000 in
/-- Label 20: the scope check, then the locals of the loop. -/
theorem c_head {SB : Bytes → Args → Nat} {u : Cpu} {n : Nat} (hr : Reach e m a u n) (hn : n + 16 ≤ SB m a)
    (hc : Core e m a u) (pc : u.rip = pcOf dv e.link 250) (F : CFacts m a)
    (r14 : u.regs.get .r14 = nv (slotRef m a).p) (r15 : u.regs.get .r15 = nv (slotRef m a).b)
    (rbp : u.regs.get .rbp = nv (scope m a)) (rdx : u.regs.get .rdx = nv (nd m a).sszSize)
    (cur : CurAt e m a u (st0 m a)) (rs : RegionOffStack e m a)
    (go : scope m a = (nd m a).sszSize → ∀ v, Reach e m a v (n + 9) → LoopC e m a v 0 (st0 m a) → Fin SB e m a) :
    Fin SB e m a := by
  have ds := h.dsp
  have he := h.entry
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  have hc' := hc
  obtain ⟨⟨live, text, df, rsp, r13, _, _, _⟩, rbx, r12, _, _, _⟩ := hc'
  have hi := Ssz.Proofs.Reference.DecodeEntry3.nodeIndex_lt_of_entry m a he
  have hs64 := h.scope_lt
  have hz64 : (nd m a).sszSize < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  -- 244: cmp %rdx, %rbp
  have st1 := cmpRegReg_step u live .rbp .rdx 3
  have p1 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 250 i250 i250_l u pc
    live text rfl rfl (by
      rw [show accessOf i250 u = _ from accessOf_binRegReg u 3 .cmp .q .rbp .rdx]; exact safeAcc_nil _ _)
    (by rw [rsp]; exact ds)
  generalize hs1 : X86.step i250 u = s1 at p1 st1
  have l1 : s1.ms = none := by rw [st1]; exact live
  have rp1 : s1.rip = pcOf dv e.link 253 := by rw [st1]; show u.rip + _ = _; rw [pc, pcOf_next]
  have m1 : s1.mem = u.mem := by rw [st1]
  have g1 : ∀ g, s1.regs.get g = u.regs.get g := by intro g; rw [st1]
  have f1 : Cc.ne.eval s1.flags = !decide (nv (scope m a) = nv (nd m a).sszSize) := by
    rw [st1]; show Cc.ne.eval (Flags.sub .q (u.regs.get .rbp) (u.regs.get .rdx) u.flags) = _
    rw [ne_sub, rbp, rdx]
  have hstep := c_step (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a)
    F.hpl F.hs F.hk9 F.hk7
  by_cases hsc : scope m a = (nd m a).sszSize
  · -- equal: fall to 253
    have hold : Cc.ne.eval s1.flags = false := by rw [f1, hsc]; simp
    have pf := jcc_fall_piece (m := m) (a := a) 253 .ne 0x6e9#64 6 i253_l s1 rp1 l1 (by rw [m1]; exact text) hold
      (by rw [g1, rsp]; exact ds)
    generalize hs2 : ({s1 with rip := pcOf dv e.link (253 + 6)} : Cpu) = s2 at pf
    have l2 : s2.ms = none := by rw [← hs2]; exact l1
    have rp2 : s2.rip = pcOf dv e.link 259 := by rw [← hs2]
    have m2 : s2.mem = u.mem := by rw [← hs2]; exact m1
    have g2 : ∀ g, s2.regs.get g = u.regs.get g := by intro g; rw [← hs2]; exact g1 g
    exact h.c_locals rs F (hr.append (p1.append pf)) hc l2 rp2 m2 g2 r14 r15 cur (go hsc)
  · -- different: `SCOPE`
    have hold : Cc.ne.eval s1.flags = true := by
      rw [f1]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]
      intro c; exact hsc ((nv_eq_lit hs64 hz64).mp c)
    have pj := jcc_taken_piece (m := m) (a := a) 253 .ne 0x6e9#64 6 i253_l 2028 (by decide)
      (by rw [offset_eq]; rfl) s1 rp1 l1 (by rw [m1]; exact text) hold (by rw [g1, rsp]; exact ds) h.adm.valid
    have hwk : walk m a = .error Ssz.Status.SCOPE := by
      rw [walk_step, hstep, if_pos hsc]; rfl
    have hw0 : writes m a = false := by
      cases hw : writes m a
      · rfl
      · obtain ⟨r', hr', _⟩ := Ssz.Proofs.Reference.DecodeEntry3.walk_of_write m a he hw
        rw [← walk_eq, hwk] at hr'; cases hr'
    have df2 := h.reach_df (hr.append (p1.append pj))
    exact h.c_refuse (hr.append (p1.append pj)) (by omega)
      ⟨l1, by rw [m1]; exact text, df2, by rw [g1]; exact rsp, by rw [g1]; exact r13,
        by rw [m1]; exact hc.fr.saved, by rw [m1]; exact hc.fr.pos0, by rw [m1]; exact hc.fr.next0⟩ rfl
      (by rw [m1]; exact cur.keepM hw0) hwk

end Setup

end Ssz.X86_64.ssz_decode_value
