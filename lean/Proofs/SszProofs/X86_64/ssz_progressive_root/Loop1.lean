import SszProofs.X86_64.ssz_progressive_root.HashCall2

/-! One turn of the second loop (the two calls), the depth test (0xa3 to 0xad) and the step up
(0xaf to the `jmp` at 0xc4). -/
namespace Ssz.X86_64.ssz_progressive_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ProgressiveRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.ProgressiveCall
open Ssz.X86_64.ssz_level_root (u64_of_read calleeName_st calleeName_hp ld stR stI movR leaI cmpMI zeroD retI)
open Crypto.ARM64.Imported (DataAccess)

theorem sp_fs0 {e : Env} : SP e = fs e 0 := by unfold SP fs; simp

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem d0_lt : d0 m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _

theorem sp_stack (k : Val) (hk : k.toNat + 8 ≤ 128) (j : Nat) (hj : j < 8) : stack e (SP e + k + BitVec.ofNat 64 j) := by
  rw [sp_add (e := e)]; exact h.fs_stack _ j (by omega)

theorem sp0_stack (j : Nat) (hj : j < 8) : stack e (SP e + BitVec.ofNat 64 j) := by
  rw [sp_fs0]; exact h.fs_stack _ j (by omega)

theorem sp_text (k : Val) (hk : k.toNat + 8 ≤ 128) : TextApart e.link (SP e + k) := by
  have := h.room; have := h.big
  rw [sp_add (e := e)]; unfold fs
  exact h.textApart_stack _ (by omega) (by omega)

theorem sp0_text : TextApart e.link (SP e) := by
  have := h.room; have := h.big
  unfold SP
  exact h.textApart_stack _ (by omega) (by omega)

theorem core_store {u : Cpu} (c : Core e m a u) (k : Nat) (hk : k = 0 ∨ k = 8) (val : Val) :
    Core e m a {u with mem := u.mem.writeSize .q (fs e k) val} := by
  refine ⟨c.live, c.df, c.rsp, c.rbx, c.r12, c.r13, c.r14, ?_, ?_, ?_, ?_, ?_⟩
  · show (u.mem.writeSize .q (fs e k) val).readSize .q (fs e 0x10) = _
    rw [h.slot_other u.mem 0x10 k (by omega) (by omega) (by omega) val]; exact c.sD
  · intro p ns nw
    show (u.mem.writeSize .q (fs e k) val).read p = m p
    rw [h.store_fs_off u.mem k (by omega) val p ns]; exact c.keep p ns nw
  · have : levelAt (u.mem.writeSize .q (fs e k) val).read a.level = levelAt u.mem.read a.level := by
      apply levelAt_same; intro i hi
      exact h.store_fs_off u.mem k (by omega) val _ (h.level_not_stack _ (h.within_lvl i hi))
    show WalkOf m _ (levelAt (u.mem.writeSize .q (fs e k) val).read a.level)
    rw [this]; exact c.walk
  · have : u64At (u.mem.writeSize .q (fs e k) val).read a.work = u64At u.mem.read a.work := by
      apply u64At_same; intro i hi
      exact h.store_fs_off u.mem k (by omega) val _ (h.work_not_stack _ (h.within_wk i hi))
    show u64At (u.mem.writeSize .q (fs e k) val).read a.work = _
    rw [this]; exact c.wsz
  · exact h.saved_fs c.saved k (by omega) val

/-- The accesses of the depth test: the depth and the first depth. -/
def testAcc (e : Env) : List DataAccess := [⟨false, SP e + 8, 8⟩, ⟨false, SP e + 0x10, 8⟩]

/-- One turn: the call of `ssz_subtree_root` and the call of `ssz_hash_pair`. -/
theorem turn {u : Cpu} {lo d : Nat} {acc : ByteArray} (c : LS e m a u 0x7a lo d acc) (hsp : SpineStart lo d)
    (hlo : lo < cnt m a) (T : Nat) (bS sbS : Bytes → Ssz.Contract.SubtreeRoot.Args → Nat)
    (hS : ProgSubOk m a N T bS sbS) :
    ∃ tr g n, n ≤ 11 + T + (38 + Crypto.X86_64.callSteps 64) ∧ SPiece e m a N u g tr n ∧
      LS e m a g 0xa3 lo d (hashPair (subtreeWith (leafF m a) (cnt m a) lo d) acc) := by
  obtain ⟨tr1, v, p1, c1, -⟩ := h.sub_args c
  obtain ⟨tr2, g, k, hk, p2, c2, -, -⟩ := h.sub_run c1 hsp hlo T bS sbS hS
  obtain ⟨tr3, w, p3, c3, -⟩ := h.hash_args c2
  obtain ⟨tr4, f, k', hk', p4, c4, -, -⟩ := h.hash_run c3
  exact ⟨_, f, 5 + (1 + k) + 4 + (1 + k'), by omega, ((((p1.piece.append p2).append p3.piece).append p4)), c4⟩

/-- The depth test and the `je`. -/
theorem test {g : Cpu} {lo d : Nat} {acc : ByteArray} (c : LS e m a g 0xa3 lo d acc) (hd : d < 2 ^ 64) :
    ∃ tr w, AP e m a N g w tr 3 (testAcc e) ∧ (d = d0 m a → LS e m a w 0xc6 lo d acc) ∧
      (d ≠ d0 m a → LS e m a w 0xaf lo d acc) ∧ w.regs.get .rcx = nv d ∧ w.mem = g.mem := by
  have r := h.room; have := h.big
  have t0 := h.text_core c.core
  have lv := c.core.live
  have hd0 := h.d0_lt
  obtain ⟨tr1, p1⟩ := block_ap (e := e) (m := m) (a := a) (N := N) 0xa3 dB l_d g c.rip
    (d_straight g lv e.link t0) d_plain (by
      rw [d_access g lv, c.core.rsp]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      left
      rcases hacc with rfl | rfl <;> simp only at hj ⊢
      · exact h.sp_stack 8 (by decide) j hj
      · exact h.sp_stack 0x10 (by decide) j hj)
    (fun x hx => by rw [d_rsp g lv x hx, c.core.rsp]; exact h.dsp)
  have p1 := p1.congr (A' := testAcc e) (by rw [d_access g lv, c.core.rsp] <;> rfl)
  obtain ⟨l1, rip1, mem1, fl1, rcx1, oth1⟩ := d_facts g lv
  generalize hs1 : runBlock dB g = s1 at p1 l1 rip1 mem1 fl1 rcx1 oth1
  have pc1 : s1.rip = pcAt e.link 0xad := by rw [rip1, c.rip]; exact pcOf_next pr e.link 0xa3 10
  have t1 : TextLoaded e.link s1.mem := by rw [mem1]; exact t0
  have rsp1 : s1.regs.get .rsp = SP e := by rw [oth1 .rsp (by decide), c.core.rsp]
  have p2 := jcc_ap (e := e) (m := m) (a := a) (N := N) 0xad 0xc6 .e 0x17 l_je (t_je e.link) (by decide)
    h.adm.valid s1 pc1 l1 t1 (by rw [rsp1]; exact h.dsp)
  have r8 : g.mem.readSize .q (g.regs.get .rsp + 8) = nv d := by
    rw [c.core.rsp, show SP e + 8 = fs e 8 from sp_add (e := e) 8]; exact c.d
  have r16 : g.mem.readSize .q (g.regs.get .rsp + 0x10) = nv (d0 m a) := by
    rw [c.core.rsp, show SP e + 0x10 = fs e 0x10 from sp_add (e := e) 0x10]; exact c.core.sD
  have ev : Cc.e.eval s1.flags = decide (d = d0 m a) := by
    rw [fl1, r8, r16, Ssz.X86_64.ssz_value_level.e_sub]
    exact decide_eq_decide.mpr ⟨ssz_child_level.nv_inj hd hd0, fun q => by rw [q]⟩
  simp only [ev] at p2
  have core1 : Core e m a s1 := c.core.congr' l1 (by rw [fl1]; exact (by rw [df_sub]; exact c.core.df))
    (fun q hq => by rw [oth1 q (by rcases hq with rfl | rfl | rfl | rfl | rfl <;> decide)]) mem1
  have rcx : s1.regs.get .rcx = nv d := by rw [rcx1]; exact r8
  refine ⟨_, _, (p1.append p2).congr (by simp only [List.append_nil]), fun hq => ?_, fun hq => ?_, ?_⟩
  · refine ⟨core1.congr' l1 (by exact core1.df) (fun q _ => rfl) rfl, ?_, by exact (by rw [mem1]; exact c.lo), by exact (by rw [mem1]; exact c.d), by exact (by rw [mem1]; exact c.out)⟩
    show (if decide (d = d0 m a) = true then pcAt e.link 0xc6 else pcAt e.link (0xad + 2)) = _
    rw [if_pos (by simp [hq])]
  · refine ⟨core1.congr' l1 (by exact core1.df) (fun q _ => rfl) rfl, ?_, by exact (by rw [mem1]; exact c.lo), by exact (by rw [mem1]; exact c.d), by exact (by rw [mem1]; exact c.out)⟩
    show (if decide (d = d0 m a) = true then pcAt e.link 0xc6 else pcAt e.link (0xad + 2)) = _
    rw [if_neg (by simp [hq])]
  · exact ⟨rcx, mem1⟩

end Setup

end Ssz.X86_64.ssz_progressive_root
