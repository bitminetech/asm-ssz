import SszProofs.X86_64.ssz_subtree_root.Loop8

/-! Bit `j` of `m` clear (0x1b6), one closing turn (`close_turn`) and the closing loop
(`close_loop`) of `ssz_subtree_root` against `closeRun`. -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference.CallSite.SubtreeCall
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI ld cmpMI movR)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

/-- Bit `j` of `m` clear, from 0x1b6 to 0x1d7. -/
theorem bit_clear {u : Cpu} {j : Nat} {F : Frontier} {hc : ByteArray} {p : Bool} (s : CSt e m a u j F hc p)
    (pc : u.rip = pcAt e.link 0x1b6) (hj : j < dp m a) (hb : (mm m a).testBit j = false) :
    ∃ tr v n, n ≤ closeTurn - 7 ∧ SPiece e m a N u v tr n ∧
      CSt e m a v j F (closeStep F (mm m a) j p hc).2 (closeStep F (mm m a) j p hc).1 ∧ v.rip = pcAt e.link 0x1d7 := by
  have c := s.l.core
  have d64 := h.depth_le64
  have s28 : u.regs.get .rsp + 0x28 = fs e 0x28 := by rw [c.rsp, h.sp_add]; rfl
  have p1 := h.one_frame 0x1b6 _ l_cmpQ u c pc rfl rfl (by
    rw [cmpMI, accessOf_cmpMI]; intro x hx; simp only [List.mem_singleton] at hx; subst hx
    exact ⟨rfl, 0x28, by omega, rfl⟩)
  rw [cmpMI, ssz_get_generalized_index.cmpMI_step u c.live] at p1
  generalize hs1 : ({u with rip := u.rip + BitVec.ofNat 64 6, flags := Flags.sub .q (u.mem.readSize .q (u.regs.get .rsp + 0x28)) 0 u.flags} : Cpu) = s1 at p1
  have l1 : s1.ms = none := by rw [← hs1]; exact c.live
  have m1 : CSt e m a s1 j F hc p := h.cst_transfer s l1
    (by rw [← hs1]; show (Flags.sub _ _ _ _).df = false; rw [df_sub]; exact c.df) (fun g _ => by rw [← hs1])
    (by rw [← hs1])
  have p2 := jcc_piece (N := N) (Al := Allowed m a) (C := CallOk) 0x1bc 2 0x1d7 .e 0x19 l_jeQ (t_jeQ e.link)
    (by decide) h.adm.valid s1 (by rw [← hs1]; show u.rip + _ = _; rw [pc, pcOf_next]) l1 (h.text_core m1.l.core)
    (by rw [m1.l.core.rsp]; exact h.dsp)
  have ev : Cc.e.eval s1.flags = !p := by
    rw [← hs1]; show Cc.e.eval (Flags.sub _ _ _ _) = _
    rw [ssz_get_generalized_index.e_sub, s28, s.p28, pend_e]
  rw [ev] at p2
  have hst : closeStep F (mm m a) j p hc =
      if p then (true, hashPair hc (EthLib.Serialization.Ssz.zeroSubtree j)) else (false, hc) := by
    unfold closeStep; rw [if_neg (by rw [hb]; decide)]
  rw [hst]
  cases p
  · exact ⟨_, _, 2, by show 2 ≤ 21 + hpSteps - 7; omega, p1.append p2,
      h.cst_transfer m1 l1 m1.l.core.df (fun _ _ => rfl) rfl, rfl⟩
  · generalize hs2 : ({s1 with rip := if (!true) = true then pcAt e.link 0x1d7 else pcAt e.link (0x1bc + 2)} : Cpu) = s2 at p2
    have m2 : CSt e m a s2 j F hc true := h.cst_transfer m1 (by rw [← hs2]; exact l1) (by rw [← hs2]; exact m1.l.core.df)
      (fun _ _ => by rw [← hs2]) (by rw [← hs2])
    have c2 := m2.l.core
    have pc2 : s2.rip = pcAt e.link 0x1be := by rw [← hs2]; rfl
    have cf := h.ctxFits
    obtain ⟨tr3, p3⟩ := block_piece (N := N) (Al := Allowed m a) (C := CallOk) st member 0x1be c2B l_c2 s2 pc2
      (c2_straight s2 c2.live e.link (h.text_core c2)) c2_plain (by
        rw [c2_access s2 c2.live]
        intro acc hacc jj hjj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
        subst hacc
        right; right; show readable m a _ ∨ writable m a _; left
        have hj' : jj < 8 := hjj
        rw [c2.rbx, nv_add, nv_add, show (0x28 : Val).toNat = 40 from rfl, toNat_ofNat_lt (show jj < 2 ^ 64 by omega),
          show a.ctx + 40 + jj = a.ctx + (40 + jj) by omega]
        exact h.within_ctx _ (by omega))
      (fun x hx => by rw [c2_rsp s2 c2.live x hx, c2.rsp]; exact h.dsp)
    obtain ⟨l3, rip3, mem3, df3, rdi3, rsi3, rdx3, rcx3, oth3⟩ := c2_facts s2 c2.live
    generalize hs3 : runBlock c2B s2 = s3 at p3 l3 rip3 mem3 df3 rdi3 rsi3 rdx3 rcx3 oth3
    have m3 : CSt e m a s3 j F hc true := h.cst_transfer m2 l3 (by rw [df3]; exact c2.df)
      (fun g hg => oth3 g (by rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide)
        (by rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide)
        (by rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide)
        (by rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide)) mem3
    rw [m2.l.rbp, c2.rbx, h.ctx_zero_core c2, h.zero_addr j (by omega)] at rdx3
    obtain ⟨tr4, f, k4, hk4, p4, cf4, ripf⟩ := h.close_hash 0x1d2 _ l_callQ (by decide) _ l_inc41 rfl (by decide) m3
      (by rw [rip3, pc2, pcOf_next]) _ _ h.h_node (h.zero_node j (by omega)) (by rw [rdi3, c2.rbx])
      (by rw [rsi3, c2.r15]) rdx3 (by rw [rcx3, c2.r15])
    rw [m3.l.hv, h.zero_root m3.l.core.keep j (by omega)] at cf4
    exact ⟨_, f, _, by simp only [c2B, List.length_cons, List.length_nil]; show _ ≤ 21 + hpSteps - 7; omega,
      ((p1.append p2).append p3).append p4, cf4, ripf⟩

/-- One closing turn from 0x170 back to label 41. -/
theorem close_turn {u : Cpu} {j : Nat} {F : Frontier} {hc : ByteArray} {p : Bool} (s : CSt e m a u j F hc p)
    (pc : u.rip = pcAt e.link 0x170) (hj : j < dp m a) :
    ∃ tr v n, n ≤ closeTurn ∧ SPiece e m a N u v tr n ∧
      CSt e m a v (j + 1) F (closeStep F (mm m a) j p hc).2 (closeStep F (mm m a) j p hc).1 ∧
      v.rip = pcAt e.link 0x169 := by
  have d64 := h.depth_le64
  obtain ⟨tr1, s1, p1, m1, rip1⟩ := h.bit41 s pc hj
  have fin : ∀ {v : Cpu} {n : Nat} {tr : List (Val × Instr)}, n ≤ closeTurn - 7 → SPiece e m a N s1 v tr n →
      CSt e m a v j F (closeStep F (mm m a) j p hc).2 (closeStep F (mm m a) j p hc).1 → v.rip = pcAt e.link 0x1d7 →
      ∃ tr v n, n ≤ closeTurn ∧ SPiece e m a N u v tr n ∧
        CSt e m a v (j + 1) F (closeStep F (mm m a) j p hc).2 (closeStep F (mm m a) j p hc).1 ∧
        v.rip = pcAt e.link 0x169 := by
    intro v n tr hn P cv rv
    obtain ⟨tr3, w, p3, cw, rw'⟩ := h.close_inc cv rv (by omega)
    exact ⟨_, w, _, by show _ ≤ 21 + hpSteps; have : n ≤ 21 + hpSteps - 7 := hn; omega, (p1.append P).append p3, cw, rw'⟩
  cases hb : (mm m a).testBit j
  · rw [hb, if_neg (by decide)] at rip1
    obtain ⟨tr2, v, n, hn, P, cv, rv⟩ := h.bit_clear m1 rip1 hj hb
    exact fin hn P cv rv
  · rw [hb, if_pos rfl] at rip1
    obtain ⟨tr2, v, n, hn, P, cv, rv⟩ := h.bit_set m1 rip1 hj hb
    exact fin hn P cv rv

/-- The closing loop from label 41 with RBP = `j` to 0x1dc, against `closeRun`. -/
theorem close_loop (n : Nat) : ∀ {u : Cpu} {j : Nat} {F : Frontier} {hc : ByteArray} {p : Bool},
    n + j = dp m a → CSt e m a u j F hc p → u.rip = pcAt e.link 0x169 →
    ∃ tr v q, SPiece e m a N u v tr q ∧ q ≤ n * (closeTurn + 2) + 2 ∧
      CSt e m a v (dp m a) F (closeRun F (mm m a) (dp m a) j p hc).2 (closeRun F (mm m a) (dp m a) j p hc).1 ∧
      v.rip = pcAt e.link 0x1dc := by
  induction n with
  | zero =>
    intro u j F hc p hn s pc
    obtain ⟨tr1, s1, p1, m1, rip1⟩ := h.test41 s pc (by omega)
    rw [if_neg (by omega)] at rip1
    have e1 : closeRun F (mm m a) (dp m a) j p hc = (p, hc) := by rw [closeRun, if_neg (by omega)]
    rw [e1, show dp m a = j by omega]
    exact ⟨_, s1, 2, p1, by omega, m1, rip1⟩
  | succ n ih =>
    intro u j F hc p hn s pc
    obtain ⟨tr1, s1, p1, m1, rip1⟩ := h.test41 s pc (by omega)
    rw [if_pos (by omega)] at rip1
    obtain ⟨tr2, s2, n2, hn2, p2, m2, rip2⟩ := h.close_turn m1 rip1 (by omega)
    obtain ⟨tr3, s3, n3, p3, hn3, m3, rip3⟩ := ih (j := j + 1) (by omega) m2 rip2
    rw [closeRun_step F (mm m a) (dp m a) j p hc (by omega)]
    refine ⟨_, s3, _, (p1.append p2).append p3, ?_, m3, rip3⟩
    rw [Nat.succ_mul]; omega

end Setup

end Ssz.X86_64.ssz_subtree_root
