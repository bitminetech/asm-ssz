import SszProofs.X86_64.ssz_subtree_root.Loop2

/-! Label 21 of `ssz_subtree_root` (0xff): while bit `j` of the leaf counter is 1,
`h := hash_pair(F[j], h)` and `j += 1` (`mergeRun`). -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI ld cmpMI movR)
open Crypto.ARM64.Imported (DataAccess)

/-- The merge loop state: `LSt` and the counter `j` in frame slot 0x38. -/
structure MSt (e : Env) (m : Bytes) (a : Args) (u : Cpu) (k j : Nat) (F : Frontier) (hc : ByteArray) : Prop where
  l : LSt e m a u k F hc
  j38 : u.mem.readSize .q (fs e 0x38) = nv j

/-- One merge turn: 13 instructions and one `ssz_hash_pair` call. -/
abbrev mergeTurn : Nat := 13 + hpSteps

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem k_lt (k : Nat) (hk : k < mm m a) : k < 2 ^ dp m a ∧ k + 2 ≤ 2 ^ 64 := by
  have := Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot.levelAt_count_lt m a.level
  have : cnt m a = (levelAt m a.level).count := rfl
  have d64 := h.depth_le64
  have h1 : mm m a ≤ cnt m a - lo0 m a := by unfold mm subtreeLeaves; split <;> omega
  refine ⟨?_, by omega⟩
  by_cases q : dp m a < 64
  · have : mm m a ≤ 2 ^ dp m a := by unfold mm subtreeLeaves; rw [if_pos q]; omega
    omega
  · have : dp m a = 64 := by omega
    rw [this]; omega

/-- The test of label 21: `m21B` and `je` (5 instructions); to 0x10e when bit `j` is 1, else 0x12b. -/
theorem test21 {u : Cpu} {k j : Nat} {F : Frontier} {hc : ByteArray} (s : MSt e m a u k j F hc)
    (pc : u.rip = pcAt e.link 0xff) (hk : k < mm m a) (hj : j < 64) :
    ∃ tr v, SPiece e m a N u v tr 5 ∧ MSt e m a v k j F hc ∧ v.regs.get .rcx = nv j ∧
      v.rip = (if k.testBit j then pcAt e.link 0x10e else pcAt e.link 0x12b) := by
  have c := s.l.core
  have text := h.text_core c
  obtain ⟨kd, k64⟩ := h.k_lt k hk
  have s38 : u.regs.get .rsp + 0x38 = fs e 0x38 := by rw [c.rsp, h.sp_add]; rfl
  obtain ⟨tr1, p1⟩ := block_piece (N := N) (Al := Allowed m a) (C := CallOk) st member 0xff m21B l_m21 u pc
    (m21_straight u c.live e.link text) m21_plain (by
      rw [m21_access u c.live]
      intro acc hacc jj hjj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc; left; exact h.fs_acc u c false 0x38 (by decide) jj (by simpa using hjj))
    (fun x hx => by rw [m21_rsp u c.live x hx, c.rsp]; exact h.dsp)
  obtain ⟨l1, rip1, mem1, df1, ev1, rcx1, oth1⟩ := m21_facts u c.live
  generalize hs1 : runBlock m21B u = s1 at p1 l1 rip1 mem1 df1 ev1 rcx1 oth1
  have regs1 : ∀ g, g = .rsp ∨ g = .rbx ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 ∨ g = .rbp →
      s1.regs.get g = u.regs.get g := by
    intro g hg
    apply oth1 <;> rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide
  have m1 : MSt e m a s1 k j F hc := ⟨h.lst_transfer s.l l1 (by rw [df1]; exact c.df) regs1 mem1, by rw [mem1]; exact s.j38⟩
  rw [s38, s.j38, s.l.rbp, shr_bit k j (by omega) hj] at ev1
  have p2 := jcc_piece (N := N) (Al := Allowed m a) (C := CallOk) 0x10c 2 0x12b .e 0x1d l_je21 (t_je21 e.link)
    (by decide) h.adm.valid s1 (by rw [rip1, pc, pcOf_next]) l1 (h.text_core m1.l.core)
    (by rw [m1.l.core.rsp]; exact h.dsp)
  rw [ev1] at p2
  refine ⟨_, _, p1.append p2, ⟨h.lst_transfer m1.l l1 m1.l.core.df (fun _ _ => rfl) rfl, m1.j38⟩,
    by show s1.regs.get .rcx = _; rw [rcx1, s38, s.j38], ?_⟩
  show (if (!k.testBit j) = true then pcAt e.link 0x12b else pcAt e.link (0x10c + 2)) = _
  cases k.testBit j <;> rfl

/-- One merge turn from label 21 with bit `j` set, back to label 21. -/
theorem merge_turn {u : Cpu} {k j : Nat} {F : Frontier} {hc : ByteArray} (s : MSt e m a u k j F hc)
    (pc : u.rip = pcAt e.link 0xff) (hk : k < mm m a) (hj : j < 64) (hjd : j ≤ dp m a)
    (hb : k.testBit j = true) :
    ∃ tr v n, SPiece e m a N u v tr n ∧ n ≤ mergeTurn ∧ MSt e m a v k (j + 1) F (hashPair (F j) hc) ∧
      v.rip = pcAt e.link 0xff := by
  have r := h.room; have := h.big
  obtain ⟨ws1, ws2, ws3, ws4, ws5⟩ := h.work_split
  have wf := h.workFits
  obtain ⟨tr1, s1, p1, m1, rcx1, rip1⟩ := h.test21 s pc hk hj
  rw [hb, if_pos rfl] at rip1
  have c1 := m1.l.core
  obtain ⟨tr2, p2⟩ := block_piece (N := N) (Al := Allowed m a) (C := CallOk) st member 0x10e mergeB l_merge s1 rip1
    (merge_straight s1 c1.live e.link (h.text_core c1)) merge_plain
    (by rw [merge_access s1 c1.live]; exact safeAcc_nil _ _)
    (fun x hx => by rw [merge_rsp s1 c1.live x hx, c1.rsp]; exact h.dsp)
  obtain ⟨l2, rip2, mem2, df2, rdi2, rsi2, rdx2, rcx2, oth2⟩ := merge_facts s1 c1.live
  generalize hs2 : runBlock mergeB s1 = s2 at p2 l2 rip2 mem2 df2 rdi2 rsi2 rdx2 rcx2 oth2
  have regs2 : ∀ g, g = .rsp ∨ g = .rbx ∨ g = .r12 ∨ g = .r13 ∨ g = .r14 ∨ g = .r15 ∨ g = .rbp →
      s2.regs.get g = s1.regs.get g := by
    intro g hg
    apply oth2 <;> rcases hg with q | q | q | q | q | q | q <;> subst q <;> decide
  have m2 : MSt e m a s2 k j F hc :=
    ⟨h.lst_transfer m1.l l2 (by rw [df2]; exact c1.df) regs2 mem2, by rw [mem2]; exact m1.j38⟩
  have slotA : subtreeSlotAt a.work j = a.work + 8 + 32 * j := rfl
  have hsl : s2.regs.get .rsi = nv (subtreeSlotAt a.work j) := by
    rw [rsi2, c1.r14, rcx1, ssz_level_leaf.shl5 j (by omega), slotA]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_mul, toNat_ofNat_lt (show a.work + 8 < 2 ^ 64 by omega),
      toNat_ofNat_lt (show 32 * j < 2 ^ 64 by omega), toNat_ofNat_lt (show a.work + 8 + 32 * j < 2 ^ 64 by omega)]
    simp; omega
  obtain ⟨tr3, f, k3, hk3, p3, cf, ripf, gf, hf, keepf, slotf⟩ := h.hash_call 0x11f 0xfffffffffffff99c l_callM
    (by decide) _ l_incJ rfl (by decide) s2 m2.l.core (by rw [rip2, rip1, pcOf_next]) _ _ (h.slot_node j hjd)
    h.h_node (by rw [rdi2, c1.rbx]) hsl (by rw [rdx2, c1.r15]) (by rw [rcx2, c1.r15])
  have mf : MSt e m a f k j F (hashPair (F j) hc) := by
    refine ⟨⟨cf, by rw [gf .rbp (by simp [calleeSaved])]; exact m2.l.rbp, h.fr_keep m2.l.fr keepf, ?_,
      h.wz_keep m2.l.wz keepf⟩, by rw [slotf 0x38 (by omega)]; exact m2.j38⟩
    rw [hf, m2.l.fr j hjd, m2.l.hv]
  have p4 := h.one_frame 0x124 _ l_incJ f cf ripf rfl rfl (by
    intro x hx
    obtain ⟨xa, xb⟩ := accessOf_incM .rsp 0x38 5 f x hx
    exact ⟨xb, 0x38, by omega, xa⟩)
  rw [incM, incM_step' f cf.live] at p4
  have s38 : f.regs.get .rsp + 0x38 = fs e 0x38 := by rw [cf.rsp, h.sp_add]; rfl
  generalize hs4 : ({f with rip := f.rip + BitVec.ofNat 64 5, flags := Flags.inc .q (f.mem.readSize .q (f.regs.get .rsp + 0x38)) f.flags, mem := f.mem.writeSize .q (f.regs.get .rsp + 0x38) (f.mem.readSize .q (f.regs.get .rsp + 0x38) + 1#64)} : Cpu) = s4 at p4
  have m4 : MSt e m a s4 k (j + 1) F (hashPair (F j) hc) := by
    refine ⟨h.lst_fs mf.l 0x38 (by simp) (nv (j + 1)) (by rw [← hs4]; exact cf.live)
      (by rw [← hs4]; show (Flags.inc _ _ _).df = false; rw [df_inc]; exact cf.df) (fun _ _ => by rw [← hs4])
      (by rw [← hs4]; show f.mem.writeSize .q _ _ = _; rw [s38, mf.j38, ← BitVec.ofNat_add]), ?_⟩
    rw [← hs4]; show (f.mem.writeSize .q _ _).readSize .q _ = _
    rw [s38, load_store, mf.j38, ← BitVec.ofNat_add]
  have p5 := jmp_piece (N := N) (Al := Allowed m a) (C := CallOk) 0x129 2 0xff _ l_jmp21 (t_jmp21 e.link) (by decide)
    h.adm.valid s4 (by rw [← hs4]; show f.rip + _ = _; rw [ripf, pcOf_next]) m4.l.core.live (h.text_core m4.l.core)
    (by rw [m4.l.core.rsp]; exact h.dsp)
  refine ⟨_, _, _, (((p1.append p2).append p3).append p4).append p5, by
      simp only [mergeB, List.length_cons, List.length_nil]; show _ ≤ 13 + hpSteps; omega,
    ⟨h.lst_transfer m4.l m4.l.core.live m4.l.core.df (fun _ _ => rfl) rfl, m4.j38⟩, rfl⟩

/-- The end of label 21: bit `j` is 0, to the store at 0x12b (5 instructions). -/
theorem merge_end {u : Cpu} {k j : Nat} {F : Frontier} {hc : ByteArray} (s : MSt e m a u k j F hc)
    (pc : u.rip = pcAt e.link 0xff) (hk : k < mm m a) (hj : j < 64) (hb : k.testBit j = false) :
    ∃ tr v, SPiece e m a N u v tr 5 ∧ MSt e m a v k j F hc ∧ v.rip = pcAt e.link 0x12b := by
  obtain ⟨tr1, s1, p1, m1, _, rip1⟩ := h.test21 s pc hk hj
  rw [hb, if_neg (by decide)] at rip1
  exact ⟨_, _, p1, m1, rip1⟩

/-- Bits `0 … j−1` of `k < m` set: `j < 64` and `j ≤ depth`. -/
theorem bits_bound {k j : Nat} (hk : k < mm m a) (bits : ∀ i < j, k.testBit i = true) : j < 64 ∧ j ≤ dp m a := by
  obtain ⟨kd, k64⟩ := h.k_lt k hk
  have ab := all_bits j k bits
  constructor
  · by_contra q
    have : 2 ^ 64 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  · by_contra q
    have : 2 ^ (dp m a + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.pow_succ] at this
    omega

/-- Label 21 from `j` with bits `0 … j−1` of `k` set: up to the store, with `mergeRun`. -/
theorem merge_loop (n : Nat) : ∀ {u : Cpu} {k j : Nat} {F : Frontier} {hc : ByteArray},
    n + j = 64 → MSt e m a u k j F hc → u.rip = pcAt e.link 0xff → k < mm m a →
    (∀ i < j, k.testBit i = true) →
    ∃ tr v q, SPiece e m a N u v tr q ∧ q ≤ n * mergeTurn + 5 ∧ MSt e m a v k (mergeRun F k j hc).1 F
      (mergeRun F k j hc).2 ∧ v.rip = pcAt e.link 0x12b ∧ (mergeRun F k j hc).1 ≤ dp m a := by
  induction n with
  | zero =>
    intro u k j F hc hn s pc hk bits
    have := (h.bits_bound hk bits).1
    omega
  | succ n ih =>
    intro u k j F hc hn s pc hk bits
    obtain ⟨hj, hjd⟩ := h.bits_bound hk bits
    obtain ⟨kd, k64⟩ := h.k_lt k hk
    cases hb : k.testBit j with
    | false =>
      obtain ⟨tr, v, p, mv, rv⟩ := h.merge_end s pc hk hj hb
      have e1 : mergeRun F k j hc = (j, hc) := by rw [mergeRun, dif_neg (by rw [hb]; decide)]
      rw [e1]
      exact ⟨tr, v, 5, p, by omega, mv, rv, hjd⟩
    | true =>
      obtain ⟨tr, v, q, p, hq, mv, rv⟩ := h.merge_turn s pc hk hj hjd hb
      obtain ⟨tr', w, q', p', hq', mw, rw', hd⟩ := ih (j := j + 1) (by omega) mv rv hk (fun i hi => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
        · exact bits i hi
        · rw [hi]; exact hb)
      have e1 : mergeRun F k j hc = mergeRun F k (j + 1) (hashPair (F j) hc) := by
        rw [mergeRun, dif_pos hb]
      rw [e1]
      refine ⟨_, w, _, p.append p', ?_, mw, rw', hd⟩
      rw [Nat.add_mul, Nat.one_mul]; omega

end Setup

end Ssz.X86_64.ssz_subtree_root
