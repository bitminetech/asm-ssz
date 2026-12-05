import SszProofs.X86_64.ssz_decode_value.DecodePubSeqPoint
import SszProofs.X86_64.ssz_decode_value.PathEN3

/-! Relative executions through the variable-size sequence child loop. -/
namespace Ssz.X86_64.ssz_decode_value

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_get_generalized_index (ae_sub ne_logic testRR_step stImm_step)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt nestedStep nestedStart nestedStop)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)
open Crypto.ARM64.Imported (DataAccess)

set_option maxRecDepth 100000

structure NestTrace (e : Env) (m : Bytes) (a : Args) (u : Cpu) (r b : Nat) (stp : DState)
    (count k : Nat) (stk : DState) : Prop where
  point : TracePoint e m a u 1888 stk
  kle : k ≤ count
  rbp : u.regs.get .rbp = nv (scope m a)
  l48 : lw e u 0x48 = nv ((D m a).nodeAddr (nd m a).element)
  l50 : lw e u 0x50 = nv count
  l58 : lw e u 0x58 = nv (pos m a)
  l60 : lw e u 0x60 = nv k
  walk : (List.range k).foldlM (nestedStep m (kid m a) (nd m a).element (pos m a) (scope m a) count)
    (nestedStart r b stp count) = .ok stk

def nestHeadCode (last : Prop) [Decidable last] : List Instr :=
  [i1888, i1893, i1898, i1900, i1905, i1908, i1912, i1915, i1920] ++ (if last then [] else [i1922])

def nestHeadAccess (e : Env) (m : Bytes) (a : Args) (k : Nat) (last : Prop) [Decidable last] : List DataAccess :=
  [⟨false, SP e + 0x60#64, 8⟩, ⟨false, SP e + 0x50#64, 8⟩, ⟨false, SP e + 0x58#64, 8⟩,
    ⟨false, nv (pos m a + 4 * k), 4⟩, ⟨false, SP e + 0x50#64, 8⟩] ++
    (if last then [] else [⟨false, nv (pos m a + 4 * (k + 1)), 4⟩])

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

private theorem piece_rdC8 {s : Cpu} {j : Nat} {st : DState} (g : TracePoint e m a s j st) :
    SafeAcc e (Allowed m a) [⟨false, s.regs.get .r13 + 0x8#64, 8⟩] ∧
      s.mem.readSize .q (s.regs.get .r13 + 0x8#64) = nv st.next := by
  rw [g.core.fr.r13]
  refine ⟨h.sf1 (fun i hi => Or.inr (Or.inr (allowed_rd (Or.inl (h.cursor_readable _
    (h.cursor_byte 8 i (Or.inr rfl) hi)))))), ?_⟩
  rw [h.cur8']
  exact g.cur.nextWord

set_option maxHeartbeats 8000000 in
theorem nest_head_observed {u : Cpu} {r b : Nat} {stp stk : DState} {count k : Nat} (F : NestF m a r b stp count)
    (I : NestTrace e m a u r b stp count k stk) (hk : k < count) :
    ∃ t s, DPiece e m a u s t (if count ≤ k + 1 then 9 else 10) ∧ TracePoint e m a s 1926 stk ∧ s.regs.get .rax = nv (u32At m (pos m a + 4 * k)) ∧
      s.regs.get .r9 = nv (nestedStop m (pos m a) (scope m a) count k) ∧ s.regs.get .rsi = nv (pos m a) ∧
      s.regs.get .rbp = nv (scope m a) ∧ s.mem = u.mem ∧
      t.map Prod.snd = nestHeadCode (count ≤ k + 1) ∧
      accessList (observe u (t.map Prod.snd)) = nestHeadAccess e m a k (count ≤ k + 1) := by
  have g0 := I.point
  have co0 := g0.core
  have l0 := co0.fr.live
  have hsc := sc_lt m a
  have hend := (enc_fit h.entry).2
  have hc64 : count < 2 ^ 64 := by have := F.fsc; omega
  -- 1888: rcx := [SP + 0x60]
  obtain ⟨sf1, v1⟩ := h.rdS co0 0x60 (by omega)
  obtain ⟨s1, p1, g1, rg1, mm1, ff1⟩ := h.piece_adv g0 i1888_l rfl rfl
    (by rw [accessOf_load u 5 .rcx .rsp 0x60#64]; exact sf1)
    (movLoad_step u l0 .rcx .rsp 0x60#64 5) (keepR .rcx (by decide) _ _) rfl
  have l1 := g1.core.fr.live
  have co1 := g1.core
  have x1 : s1.regs.get .rcx = nv k := by rw [rg1, Regs.get_set_same, v1]; exact I.l60
  -- 1893: cmp rcx, [SP + 0x50]
  obtain ⟨sf2, v2⟩ := h.rdS co1 0x50 (by omega)
  have l50' : lw e s1 0x50 = nv count := by show s1.mem.readSize .q _ = _; rw [mm1]; exact I.l50
  obtain ⟨s2, p2, g2, rg2, mm2, ff2⟩ := h.piece_adv g1 i1893_l rfl rfl
    (by rw [Acc2.cmpRM s1 5 .rcx .rsp 0x50#64]; exact sf2)
    (cmpRMq_step s1 l1 .rcx .rsp 0x50#64 5) (keepR0 _) (df_sub _ _ _ _)
  have fz : Cc.ae.eval s2.flags = false := by
    rw [ff2, ae_sub, x1, v2, l50', toNat_ofNat_lt hc64, toNat_ofNat_lt (by omega)]
    exact decide_eq_false (by omega)
  -- 1898: jae 1994, not taken
  obtain ⟨p3, g3⟩ := h.piece_jf g2 i1898_l fz
  generalize hs3 : ({s2 with rip := pcOf dv e.link (1898 + 2)} : Cpu) = s3 at g3 p3
  have l3 := g3.core.fr.live
  have co3 := g3.core
  have rs3 : ∀ x, s3.regs.get x = s1.regs.get x := by intro x; rw [← hs3]; show s2.regs.get x = _; rw [rg2]
  have ms3 : s3.mem = u.mem := by rw [← hs3]; show s2.mem = _; rw [mm2, mm1]
  -- 1900: rsi := [SP + 0x58]
  obtain ⟨sf4, v4⟩ := h.rdS co3 0x58 (by omega)
  obtain ⟨s4, p4, g4, rg4, mm4, ff4⟩ := h.piece_adv g3 i1900_l rfl rfl
    (by rw [accessOf_load s3 5 .rsi .rsp 0x58#64]; exact sf4)
    (movLoad_step s3 l3 .rsi .rsp 0x58#64 5) (keepR .rsi (by decide) _ _) rfl
  have l4 := g4.core.fr.live
  have ms4 : s4.mem = u.mem := by rw [mm4, ms3]
  have x4 : s4.regs.get .rsi = nv (pos m a) := by
    rw [rg4, Regs.get_set_same, v4]; show s3.mem.readSize .q _ = _; rw [ms3]; exact I.l58
  have x4c : s4.regs.get .rcx = nv k := by rw [rg4, Regs.get_set_ne _ _ _ _ (by decide), rs3]; exact x1
  -- 1905: eax := [rsi + 4 * rcx]
  have hx1 : pos m a ≤ pos m a + 4 * k ∧ pos m a + 4 * k + 4 ≤ endAddr m a :=
    ⟨by omega, by have := F.fit; omega⟩
  obtain ⟨hr1, al1⟩ := h.en_enc32 g4.cur hx1
  obtain ⟨s5, p5, g5, rg5, mm5, ff5⟩ := h.piece_adv g4 i1905_l rfl rfl
    (by rw [show accessOf i1905 s4 = _ from Acc2.ld32x s4 3 .rax .rsi .rcx, x4, x4c, en_reg4]
        exact h.sf1 (fun i hi => Or.inr (Or.inr (al1 i hi))))
    (ld32x_step s4 l4 .rax .rsi .rcx 3) (keepR .rax (by decide) _ _) rfl
  have l5 := g5.core.fr.live
  have ms5 : s5.mem = u.mem := by rw [mm5, ms4]
  have x5 : s5.regs.get .rax = nv (u32At m (pos m a + 4 * k)) := by
    rw [rg5, Regs.get_set_same, x4, x4c, en_reg4, hr1, en_and32 _ (en_u32_lt _ _)]
  have x5s : s5.regs.get .rsi = nv (pos m a) := by rw [rg5, Regs.get_set_ne _ _ _ _ (by decide)]; exact x4
  have x5c : s5.regs.get .rcx = nv k := by rw [rg5, Regs.get_set_ne _ _ _ _ (by decide)]; exact x4c
  have x5b : s5.regs.get .rbp = nv (scope m a) := by
    rw [rg5, Regs.get_set_ne _ _ _ _ (by decide), rg4, Regs.get_set_ne _ _ _ _ (by decide), rs3, rg1,
      Regs.get_set_ne _ _ _ _ (by decide)]; exact I.rbp
  -- 1908: rdx := rcx + 1
  obtain ⟨s6, p6, g6, rg6, mm6, ff6⟩ := h.piece_adv g5 i1908_l rfl rfl
    (by rw [accessOf_lea s5 4 .rdx {base := some .rcx, disp := 1#64}]; exact safeAcc_nil _ _)
    (lea_step s5 l5 .rdx .rcx 1#64 4) (keepR .rdx (by decide) _ _) rfl
  have l6 := g6.core.fr.live
  have ms6 : s6.mem = u.mem := by rw [mm6, ms5]
  have x6 : s6.regs.get .rdx = nv (k + 1) := by
    rw [rg6, Regs.get_set_same, x5c, ← BitVec.ofNat_add]
  have x6a : s6.regs.get .rax = nv (u32At m (pos m a + 4 * k)) := by
    rw [rg6, Regs.get_set_ne _ _ _ _ (by decide)]; exact x5
  have x6s : s6.regs.get .rsi = nv (pos m a) := by rw [rg6, Regs.get_set_ne _ _ _ _ (by decide)]; exact x5s
  have x6b : s6.regs.get .rbp = nv (scope m a) := by rw [rg6, Regs.get_set_ne _ _ _ _ (by decide)]; exact x5b
  -- 1912: r9 := rbp
  obtain ⟨s7, p7, g7, rg7, mm7, ff7⟩ := h.piece_adv g6 i1912_l rfl rfl
    (by rw [accessOf_movReg s6 3 .r9 .rbp]; exact safeAcc_nil _ _)
    (movReg_step s6 l6 .r9 .rbp 3) (keepR .r9 (by decide) _ _) rfl
  have l7 := g7.core.fr.live
  have co7 := g7.core
  have ms7 : s7.mem = u.mem := by rw [mm7, ms6]
  have x7 : s7.regs.get .r9 = nv (scope m a) := by rw [rg7, Regs.get_set_same]; exact x6b
  have x7a : s7.regs.get .rax = nv (u32At m (pos m a + 4 * k)) := by
    rw [rg7, Regs.get_set_ne _ _ _ _ (by decide)]; exact x6a
  have x7s : s7.regs.get .rsi = nv (pos m a) := by rw [rg7, Regs.get_set_ne _ _ _ _ (by decide)]; exact x6s
  have x7d : s7.regs.get .rdx = nv (k + 1) := by rw [rg7, Regs.get_set_ne _ _ _ _ (by decide)]; exact x6
  have x7b : s7.regs.get .rbp = nv (scope m a) := by rw [rg7, Regs.get_set_ne _ _ _ _ (by decide)]; exact x6b
  -- 1915: cmp rdx, [SP + 0x50]
  obtain ⟨sf8, v8⟩ := h.rdS co7 0x50 (by omega)
  have l50'' : lw e s7 0x50 = nv count := by show s7.mem.readSize .q _ = _; rw [ms7]; exact I.l50
  obtain ⟨s8, p8, g8, rg8, mm8, ff8⟩ := h.piece_adv g7 i1915_l rfl rfl
    (by rw [Acc2.cmpRM s7 5 .rdx .rsp 0x50#64]; exact sf8)
    (cmpRMq_step s7 l7 .rdx .rsp 0x50#64 5) (keepR0 _) (df_sub _ _ _ _)
  have l8 := g8.core.fr.live
  have ms8 : s8.mem = u.mem := by rw [mm8, ms7]
  have hae : Cc.ae.eval s8.flags = decide (count ≤ k + 1) := by
    rw [ff8, ae_sub, x7d, v8, l50'', toNat_ofNat_lt hc64, toNat_ofNat_lt (by omega)]
  have A1 : accessList (observe u [i1888]) = [⟨false, SP e + 0x60#64, 8⟩] := by
    simp [observe, accessList, accessOf_load, co0.fr.rsp]
  have A2 : accessList (observe s1 [i1893]) = [⟨false, SP e + 0x50#64, 8⟩] := by
    simp [observe, accessList, Acc2.cmpRM, co1.fr.rsp]
  have A3 : accessList (observe s2 [i1898]) = [] := by
    simp [observe, accessList, accessOf_jcc]
  have A4 : accessList (observe s3 [i1900]) = [⟨false, SP e + 0x58#64, 8⟩] := by
    simp [observe, accessList, accessOf_load, co3.fr.rsp]
  have A5 : accessList (observe s4 [i1905]) = [⟨false, nv (pos m a + 4 * k), 4⟩] := by
    simp only [observe, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show accessOf i1905 s4 = _ from Acc2.ld32x s4 3 .rax .rsi .rcx, x4, x4c, en_reg4]
  have A6 : accessList (observe s5 [i1908]) = [] := by
    simp [observe, accessList, accessOf_lea]
  have A7 : accessList (observe s6 [i1912]) = [] := by
    simp [observe, accessList, accessOf_movReg]
  have A8 : accessList (observe s7 [i1915]) = [⟨false, SP e + 0x50#64, 8⟩] := by
    simp [observe, accessList, Acc2.cmpRM, co7.fr.rsp]
  have A9 : accessList (observe s8 [i1920]) = [] := by
    simp [observe, accessList, accessOf_jcc]
  have P2 := p1.append p2
  have O2 := piece_access_append p1 p2 A1 A2
  have P3 := P2.append p3
  have O3 := piece_access_append P2 p3 O2 A3
  have P4 := P3.append p4
  have O4 := piece_access_append P3 p4 O3 A4
  have P5 := P4.append p5
  have O5 := piece_access_append P4 p5 O4 A5
  have P6 := P5.append p6
  have O6 := piece_access_append P5 p6 O5 A6
  have P7 := P6.append p7
  have O7 := piece_access_append P6 p7 O6 A7
  have P8 := P7.append p8
  have O8 := piece_access_append P7 p8 O7 A8
  by_cases hlast : count ≤ k + 1
  · -- 1920: jae 1926, taken
    obtain ⟨p9, g9⟩ := h.piece_jt g8 i1920_l 1926 (by decide) (by rw [offset_eq]; rfl) (by rw [hae]; exact decide_eq_true hlast)
    have hstop : nestedStop m (pos m a) (scope m a) count k = scope m a := by
      unfold nestedStop; rw [if_neg (by omega)]
    have O := piece_access_append P8 p9 O8 A9
    refine ⟨_, _, by simpa only [if_pos hlast] using P8.append p9, g9, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show s8.regs.get .rax = _; rw [rg8]; exact x7a
    · show s8.regs.get .r9 = _; rw [rg8, hstop]; exact x7
    · show s8.regs.get .rsi = _; rw [rg8]; exact x7s
    · show s8.regs.get .rbp = _; rw [rg8]; exact x7b
    · show s8.mem = _; rw [ms8]
    · simp only [nestHeadCode, if_pos hlast, List.append_nil]; rfl
    · simpa only [nestHeadAccess, if_pos hlast, List.append_nil, List.nil_append, List.cons_append] using O
  · -- 1920: jae 1926, not taken; 1922: r9d := [rsi + 4 * rdx]
    obtain ⟨p9, g9⟩ := h.piece_jf g8 i1920_l (by rw [hae]; exact decide_eq_false hlast)
    generalize hs9 : ({s8 with rip := pcOf dv e.link (1920 + 2)} : Cpu) = s9 at g9 p9
    have l9 := g9.core.fr.live
    have rs9 : ∀ x, s9.regs.get x = s8.regs.get x := by intro x; rw [← hs9]
    have ms9 : s9.mem = u.mem := by rw [← hs9]; show s8.mem = _; exact ms8
    have hx2 : pos m a ≤ pos m a + 4 * (k + 1) ∧ pos m a + 4 * (k + 1) + 4 ≤ endAddr m a :=
      ⟨by omega, by have := F.fit; omega⟩
    obtain ⟨hr2, al2⟩ := h.en_enc32 g9.cur hx2
    have x9s : s9.regs.get .rsi = nv (pos m a) := by rw [rs9, rg8]; exact x7s
    have x9d : s9.regs.get .rdx = nv (k + 1) := by rw [rs9, rg8]; exact x7d
    obtain ⟨s10, p10, g10, rg10, mm10, ff10⟩ := h.piece_adv g9 i1922_l rfl rfl
      (by rw [show accessOf i1922 s9 = _ from Acc2.ld32x s9 4 .r9 .rsi .rdx, x9s, x9d, en_reg4]
          exact h.sf1 (fun i hi => Or.inr (Or.inr (al2 i hi))))
      (ld32x_step s9 l9 .r9 .rsi .rdx 4) (keepR .r9 (by decide) _ _) rfl
    have hstop : nestedStop m (pos m a) (scope m a) count k = u32At m (pos m a + 4 * (k + 1)) := by
      unfold nestedStop; rw [if_pos (by omega)]
    have A10 : accessList (observe s9 [i1922]) = [⟨false, nv (pos m a + 4 * (k + 1)), 4⟩] := by
      simp only [observe, accessList, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      rw [show accessOf i1922 s9 = _ from Acc2.ld32x s9 4 .r9 .rsi .rdx, x9s, x9d, en_reg4]
    have O := piece_access_append (P8.append p9) p10 (piece_access_append P8 p9 O8 A9) A10
    refine ⟨_, _, by simpa only [if_neg hlast] using (P8.append p9).append p10, g10, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · show s10.regs.get .rax = _
      rw [rg10, Regs.get_set_ne _ _ _ _ (by decide), rs9, rg8]; exact x7a
    · show s10.regs.get .r9 = _
      rw [rg10, Regs.get_set_same, x9s, x9d, en_reg4, hr2, hstop, en_and32 _ (en_u32_lt _ _)]
    · show s10.regs.get .rsi = _
      rw [rg10, Regs.get_set_ne _ _ _ _ (by decide), rs9, rg8]; exact x7s
    · show s10.regs.get .rbp = _
      rw [rg10, Regs.get_set_ne _ _ _ _ (by decide), rs9, rg8]; exact x7b
    · show s10.mem = _; rw [mm10, ms9]
    · simp only [nestHeadCode, if_neg hlast]; rfl
    · simpa only [nestHeadAccess, if_neg hlast, List.append_nil, List.nil_append, List.cons_append] using O

set_option maxHeartbeats 4000000 in
/-- The loop at 1888 with no entry left: label 288. -/
theorem nest_exit_observed {u : Cpu} {r b k : Nat} {stp stk : DState} {count : Nat}
    (F : NestF m a r b stp count) (I : NestTrace e m a u r b stp count k stk) (done : k = count) :
    ∃ t v, DPiece e m a u v t 3 ∧ TracePoint e m a v 1994 stk ∧
      t.map Prod.snd = [i1888, i1893, i1898] ∧ accessList (observe u (t.map Prod.snd)) =
        [⟨false, SP e + 0x60#64, 8⟩, ⟨false, SP e + 0x50#64, 8⟩] := by
  subst k
  have g0 := I.point
  have co0 := g0.core
  have l0 := co0.fr.live
  have hc64 : count < 2 ^ 64 := by have := F.fsc; have := sc_lt m a; omega
  obtain ⟨sf1, v1⟩ := h.rdS co0 0x60 (by omega)
  obtain ⟨s1, p1, g1, rg1, mm1, ff1⟩ := h.piece_adv g0 i1888_l rfl rfl
    (by rw [accessOf_load u 5 .rcx .rsp 0x60#64]; exact sf1)
    (movLoad_step u l0 .rcx .rsp 0x60#64 5) (keepR .rcx (by decide) _ _) rfl
  have l1 := g1.core.fr.live
  have co1 := g1.core
  have x1 : s1.regs.get .rcx = nv count := by rw [rg1, Regs.get_set_same, v1]; exact I.l60
  obtain ⟨sf2, v2⟩ := h.rdS co1 0x50 (by omega)
  have l50' : lw e s1 0x50 = nv count := by show s1.mem.readSize .q _ = _; rw [mm1]; exact I.l50
  obtain ⟨s2, p2, g2, rg2, mm2, ff2⟩ := h.piece_adv g1 i1893_l rfl rfl
    (by rw [Acc2.cmpRM s1 5 .rcx .rsp 0x50#64]; exact sf2)
    (cmpRMq_step s1 l1 .rcx .rsp 0x50#64 5) (keepR0 _) (df_sub _ _ _ _)
  have fz : Cc.ae.eval s2.flags = true := by
    rw [ff2, ae_sub, x1, v2, l50', toNat_ofNat_lt hc64]
    exact decide_eq_true (le_refl _)
  obtain ⟨p3, g3⟩ := h.piece_jt g2 i1898_l 1994 (by decide) (by rw [offset_eq]; rfl) fz
  have A1 : accessList (observe u [i1888]) = [⟨false, SP e + 0x60#64, 8⟩] := by
    simp [observe, accessList, accessOf_load, co0.fr.rsp]
  have A2 : accessList (observe s1 [i1893]) = [⟨false, SP e + 0x50#64, 8⟩] := by
    simp [observe, accessList, Acc2.cmpRM, co1.fr.rsp]
  have A3 : accessList (observe s2 [i1898]) = [] := by
    simp [observe, accessList, accessOf_jcc]
  have P2 := p1.append p2
  have O2 := piece_access_append p1 p2 A1 A2
  have P3 := P2.append p3
  have O3 := piece_access_append P2 p3 O2 A3
  exact ⟨_, _, P3, g3, rfl, by simpa only [List.append_nil, List.nil_append, List.cons_append] using O3⟩

set_option maxHeartbeats 8000000 in
/-- 1926 to the `call` at 1973. -/
theorem nest_setup_observed (rs : RegionOffStack e m a) {s : Cpu} {r b : Nat} {stp stk : DState} {count k : Nat}
    (F : NestF m a r b stp count) (hk : k < count) (hel : (nd m a).element < (D m a).nodesCount)
    (top : TopCall m a (nd m a).element ⟨stk.next, stk.next, formNested⟩
      (nestedStop m (pos m a) (scope m a) count k - u32At m (pos m a + 4 * k)) stk)
    (g : TracePoint e m a s 1926 stk) (hrax : s.regs.get .rax = nv (u32At m (pos m a + 4 * k)))
    (hr9 : s.regs.get .r9 = nv (nestedStop m (pos m a) (scope m a) count k))
    (hbp : s.regs.get .rbp = nv (scope m a))
    (l48 : lw e s 0x48 = nv ((D m a).nodeAddr (nd m a).element)) (l50 : lw e s 0x50 = nv count)
    (l58 : lw e s 0x58 = nv (pos m a)) (l60 : lw e s 0x60 = nv k) :
    ∃ tr v, DPiece e m a s v tr 11 ∧
      CallAt e m a v 1973 (nd m a).element ⟨stk.next, stk.next, formNested⟩
        (nestedStop m (pos m a) (scope m a) count k - u32At m (pos m a + 4 * k)) stk ∧
      lw e v 0x48 = nv ((D m a).nodeAddr (nd m a).element) ∧ lw e v 0x50 = nv count ∧
      lw e v 0x58 = nv (pos m a) ∧ lw e v 0x60 = nv k ∧ v.regs.get .rbp = nv (scope m a) ∧
      tr.map Prod.snd = [i1926, i1929, i1933, i1938, i1942, i1947, i1956, i1961, i1964, i1967, i1970] ∧
      accessList (observe s (tr.map Prod.snd)) =
        [⟨false, nv a.cursor + 8#64, 8⟩, ⟨false, SP e + 0x48#64, 8⟩, ⟨true, SP e + 0#64, 8⟩,
          ⟨true, SP e + 8#64, 8⟩, ⟨true, SP e + 0x10#64, 8⟩, ⟨true, SP e + 0x18#64, 8⟩] := by
  have co0 := g.core
  have l0 := co0.fr.live
  have hnx : stk.next < 2 ^ 64 :=
    ((Ssz.Proofs.Reference.DecodeRequests2.top_fit m a h.entry top).2.2 (Or.inr F.hes)).2
  have hss := en_chk_at F.hchk hk
  have hsl := en_stop_lt m a (pos m a) count k
  have hsub : nestedStop m (pos m a) (scope m a) count k - u32At m (pos m a + 4 * k) < 2 ^ 64 := by omega
  have ⟨hs64, hm64⟩ := el_lt m a
  -- 1926: r9 := r9 - rax
  obtain ⟨s1, p1, g1, rg1, mm1, ff1⟩ := h.piece_adv g i1926_l rfl rfl
    (by rw [accessOf_binRegReg s 3 .sub .q .r9 .rax]; exact safeAcc_nil _ _)
    (subRR_step s l0 .r9 .rax 3) (keepR .r9 (by decide) _ _) (df_sub _ _ _ _)
  have l1 := g1.core.fr.live
  have x1 : s1.regs.get .r9 = nv (nestedStop m (pos m a) (scope m a) count k - u32At m (pos m a + 4 * k)) := by
    rw [rg1, Regs.get_set_same, hr9, hrax, nv_sub hss hsl]
  have x1b : s1.regs.get .rbp = nv (scope m a) := by
    rw [rg1, Regs.get_set_ne _ _ _ _ (by decide)]; exact hbp
  -- 1929: r8 := [r13 + 8]
  obtain ⟨sf2, v2⟩ := h.piece_rdC8 g1
  obtain ⟨s2, p2, g2, rg2, mm2, ff2⟩ := h.piece_adv g1 i1929_l rfl rfl
    (by rw [accessOf_load s1 4 .r8 .r13 0x8#64]; exact sf2)
    (movLoad_step s1 l1 .r8 .r13 0x8#64 4) (keepR .r8 (by decide) _ _) rfl
  have l2 := g2.core.fr.live
  have co2 := g2.core
  have x2 : s2.regs.get .r8 = nv stk.next := by rw [rg2, Regs.get_set_same]; exact v2
  have x2r9 : s2.regs.get .r9 = nv (nestedStop m (pos m a) (scope m a) count k - u32At m (pos m a + 4 * k)) := by
    rw [rg2, Regs.get_set_ne _ _ _ _ (by decide)]; exact x1
  -- 1933: rsi := [SP + 0x48]
  obtain ⟨sf3, v3⟩ := h.rdS co2 0x48 (by omega)
  have lm2 : ∀ c, lw e s2 c = lw e s c := by
    intro c; show s2.mem.readSize .q _ = s.mem.readSize .q _; rw [mm2, mm1]
  obtain ⟨s3, p3, g3, rg3, mm3, ff3⟩ := h.piece_adv g2 i1933_l rfl rfl
    (by rw [accessOf_load s2 5 .rsi .rsp 0x48#64]; exact sf3)
    (movLoad_step s2 l2 .rsi .rsp 0x48#64 5) (keepR .rsi (by decide) _ _) rfl
  have l3 := g3.core.fr.live
  have x3 : s3.regs.get .rsi = nv ((D m a).nodeAddr (nd m a).element) := by
    rw [rg3, Regs.get_set_same, v3, lm2]; exact l48
  have co3 := g3.core
  -- 1938: [SP] := r8
  obtain ⟨s4, p4, g4, rg4, ff4, w4, fr4⟩ := h.piece_advS g3 rs i1938_l rfl rfl 0x0 (Or.inl (by omega))
    (h.rsp_add co3 0x0) (by rw [accessOf_store s3 4 .rsp .r8 0x0#64]; simp)
    (movStore_step s3 l3 .r8 .rsp 0x0#64 4) rfl
  have l4 := g4.core.fr.live
  have co4 := g4.core
  -- 1942: [SP + 8] := r8
  obtain ⟨s5, p5, g5, rg5, ff5, w5, fr5⟩ := h.piece_advS g4 rs i1942_l rfl rfl 0x8 (Or.inl (by omega))
    (h.rsp_add co4 0x8) (by rw [accessOf_store s4 5 .rsp .r8 0x8#64]; simp)
    (movStore_step s4 l4 .r8 .rsp 0x8#64 5) rfl
  have l5 := g5.core.fr.live
  have co5 := g5.core
  -- 1947: [SP + 0x10] := 1
  obtain ⟨s6, p6, g6, rg6, ff6, w6, fr6⟩ := h.piece_advS g5 rs i1947_l rfl rfl 0x10 (Or.inl (by omega))
    (h.rsp_add co5 0x10) (by rw [accessOf_stImm s5 9 .rsp 0x10#64 0x1#64]; simp)
    (stImm_step s5 l5 .rsp 0x10#64 0x1#64 9) rfl
  have l6 := g6.core.fr.live
  have co6 := g6.core
  -- 1956: [SP + 0x18] := r9
  obtain ⟨s7, p7, g7, rg7, ff7, w7, fr7⟩ := h.piece_advS g6 rs i1956_l rfl rfl 0x18 (Or.inl (by omega))
    (h.rsp_add co6 0x18) (by rw [accessOf_store s6 5 .rsp .r9 0x18#64]; simp)
    (movStore_step s6 l6 .r9 .rsp 0x18#64 5) rfl
  have l7 := g7.core.fr.live
  -- the register moves
  obtain ⟨s8, p8, g8, rg8, mm8, ff8⟩ := h.piece_adv g7 i1961_l rfl rfl
    (by rw [accessOf_movReg s7 3 .rsi .rsi]; exact safeAcc_nil _ _)
    (movReg_step s7 l7 .rsi .rsi 3) (keepR .rsi (by decide) _ _) rfl
  have l8 := g8.core.fr.live
  obtain ⟨s9, p9, g9, rg9, mm9, ff9⟩ := h.piece_adv g8 i1964_l rfl rfl
    (by rw [accessOf_movReg s8 3 .rdi .rbx]; exact safeAcc_nil _ _)
    (movReg_step s8 l8 .rdi .rbx 3) (keepR .rdi (by decide) _ _) rfl
  have l9 := g9.core.fr.live
  obtain ⟨s10, p10, g10, rg10, mm10, ff10⟩ := h.piece_adv g9 i1967_l rfl rfl
    (by rw [accessOf_movReg s9 3 .rdx .rsp]; exact safeAcc_nil _ _)
    (movReg_step s9 l9 .rdx .rsp 3) (keepR .rdx (by decide) _ _) rfl
  have l10 := g10.core.fr.live
  obtain ⟨s11, p11, g11, rg11, mm11, ff11⟩ := h.piece_adv g10 i1970_l rfl rfl
    (by rw [accessOf_movReg s10 3 .rcx .r13]; exact safeAcc_nil _ _)
    (movReg_step s10 l10 .rcx .r13 3) (keepR .rcx (by decide) _ _) rfl
  -- the facts of the state at 1973
  have MM : s11.mem = s7.mem := by rw [mm11, mm10, mm9, mm8]
  have G7 : ∀ x, x ≠ .rsi → x ≠ .rdi → x ≠ .rdx → x ≠ .rcx → s11.regs.get x = s7.regs.get x := by
    intro x h1 h2 h3 h4
    rw [rg11, Regs.get_set_ne _ _ _ _ (Ne.symm h4), rg10, Regs.get_set_ne _ _ _ _ (Ne.symm h3), rg9,
      Regs.get_set_ne _ _ _ _ (Ne.symm h2), rg8, Regs.get_set_ne _ _ _ _ (Ne.symm h1)]
  have lm7 : ∀ c, c + 8 ≤ 176 → (c + 8 ≤ 0x0 ∨ 0x0 + 8 ≤ c) → (c + 8 ≤ 0x8 ∨ 0x8 + 8 ≤ c) →
      (c + 8 ≤ 0x10 ∨ 0x10 + 8 ≤ c) → (c + 8 ≤ 0x18 ∨ 0x18 + 8 ≤ c) → lw e s7 c = lw e s3 c := by
    intro c hc a1 a2 a3 a4
    rw [fr7 c hc a4, fr6 c hc a3, fr5 c hc a2, fr4 c hc a1]
  have lm3 : ∀ c, lw e s3 c = lw e s c := by
    intro c; show s3.mem.readSize .q _ = s.mem.readSize .q _; rw [mm3, mm2, mm1]
  have W0 : lw e s7 0x0 = nv stk.next := by
    rw [fr7 0x0 (by omega) (Or.inl (by omega)), fr6 0x0 (by omega) (Or.inl (by omega)),
      fr5 0x0 (by omega) (Or.inl (by omega)), w4, rg3, Regs.get_set_ne _ _ _ _ (by decide)]
    exact x2
  have W8 : lw e s7 0x8 = nv stk.next := by
    rw [fr7 0x8 (by omega) (Or.inl (by omega)), fr6 0x8 (by omega) (Or.inl (by omega)), w5, rg4, rg3,
      Regs.get_set_ne _ _ _ _ (by decide)]
    exact x2
  have W16 : lw e s7 0x10 = nv formNested := by
    rw [fr7 0x10 (by omega) (Or.inl (by omega)), w6]; rfl
  have W24 : lw e s7 0x18 = nv (nestedStop m (pos m a) (scope m a) count k - u32At m (pos m a + 4 * k)) := by
    rw [w7, rg6, rg5, rg4, rg3, Regs.get_set_ne _ _ _ _ (by decide)]; exact x2r9
  have W48 : lw e s7 0x48 = nv ((D m a).nodeAddr (nd m a).element) := by
    rw [lm7 0x48 (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
      lm3]; exact l48
  have W50 : lw e s7 0x50 = nv count := by
    rw [lm7 0x50 (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
      lm3]; exact l50
  have W58 : lw e s7 0x58 = nv (pos m a) := by
    rw [lm7 0x58 (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
      lm3]; exact l58
  have W60 : lw e s7 0x60 = nv k := by
    rw [lm7 0x60 (by omega) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)) (Or.inr (by omega)),
      lm3]; exact l60
  have LW11 : ∀ c, lw e s11 c = lw e s7 c := by
    intro c; show s11.mem.readSize .q _ = s7.mem.readSize .q _; rw [MM]
  have g10c := g10.core
  have g9c := g9.core
  have e0 : SP e = nv (rE e - 168 + 0x0) := by rw [Nat.add_zero]; rfl
  have A1 : accessList (observe s [i1926]) = [] := by
    simp [observe, accessList, accessOf_binRegReg]
  have A2 : accessList (observe s1 [i1929]) = [⟨false, nv a.cursor + 8#64, 8⟩] := by
    simp [observe, accessList, accessOf_load, g1.core.fr.r13]
  have A3 : accessList (observe s2 [i1933]) = [⟨false, SP e + 0x48#64, 8⟩] := by
    simp [observe, accessList, accessOf_load, co2.fr.rsp]
  have A4 : accessList (observe s3 [i1938]) = [⟨true, SP e + 0#64, 8⟩] := by
    simp [observe, accessList, accessOf_store, co3.fr.rsp]
  have A5 : accessList (observe s4 [i1942]) = [⟨true, SP e + 8#64, 8⟩] := by
    simp [observe, accessList, accessOf_store, co4.fr.rsp]
  have A6 : accessList (observe s5 [i1947]) = [⟨true, SP e + 0x10#64, 8⟩] := by
    simp [observe, accessList, accessOf_stImm, co5.fr.rsp]
  have A7 : accessList (observe s6 [i1956]) = [⟨true, SP e + 0x18#64, 8⟩] := by
    simp [observe, accessList, accessOf_store, co6.fr.rsp]
  have A8 : accessList (observe s7 [i1961]) = [] := by
    simp [observe, accessList, accessOf_movReg]
  have A9 : accessList (observe s8 [i1964]) = [] := by
    simp [observe, accessList, accessOf_movReg]
  have A10 : accessList (observe s9 [i1967]) = [] := by
    simp [observe, accessList, accessOf_movReg]
  have A11 : accessList (observe s10 [i1970]) = [] := by
    simp [observe, accessList, accessOf_movReg]
  have P2 := p1.append p2
  have O2 := piece_access_append p1 p2 A1 A2
  have P3 := P2.append p3
  have O3 := piece_access_append P2 p3 O2 A3
  have P4 := P3.append p4
  have O4 := piece_access_append P3 p4 O3 A4
  have P5 := P4.append p5
  have O5 := piece_access_append P4 p5 O4 A5
  have P6 := P5.append p6
  have O6 := piece_access_append P5 p6 O5 A6
  have P7 := P6.append p7
  have O7 := piece_access_append P6 p7 O6 A7
  have P8 := P7.append p8
  have O8 := piece_access_append P7 p8 O7 A8
  have P9 := P8.append p9
  have O9 := piece_access_append P8 p9 O8 A9
  have P10 := P9.append p10
  have O10 := piece_access_append P9 p10 O9 A10
  have P11 := P10.append p11
  have O11 := piece_access_append P10 p11 O10 A11
  refine ⟨_, s11, P11, ⟨g11.core, g11.cur, g11.rip, top, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, ?_, ?_, ?_, ?_, rfl, ?_⟩
  · rw [rg11, Regs.get_set_ne _ _ _ _ (by decide), rg10, Regs.get_set_ne _ _ _ _ (by decide), rg9,
      Regs.get_set_same]; exact g8.core.rbx
  · rw [rg11, Regs.get_set_ne _ _ _ _ (by decide), rg10, Regs.get_set_ne _ _ _ _ (by decide), rg9,
      Regs.get_set_ne _ _ _ _ (by decide), rg8, Regs.get_set_same, rg7, rg6, rg5, rg4]; exact x3
  · rw [rg11, Regs.get_set_ne _ _ _ _ (by decide), rg10, Regs.get_set_same]; exact g9c.fr.rsp
  · rw [rg11, Regs.get_set_same]; exact g10c.fr.r13
  · rw [e0]; show lw e s11 0x0 = _; rw [LW11]; exact W0
  · rw [show SP e + (8 : Val) = nv (rE e - 168 + 0x8) from h.sp_add 8]; show lw e s11 0x8 = _; rw [LW11]; exact W8
  · rw [show SP e + (0x10 : Val) = nv (rE e - 168 + 0x10) from h.sp_add 0x10]; show lw e s11 0x10 = _
    rw [LW11]; exact W16
  · rw [show SP e + (0x18 : Val) = nv (rE e - 168 + 0x18) from h.sp_add 0x18]; show lw e s11 0x18 = _
    rw [LW11]; exact W24
  · exact ⟨hnx, by show formNested < 2 ^ 64; decide, hsub⟩
  · rw [LW11]; exact W48
  · rw [LW11]; exact W50
  · rw [LW11]; exact W58
  · rw [LW11]; exact W60
  · rw [G7 .rbp (by decide) (by decide) (by decide) (by decide), rg7, rg6, rg5, rg4, rg3,
      Regs.get_set_ne _ _ _ _ (by decide), rg2, Regs.get_set_ne _ _ _ _ (by decide), rg1,
      Regs.get_set_ne _ _ _ _ (by decide)]; exact hbp
  · simpa only [List.append_nil, List.nil_append, List.cons_append] using O11

set_option maxHeartbeats 8000000 in
theorem nest_next_observed (rs : RegionOffStack e m a) {f : Cpu} {r b : Nat} {stp stk : DState} {count k : Nat}
    (g : TracePoint e m a f 1978 stk) (rax : f.regs.get .rax = 0) (hk : k < count)
    (rbp : f.regs.get .rbp = nv (scope m a))
    (l48 : lw e f 0x48 = nv ((D m a).nodeAddr (nd m a).element)) (l50 : lw e f 0x50 = nv count)
    (l58 : lw e f 0x58 = nv (pos m a)) (l60 : lw e f 0x60 = nv k)
    (pre : (List.range (k + 1)).foldlM (nestedStep m (kid m a) (nd m a).element (pos m a) (scope m a) count)
      (nestedStart r b stp count) = .ok stk) :
    ∃ t v, DPiece e m a f v t 4 ∧ NestTrace e m a v r b stp count (k + 1) stk ∧
      t.map Prod.snd = [i1978, i1981, i1987, i1992] ∧ accessList (observe f (t.map Prod.snd)) =
        [⟨false, SP e + 0x60#64, 8⟩, ⟨true, SP e + 0x60#64, 8⟩] := by
  have co0 := g.core
  have l0 := co0.fr.live
  -- 1978: test rax, rax
  obtain ⟨s1, p1, g1, rg1, mm1, ff1⟩ := h.piece_adv g i1978_l rfl rfl
    (by rw [show accessOf i1978 f = [] from accessOf_binRegReg f 3 .test .q .rax .rax]; exact safeAcc_nil _ _)
    (testRR_step f l0 .rax 3) (keepR0 _) (df_logic _ _ _ _)
  have l1 := g1.core.fr.live
  have fz : Cc.ne.eval s1.flags = false := by
    rw [ff1, ne_logic, rax]; rfl
  obtain ⟨p2, g2⟩ := h.piece_jf g1 i1981_l fz
  generalize hs2 : ({s1 with rip := pcOf dv e.link (1981 + 6)} : Cpu) = s2 at g2 p2
  have l2 := g2.core.fr.live
  have co2 := g2.core
  have rs2 : ∀ x, s2.regs.get x = f.regs.get x := by intro x; rw [← hs2]; show s1.regs.get x = _; rw [rg1]
  have ms2 : s2.mem = f.mem := by rw [← hs2]; show s1.mem = _; rw [mm1]
  -- 1987: incq 0x60(%rsp)
  obtain ⟨sf3, v3⟩ := h.rdS co2 0x60 (by omega)
  have l60' : lw e s2 0x60 = nv k := by show s2.mem.readSize .q _ = _; rw [ms2]; exact l60
  obtain ⟨s3, p3, g3, rg3, ff3, w3, fr3⟩ := h.piece_advS g2 rs i1987_l rfl rfl 0x60 (Or.inr ⟨by omega, by omega⟩)
    (h.rsp_add co2 0x60) (by rw [Acc2.incM s2 5 .rsp 0x60#64]; simp)
    (incM_step s2 l2 .rsp 0x60#64 5) (df_inc _ _ _)
  have w3' : lw e s3 0x60 = nv (k + 1) := by
    rw [w3, v3, l60', ← BitVec.ofNat_add]
  -- 1992: jmp 1888
  obtain ⟨p4, g4⟩ := h.piece_jm g3 i1992_l 1888 (by decide) (by rw [offset_eq]; decide)
  have lm : ∀ c, c + 8 ≤ 176 → (c + 8 ≤ 0x60 ∨ 0x60 + 8 ≤ c) → lw e s3 c = lw e f c := by
    intro c hc hd
    rw [fr3 c hc hd]; show s2.mem.readSize .q _ = f.mem.readSize .q _; rw [ms2]
  have A1 : accessList (observe f [i1978]) = [] := by
    simp [observe, accessList, accessOf_binRegReg]
  have A2 : accessList (observe s1 [i1981]) = [] := by
    simp [observe, accessList, accessOf_jcc]
  have A3 : accessList (observe s2 [i1987]) = [⟨false, SP e + 0x60#64, 8⟩, ⟨true, SP e + 0x60#64, 8⟩] := by
    simp [observe, accessList, Acc2.incM, co2.fr.rsp]
  have A4 : accessList (observe s3 [i1992]) = [] := by
    simp [observe, accessList, accessOf_jmp]
  have P2 := p1.append p2
  have O2 := piece_access_append p1 p2 A1 A2
  have P3 := P2.append p3
  have O3 := piece_access_append P2 p3 O2 A3
  have P4 := P3.append p4
  have O4 := piece_access_append P3 p4 O3 A4
  refine ⟨_, _, P4, ⟨g4, by omega, ?_, ?_, ?_, ?_, ?_, pre⟩, rfl, ?_⟩
  · show s3.regs.get .rbp = _
    rw [rg3, rs2]; exact rbp
  · show lw e s3 0x48 = _
    rw [lm 0x48 (by omega) (Or.inl (by omega))]; exact l48
  · show lw e s3 0x50 = _
    rw [lm 0x50 (by omega) (Or.inl (by omega))]; exact l50
  · show lw e s3 0x58 = _
    rw [lm 0x58 (by omega) (Or.inl (by omega))]; exact l58
  · exact w3'
  · simpa only [List.append_nil, List.nil_append, List.cons_append] using O4

end Setup

end Ssz.X86_64.ssz_decode_value
