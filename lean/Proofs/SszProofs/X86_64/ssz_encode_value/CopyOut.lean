import SszProofs.X86_64.ssz_encode_value.Out
import SszProofs.X86_64.ssz_encode_value.Dispatch

/-! `COPY_OUT` (offsets `c` to `c + 24` for `c` = 96, 205, 251, 656): move `cursor.out` past
`n` bytes and, in write mode, copy them from `S`. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0
open Crypto.ARM64.Imported (DataAccess)

def copyA (c : Nat) : List (Nat × Instr) := [(c, i104), (c + 4, i108), (c + 8, i112), (c + 12, i116)]

/-- The four sites of `COPY_OUT`. -/
def CopySite (c : Nat) : Prop := c = 104 ∨ c = 213 ∨ c = 259 ∨ c = 698

theorem copy_listed {c : Nat} (hc : CopySite c) : pathListed (copyA c) = true ∧
    listed ev (c + 17) [⟨.jcc .e 5#64, 2⟩] = true ∧ listed ev (c + 19) [i123] = true ∧
    listed ev (c + 22) [movsbI] = true ∧ c + 24 < 976 := by
  rcases hc with rfl | rfl | rfl | rfl <;> exact ⟨by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, by decide⟩

theorem copy_target {c : Nat} (hc : CopySite c) :
    BitVec.ofNat 64 (ev.offset + (c + 17)) + BitVec.ofNat 64 2 + 5#64 = BitVec.ofNat 64 (ev.offset + (c + 24)) := by
  rw [ev_offset]; rcases hc with rfl | rfl | rfl | rfl <;> decide

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem write_cases : ctxWrite m a.ctx = 0 ∨ ctxWrite m a.ctx = 1 := h.entry.1.2.2.2.2.2.2.2

theorem writes_iff : writes m a = true ↔ ¬ctxWrite m a.ctx = 0 := by
  unfold writes; rcases h.write_cases with c | c <;> simp [c]

theorem memOK_copy {M : Mem} (ok : MemOK e m a M) (S T n : Nat) (hS : S + n ≤ 2 ^ 64) (hT : T + n ≤ 2 ^ 64)
    (ap : S + n ≤ T ∨ T + n ≤ S) (wr : ∀ k < n, writable m a (nv (T + k))) :
    MemOK e m a (copyMem M (nv S) (nv T) n) := by
  have r := h.rR
  refine ⟨fun p ns nw => ?_, fun p lo hi => ?_⟩
  · have hp : p = nv p.toNat := by simp
    rw [hp, copyMem_nat n M S T hS hT ap _ p.isLt, if_neg, ← hp]
    · exact ok.keep p ns nw
    · rintro ⟨c1, c2⟩
      apply nw
      have := wr (p.toNat - T) (by omega)
      rwa [show T + (p.toNat - T) = p.toNat by omega, ← hp] at this
  · have hp : p = nv p.toNat := by simp
    rw [hp, copyMem_nat n M S T hS hT ap _ p.isLt, if_neg, ← hp]
    · exact ok.saved p lo hi
    · rintro ⟨c1, c2⟩
      have := h.writable_not_frame (wr (p.toNat - T) (by omega))
      rw [nv_toNat (by omega)] at this; omega

theorem u64_copy (M : Mem) (S T n B : Nat) (hS : S + n ≤ 2 ^ 64) (hT : T + n ≤ 2 ^ 64)
    (ap : S + n ≤ T ∨ T + n ≤ S) (hB : B + 8 ≤ 2 ^ 64) (out : n = 0 ∨ B + 8 ≤ T ∨ T + n ≤ B) :
    u64At (copyMem M (nv S) (nv T) n).read B = u64At M.read B := by
  apply ssz_child_level.u64_congr
  intro i hi
  rw [copyMem_nat n M S T hS hT ap _ (by omega), if_neg (by omega)]

/-- A writable range lies off the frame. -/
theorem range_frame (T n : Nat) (hT : T + n ≤ 2 ^ 64) (wr : ∀ k < n, writable m a (nv (T + k)))
    (B : Nat) (hB : R e - 136 ≤ B) (hB' : B + 8 ≤ R e + 8) : n = 0 ∨ B + 8 ≤ T ∨ T + n ≤ B := by
  have r := h.rR
  by_contra c0
  have k : max B T - T < n := by omega
  have w := wr _ k
  rw [show T + (max B T - T) = R e - 136 + (max B T - (R e - 136)) by omega] at w
  exact h.writable_not_stack w (h.frame_stack _ (by omega))

/-- `COPY_OUT` at a site `c`: from `n` bytes at `S`, `cursor.out` moves past them and in
write mode they are copied after the bytes so far. -/
theorem copy_out {c : Nat} (hc : CopySite c) (u : Cpu) (hb : Base e m a u) (pc : u.rip = pcAt e.link c)
    (S n : Nat) (o : ByteArray) (hsi : u.regs.get .rsi = nv S) (hdx : u.regs.get .rdx = nv n)
    (hout : Out m a u.mem o) (hroom : o.size + n ≤ encodedLength m a)
    (src : ∀ k < n, readable m a (nv (S + k)) ∧ ¬Within a.cursor 8 (nv (S + k))) (hS : S + n ≤ 2 ^ 64) :
    ∃ tr t, Piece e m a u t tr (if writes m a then n + 7 else 5) ∧ Base e m a t ∧ t.rip = pcAt e.link (c + 24) ∧
      Out m a t.mem (o ++ bytesAt m S n) ∧
      (∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rsi → g ≠ .rdi → t.regs.get g = u.regs.get g) ∧
      (∀ d, d + 8 ≤ 144 → u64At t.mem.read (R e - 136 + d) = u64At u.mem.read (R e - 136 + d)) := by
  obtain ⟨lA, lJ, lC, lM, lc⟩ := copy_listed hc
  have room := h.outRoom
  have cf := h.cursorFits
  set T := out m a + o.size with hT
  have hTn : T + n < 2 ^ 64 := by omega
  have pA : PathOk e m a (copyA c) u := by
    rcases hc with rfl | rfl | rfl | rfl <;>
    · simp only [copyA]
      ev_path [hb.live, pc, hb.rsp, hb.r13, hb.rbx, h.depth_sub 136 (by decide), SP, h.text_of hb.mem,
        h.text_of (h.memOK_cursor hb.mem _)]
      exact ⟨h.cursor_safe_r, h.cursor_safe_w, h.ctx_safe 16 (by decide)⟩
  obtain ⟨trA, qA⟩ := path_piece _ u lA pA
  have lea : (nv n * 1 : Val).toNat = n := by
    rw [show (nv n * 1 : Val) = nv n by simp, nv_toNat (by omega)]
  have cr : u.mem.readSize .q (nv a.cursor) = nv T := by rw [h.cursor_read, hout.1]
  set M1 := u.mem.writeSize .q (nv a.cursor) (nv (T + n)) with hM1
  have ok1 : MemOK e m a M1 := h.memOK_cursor hb.mem _
  have W := h.ctx_load ok1 16 (by decide)
  set ua := runPath (copyA c) u with hua
  have fa : ua.ms = none ∧ ua.rip = pcAt e.link (c + 17) ∧ ua.mem = M1 ∧ ua.flags.df = false ∧
      Cc.e.eval ua.flags = decide (nv (ctxWrite m a.ctx) = 0#64) ∧ ua.regs.get .rdi = nv T ∧
      (∀ g, g ≠ .rax → g ≠ .rdi → ua.regs.get g = u.regs.get g) := by
    rcases hc with rfl | rfl | rfl | rfl <;>
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp only [hua, copyA] <;>
        ev_path [hb.live, pc, hb.r13, hb.rbx, cr, hdx, lea, ← hM1, W, hb.df, df_sub, ssz_get_generalized_index.e_sub]
      all_goals try rfl
      intro g n1 n2
      ev_path [hb.live, Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2)]
  obtain ⟨la, pca, ma, dfa, fza, dia, oth⟩ := fa
  have kind1 : u64At M1.read (R e - 136 + 32) = (nd m a).kind := by
    rw [hM1, h.local_cursor _ 32 (by decide), hb.kind]
  have saved1 : u64At M1.read (R e - 136 + 72) = out m a := by
    rw [hM1, h.local_cursor _ 72 (by decide), hb.saved]
  have hba : Base e m a ua := ⟨la, dfa, by rw [oth _ (by decide) (by decide)]; exact hb.rsp,
    by rw [oth _ (by decide) (by decide)]; exact hb.rbx, by rw [oth _ (by decide) (by decide)]; exact hb.r12,
    by rw [oth _ (by decide) (by decide)]; exact hb.r13, by rw [ma]; exact ok1, by rw [ma]; exact kind1, by rw [ma]; exact saved1⟩
  have pj := h.jcc_base hba (c + 17) .e 5#64 2 lJ (c + 24) lc (copy_target hc) pca
  rw [fza] at pj
  have cur1 : u64At M1.read a.cursor = T + n := by
    rw [hM1, h.u64_cursor_store, nv_toNat hTn]
  have size1 : (o ++ bytesAt m S n).size = o.size + n := by
    rw [ByteArray.size_append, Ssz.Layout.bytesAt_size]
  by_cases hw : writes m a = true
  · have hz : decide (nv (ctxWrite m a.ctx) = 0#64) = false := by
      simp only [decide_eq_false_iff_not]
      intro c0
      have := (nv_eq_iff (u64_lt _ _) (by decide)).mp c0
      exact (h.writes_iff.mp hw) this
    rw [hz] at pj
    simp only [Bool.false_eq_true, if_false] at pj
    set ub := {ua with rip := pcAt e.link (c + 17 + 2)} with hub
    have pB : PathOk e m a [(c + 19, i123)] ub := by
      have : c + 17 + 2 = c + 19 := by omega
      ev_path [hub, la, this, hba.rsp, h.depth_sub 136 (by decide), SP, h.text_of hba.mem]
    obtain ⟨trB, qB⟩ := path_piece _ ub (by simpa [pathListed] using lC) pB
    set uc := runPath [(c + 19, i123)] ub with huc
    have fc : uc.ms = none ∧ uc.rip = pcAt e.link (c + 22) ∧ uc.mem = M1 ∧ uc.flags = ua.flags ∧
        uc.regs.get .rcx = nv n ∧ (∀ g, g ≠ .rcx → uc.regs.get g = ua.regs.get g) := by
      have e19 : c + 17 + 2 = c + 19 := by omega
      have e22 : c + 19 + 3 = c + 22 := by omega
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      all_goals try (ev_path [huc, hub, la, e19, e22, ma, oth _ (by decide : GPR.rdx ≠ .rax) (by decide), hdx])
      intro g n1
      ev_path [huc, hub, la, Regs.get_set_ne _ _ _ _ (Ne.symm n1)]
    have hT' : T + n ≤ 2 ^ 64 := by omega
    have wr : ∀ k < n, writable m a (nv (T + k)) := fun k hk => by
      rw [hT, Nat.add_assoc]; exact h.out_writable hw _ (by omega)
    have ap : S + n ≤ T ∨ T + n ≤ S := by
      by_contra c0
      have k0 : max S T - S < n := by omega
      have k1 : max S T - T < n := by omega
      have w1 := wr _ k1
      have s1 := src _ k0
      rw [show T + (max S T - T) = max S T by omega] at w1
      rw [show S + (max S T - S) = max S T by omega] at s1
      exact h.frozen s1.1 s1.2 w1
    obtain ⟨trC, t, qC, lt, pt, ft, mt, _, otht⟩ := h.copy_piece (c + 22) lM n uc S T fc.1 fc.2.1
      (by rw [fc.2.2.2.1, dfa]) (by rw [fc.2.2.2.2.2 _ (by decide)]; exact hba.rsp) (by rw [fc.2.2.1]; exact ok1)
      (by rw [fc.2.2.2.2.2 _ (by decide), oth _ (by decide) (by decide)]; exact hsi)
      (by rw [fc.2.2.2.2.2 _ (by decide)]; exact dia) fc.2.2.2.2.1 (by omega)
      (fun k hk => Or.inl (src k hk).1) wr hS hT'
    rw [fc.2.2.1] at mt
    have oc := h.out_cursor hw
    unfold Apart at oc
    have G : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rsi → g ≠ .rdi → t.regs.get g = u.regs.get g := by
      intro g n1 n2 n3 n4
      rw [otht g n3 n4 n2, fc.2.2.2.2.2 g n2, oth g n1 n4]
    refine ⟨_, t, (((qA.append pj).append qB).append qC).congr rfl (by simp [hw, copyA]; omega),
      ⟨lt, by rw [ft, fc.2.2.2.1, dfa], by rw [G _ (by decide) (by decide) (by decide) (by decide)]; exact hb.rsp,
        by rw [G _ (by decide) (by decide) (by decide) (by decide)]; exact hb.rbx,
        by rw [G _ (by decide) (by decide) (by decide) (by decide)]; exact hb.r12,
        by rw [G _ (by decide) (by decide) (by decide) (by decide)]; exact hb.r13,
        by rw [mt]; exact h.memOK_copy ok1 S T n hS hT' ap wr, ?_, ?_⟩,
      by rw [pt], ⟨?_, fun _ => ?_⟩, G, fun d hd => ?_⟩
    · have r0 := h.rR
      rw [mt, h.u64_copy _ S T n _ hS hT' ap (by omega) (h.range_frame T n hT' wr _ (by omega) (by omega)), kind1]
    · have r0 := h.rR
      rw [mt, h.u64_copy _ S T n _ hS hT' ap (by omega) (h.range_frame T n hT' wr _ (by omega) (by omega)), saved1]
    · have hTd : T = out m a + o.size := hT
      rw [mt, h.u64_copy _ S T n _ hS hT' ap (by omega) (by omega), cur1, size1]; omega
    · intro i
      have hi : i.val < o.size + n := by have := i.isLt; omega
      have hTd : T = out m a + o.size := hT
      show byteAt _ _ = _
      unfold byteAt
      simp only [Fin.getElem_fin]
      rw [mt, copyMem_nat n M1 S T hS hT' ap _ (by omega)]
      by_cases ci : i.val < o.size
      · rw [if_neg (by omega), ByteArray.getElem_append_left ci]
        have := h.out_store o (by omega) hout.2 (nv (T + n)) hw ⟨i.val, ci⟩
        exact this
      · rw [if_pos (by omega), ByteArray.getElem_append_right (by omega),
          Ssz.Proofs.Reference.MerkleBase.bytesAt_getElem]
        have k := i.val - o.size
        have sk := src (i.val - o.size) (by omega)
        rw [show S + (out m a + i.val - T) = S + (i.val - o.size) by omega, hM1, store_nat_outside _ _ (by omega) _ _
          (by have := sk.2; unfold Within at this; rw [nv_toNat (by omega)] at this ⊢; omega),
          hb.mem.keep _ (h.readable_not_stack sk.1) (h.frozen sk.1 sk.2)]
        rfl
    · have r0 := h.rR
      rw [mt, h.u64_copy _ S T n _ hS hT' ap (by omega) (h.range_frame T n hT' wr _ (by omega) (by omega)), hM1,
        h.local_cursor _ d hd]
  · have hz : decide (nv (ctxWrite m a.ctx) = 0#64) = true := by
      simp only [decide_eq_true_eq]
      have : ctxWrite m a.ctx = 0 := by
        by_contra c0; exact hw (h.writes_iff.mpr c0)
      rw [this]
    rw [hz, if_pos rfl] at pj
    refine ⟨_, _, (qA.append pj).congr rfl (by simp [hw, copyA]), hba.rip _, rfl, ⟨?_, fun c0 => absurd c0 hw⟩, ?_, ?_⟩
    · show u64At ua.mem.read a.cursor = _
      rw [ma, cur1, size1]; omega
    · intro g n1 n2 n3 n4; exact oth g n1 n4
    · intro d hd
      show u64At ua.mem.read _ = _
      rw [ma, hM1, h.local_cursor _ d hd]

end Setup

end Ssz.X86_64.ssz_encode_value
