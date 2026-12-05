import SszProofs.X86_64.ssz_decode_value.PathB0
import SszProofs.X86_64.ssz_level_leaf.Copy

/-! Group (b) on x86-64: memory tools.

- `copyMem_nat'`, `Setup.copy_piece`: `rep movsb` between ranges that do not wrap or overlap, as a
  piece; `Setup.core_chg`: the facts of a label survive a change of bytes off the stack and the text.
- `Setup.curAt_cursor`: `CurAt` after a change of the cursor words only.
- `Setup.bd_stPos`, `Setup.bd_stNext`: the stores of `cursor.pos` and `cursor.next` from a register.
- `Setup.fin_region`: a store of the accepted walk lies in the value region.
- `Setup.bd_pr2`: the two stores of `WRITE_PARTREF` (write mode).
- `Setup.bd_copy`: `rep movsb` of the part bytes (write mode). -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt PartAt)
open Crypto.ARM64.Imported (DataAccess)
open Ssz.X86_64.ssz_level_leaf (copyMem copyAcc movsb_step movsb_done movsb_acc movsb_acc_done byte_outside movsbI)

theorem byte_copy' (M src : Mem) (a b : Val) : (M.writeSize .b a (src.readSize .b b)).read a = src.read b := by
  simp only [Mem.writeSize, Mem.readSize, Size.bytes]
  have h1 := writeN_read_inside M a (src.readN b 1) 1 0 (by omega) (by omega)
  have h2 := readN_byte src b 1 0 (by omega) (by omega)
  simp only [BitVec.add_zero] at h1 h2
  rw [h1, ← h2]

theorem copyMem_nat' (n : Nat) : ∀ (M : Mem) (S T : Nat), S + n ≤ 2 ^ 64 → T + n ≤ 2 ^ 64 → (S + n ≤ T ∨ T + n ≤ S) →
    ∀ P, P < 2 ^ 64 → (copyMem M (nv S) (nv T) n).read (nv P) =
      if T ≤ P ∧ P < T + n then M.read (nv (S + (P - T))) else M.read (nv P) := by
  induction n with
  | zero => intro M S T _ _ _ P _; simp only [copyMem]; rw [if_neg (by omega)]
  | succ n ih =>
    intro M S T hS hT ap P hP
    show (copyMem (M.writeSize .b (nv T) (M.readSize .b (nv S))) (nv S + 1#64) (nv T + 1#64) n).read (nv P) = _
    rw [show nv S + 1#64 = nv (S + 1) by rw [nv_add]; rfl, show nv T + 1#64 = nv (T + 1) by rw [nv_add]; rfl,
      ih _ (S + 1) (T + 1) (by omega) (by omega) (by omega) P hP]
    by_cases c1 : T + 1 ≤ P ∧ P < T + 1 + n
    · rw [if_pos c1, if_pos (by omega), byte_outside _ _ _ _ (by
        intro c; have := congrArg BitVec.toNat c
        rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)] at this; omega),
        show S + 1 + (P - (T + 1)) = S + (P - T) by omega]
    · rw [if_neg c1]
      by_cases c2 : P = T
      · subst c2
        rw [if_pos (by omega), byte_copy', Nat.sub_self, Nat.add_zero]
      · rw [byte_outside _ _ _ _ (by
          intro c; have := congrArg BitVec.toNat c
          rw [toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)] at this; omega)]
        rw [if_neg (by omega)]

theorem ranges_apart {m : Bytes} {a : Args} (he : entry m a) (hw : writes m a = true) (S T k : Nat)
    (hsrc : ∀ q : Nat, S ≤ q → q < S + k → Within (pos m a) (endAddr m a - pos m a) (addr q))
    (hreg : ∀ i < k, InRegion m a (addr (T + i))) (hT : T + k ≤ 2 ^ 64) (hS : S + k ≤ 2 ^ 64) :
    S + k ≤ T ∨ T + k ≤ S := by
  by_contra hc
  push_neg at hc
  obtain ⟨c1, c2⟩ := hc
  by_cases hk : k = 0
  · omega
  by_cases hST : S < T
  · have h1 := hsrc T (by omega) (by omega)
    have h2 := (region_apart' he hw _ (hreg 0 (by omega))).2.2.1
    rw [Nat.add_zero] at h2
    exact h2 h1
  · have h1 := hsrc S (by omega) (by omega)
    have h2 := (region_apart' he hw _ (hreg (S - T) (by omega))).2.2.1
    rw [show T + (S - T) = S by omega] at h2
    exact h2 h1

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The bytes of `cursor` are neither stack nor code. -/
theorem curbytes_safe (q : Address) (hq : Within a.cursor 16 q) : ¬stack e q ∧ ¬code e.link q :=
  ⟨h.cursor_not_stack q hq, h.adm.dataApart q (Or.inl hq)⟩

/-- A change of bytes off the stack and off the text keeps the facts of a label. -/
theorem core_chg_of_df {u v : Cpu} (c : Core e m a u) (hl : v.ms = none) (df : v.flags.df = false)
    (hg : ∀ g, ¬Wr g → v.regs.get g = u.regs.get g)
    (hv : ∀ q : Address, (stack e q ∨ code e.link q) → v.mem.read q = u.mem.read q) : Core e m a v := by
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have n1 : ∀ g, g = .rsp ∨ g = .r13 ∨ g = .rbx ∨ g = .r12 → ¬Wr g := by
    intro g hg hw; rcases hg with rfl | rfl | rfl | rfl <;> simp [Wr] at hw
  refine h.core_keep c hl df (hg _ (n1 _ (by simp))) (hg _ (n1 _ (by simp))) (hg _ (n1 _ (by simp)))
    (hg _ (n1 _ (by simp))) (TextLoaded.frame (fun p hp => hv p (Or.inr (Or.inl hp))) c.fr.text) ?_ ?_
  · intro c' hc'
    apply load_congr
    intro k hk
    apply hv
    left
    have : nv (rE e - 168 + c') + BitVec.ofNat 64 k = nv (rE e - 168 + c' + k) := by rw [← BitVec.ofNat_add]
    rw [this]
    exact h.stack_nat _ (by rcases hc' with rfl | rfl | rfl | rfl | rfl <;> omega)
      (by rcases hc' with rfl | rfl | rfl | rfl | rfl <;> omega)
  · intro q lo hi
    apply hv; left
    have : q = nv q.toNat := by simp
    rw [this]; exact h.stack_nat _ (by omega) hi

theorem core_chg {u v : Cpu} {n : Nat} (c : Core e m a u) (R : Reach e m a v n) (hl : v.ms = none)
    (hg : ∀ g, ¬Wr g → v.regs.get g = u.regs.get g)
    (hv : ∀ q : Address, (stack e q ∨ code e.link q) → v.mem.read q = u.mem.read q) : Core e m a v :=
  h.core_chg_of_df c hl (h.reach_df R) hg hv

/-- `CurAt` after a change that leaves every byte off `cursor`. -/
theorem curAt_cursor {u v : Cpu} {st st' : DState} (c : CurAt e m a u st)
    (hpos : u64At v.mem.read a.cursor = st'.pos) (hnext : u64At v.mem.read (a.cursor + 8) = st'.next % 2 ^ 64)
    (hw : st'.writes = st.writes) (hv : ∀ q : Address, ¬Within a.cursor 16 q → v.mem.read q = u.mem.read q) :
    CurAt e m a v st' := by
  refine ⟨hpos, hnext, fun hw1 p x hp => ?_, fun p ns nc hs => ?_, fun hw1 x y hl => ?_⟩
  · rw [hw] at hp
    obtain ⟨_, hreg⟩ := c.inR hw1 p x hp
    have nc := (region_apart' h.entry hw1 (addr p) ((inRegion_iff m a _).mpr hreg)).1
    have := c.stores hw1 p x hp
    unfold byteAt at this ⊢
    rw [hv _ nc]; exact this
  · rw [hv p nc]
    exact c.keep p ns nc (fun hw1 hin => hs hw1 (by rw [hw]; exact hin))
  · exact c.inR hw1 x y (by rw [← hw]; exact hl)

theorem cur_within (d k : Nat) (hd : d = 0 ∨ d = 8) (hk : k < 8) :
    Within a.cursor 16 (nv (a.cursor + d) + BitVec.ofNat 64 k) := by
  have := h.cursor_fits
  rw [← BitVec.ofNat_add]
  unfold Within
  rw [toNat_ofNat_lt (by omega)]
  omega

set_option maxHeartbeats 1000000 in
/-- 533: `mov %rax, (%r13)` style store of a register to `cursor.pos`. -/
theorem bd_stPos {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st) {j len : Nat} {src : GPR}
    (ok : listed dv j [⟨.mov .q (.mem {base := some .r13, disp := 0#64}) (.reg src), len⟩] = true)
    (pc : u.rip = pcOf dv e.link j) {x : Nat} (hx : x < 2 ^ 64) (hs : u.regs.get src = nv x) :
    ∃ v, Bd e m a v (n + 1) {st with pos := x} ∧ v.rip = pcOf dv e.link (j + len) ∧
      v.mem = u.mem.writeSize .q (nv a.cursor) (nv x) ∧ (∀ g, v.regs.get g = u.regs.get g) := by
  obtain ⟨R, c, cur⟩ := b
  have cf := h.cursor_fits
  have st1 := movStore_step u c.fr.live src .r13 0#64 len
  have e13 : u.regs.get .r13 + 0#64 = nv (a.cursor + 0) := by rw [c.fr.r13]; simp
  have p := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member j _ ok u pc c.fr.live c.fr.text rfl rfl
    (by
      rw [show accessOf ⟨.mov .q (.mem {base := some .r13, disp := 0#64}) (.reg src), len⟩ u = _ from
        accessOf_store u len .r13 src 0#64]
      intro acc hacc k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      right; right
      apply allowed_wr
      left
      simp only at hk ⊢
      rw [e13]
      exact h.cur_within 0 k (Or.inl rfl) hk) (by rw [c.fr.rsp]; exact h.dsp)
  have R' := R.append p
  have hm : (X86.step ⟨.mov .q (.mem {base := some .r13, disp := 0#64}) (.reg src), len⟩ u).mem =
      u.mem.writeSize .q (nv a.cursor) (nv x) := by
    rw [st1]; show u.mem.writeSize .q (u.regs.get .r13 + 0#64) (u.regs.get src) = _
    rw [e13, hs, Nat.add_zero]
  have ta : TextApart e.link (nv a.cursor) := h.cur_textApart 0 (by omega)
  have hout : ∀ q : Address, ¬Within a.cursor 16 q →
      (X86.step ⟨.mov .q (.mem {base := some .r13, disp := 0#64}) (.reg src), len⟩ u).mem.read q = u.mem.read q := by
    intro q hq
    rw [hm]
    apply store_nat_outside _ _ (by omega)
    by_contra c0
    apply hq
    unfold Within; omega
  refine ⟨_, ⟨R', h.core_chg c R' (by rw [st1]; exact c.fr.live) (fun g _ => by rw [st1])
    (fun q hq => hout q (by
      intro hw; rcases hq with s | cd
      · exact (h.curbytes_safe q hw).1 s
      · exact (h.curbytes_safe q hw).2 cd)), ?_⟩, ?_, hm, fun g => by rw [st1]⟩
  · refine h.curAt_cursor cur ?_ ?_ rfl hout
    · show u64At (X86.step _ u).mem.read a.cursor = x
      rw [hm, u64_st_same, toNat_ofNat_lt hx]
    · show u64At (X86.step _ u).mem.read (a.cursor + 8) = st.next % 2 ^ 64
      rw [hm, u64_st_other _ _ _ (by omega) (by omega) (Or.inr (by omega))]
      exact cur.next
  · rw [st1]; show u.rip + _ = _; rw [pc, pcOf_next]

set_option maxHeartbeats 1000000 in
/-- 590: store of a register to `cursor.next`. -/
theorem bd_stNext {u : Cpu} {n : Nat} {st : DState} (b : Bd e m a u n st) {j len : Nat} {src : GPR}
    (ok : listed dv j [⟨.mov .q (.mem {base := some .r13, disp := 8#64}) (.reg src), len⟩] = true)
    (pc : u.rip = pcOf dv e.link j) {x : Nat} (hx : x < 2 ^ 64) (hs : u.regs.get src = nv x) :
    ∃ v, Bd e m a v (n + 1) {st with next := x} ∧ v.rip = pcOf dv e.link (j + len) ∧
      v.mem = u.mem.writeSize .q (nv (a.cursor + 8)) (nv x) ∧ (∀ g, v.regs.get g = u.regs.get g) := by
  obtain ⟨R, c, cur⟩ := b
  have cf := h.cursor_fits
  have st1 := movStore_step u c.fr.live src .r13 8#64 len
  have e13 : u.regs.get .r13 + 8#64 = nv (a.cursor + 8) := by
    rw [c.fr.r13, nv_add]; rfl
  have p := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member j _ ok u pc c.fr.live c.fr.text rfl rfl
    (by
      rw [show accessOf ⟨.mov .q (.mem {base := some .r13, disp := 8#64}) (.reg src), len⟩ u = _ from
        accessOf_store u len .r13 src 8#64]
      intro acc hacc k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      right; right
      apply allowed_wr
      left
      simp only at hk ⊢
      rw [e13]
      exact h.cur_within 8 k (Or.inr rfl) hk) (by rw [c.fr.rsp]; exact h.dsp)
  have R' := R.append p
  have hm : (X86.step ⟨.mov .q (.mem {base := some .r13, disp := 8#64}) (.reg src), len⟩ u).mem =
      u.mem.writeSize .q (nv (a.cursor + 8)) (nv x) := by
    rw [st1]; show u.mem.writeSize .q (u.regs.get .r13 + 8#64) (u.regs.get src) = _
    rw [e13, hs]
  have hout : ∀ q : Address, ¬Within a.cursor 16 q →
      (X86.step ⟨.mov .q (.mem {base := some .r13, disp := 8#64}) (.reg src), len⟩ u).mem.read q = u.mem.read q := by
    intro q hq
    rw [hm]
    apply store_nat_outside _ _ (by omega)
    by_contra c0
    apply hq
    unfold Within; omega
  refine ⟨_, ⟨R', h.core_chg c R' (by rw [st1]; exact c.fr.live) (fun g _ => by rw [st1])
    (fun q hq => hout q (by
      intro hw; rcases hq with s | cd
      · exact (h.curbytes_safe q hw).1 s
      · exact (h.curbytes_safe q hw).2 cd)), ?_⟩, ?_, hm, fun g => by rw [st1]⟩
  · refine h.curAt_cursor cur ?_ ?_ rfl hout
    · show u64At (X86.step _ u).mem.read a.cursor = st.pos
      rw [hm, u64_st_other _ _ _ (by omega) (by omega) (Or.inl (by omega))]
      exact cur.pos
    · show u64At (X86.step _ u).mem.read (a.cursor + 8) = x % 2 ^ 64
      rw [hm, u64_st_same, BitVec.toNat_ofNat]
  · rw [st1]; show u.rip + _ = _; rw [pc, pcOf_next]

end Setup

end Ssz.X86_64.ssz_decode_value
