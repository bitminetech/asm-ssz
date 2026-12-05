import SszProofs.X86_64.ssz_decode_value.PathB12

/-! Group (b) on x86-64: the delimiter clear `and %al, -1(%r8,%rdx)` (offset 812, write mode). -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore finish_ok)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt PartAt step_part)
open Crypto.ARM64.Imported (DataAccess)
open Ssz.X86_64.ssz_level_leaf (byte_outside)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 4000000 in
theorem andB_piece {u : Cpu} {s : DState} (co : Core e m a u) (cur : CurAt e m a u s) (pc : u.rip = pcOf dv e.link 812) {c data d : Nat}
    (hd : 1 ≤ d ∧ d < 8) (r8 : u.regs.get .r8 = nv c) (rdx : u.regs.get .rdx = nv data)
    (rax : u.regs.get .rax = raxClr d) (h1 : 1 ≤ data) (hc64 : c < 2 ^ 64) (hd64 : data < 2 ^ 64)
    (hc : c + data ≤ 2 ^ 64) {y : UInt8} (hy : byteAt u.mem.read (c + data - 1) = y) (hw : writes m a = true)
    {fin : DState} (hfin : walk m a = .ok fin)
    (hmem : (c + data - 1, (⟨#[y &&& ~~~((1 : UInt8) <<< UInt8.ofNat d)]⟩ : ByteArray)) ∈ fin.writes)
    (hpre : ∃ ws, fin.writes = (s.store (c + data - 1,
      (⟨#[y &&& ~~~((1 : UInt8) <<< UInt8.ofNat d)]⟩ : ByteArray))).writes ++ ws) :
    ∃ tr v, DPiece e m a u v tr 1 ∧ Core e m a v ∧ CurAt e m a v (s.store (c + data - 1,
        (⟨#[y &&& ~~~((1 : UInt8) <<< UInt8.ofNat d)]⟩ : ByteArray))) ∧ v.rip = pcOf dv e.link 817 ∧
      (∀ g, v.regs.get g = u.regs.get g) ∧ (∀ q, stack e q → v.mem.read q = u.mem.read q) ∧
      tr.map Prod.snd = [i812] ∧ accessList (observe u (tr.map Prod.snd)) =
        [⟨false, nv (c + data - 1), 1⟩, ⟨true, nv (c + data - 1), 1⟩] := by
  have ds := h.dsp
  have cf := h.cursor_fits
  generalize hA : c + data - 1 = A at hy hmem hpre
  have hA64 : A < 2 ^ 64 := by omega
  have wsz : (⟨#[y &&& ~~~((1 : UInt8) <<< UInt8.ofNat d)]⟩ : ByteArray).size = 1 := rfl
  have reg := h.fin_region hw hfin hmem 0 (by rw [wsz]; omega)
  have wr := h.fin_writable hw hfin hmem 0 (by rw [wsz]; omega)
  simp only [Nat.add_zero] at reg wr
  obtain ⟨_, hreg⟩ := reg
  obtain ⟨hr, hm, hp, hl⟩ := (by
    have := andB_facts u co.fr.live
    exact ⟨this.2.1, this.1, this.2.2.1, this.2.2.2⟩ : (X86.step i812 u).regs = u.regs ∧ _ ∧ _ ∧ _)
  have hadr : u.regs.get .r8 + u.regs.get .rdx + 18446744073709551615#64 = nv A := by
    rw [r8, rdx, ← hA]; exact addr_clr hc64 hd64 h1 hc
  rw [hadr] at hm
  have p := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 812 i812 i812_l u pc co.fr.live
    co.fr.text rfl rfl (by
      rw [acc_andB, hadr]
      intro acc hacc k hk
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl
      · right; right
        simp only at hk ⊢
        have hk0 : k = 0 := by omega
        subst hk0
        simp only [BitVec.add_zero]
        exact allowed_rd (Or.inr wr)
      · right; right
        simp only at hk ⊢
        have hk0 : k = 0 := by omega
        subst hk0
        simp only [BitVec.add_zero]
        exact allowed_wr wr) (by rw [co.fr.rsp]; exact ds)
  have hout : ∀ q : Address, q ≠ nv A → (X86.step i812 u).mem.read q = u.mem.read q := by
    intro q hq; rw [hm]; exact byte_outside _ _ _ _ hq
  have nsA : ¬stack e (nv A) := h.writable_not_stack wr
  have ncA : ¬code e.link (nv A) := h.adm.dataApart _ wr
  have curA : ¬Within a.cursor 16 (nv A) := (region_apart' h.entry hw _ hreg).1
  have core' : Core e m a (X86.step i812 u) :=
    h.core_chg_of_df co hl (by rw [p.run.df]; exact co.fr.df) (fun g _ => by rw [hr]) (fun q hq => hout q (by
      intro e'; rcases hq with s' | c'
      · exact nsA (by rw [← e']; exact s')
      · exact ncA (by rw [← e']; exact c')))
  have hM : u.mem.read (nv A) = y.toBitVec := by rw [← hy]; rfl
  have hval : (X86.step i812 u).mem.read (nv A) = (y &&& ~~~((1 : UInt8) <<< UInt8.ofNat d)).toBitVec := by
    rw [hm, byte_write_read, readB_eq, rax]
    exact clear_byte d hd.1 hd.2 y _ hM
  have hP : (s.store (A, (⟨#[y &&& ~~~((1 : UInt8) <<< UInt8.ofNat d)]⟩ : ByteArray))).writes =
      s.writes ++ [(A, (⟨#[y &&& ~~~((1 : UInt8) <<< UInt8.ofNat d)]⟩ : ByteArray))] := rfl
  have curOut : ∀ d' j : Nat, d' = 0 ∨ d' = 8 → j < 8 → addr (a.cursor + d' + j) ≠ nv A := by
    intro d' j hd' hj e'
    apply curA
    rw [← e']
    unfold Within addr
    rw [toNat_ofNat_lt (by omega)]
    omega
  have access : accessList (observe u [i812]) = [⟨false, nv A, 1⟩, ⟨true, nv A, 1⟩] := by
    simp [observe, accessList, acc_andB, hadr]
  refine ⟨_, _, p, core', ?_, by rw [hp, pc, pcOf_next], fun g => by rw [hr],
    (fun q hq => hout q (fun e' => nsA (by rw [← e']; exact hq))), rfl, access⟩
  refine ⟨?_, ?_, fun hw' => ?_, fun q nsq ncq hin => ?_, ?_⟩
  · show u64At (X86.step i812 u).mem.read a.cursor = s.pos
    rw [u64At_congr' (M' := u.mem.read) a.cursor (fun j hj => hout _ (curOut 0 j (Or.inl rfl) hj))]
    exact cur.pos
  · show u64At (X86.step i812 u).mem.read (a.cursor + 8) = s.next % 2 ^ 64
    rw [u64At_congr' (M' := u.mem.read) (a.cursor + 8) (fun j hj => hout _ (curOut 8 j (Or.inr rfl) hj))]
    exact cur.next
  · show HoldsStores (X86.step i812 u).mem.read (s.store _).writes
    rw [hP]
    apply holds_append' (cur.stores hw') (fun x y' hl => (cur.inR hw' x y' hl).1)
    · intro q hq
      apply hout
      intro e'
      apply hq
      refine ⟨_, List.mem_cons_self, ?_, ?_⟩
      · show A ≤ q.toNat; rw [e', toNat_ofNat_lt hA64]
      · show q.toNat < A + _; rw [e', toNat_ofNat_lt hA64, wsz]; omega
    · intro x y' hl
      rw [Ssz.Proofs.Reference.DecodeStores.lastStore_single] at hl
      by_cases hin : A ≤ x ∧ x < A + (⟨#[y &&& ~~~((1 : UInt8) <<< UInt8.ofNat d)]⟩ : ByteArray).size
      · rw [if_pos hin] at hl
        simp only [Option.some.injEq] at hl
        subst hl
        have hx : x = A := by rw [wsz] at hin; omega
        subst hx
        unfold byteAt
        show (⟨(X86.step i812 u).mem.read (nv x)⟩ : UInt8) = _
        rw [hval, Nat.sub_self]
        rfl
      · rw [if_neg hin] at hl; cases hl
  · show (X86.step i812 u).mem.read q = m q
    have hq : q ≠ nv A := by
      intro e'
      apply hin hw
      refine ⟨_, by rw [hP]; exact List.mem_append_right _ List.mem_cons_self, ?_, ?_⟩
      · show A ≤ q.toNat; rw [e', toNat_ofNat_lt hA64]
      · show q.toNat < A + _; rw [e', toNat_ofNat_lt hA64, wsz]; omega
    rw [hout q hq]
    exact cur.keep q nsq ncq (fun hw2 hin2 => hin hw2 (by
      obtain ⟨w, hwm, h1', h2'⟩ := hin2
      exact ⟨w, by rw [hP]; exact List.mem_append_left _ hwm, h1', h2'⟩))
  · obtain ⟨ws, hws⟩ := hpre
    exact h.inR_prefix hw hfin _ ws hws

set_option maxHeartbeats 4000000 in
theorem bd_andB {u : Cpu} {n : Nat} {s : DState} (b : Bd e m a u n s) (pc : u.rip = pcOf dv e.link 812) {c data d : Nat}
    (hd : 1 ≤ d ∧ d < 8) (r8 : u.regs.get .r8 = nv c) (rdx : u.regs.get .rdx = nv data)
    (rax : u.regs.get .rax = raxClr d) (h1 : 1 ≤ data) (hc64 : c < 2 ^ 64) (hd64 : data < 2 ^ 64)
    (hc : c + data ≤ 2 ^ 64) {y : UInt8} (hy : byteAt u.mem.read (c + data - 1) = y) (hw : writes m a = true)
    {fin : DState} (hfin : walk m a = .ok fin)
    (hmem : (c + data - 1, (⟨#[y &&& ~~~((1 : UInt8) <<< UInt8.ofNat d)]⟩ : ByteArray)) ∈ fin.writes)
    (hpre : ∃ ws, fin.writes = (s.store (c + data - 1,
      (⟨#[y &&& ~~~((1 : UInt8) <<< UInt8.ofNat d)]⟩ : ByteArray))).writes ++ ws) :
    ∃ v, Bd e m a v (n + 1) (s.store (c + data - 1,
        (⟨#[y &&& ~~~((1 : UInt8) <<< UInt8.ofNat d)]⟩ : ByteArray))) ∧ v.rip = pcOf dv e.link 817 ∧
      (∀ g, v.regs.get g = u.regs.get g) ∧ (∀ q, stack e q → v.mem.read q = u.mem.read q) := by
  obtain ⟨tr, v, P, core, cur, ip, regs, stk, _, _⟩ :=
    h.andB_piece b.core b.cur pc hd r8 rdx rax h1 hc64 hd64 hc hy hw hfin hmem hpre
  exact ⟨v, ⟨b.reach.append P, core, cur⟩, ip, regs, stk⟩

end Setup

end Ssz.X86_64.ssz_decode_value
