import SszProofs.X86_64.ssz_get_generalized_index.Init

/-! From label 50 to label 1: the list shift, the depth splice and the next step,
composed. -/
namespace Ssz.X86_64.ssz_get_generalized_index
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.GetGeneralizedIndex
open Crypto.ARM64.Imported (DataAccess)

def tailAcc (P kind depth : Nat) : List DataAccess :=
  (if isListKind kind then [rd (P + 16), wr (P + 16)] else []) ++ [rd (P + 8)] ++
    (if depth = 0 then [] else [rd (P + 16), wr (P + 16)])

def tailLen (kind depth : Nat) : Nat :=
  lsN kind + (if isListKind kind then 4 else 0) + 3 + (if depth = 0 then 0 else 11) + 3

/-- The index and overflow flag after the list shift and the depth splice, as `asmStep` computes them. -/
def splice (b : Bool) (depth leaf idx : Nat) (o : Bool) : Nat × Bool :=
  let p1 : Nat × Bool := if b then (idx * 2 % 2 ^ 64, o || decide (2 ^ 63 ≤ idx)) else (idx, o)
  if depth = 0 then p1
  else ((p1.1 <<< (depth % 64)) % 2 ^ 64 ||| leaf, p1.2 || decide (p1.1 >>> (64 - depth) ≠ 0))

theorem splice_lt (b : Bool) (depth leaf idx : Nat) (o : Bool) (hi : idx < 2 ^ 64) (hl : leaf < 2 ^ 64) :
    (splice b depth leaf idx o).1 < 2 ^ 64 := by
  unfold splice
  split <;> split
  all_goals first
    | exact Nat.or_lt_two_pow (Nat.mod_lt _ (by decide)) hl
    | simp only; omega
    | exact hi

section
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem seg_tailLoop {k : Nat} {u : Cpu} (c : Com e m a k u) (pc : u.rip = pcAt e.link 350) (kind depth leaf idx : Nat)
    (o packed : Bool) (nxt : Nat) (hk : kind < 2 ^ 64) (hd : depth ≤ 64) (hl : leaf < 2 ^ 64) (hi : idx < 2 ^ 64)
    (hk1 : k + 1 < 2 ^ 64)
    (r11 : u.regs.get .r11 = nv kind) (dep : u.mem.readSize .q (nv (sp e + 8)) = nv depth)
    (r8 : u.regs.get .r8 = nv idx) (flag : u.mem.readSize .q (nv (sp e + 16)) = nv (if o then 1 else 0))
    (rsi : u.regs.get .rsi = nv leaf) (rdi : u.regs.get .rdi = nv ((dOf m a).nodeAddr nxt))
    (r9 : u.regs.get .r9 = nv (if packed then 1 else 0)) :
    ∃ tr t, Piece e u t tr (tailAcc (sp e) kind depth) (tailLen kind depth) ∧
      Head e m a (k + 1) ⟨nxt, (splice (isListKind kind) depth leaf idx o).1, packed,
        (splice (isListKind kind) depth leaf idx o).2⟩ t := by
  have room := h.room
  obtain ⟨tr1, u1, p1, g1, m1, l1, rp1⟩ := seg_lst h c pc kind r11 hk
  have c1 := c.frame l1 (fun g _ => by rw [g1]) m1
  -- the list shift
  obtain ⟨tr2, u2, i1, o1, p2, c2, rp2, r82, oth2, fl2, dep2, hi1, hp1⟩ : ∃ tr2 u2 i1 o1,
      Piece e u1 u2 tr2 (if isListKind kind then [rd (sp e + 16), wr (sp e + 16)] else [])
        (if isListKind kind then 4 else 0) ∧ Com e m a k u2 ∧ u2.rip = pcAt e.link 383 ∧ u2.regs.get .r8 = nv i1 ∧
      (∀ g, g ≠ .rax → g ≠ .r8 → u2.regs.get g = u.regs.get g) ∧
      u2.mem.readSize .q (nv (sp e + 16)) = nv (if o1 then 1 else 0) ∧
      u2.mem.readSize .q (nv (sp e + 8)) = nv depth ∧ i1 < 2 ^ 64 ∧
      (if isListKind kind then (idx * 2 % 2 ^ 64, o || decide (2 ^ 63 ≤ idx)) else (idx, o)) = (i1, o1) := by
    by_cases hL : isListKind kind = true
    · rw [if_pos hL] at rp1
      obtain ⟨tr2, u2, p2, c2, rp2, r82, oth, mm⟩ := seg_lstD h c1 rp1 idx o hi (by rw [g1, r8])
        (by rw [m1, flag])
      refine ⟨tr2, u2, idx * 2 % 2 ^ 64, o || decide (2 ^ 63 ≤ idx), by simpa [hL] using p2, c2, rp2, r82, fun g ha h8 => by rw [oth g ha h8, g1], ?_, ?_,
        Nat.mod_lt _ (by decide), by simp [hL]⟩
      · rw [mm, load_store]
      · rw [mm, Ssz.X86_64.ssz_hash_pair.load_through _ _ _ (by simp only [sp]; omega) (by simp only [sp]; omega)
          (by omega), m1, dep]
    · rw [if_neg hL] at rp1
      exact ⟨[], u1, idx, o, by simpa [hL] using Piece.nil e u1, c1, rp1, by rw [g1, r8],
        fun g _ _ => by rw [g1], by rw [m1, flag], by rw [m1, dep], hi, by simp [hL]⟩
  have sp_eq : splice (isListKind kind) depth leaf idx o =
      if depth = 0 then (i1, o1)
      else ((i1 <<< (depth % 64)) % 2 ^ 64 ||| leaf, o1 || decide (i1 >>> (64 - depth) ≠ 0)) := by
    unfold splice; rw [hp1]
  obtain ⟨tr3, u3, p3, g3, m3, l3, rp3⟩ := seg_depA h c2 rp2 depth (by omega) dep2
  have c3 := c2.set l3 .r11 _ (by simp [comRegs]) g3 m3
  -- the depth splice
  obtain ⟨tr4, u4, p4, c4, rp4, r84, oth4, fl4⟩ : ∃ tr4 u4,
      Piece e u3 u4 tr4 (if depth = 0 then [] else [rd (sp e + 16), wr (sp e + 16)]) (if depth = 0 then 0 else 11) ∧
      Com e m a k u4 ∧ u4.rip = pcAt e.link 430 ∧
      u4.regs.get .r8 = nv (splice (isListKind kind) depth leaf idx o).1 ∧
      (∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .r8 → g ≠ .r11 → u4.regs.get g = u.regs.get g) ∧
      u4.mem.readSize .q (nv (sp e + 16)) = nv (if (splice (isListKind kind) depth leaf idx o).2 then 1 else 0) := by
    have o3 : ∀ g, g ≠ .rax → g ≠ .r8 → g ≠ .r11 → u3.regs.get g = u.regs.get g := by
      intro g ha h8 h11; rw [g3, Regs.get_set_ne _ _ _ _ (Ne.symm h11), oth2 g ha h8]
    by_cases hz : depth = 0
    · rw [if_pos hz] at rp3
      refine ⟨[], u3, by simpa [hz] using Piece.nil e u3, c3, rp3, ?_, fun g ha _ h8 h11 => o3 g ha h8 h11, ?_⟩
      · rw [sp_eq, if_pos hz, g3, Regs.get_set_ne _ _ _ _ (by decide), r82]
      · rw [sp_eq, if_pos hz, m3, fl2]
    · rw [if_neg hz] at rp3
      obtain ⟨tr4, u4, p4, c4, rp4, r84, oth, mm⟩ := seg_depB h c3 rp3 depth i1 leaf o1 (by omega) hd hi1 hl
        (by rw [g3, Regs.get_set_same]) (by rw [g3, Regs.get_set_ne _ _ _ _ (by decide), r82])
        (by rw [o3 _ (by decide) (by decide) (by decide), rsi]) (by rw [m3, fl2])
      refine ⟨tr4, u4, by simpa [hz] using p4, c4, rp4, by rw [r84, sp_eq, if_neg hz], ?_, ?_⟩
      · intro g ha hc h8 h11; rw [oth g ha hc h8, o3 g ha h8 h11]
      · rw [mm, load_store, sp_eq, if_neg hz]
  obtain ⟨tr5, t5, p5, c5, rp5, r145, oth5, m5⟩ := seg_nxt h c4 rp4 hk1
  refine ⟨tr1 ++ tr2 ++ tr3 ++ tr4 ++ tr5, t5, ?_, ⟨c5, rp5, ?_, ?_, ?_, ?_⟩⟩
  · have := (((p1.append p2).append p3).append p4).append p5
    simp only [tailAcc, tailLen]
    convert this using 1
    · simp
  · rw [r145, oth4 _ (by decide) (by decide) (by decide) (by decide), rdi]
  · rw [oth5 _ (by decide) (by decide), r84]
  · rw [oth5 _ (by decide) (by decide), oth4 _ (by decide) (by decide) (by decide) (by decide), r9]
  · rw [m5, fl4]

end

end Ssz.X86_64.ssz_get_generalized_index
