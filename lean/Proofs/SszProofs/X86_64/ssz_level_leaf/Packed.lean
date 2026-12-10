import SszProofs.X86_64.ssz_level_leaf.PackedMem

/-! The packed path of `ssz_level_leaf`: from offset 0x24 the four zero stores into `out`,
the loads of the copy, `rep movsb` of `packedCopyCount` bytes, `jmp` to label 90 (0xc5).
Only `out` changes off the stack (`OffOut`); `out` holds `packedChunk`. -/
namespace Ssz.X86_64.ssz_level_leaf
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelLeaf Ssz.Contract.L0 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved mixMem mixMem_byte)
open Crypto.ARM64.Imported (DataAccess)

/-- The memory equals the memory after ENTER everywhere but `out`. -/
def OffOut (e : Env) (a : Args) (M : Mem) : Prop := ∀ p, ¬Within a.out 32 p → M.read p = (M1 e).read p

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem outFits : a.out + 32 ≤ 2 ^ 64 := h.entry.2.2.2.2.2.2.2.2.1.2

theorem out_level : a.out + 32 ≤ a.level ∨ a.level + 96 ≤ a.out := h.entry.2.2.2.2.2.2.2.2.2.1
theorem out_index : a.out + 32 ≤ a.index ∨ a.index + 8 ≤ a.out := h.entry.2.2.2.2.2.2.2.2.2.2.1

theorem out_not_stack (p : Val) (hp : Within a.out 32 p) : ¬stack e p := h.writable_not_stack (Or.inl hp)

theorem text_off {M : Mem} (ok : OffOut e a M) : TextLoaded e.link M :=
  h.adm.loaded.text.frame (fun p hp => by
    have c : code e.link p := Or.inl hp
    rw [ok p (fun w => h.adm.dataApart p (Or.inl w) c)]
    exact h.keep0_M1 p (fun st => (h.adm.stackApart p st).1 c))

theorem saved_off {M : Mem} (ok : OffOut e a M) : Saved e M := by
  intro p lo hi
  have := h.room; have := h.big
  exact ok p (fun w => h.out_not_stack p w (h.stack_frame p (by omega) hi))

theorem keep_off {M : Mem} (ok : OffOut e a M) (p : Val) (ns : ¬stack e p) (nw : ¬writable m a p) :
    M.read p = m p := by
  rw [ok p (fun w => nw (Or.inl w)), h.keep0_M1 p ns, h.adm.memory]

/-- A byte of the zeroed memory off `out` and off the stack is the entry byte. -/
theorem zread (P : Nat) (hP : P < 2 ^ 64) (ho : P < a.out ∨ a.out + 32 ≤ P) (ns : ¬stack e (nv P)) :
    (mixMem (M1 e) a.out 0).read (nv P) = m (nv P) := by
  rw [mixMem_outside _ _ _ h.outFits _ (by rw [toNat_ofNat_lt hP]; exact ho), h.keep0_M1 _ ns, h.adm.memory]

theorem allow_out (d : Val) (j : Nat) (hj : d.toNat + j < 32) : Allowed m a true (nv a.out + d + BitVec.ofNat 64 j) := by
  have of := h.outFits
  show writable m a _
  left
  rw [nv_add, nv_add, toNat_ofNat_lt (show j < 2 ^ 64 by omega)]
  unfold Within; rw [toNat_ofNat_lt (by omega)]; omega

theorem allow_level (d : Val) (j : Nat) (hj : d.toNat + j < 96) :
    Allowed m a false (nv a.level + d + BitVec.ofNat 64 j) := by
  show readable m a _ ∨ writable m a _
  left
  rw [nv_add, nv_add, toNat_ofNat_lt (show j < 2 ^ 64 by omega), Nat.add_assoc]
  exact h.within_level _ hj

theorem allow_index (j : Nat) (hj : j < 8) : Allowed m a false (nv a.index + 0 + BitVec.ofNat 64 j) := by
  show readable m a _ ∨ writable m a _
  left
  rw [nv_add, nv_add, toNat_ofNat_lt (show j < 2 ^ 64 by omega), show (0 : Val).toNat = 0 from rfl, Nat.add_zero]
  exact h.within_index _ hj

/-- `rep movsb` of `r` bytes from `S` to `T` (inside `out`) at offset 0x6a as a piece. -/
theorem copy_piece : ∀ (r : Nat) (u : Cpu) (S T : Nat), u.ms = none → u.rip = pcAt e.link 0x6a →
    u.flags.df = false → u.regs.get .rsp = SP e → OffOut e a u.mem → u.regs.get .rsi = nv S →
    u.regs.get .rdi = nv T → u.regs.get .rcx = nv r → r < 2 ^ 64 → (∀ k < r, readable m a (nv (S + k))) →
    (∀ k < r, Within a.out 32 (nv (T + k))) → S + r ≤ 2 ^ 64 → T + r ≤ 2 ^ 64 →
    ∃ tr t, LPiece e m a N u t tr (r + 1) ∧ t.ms = none ∧ t.rip = pcAt e.link 0x6c ∧ t.flags = u.flags ∧
      t.mem = copyMem u.mem (nv S) (nv T) r ∧
      (∀ g, g ≠ .rsi → g ≠ .rdi → g ≠ .rcx → t.regs.get g = u.regs.get g) := by
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ N := by rw [h.depth_sp]; have := h.big; omega
  intro r
  induction r with
  | zero =>
    intro u S T live pc df sp mok si di cx _ _ _ _ _
    have z : u.regs.get .rcx = 0 := by rw [cx]; rfl
    have st : X86.step movsbI u = {u with rip := u.rip + BitVec.ofNat 64 2} := movsb_done u live 2 z
    have p := one_piece (N := N) (Al := Allowed m a) (C := CallOk) ll member 0x6a movsbI l_movsb u pc live
      (h.text_off mok) rfl rfl (by rw [movsbI, movsb_acc_done u 2 z]; exact safeAcc_nil _ _) (by rw [sp]; exact dsp)
    rw [st] at p
    exact ⟨_, _, p, live, by show u.rip + _ = _; rw [pc, pcOf_next], rfl, rfl, fun _ _ _ _ => rfl⟩
  | succ r ih =>
    intro u S T live pc df sp mok si di cx hr rd wr hS hT
    have nz : u.regs.get .rcx ≠ 0 := by
      rw [cx]; intro c
      have := congrArg BitVec.toNat c
      rw [toNat_ofNat_lt hr] at this; simp at this
    have st := movsb_step u live 2 nz df
    have r0 := rd 0 (by omega)
    have w0 := wr 0 (by omega)
    rw [Nat.add_zero] at r0 w0
    have p1 := one_piece (N := N) (Al := Allowed m a) (C := CallOk) ll member 0x6a movsbI l_movsb u pc live
      (h.text_off mok) rfl rfl (by
        rw [movsbI, movsb_acc u 2 nz, si, di]
        intro acc hacc j hj
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
        rcases hacc with rfl | rfl <;> simp only at hj ⊢ <;>
          (have : j = 0 := by omega
           subst this; right; right)
        · simp only [Allowed, Bool.false_eq_true, if_false, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
          exact Or.inl r0
        · simp only [Allowed, if_true, BitVec.ofNat_eq_ofNat, BitVec.add_zero]
          exact Or.inl w0) (by rw [sp]; exact dsp)
    have mok1 : OffOut e a (u.mem.writeSize .b (u.regs.get .rdi) (u.mem.readSize .b (u.regs.get .rsi))) := by
      intro p hp
      rw [byte_outside _ _ _ _ (fun c => hp (by rw [c, di]; exact w0))]; exact mok p hp
    obtain ⟨tr, t, p2, lt, pt, ft, mt, others⟩ := ih (X86.step movsbI u) (S + 1) (T + 1)
      (by rw [movsbI, st]; exact live) (by rw [movsbI, st]; exact pc) (by rw [movsbI, st]; exact df)
      (by rw [movsbI, st]; simpa [Regs.get_set_ne] using sp) (by rw [movsbI, st]; exact mok1)
      (by rw [movsbI, st]; simp [Regs.get_set_ne, si, nv_add]) (by rw [movsbI, st]; simp [Regs.get_set_ne, di, nv_add])
      (by rw [movsbI, st]; simp only [Regs.get_set_same, cx]; apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_sub, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]; simp; omega) (by omega)
      (fun k hk => by rw [show S + 1 + k = S + (k + 1) by omega]; exact rd _ (by omega))
      (fun k hk => by rw [show T + 1 + k = T + (k + 1) by omega]; exact wr _ (by omega))
      (by omega) (by omega)
    refine ⟨_, t, (p1.append p2).congr rfl (by omega), lt, pt, by rw [ft, movsbI, st], ?_, ?_⟩
    · rw [mt, movsbI, st]
      show _ = copyMem (u.mem.writeSize .b (nv T) (u.mem.readSize .b (nv S))) (nv S + 1#64) (nv T + 1#64) r
      rw [si, di, show nv S + 1#64 = nv (S + 1) by rw [nv_add]; rfl, show nv T + 1#64 = nv (T + 1) by rw [nv_add]; rfl]
    · intro g n1 n2 n3
      rw [others g n1 n2 n3, movsbI, st]
      simp [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
        Regs.get_set_ne _ _ _ _ (Ne.symm n3)]

end Setup

end Ssz.X86_64.ssz_level_leaf
