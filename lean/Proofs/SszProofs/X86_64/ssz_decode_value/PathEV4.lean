import SszProofs.X86_64.ssz_decode_value.PathEV1

/-! Group (e) on x86-64, the reference side of the offset table and the refusal at 2126.

- `ev_decElems_var`, `ev_walk_tab`, `ev_walk_chk`: the walk of the call refuses when the table
  (`varTable`) or the offset checks (`checkOffsets`) refuse.
- `ev_F65`, `ev_chk_eq`, `ev_fold_succ`, `ev_fold_err`: the offset checks as a fold of one step per entry.
- `ev_tab_fit`: an accepted table lies within the encoding.
- `ev_idx4`: the address of an indexed offset (`rsi + 4 * rcx`).
- `Setup.refuse_215`: the block at 2126 (`mov $8, %eax`, falls into 280). -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt varTable)

section
variable {m : Bytes} {a : Args} {r b : Nat} {stp : DState}

theorem ev_decElems_var (hes : (el m a).sszSize = 0) (hne : ¬((nd m a).kind ≠ kindVector ∧ scope m a = 0)) :
    decElems (D m a) m (kid m a) (nd m a) r b (scope m a) (endAddr m a) stp =
      decVarEntries m (kid m a) (nd m a) r b (scope m a) (endAddr m a) stp := by
  unfold decElems; dsimp only
  rw [if_neg (show ¬((nodeRec (D m a) (nd m a).element).sszSize ≠ 0) from fun h => h hes), if_neg hne]

theorem ev_walk_tab (hpw : peWalk m a r b stp) (hes : (el m a).sszSize = 0)
    (hne : ¬((nd m a).kind ≠ kindVector ∧ scope m a = 0)) {c : Nat}
    (ht : varTable m (nd m a) (scope m a) (endAddr m a) stp.pos = .error c) : walk m a = .error c := by
  rw [walk_step, hpw, ev_decElems_var hes hne, Ssz.Proofs.Reference.CallSite.DecodeRel.varEntries_eq, ht]; rfl

theorem ev_walk_chk (hpw : peWalk m a r b stp) (hes : (el m a).sszSize = 0)
    (hne : ¬((nd m a).kind ≠ kindVector ∧ scope m a = 0)) {count c : Nat}
    (ht : varTable m (nd m a) (scope m a) (endAddr m a) stp.pos = .ok count)
    (hc : checkOffsets m stp.pos (scope m a) count = .error c) : walk m a = .error c := by
  rw [walk_step, hpw, ev_decElems_var hes hne, Ssz.Proofs.Reference.CallSite.DecodeRel.varEntries_eq, ht]
  show decFinish (slotRef m a) (match checkOffsets m stp.pos (scope m a) count with
    | .error c => .error c
    | .ok () => _) = _
  rw [hc]; rfl

end

/-- The step of `checkOffsets`. -/
def ev_F65 (m : Bytes) (t scope count : Nat) : Unit → Nat → Except Nat Unit := fun _ k =>
  if k + 1 < count then
    if u32At m (t + 4 * (k + 1)) < u32At m (t + 4 * k) then .error Ssz.Status.OFFSET_UNORDERED else .ok ()
  else if scope < u32At m (t + 4 * k) then .error Ssz.Status.OFFSET_PAST_SCOPE else .ok ()

theorem ev_chk_eq (m : Bytes) (t scope count : Nat) :
    checkOffsets m t scope count = (List.range count).foldlM (ev_F65 m t scope count) () := rfl

theorem ev_fold_succ (F : Unit → Nat → Except Nat Unit) (k : Nat) (h : (List.range k).foldlM F () = .ok ())
    (h2 : F () k = .ok ()) : (List.range (k + 1)).foldlM F () = .ok () := by
  rw [List.range_succ, List.foldlM_append, h]
  show List.foldlM F () [k] = _
  show (F () k >>= fun s => List.foldlM F s []) = _
  rw [h2]; rfl

theorem ev_fold_err (F : Unit → Nat → Except Nat Unit) {k n c : Nat} (hk : k < n)
    (h : (List.range k).foldlM F () = .ok ()) (h2 : F () k = .error c) : (List.range n).foldlM F () = .error c := by
  obtain ⟨rest, hr⟩ := Ssz.Proofs.Reference.CallSite.DecodeRel.range_split k n hk
  rw [hr, List.foldlM_append, h]
  show List.foldlM F () (k :: rest) = _
  show (F () k >>= fun s => List.foldlM F s rest) = _
  rw [h2]; rfl

theorem ev_tab_fit {m : Bytes} {n : TypeNode} {scope e t count : Nat}
    (h : varTable m n scope e t = .ok count) : t + 4 * count ≤ e := by
  unfold varTable at h
  simp only at h
  split_ifs at h <;> (try cases h) <;> omega

/-- The address of the offset `k` of the table at `t`. -/
theorem ev_idx4 {t k : Nat} (h : t + 4 * k < 2 ^ 64) : nv t + nv k * 4 = nv (t + 4 * k) := by
  show BitVec.ofNat 64 t + BitVec.ofNat 64 k * BitVec.ofNat 64 4 = _
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The block at 2126, `mov $8, %eax`, which falls into 280: `Fin`, from a refusal of the walk. -/
theorem refuse_215 {SB : Bytes → Args → Nat} {s : Cpu} {n : Nat} {st : DState} (g : Gd e m a s n 2126 st)
    (hn : n + 14 ≤ SB m a) (hwk : walk m a = .error Ssz.Status.OFFSET_UNORDERED) : Fin SB e m a := by
  have co := g.core
  have st1 := Ssz.X86_64.ssz_get_generalized_index.movImmD_step s co.fr.live .rax
    (BitVec.ofNat 64 Ssz.Status.OFFSET_UNORDERED) 5
  have g1 := h.adv g i2126_l rfl rfl (by
    rw [show accessOf i2126 s = [] from by
      simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]]
    exact safeAcc_nil _ _) st1 (keepR .rax (by decide) _ _) rfl
  obtain ⟨s1, g1, rg1, mm1, ff1⟩ := g1
  have co1 := g1.core
  have hw0 : writes m a = false := by
    cases hw : writes m a
    · rfl
    · obtain ⟨r', hr', _⟩ := Ssz.Proofs.Reference.DecodeEntry3.walk_of_write m a h.entry hw
      rw [← walk_eq, hwk] at hr'; cases hr'
  refine refuse_fin h g1.reach (by omega) co1.fr g1.rip (g1.cur.keepM hw0) (c := Ssz.Status.OFFSET_UNORDERED)
    (by decide) ?_ hwk
  show s1.regs.get .rax = _
  rw [rg1, Regs.get_set_same]
  decide

end Setup

end Ssz.X86_64.ssz_decode_value
