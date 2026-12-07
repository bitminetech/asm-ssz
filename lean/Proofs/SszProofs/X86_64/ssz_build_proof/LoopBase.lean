import SszProofs.X86_64.ssz_build_proof.CallV
import SszProofs.Reference.CallSiteBuildProof4
import SszProofs.Reference.CallSiteBounds

/-! The loop state of `ssz_build_proof` at label 31 (offset 275, `At31`) and the work block
after `ssz_value_level` (offsets 246 to 275) that enters it.

`At31 P lv w i s used acc`: pass `P`; the `Level` of node `i` in slot `s` at `lv`, the work
at `w` (`BuildProofCall.LevelState`); `used` turns taken; in pass 1 the nodes `acc` written
so far, node `k` at `branch + 24 + 32 × (D − 1 − k)`. -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.BuildProofCall (LevelState)
open Ssz.X86_64.ssz_level_root (rip_add plain_of)
open Crypto.ARM64.Imported (DataAccess)

/-- The branch node address of turn `k` (0 based, in the order written). -/
abbrev nodeAt (m : Bytes) (a : Args) (k : Nat) : Nat := a.branch + 24 + 32 * (dOf m a - 1 - k)

/-- In pass 1 the nodes written so far. -/
def Written (m : Bytes) (a : Args) (M : Mem) (acc : List ByteArray) : Prop :=
  ∀ k (hk : k < acc.length), rootAt (fun p => M.read p) (nodeAt m a k) = acc[k]

/-- The state at label 31 (offset 275) of pass `P`. -/
structure At31 (e : Env) (m : Bytes) (a : Args) (P lv w i : Nat) (s : SlotRef) (used : Nat)
    (acc : List ByteArray) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rip : u.rip = pcAt e.link 275
  rsp : u.regs.get .rsp = SP e
  rbx : u.regs.get .rbx = nv (a.scratch + 96)
  rbp : u.regs.get .rbp = nv (dOf m a)
  r15 : u.regs.get .r15 = nv (index m a)
  r12 : u.regs.get .r12 = nv lv
  r13 : u.regs.get .r13 = nv w
  r14 : u.regs.get .r14 = nv used
  inv : Inv e m a u.mem
  pass : u.mem.readSize .q (SP e + 0x38) = nv P
  head : P = 1 → u.mem.readSize .q (nv (a.branch + 8)) = nv 24 ∧
    u.mem.readSize .q (nv (a.branch + 16)) = nv (dOf m a)
  st : LevelState m (fun p => u.mem.read p) a lv w i s
  usedLe : used ≤ dOf m a
  len : P = 1 → acc.length = used
  nodes : P = 1 → Written m a u.mem acc

/-- A `Level` that holds keeps holding where its 80 bytes agree. -/
theorem holds_same {M M' : Bytes} {lv : Nat} {L : Level} (h : HoldsLevel M lv L) (hs : SameBytes M M' lv 80) :
    HoldsLevel M' lv L := by
  have q (k : Nat) (hk : k + 8 ≤ 80) : u64At M' (lv + k) = u64At M (lv + k) :=
    Frame.u64At_same (fun i hi => by rw [Nat.add_assoc]; exact hs (k + i) (by omega))
  have q0 : u64At M' lv = u64At M lv := by simpa using q 0 (by omega)
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  exact ⟨⟨h0.1, by rw [q0]; exact h0.2⟩, ⟨h1.1, by rw [q 8 (by omega)]; exact h1.2⟩,
    ⟨h2.1, by rw [q 16 (by omega)]; exact h2.2⟩, ⟨h3.1, by rw [q 24 (by omega)]; exact h3.2⟩,
    ⟨h4.1, by rw [q 32 (by omega)]; exact h4.2⟩, ⟨h5.1, by rw [q 40 (by omega)]; exact h5.2⟩,
    ⟨h6.1, by rw [q 48 (by omega)]; exact h6.2⟩, ⟨h7.1, by rw [q 56 (by omega)]; exact h7.2⟩,
    ⟨h8.1, by rw [q 64 (by omega)]; exact h8.2⟩, ⟨h9.1, by rw [q 72 (by omega)]; exact h9.2⟩⟩

/-- `LevelState` keeps holding where the `Level` and the work size word agree. -/
theorem state_same {m M M' : Bytes} {a : Args} {lv w i : Nat} {s : SlotRef} (st : LevelState m M a lv w i s)
    (h1 : SameBytes M M' lv 80) (h2 : SameBytes M M' w 8) : LevelState m M' a lv w i s := by
  have ws : workSize M' w = workSize M w := Frame.u64At_same h2
  exact ⟨st.lvLo, st.wEq, st.w8, by rw [ws]; exact st.wEnd, by rw [ws]; exact st.need,
    by rw [Frame.levelAt_same h1]; exact st.level, st.sub, st.lev⟩

/-- The work of a node holds at least its size word and a frontier. -/
theorem work_need_ge {m : Bytes} {d i : Nat} (hv : DescriptorValid m d) (hi : i < (descriptorAt m d).nodesCount) :
    72 ≤ Ssz.Contract.L0.workNeed (descriptorAt m d) i := by
  obtain ⟨_, _, _, _, _, _, _, _, hN, _⟩ := hv
  obtain ⟨_, x, _, hx, _⟩ := hN i hi
  have hw := SubtreeContract.info_work_ge _ _ i x hx
  unfold Ssz.Contract.L0.workNeed
  rw [hx]
  unfold subtreeOwnBytes at hw
  simp only [Option.map_some, Option.getD_some]
  omega

theorem LevelState.work_ge {m M : Bytes} {a : Args} {lv w i : Nat} {s : SlotRef}
    (he : Ssz.Contract.BuildProof.entry m a) (st : LevelState m M a lv w i s) : 72 ≤ workSize M w := by
  have hv : DescriptorValid m a.type := he.1.1
  have h1 := work_need_ge hv st.level.1.1
  have h2 := st.need
  omega

/-- `SameBytes` of the call-site memories off a set of bytes. -/
theorem sameBytes_off {X : Val → Prop} {M M' : Mem} (hs : SameOff X M M') (x n : Nat) (hx : x + n ≤ 2 ^ 64)
    (hn : ∀ j < n, ¬X (nv (x + j))) : SameBytes (fun p => M.read p) (fun p => M'.read p) x n :=
  fun j hj => hs _ (hn j hj)

theorem add0 (x : Val) : x + 0 = x := BitVec.add_zero x

theorem safe_w {e : Env} {m : Bytes} {a : Args} {p : Val} (hw : writable m a p) :
    stack e p ∨ code e.link p ∨ Allowed e m a true p :=
  Or.inr (Or.inr (by simp only [Allowed, if_true]; exact hw))

theorem safe_r {e : Env} {m : Bytes} {a : Args} {p : Val} (hr : readable m a p ∨ writable m a p) :
    stack e p ∨ code e.link p ∨ Allowed e m a false p :=
  Or.inr (Or.inr (by
    simp only [Allowed, Bool.false_eq_true, if_false]
    rcases hr with q | q
    · exact Or.inl q
    · exact Or.inr (Or.inl q)))

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The `size` word of `scratch`. -/
theorem scratch_word (hb : Big m a) {M : Mem} (inv : Inv e m a M) :
    M.readSize .q (nv a.scratch) = nv (scratchSize m a.scratch) := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  exact u64_read_local m M _ (fun j hj => inv.rd _ (Or.inr (Or.inr (Or.inr (Or.inl (within_nv (by omega) hj))))))

/-- The scratch bytes from `x` on are in `ScrMod`. -/
theorem scr_mod (x n : Nat) (lo : a.scratch + 160 ≤ x) (hi : x + n ≤ a.scratch + scratchSize m a.scratch) :
    ∀ j < n, ScrMod e m a (nv (x + j)) := by
  have := h.scratch_fits
  intro j hj
  left; unfold Within; rw [toNat_ofNat_lt (by omega)]; omega

/-- A word store into scratch from `scratch + 160` on agrees off `ScrMod`. -/
theorem store_scr {M : Mem} (x : Nat) (lo : a.scratch + 160 ≤ x) (hi : x + 8 ≤ a.scratch + scratchSize m a.scratch)
    (v : Val) : SameOff (ScrMod e m a) M (M.writeSize .q (nv x) v) := by
  have := h.scratch_fits
  intro p hp
  apply store_nat_outside _ _ (by omega)
  by_contra c
  exact hp (by left; unfold Within; omega)

theorem work_part (hb : Big m a) {P : Nat} {u : Cpu} (hu : AfterV e m a P u) :
    ∃ tr v, BPiece e m a u v tr 6 ∧ At31 e m a P (a.scratch + 160) (a.scratch + 256) (descriptorAt m a.type).root
      (MerkleLinks.topSlot m a.type a.value) 0 [] v ∧
      HoldsLevel (fun p => v.mem.read p) (a.scratch + scrLevel) (topLv m a) := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  have r := h.room
  have dsp := h.dsp
  have hz := CallSite.BuildProofCall.size_ge h.entry hb
  have w72 := work_need_ge h.entry.1.1 (CallSite.BuildProofCall.top_valid h.entry).1
  obtain ⟨sv, sb, ss, sr⟩ := hu.inv.slots
  have e112 : u.regs.get .rsp + 0x70 = SP e + 0x70 := by rw [hu.rsp]
  have hscr : u.mem.readSize .q (u.regs.get .rsp + 0x70) = nv a.scratch := by rw [e112]; exact ss
  have addr : u.mem.readSize .q (u.regs.get .rsp + 0x70) + 0x100 = nv (a.scratch + 256) := by
    rw [hscr, ofNat_add_lit]
  have addr0 : u.mem.readSize .q (u.regs.get .rsp + 0x70) + 0x100 + 0 = nv (a.scratch + 256) := by
    rw [add0, addr]
  have hw : workW u = nv (scratchSize m a.scratch - 256) := by
    unfold workW
    rw [hscr, add0, h.scratch_word hb hu.inv]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    show (2 ^ 64 - 256 + scratchSize m a.scratch) % 2 ^ 64 = _
    omega
  have wW : ∀ k < 8, writable m a (nv (a.scratch + 256 + k)) := fun k hk => h.scr_w _ (by omega) (by omega)
  have text := hu.text
  obtain ⟨tr, p⟩ := block_piece (N := 4240) (Al := Allowed e m a) (C := CallOk) bp member 246 workB l_workB u hu.rip
    (workB_straight u hu.live e.link text (by rw [addr]; exact h.textApart_writable _ (by omega) wW)) workB_plain (by
      rw [workB_access u hu.live, hscr, e112, add0, add0, ofNat_add_lit]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl | rfl <;> simp only at hj ⊢
      · left; exact h.stk 112 j (by omega) hj
      · rw [← BitVec.ofNat_add]
        exact safe_r (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl (within_nv (by omega) hj))))))
      · rw [← BitVec.ofNat_add]; exact safe_w (wW j hj))
    (fun x hx => by rw [workB_rsp u hu.live x hx, hu.rsp]; exact dsp)
  obtain ⟨l, rip, mem, df, r13, r14, rest⟩ := workB_facts u hu.live
  have meq : (runBlock workB u).mem = u.mem.writeSize .q (nv (a.scratch + 256)) (nv (scratchSize m a.scratch - 256)) := by
    rw [mem, addr0, hw]
  have mod : SameOff (ScrMod e m a) u.mem (runBlock workB u).mem := by
    rw [meq]; exact h.store_scr _ (by omega) (by omega) _
  have hold' : HoldsLevel (fun p => (runBlock workB u).mem.read p) (a.scratch + scrLevel) (topLv m a) :=
    holds_same hu.hold (by
      rw [meq]; intro j hj
      exact store_nat_outside _ _ (by omega) _ _ (by rw [toNat_ofNat_lt (by unfold scrLevel; omega)]; unfold scrLevel; omega))
  have work' : HoldsU64 (fun p => (runBlock workB u).mem.read p) (a.scratch + scrWork) (scratchSize m a.scratch - scrWork) := by
    rw [meq]
    have := ssz_value_level.holds_read (u.mem.writeSize .q (nv (a.scratch + 256)) (nv (scratchSize m a.scratch - 256)))
      (a.scratch + 256) 0 (scratchSize m a.scratch - 256) (by simp; omega) (by omega)
      (by rw [add0]; exact load_store _ _ _)
    exact this
  have stt := CallSite.BuildProofCall.initState h.entry hb hold' work'
  have hpass : (runBlock workB u).mem.readSize .q (SP e + 0x38) = nv P := by
    rw [show (0x38 : Val) = BitVec.ofNat 64 56 from rfl, h.frame_word mod 56 (by omega)]; exact hu.pass
  have g (q : GPR) (n1 : q ≠ .rax) (n2 : q ≠ .rcx) (n3 : q ≠ .r13) (n4 : q ≠ .r14) :
      (runBlock workB u).regs.get q = u.regs.get q := rest q n1 n2 n3 n4
  refine ⟨tr, _, p, ⟨l, by rw [df, hu.df], by rw [rip, hu.rip, pcOf_next], by rw [g _ (by decide) (by decide)
    (by decide) (by decide), hu.rsp], by rw [g _ (by decide) (by decide) (by decide) (by decide), hu.rbx],
    by rw [g _ (by decide) (by decide) (by decide) (by decide), hu.rbp],
    by rw [g _ (by decide) (by decide) (by decide) (by decide), hu.r15], ?_, by rw [r13, addr], by rw [r14]; rfl,
    h.inv_frame hb hu.inv mod, hpass, ?_, stt, Nat.zero_le _, fun _ => rfl, fun _ k hk => absurd hk (by simp)⟩, hold'⟩
  · rw [g _ (by decide) (by decide) (by decide) (by decide), hu.r12]
  · intro hP
    obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
    unfold Fits at bF
    obtain ⟨w8, w16⟩ := hu.head hP
    exact ⟨(h.branch_same mod _ (by omega) (by omega)).trans w8, (h.branch_same mod _ (by omega) (by omega)).trans w16⟩

end Setup

end Ssz.X86_64.ssz_build_proof
