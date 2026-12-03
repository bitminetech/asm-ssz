import SszProofs.X86_64.ssz_build_proof.Loop1

/-! Label 70 of `ssz_build_proof` (offsets 713 to 768): the end of a pass. Pass 1 goes on to
the `SSZ_OK` exit (768). Pass 0 checks `branch.size ≥ 24 + 32 × D` (else 772,
`SSZ_BUFFER_TOO_SMALL`), writes `offset` := 24 and `count` := `D`, sets `pass` := 1 and goes
back to label 30 (`At30 1`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_level_root (rip_add plain_of)

/-- The state at label 70 (offset 713) of pass `P`, the nodes `acc` written in pass 1. -/
structure At70 (e : Env) (m : Bytes) (a : Args) (P : Nat) (acc : List ByteArray) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rip : u.rip = pcAt e.link 713
  rsp : u.regs.get .rsp = SP e
  rbx : u.regs.get .rbx = nv (a.scratch + 96)
  rbp : u.regs.get .rbp = nv (dOf m a)
  r15 : u.regs.get .r15 = nv (index m a)
  inv : Inv e m a u.mem
  pass : u.mem.readSize .q (SP e + 0x38) = nv P
  head : P = 1 → u.mem.readSize .q (nv (a.branch + 8)) = nv 24 ∧
    u.mem.readSize .q (nv (a.branch + 16)) = nv (dOf m a)
  nodes : P = 1 → Written m a u.mem acc

theorem Cr.at70 {e : Env} {m : Bytes} {a : Args} {P lv w i : Nat} {s : SlotRef} {used : Nat}
    {acc : List ByteArray} {u : Cpu} (h : Cr e m a P lv w i s used acc u) (rip : u.rip = pcAt e.link 713) :
    At70 e m a P acc u :=
  ⟨h.live, h.df, rip, h.rsp, h.rbx, h.rbp, h.r15, h.inv, h.pass, h.head, h.nodes⟩

/-- The pass 1 exit state at 768. -/
structure Ok768 (e : Env) (m : Bytes) (a : Args) (acc : List ByteArray) (u : Cpu) : Prop where
  frm : At e 768 u
  inv : Inv e m a u.mem
  head : u.mem.readSize .q (nv (a.branch + 8)) = nv 24 ∧ u.mem.readSize .q (nv (a.branch + 16)) = nv (dOf m a)
  nodes : Written m a u.mem acc

section
variable (s : Cpu) (live : s.ms = none)
include live

theorem sizeE_facts :
    (runBlock sizeE s).ms = none ∧ (runBlock sizeE s).rip = s.rip + BitVec.ofNat 64 19 ∧
    (runBlock sizeE s).mem = s.mem ∧ (runBlock sizeE s).flags.df = s.flags.df ∧
    (runBlock sizeE s).regs.get .rdx = s.mem.readSize .q (s.regs.get .rsp + 0x68) ∧
    Cc.a.eval (runBlock sizeE s).flags =
      decide ((s.mem.readSize .q (s.mem.readSize .q (s.regs.get .rsp + 0x68) + 0)).toNat <
        (s.regs.get .rbp <<< 5 + 0x18).toNat) ∧
    (∀ g, g ≠ .rax → g ≠ .rdx → (runBlock sizeE s).regs.get g = s.regs.get g) := by
  simp only [runBlock, sizeE, List.foldl]
  simp (config := {decide := true}) only [movLoad_step, movReg_step, shlRI_step, addRI_step,
    ssz_subtree_root.cmpRM_step', live]
  refine ⟨trivial, by simp [rip_add], trivial, by simp [df_sub, df_add, df_shift], ?_, ?_, ?_⟩
  · simp (config := {decide := true}) [Regs.get_set_ne]
  · rw [ssz_get_generalized_index.a_sub]
    simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same]
  · intro g n1 n2
    simp only [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2)]

theorem headB_facts :
    (runBlock headB s).ms = none ∧ (runBlock headB s).rip = s.rip + BitVec.ofNat 64 21 ∧
    (runBlock headB s).mem = ((s.mem.writeSize .q (s.regs.get .rdx + 8) 0x18).writeSize .q (s.regs.get .rdx + 0x10)
      (s.regs.get .rbp)).writeSize .q (s.regs.get .rsp + 0x38) 1 ∧
    (runBlock headB s).flags = s.flags ∧ (runBlock headB s).regs = s.regs := by
  simp only [runBlock, headB, List.foldl]
  simp only [stImm_step, movStore_step, live]
  refine ⟨trivial, by simp [rip_add], ?_, ?_, ?_⟩ <;> first | trivial | rfl

theorem headB_access :
    accessList (observe s headB) = [⟨true, s.regs.get .rdx + 8, 8⟩, ⟨true, s.regs.get .rdx + 0x10, 8⟩,
      ⟨true, s.regs.get .rsp + 0x38, 8⟩] := by
  simp only [observe, headB, accessList, List.flatMap_cons, List.flatMap_nil]
  simp only [stImm_step, movStore_step, live]
  simp (config := {decide := true}) [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    Ea.addr, Ea.offset, Size.bytes]

theorem headB_rsp : ∀ x ∈ observe s headB, x.1.regs.get .rsp = s.regs.get .rsp := by
  simp only [observe, headB]
  simp (config := {decide := true}) [stImm_step, movStore_step, live]

theorem headB_straight (link : Link) (text : TextLoaded link s.mem) (t1 : TextApart link (s.regs.get .rdx + 8))
    (t2 : TextApart link (s.regs.get .rdx + 0x10)) : Straight link headB s := by
  have t1' : TextApart link (s.regs.get .rdx + 8#64) := t1
  have t2' : TextApart link (s.regs.get .rdx + 16#64) := t2
  simp only [Straight, headB]
  simp only [stImm_step, movStore_step, live]
  simp (config := {decide := true}) [text, textLoaded_store t1', textLoaded_store t2']

end

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- `Inv` holds at every memory that agrees off writable bytes that are not readable, not
`Ctx` bytes and not stack bytes. -/
theorem inv_data (hb : Big m a) {X : Val → Prop}
    (hX : ∀ p, X p → writable m a p ∧ ¬readable m a p ∧ ¬CtxBytes a p ∧ ¬stack e p)
    {M M' : Mem} (inv : Inv e m a M) (hs : SameOff X M M') : Inv e m a M' := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  have r := h.room
  obtain ⟨sv, sb, ss, sr⟩ := inv.slots
  have fw (k : Nat) (hk : k + 8 ≤ 184) : M'.readSize .q (SP e + BitVec.ofNat 64 k) = M.readSize .q (SP e + BitVec.ofNat 64 k) :=
    hs.word _ (fun j hj q => (hX _ q).2.2.2 (h.stk k j hk hj))
  refine ⟨fun p ns nw => ?_, fun p lo hi => ?_, ⟨?_, ?_, ?_, ?_⟩,
    inv.ctx.transfer (by omega) (fun p cb => hs p (fun q => (hX p q).2.2.1 cb)),
    fun p hp => by rw [hs p (fun q => (hX p q).2.1 hp)]; exact inv.rd p hp⟩
  · rw [hs p (fun q => nw (hX p q).1)]; exact inv.keep p ns nw
  · rw [hs p (fun q => (hX p q).2.2.2 (h.stack_frame p (by omega) hi))]; exact inv.saved p lo hi
  · rw [show (0x60 : Val) = BitVec.ofNat 64 96 from rfl, fw 96 (by omega)]; exact sv
  · rw [show (0x68 : Val) = BitVec.ofNat 64 104 from rfl, fw 104 (by omega)]; exact sb
  · rw [show (0x70 : Val) = BitVec.ofNat 64 112 from rfl, fw 112 (by omega)]; exact ss
  · rw [show (0x78 : Val) = BitVec.ofNat 64 120 from rfl, fw 120 (by omega)]; exact sr

/-- The branch bytes after the `size` word are writable, not readable, not `Ctx`, not stack. -/
theorem branch_data (hb : Big m a) (p : Val) (hp : Within (a.branch + 8) (branchSize m a.branch - 8) p) :
    writable m a p ∧ ¬readable m a p ∧ ¬CtxBytes a p ∧ ¬stack e p := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, apBS, ⟨bD, bV⟩, _, bG, _⟩ := h.entry
  unfold Fits at bF
  have hw : Within a.branch (branchSize m a.branch) p := by unfold Within at hp ⊢; omega
  have w : writable m a p := Or.inl hw
  refine ⟨w, fun rd => ?_, fun cb => ?_, h.writable_not_stack w⟩
  · rcases rd with q | q | q | q | q
    · unfold Apart at bD; unfold descriptorBytes Within at q; unfold Within at hw; omega
    · exact bV p q hw
    · unfold Apart at bG; unfold Within at q hw; omega
    · unfold Apart at apBS; unfold Within at q hw; omega
    · unfold Within at q hp; omega
  · unfold Apart at apBS; unfold Within at hw
    rcases cb with cb | cb <;> (unfold Within at cb; omega)

theorem store_branch (hb : Big m a) {M : Mem} (inv : Inv e m a M) (x : Nat) (lo : a.branch + 8 ≤ x)
    (hi : x + 8 ≤ a.branch + branchSize m a.branch) (v : Val) : Inv e m a (M.writeSize .q (nv x) v) := by
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  apply h.inv_data hb (X := Within (a.branch + 8) (branchSize m a.branch - 8)) (h.branch_data hb) inv
  intro p hp
  apply store_nat_outside _ _ (by omega)
  by_contra c
  exact hp (by unfold Within; omega)

end Setup

end Ssz.X86_64.ssz_build_proof
