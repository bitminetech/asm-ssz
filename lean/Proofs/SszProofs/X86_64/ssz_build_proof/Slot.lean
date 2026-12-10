import SszProofs.X86_64.ssz_build_proof.CallSetup
import SszProofs.X86_64.ssz_build_proof.Blocks2

/-! Label 30 of `ssz_build_proof` up to the `call` of `ssz_value_level` (offset 241): TOP_SLOT
at `SP` from the value slot and the arguments, 14 instructions (`AtV`). -/
namespace Ssz.X86_64.ssz_build_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.BuildProof Ssz.Contract.L2 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)

/-- The form TOP_SLOT stores: 2 when the root type has no fixed size, else 0. -/
def topFormV (m : Bytes) (a : Args) : Nat := if (rootNode m a.type).sszSize = 0 then 2 else 0

/-- The state at the `call` of `ssz_value_level` (offset 241) in pass `P`. -/
structure AtV (e : Env) (m : Bytes) (a : Args) (P : Nat) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rip : u.rip = pcAt e.link 241
  rsp : u.regs.get .rsp = SP e
  rbx : u.regs.get .rbx = nv (a.scratch + 96)
  rbp : u.regs.get .rbp = nv (dOf m a)
  r15 : u.regs.get .r15 = nv (index m a)
  rdi : u.regs.get .rdi = nv (a.scratch + 96)
  rsi : u.regs.get .rsi = nv (rootAddr m a)
  rdx : u.regs.get .rdx = SP e
  rcx : u.regs.get .rcx = nv (a.scratch + 160)
  r12 : u.regs.get .r12 = nv (a.scratch + 160)
  inv : Inv e m a u.mem
  pass : u.mem.readSize .q (SP e + 0x38) = nv P
  head : P = 1 → u.mem.readSize .q (nv (a.branch + 8)) = nv 24 ∧
    u.mem.readSize .q (nv (a.branch + 16)) = nv (dOf m a)
  slotP : u.mem.readSize .q (SP e + BitVec.ofNat 64 0) = nv a.value
  b184 : u.mem.readSize .q (SP e + BitVec.ofNat 64 8) = nv a.value
  slotF : u.mem.readSize .q (SP e + BitVec.ofNat 64 16) = nv (topFormV m a)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem rootNode_ssz : u64At m (rootAddr m a + 24) = (rootNode m a.type).sszSize := by
  rw [h.rootNode_eq]; rfl

/-- A word store into the frame below the argument slots keeps `Inv`. -/
theorem inv_store {M : Mem} (inv : Inv e m a M) (hb : Big m a) (k : Nat) (hk : k + 8 ≤ 96 ∨ (128 ≤ k ∧ k + 8 ≤ 152)) (v : Val) :
    Inv e m a (M.writeSize .q (SP e + BitVec.ofNat 64 k) v) := by
  have r := h.room
  have R0 := h.sp_toNat
  rw [h.sp_add k (by omega)]
  have out : ∀ p, ¬stack e p → (M.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 200 + k)) v).read p = M.read p := by
    intro p ns
    have := (h.stack_iff p).not.mp ns
    exact store_nat_outside _ _ (by omega) _ _ (by omega)
  obtain ⟨sv, sb, ss, sr⟩ := inv.slots
  have rs (x : Nat) (hx : 96 ≤ x ∧ x ≤ 120) :
      (M.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 200 + k)) v).readSize .q (SP e + BitVec.ofNat 64 x) =
        M.readSize .q (SP e + BitVec.ofNat 64 x) := by
    rw [h.sp_add x (by omega)]; exact rd_over' _ _ _ _ (by omega) (by omega) (by omega)
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  refine ⟨fun p ns nw => by rw [out p ns]; exact inv.keep p ns nw, saved_store' inv.saved _ (by omega) (by omega) _,
    ⟨?_, ?_, ?_, ?_⟩, inv.ctx.transfer (by omega) (fun p cb => out p (h.writable_not_stack (h.ctx_writable hb p cb))),
    fun p hp => by rw [out p (h.readable_not_stack hp)]; exact inv.rd p hp⟩
  · rw [show (0x60 : Val) = BitVec.ofNat 64 96 from rfl, rs 96 (by omega)]; exact sv
  · rw [show (0x68 : Val) = BitVec.ofNat 64 104 from rfl, rs 104 (by omega)]; exact sb
  · rw [show (0x70 : Val) = BitVec.ofNat 64 112 from rfl, rs 112 (by omega)]; exact ss
  · rw [show (0x78 : Val) = BitVec.ofNat 64 120 from rfl, rs 120 (by omega)]; exact sr

/-- A word store into the frame keeps a word off the stack. -/
theorem off_store {M : Mem} (k : Nat) (hk : k + 8 ≤ 200) (v : Val) (x : Nat) (hx : x + 8 ≤ 2 ^ 64)
    (ns : ∀ j < 8, ¬stack e (nv (x + j))) :
    (M.writeSize .q (SP e + BitVec.ofNat 64 k) v).readSize .q (nv x) = M.readSize .q (nv x) := by
  have r := h.room
  rw [h.sp_add k (by omega)]
  apply load_congr
  intro j hj
  rw [nv_add, toNat_ofNat_lt (by omega)]
  have := (h.stack_iff _).not.mp (ns j hj)
  rw [toNat_ofNat_lt (by omega)] at this
  exact store_nat_outside _ _ (by omega) _ _ (by rw [toNat_ofNat_lt (by omega)]; omega)

/-- A word store into the frame keeps another frame word. -/
theorem frame_store {M : Mem} (k x : Nat) (hk : k + 8 ≤ 200) (hx : x + 8 ≤ 200) (hkx : k + 8 ≤ x ∨ x + 8 ≤ k)
    (v : Val) :
    (M.writeSize .q (SP e + BitVec.ofNat 64 k) v).readSize .q (SP e + BitVec.ofNat 64 x) =
      M.readSize .q (SP e + BitVec.ofNat 64 x) := by
  have r := h.room
  rw [h.sp_add k (by omega), h.sp_add x (by omega)]
  exact rd_over' _ _ _ _ (by omega) (by omega) (by omega)

theorem stk (k j : Nat) (hk : k + 8 ≤ 200) (hj : j < 8) : stack e (SP e + BitVec.ofNat 64 k + BitVec.ofNat 64 j) := by
  have r := h.room
  rw [h.sp_add k (by omega), nv_add, toNat_ofNat_lt (by omega)]
  apply h.stack_frame <;> rw [toNat_ofNat_lt (by omega)] <;> omega

theorem slot_part {P : Nat} {u : Cpu} (hu : At30 e m a P u) (hb : Big m a) :
    ∃ tr v, BPiece e m a u v tr 14 ∧ AtV e m a P v := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  have r := h.room
  have dsp := h.dsp
  have text := h.inv_text hu.inv
  obtain ⟨sv, sb, ss, sr⟩ := hu.inv.slots
  have e0 : u.regs.get .rsp + 0 = SP e + BitVec.ofNat 64 0 := by rw [hu.rsp]; rfl
  have e8 : u.regs.get .rsp + 8 = SP e + BitVec.ofNat 64 8 := by rw [hu.rsp]; rfl
  have e16 : u.regs.get .rsp + 0x10 = SP e + BitVec.ofNat 64 16 := by rw [hu.rsp]; rfl
  have e96 : u.regs.get .rsp + 0x60 = SP e + 0x60 := by rw [hu.rsp]
  have e112 : u.regs.get .rsp + 0x70 = SP e + BitVec.ofNat 64 112 := by rw [hu.rsp]; rfl
  have e120 : u.regs.get .rsp + 0x78 = SP e + BitVec.ofNat 64 120 := by rw [hu.rsp]; rfl
  have hval : valV u = nv a.value := by unfold valV; rw [e96]; exact sv
  have m0eq : slotM0 u = (u.mem.writeSize .q (SP e + BitVec.ofNat 64 0) (nv a.value)).writeSize .q
      (SP e + BitVec.ofNat 64 8) (nv a.value) := by
    unfold slotM0; rw [hval, e0, e8]
  have inv0 : Inv e m a (slotM0 u) := by
    rw [m0eq]; exact h.inv_store (h.inv_store hu.inv hb 0 (by omega) _) hb 8 (by omega) _
  have hroot : rootV u = nv (rootAddr m a) := by
    unfold rootV
    rw [m0eq, e120, h.frame_store 8 120 (by omega) (by omega) (by omega), h.frame_store 0 120 (by omega) (by omega)
      (by omega)]
    exact sr
  have szl : (rootNode m a.type).sszSize < 2 ^ 64 := by
    rw [← h.rootNode_ssz]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have hsz : (slotM0 u).readSize .q (rootV u + 0x18) = nv (rootNode m a.type).sszSize := by
    rw [hroot, nv_add, show (0x18 : Val).toNat = 24 from rfl, ← h.rootNode_ssz]
    exact u64_read_local m (slotM0 u) _ (fun j hj => inv0.rd _ (h.desc_r _ (by omega) (by omega)))
  have hform : formV u = nv (topFormV m a) := by
    unfold formV topFormV
    rw [hsz]
    by_cases z : (rootNode m a.type).sszSize = 0
    · rw [z]; rfl
    · have : nv (rootNode m a.type).sszSize ≠ 0 := fun c => z (by
        have := congrArg BitVec.toNat c; rw [toNat_ofNat_lt szl] at this; simpa using this)
      rw [if_neg this, if_neg z]; rfl
  have meq : slotM u = (slotM0 u).writeSize .q (SP e + BitVec.ofNat 64 16) (nv (topFormV m a)) := by
    unfold slotM; rw [hform, e16]
  have inv1 : Inv e m a (slotM u) := by rw [meq]; exact h.inv_store inv0 hb 16 (by omega) _
  have hscr : scrV u = nv a.scratch := by
    unfold scrV
    rw [meq, e112, h.frame_store 16 112 (by omega) (by omega) (by omega), m0eq,
      h.frame_store 8 112 (by omega) (by omega) (by omega), h.frame_store 0 112 (by omega) (by omega) (by omega)]
    exact ss
  obtain ⟨tr, p⟩ := block_piece (N := 5792) (Al := Allowed e m a) (C := CallOk) bp member 184 b184 l_b184 u hu.rip
    (slotB_straight u hu.live e.link text (fun k hk => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      rw [hu.rsp, h.sp_add k (by omega)]
      exact h.textApart_stack _ (by have := h.sp_toNat; omega) (by omega))) slotB_plain (by
      rw [slotB_access u hu.live, e0, e8, e16, e96, e112, e120, hroot]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      rcases hacc with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only at hj ⊢
      · left; exact h.stk 96 j (by omega) hj
      · left; exact h.stk 0 j (by omega) hj
      · left; exact h.stk 8 j (by omega) hj
      · left; exact h.stk 120 j (by omega) hj
      · right; right; simp only [Allowed, Bool.false_eq_true, if_false]; left
        rw [nv_add, show (0x18 : Val).toNat = 24 from rfl, nv_add, toNat_ofNat_lt (by omega)]
        exact h.desc_r _ (by omega) (by omega)
      · left; exact h.stk 16 j (by omega) hj
      · left; exact h.stk 112 j (by omega) hj)
    (fun x hx => by rw [slotB_rsp u hu.live x hx, hu.rsp]; exact dsp)
  obtain ⟨l, rip, mem, df, r12, rdi, rsi, rdx, rcx, rsp, rbx, rbp, r15⟩ := slotB_facts u hu.live
  have hpass : (slotM u).readSize .q (SP e + 0x38) = nv P := by
    rw [show (0x38 : Val) = BitVec.ofNat 64 56 from rfl, meq, h.frame_store 16 56 (by omega) (by omega) (by omega),
      m0eq, h.frame_store 8 56 (by omega) (by omega) (by omega), h.frame_store 0 56 (by omega) (by omega) (by omega)]
    exact hu.pass
  obtain ⟨_, _, _, ⟨_, b24, bF⟩, _⟩ := h.entry
  unfold Fits at bF
  have bns (x : Nat) (hx : a.branch ≤ x ∧ x + 8 ≤ a.branch + 24) : ∀ j < 8, ¬stack e (nv (x + j)) := fun j hj =>
    h.writable_not_stack (Or.inl (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega))
  refine ⟨tr, _, p, ⟨l, by rw [df, hu.df], by rw [rip, hu.rip, pcOf_next], by rw [rsp, hu.rsp],
    by rw [rbx, hu.rbx], by rw [rbp, hu.rbp], by rw [r15, hu.r15], by rw [rdi, hu.rbx], by rw [rsi, hroot],
    by rw [rdx, hu.rsp], by rw [rcx, hscr, ofNat_add_lit], by rw [r12, hscr, ofNat_add_lit], by rw [mem]; exact inv1,
    by rw [mem]; exact hpass, ?_, ?_, ?_, ?_⟩⟩
  · intro hP
    obtain ⟨w8, w16⟩ := hu.head hP
    rw [mem, meq, h.off_store 16 (by omega) _ _ (by omega) (bns _ (by omega)),
      h.off_store 16 (by omega) _ _ (by omega) (bns _ (by omega)), m0eq,
      h.off_store 8 (by omega) _ _ (by omega) (bns _ (by omega)), h.off_store 8 (by omega) _ _ (by omega) (bns _ (by omega)),
      h.off_store 0 (by omega) _ _ (by omega) (bns _ (by omega)), h.off_store 0 (by omega) _ _ (by omega) (bns _ (by omega))]
    exact ⟨w8, w16⟩
  · rw [mem, meq, h.frame_store 16 0 (by omega) (by omega) (by omega), m0eq,
      h.frame_store 8 0 (by omega) (by omega) (by omega), load_store]
  · rw [mem, meq, h.frame_store 16 8 (by omega) (by omega) (by omega), m0eq, load_store]
  · rw [mem, meq, load_store]

end Setup

end Ssz.X86_64.ssz_build_proof
