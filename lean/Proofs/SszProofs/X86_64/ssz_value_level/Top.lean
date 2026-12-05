import SszProofs.X86_64.ssz_value_level.Slot

/-! The prologue and label 1 from the entry, in contract terms. -/
namespace Ssz.X86_64.ssz_value_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ValueLevel Ssz.Contract.L0 Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

def trAP (node slot : Nat) : List DataAccess :=
  [rd8 (nv slot + 0), rd8 (nv slot + 8), rd8 (nv slot + 0x10), rd8 (nv node + 0), rd8 (nv node + 0x38)]
def trA1 (lv : Nat) : List DataAccess :=
  [wr (nv lv + 0x28), wr (nv lv + 0x30), wr (nv lv + 0x38), wr (nv lv + 0x20), wr (nv lv + 0x40), wr (nv lv + 0x48)]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

abbrev C (m : Bytes) (a : Args) : Nat := u64At m (a.node + 56)

/-- The prologue: R8, R9, R10, R11 := the slot's `p`, `b`, `form` and the node's kind; RDX := the depth. -/
theorem pro :
    ∃ u R, Seg e.link e.cpu u (if C m a ≤ 1 then 8 else 10) (trAP a.node a.slot) ∧ To e.link u 33 R e.cpu.mem ∧
      R.get .r8 = nv (P m a) ∧ R.get .r9 = nv (B m a) ∧ R.get .r10 = nv (F m a) ∧ R.get .r11 = nv (K m a) ∧
      R.get .rdx = nv (levelDepth (C m a)) ∧ R.get .rsi = nv a.node ∧ R.get .rdi = nv a.ctx ∧
      R.get .rcx = nv a.level ∧ R.get .rsp = e.cpu.regs.get .rsp := by
  have hn := h.node_index
  have k0 : Keep e a e.cpu.mem := Setup.keep_entry
  have ln := fun (d : Val) (hd : d.toNat + 8 ≤ 72) => h.load_node k0 _ hn.1 d hd
  rw [← hn.2] at ln
  have ls := fun (d : Val) (hd : d.toNat + 8 ≤ 32) => h.load_slot k0 d hd
  have cv : chunksV e.cpu.regs e.cpu.mem = nv (C m a) := by
    unfold chunksV; rw [h.rsi]; exact ln 0x38 (by decide)
  have Cl : C m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have q8 : (RP e.cpu.regs e.cpu.mem).get .r8 = nv (P m a) := by
    simp only [RP, Regs.get_set_ne _ _ _ _ (show GPR.rdx ≠ .r8 by decide), Regs.get_set_ne _ _ _ _ (show GPR.rax ≠ .r8 by decide),
      Regs.get_set_ne _ _ _ _ (show GPR.r11 ≠ .r8 by decide), Regs.get_set_ne _ _ _ _ (show GPR.r10 ≠ .r8 by decide),
      Regs.get_set_ne _ _ _ _ (show GPR.r9 ≠ .r8 by decide), Regs.get_set_same, h.rdx]
    have := ls 0 (by decide); rw [this]; rfl
  have q9 : (RP e.cpu.regs e.cpu.mem).get .r9 = nv (B m a) := by
    simp only [RP, Regs.get_set_ne _ _ _ _ (show GPR.rdx ≠ .r9 by decide), Regs.get_set_ne _ _ _ _ (show GPR.rax ≠ .r9 by decide),
      Regs.get_set_ne _ _ _ _ (show GPR.r11 ≠ .r9 by decide), Regs.get_set_ne _ _ _ _ (show GPR.r10 ≠ .r9 by decide),
      Regs.get_set_same, Regs.get_set_ne _ _ _ _ (show GPR.r8 ≠ .rdx by decide), h.rdx]
    exact ls 8 (by decide)
  have q10 : (RP e.cpu.regs e.cpu.mem).get .r10 = nv (F m a) := by
    simp only [RP, Regs.get_set_ne _ _ _ _ (show GPR.rdx ≠ .r10 by decide), Regs.get_set_ne _ _ _ _ (show GPR.rax ≠ .r10 by decide),
      Regs.get_set_ne _ _ _ _ (show GPR.r11 ≠ .r10 by decide), Regs.get_set_same,
      Regs.get_set_ne _ _ _ _ (show GPR.r9 ≠ .rdx by decide), Regs.get_set_ne _ _ _ _ (show GPR.r8 ≠ .rdx by decide), h.rdx]
    exact ls 0x10 (by decide)
  have q11 : (RP e.cpu.regs e.cpu.mem).get .r11 = nv (K m a) := by
    simp only [RP, Regs.get_set_ne _ _ _ _ (show GPR.rdx ≠ .r11 by decide), Regs.get_set_ne _ _ _ _ (show GPR.rax ≠ .r11 by decide),
      Regs.get_set_same, Regs.get_set_ne _ _ _ _ (show GPR.r10 ≠ .rsi by decide),
      Regs.get_set_ne _ _ _ _ (show GPR.r9 ≠ .rsi by decide), Regs.get_set_ne _ _ _ _ (show GPR.r8 ≠ .rsi by decide), h.rsi]
    have := ln 0 (by decide); rw [this]; rfl
  have qk : ∀ g, g ≠ .r8 → g ≠ .r9 → g ≠ .r10 → g ≠ .r11 → g ≠ .rax → g ≠ .rdx →
      (RP e.cpu.regs e.cpu.mem).get g = e.cpu.regs.get g := by
    intro g h8 h9 h10 h11 hax hdx
    simp only [RP, Regs.get_set_ne _ _ _ _ (Ne.symm hdx), Regs.get_set_ne _ _ _ _ (Ne.symm hax),
      Regs.get_set_ne _ _ _ _ (Ne.symm h11), Regs.get_set_ne _ _ _ _ (Ne.symm h10), Regs.get_set_ne _ _ _ _ (Ne.symm h9),
      Regs.get_set_ne _ _ _ _ (Ne.symm h8)]
  have ax : ∀ (R : Regs) (g : GPR) (v : Val), g ≠ .rax → (R.set .rax v).get g = R.get g :=
    fun R g v hg => Regs.get_set_ne _ _ _ _ (Ne.symm hg)
  have dx : ∀ (R : Regs) (g : GPR) (v : Val), g ≠ .rdx → (R.set .rdx v).get g = R.get g :=
    fun R g v hg => Regs.get_set_ne _ _ _ _ (Ne.symm hg)
  by_cases c1 : C m a ≤ 1
  · obtain ⟨u, k, tu⟩ := pro_zero h.start (by rw [cv, toNat_ofNat_lt Cl]; exact c1)
    refine ⟨u, _, k.congr (by simp [c1]) (by simp [AP, trAP, rd8, h.rdx, h.rsi]), tu,
      by rw [ax _ _ _ (by decide), q8], by rw [ax _ _ _ (by decide), q9], by rw [ax _ _ _ (by decide), q10],
      by rw [ax _ _ _ (by decide), q11], ?_,
      by rw [ax _ _ _ (by decide), qk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h.rsi],
      by rw [ax _ _ _ (by decide), qk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h.rdi],
      by rw [ax _ _ _ (by decide), qk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h.rcx],
      by rw [ax _ _ _ (by decide), qk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]⟩
    rw [ax _ _ _ (by decide)]
    simp only [RP, Regs.get_set_same]
    unfold levelDepth bitLength
    rw [if_pos (by omega)]; rfl
  · obtain ⟨u, k, tu⟩ := pro_bsr h.start (by rw [cv, toNat_ofNat_lt Cl]; omega)
    refine ⟨u, _, k.congr (by simp [c1]) (by simp [AP, trAP, rd8, h.rdx, h.rsi]), tu,
      by rw [dx _ _ _ (by decide), ax _ _ _ (by decide), q8], by rw [dx _ _ _ (by decide), ax _ _ _ (by decide), q9],
      by rw [dx _ _ _ (by decide), ax _ _ _ (by decide), q10], by rw [dx _ _ _ (by decide), ax _ _ _ (by decide), q11], ?_,
      by rw [dx _ _ _ (by decide), ax _ _ _ (by decide),
        qk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h.rsi],
      by rw [dx _ _ _ (by decide), ax _ _ _ (by decide),
        qk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h.rdi],
      by rw [dx _ _ _ (by decide), ax _ _ _ (by decide),
        qk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), h.rcx],
      by rw [dx _ _ _ (by decide), ax _ _ _ (by decide),
        qk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]⟩
    rw [Regs.get_set_same]
    unfold depthV levelDepth bitLength
    rw [cv, if_neg (by omega)]
    have : (nv (C m a) - 1).toNat = C m a - 1 := by
      rw [BitVec.toNat_sub, toNat_ofNat_lt Cl]; simp; omega
    rw [this]
    show _ = BitVec.ofNat 64 (Nat.log2 (C m a - 1) + 1)
    rw [BitVec.ofNat_add]; rfl

/-- The registers the prologue leaves at label 1. -/
structure At1 (u : Cpu) (R : Regs) : Prop where
  tt : To e.link u 33 R e.cpu.mem
  r8 : R.get .r8 = nv (P m a)
  r9 : R.get .r9 = nv (B m a)
  r10 : R.get .r10 = nv (F m a)
  r11 : R.get .r11 = nv (K m a)
  rdx : R.get .rdx = nv (levelDepth (C m a))
  rsi : R.get .rsi = nv a.node
  rdi : R.get .rdi = nv a.ctx
  rcx : R.get .rcx = nv a.level
  rsp : R.get .rsp = e.cpu.regs.get .rsp

omit h in
/-- The memory after label 1's stores, from the entry. -/
def W1 (e : Env) (R : Regs) : Mem := WP R e.cpu.mem

theorem keep_W1 {R : Regs} (rcx : R.get .rcx = nv a.level) : Keep e a (W1 e R) := by
  have k0 : Keep e a e.cpu.mem := Setup.keep_entry
  have hr : R.get .rcx = e.cpu.regs.get .rcx := by rw [rcx, h.rcx]
  unfold W1 WP; rw [hr]
  exact h.keep_store (h.keep_store (h.keep_store (h.keep_store (h.keep_store (h.keep_store k0 _ (by decide) _) _
    (by decide) _) _ (by decide) _) _ (by decide) _) _ (by decide) _) _ (by decide) _

theorem pre_W1 {R : Regs} (rcx : R.get .rcx = nv a.level) (rdx : R.get .rdx = nv (levelDepth (C m a))) :
    Pre (W1 e R) a.level (vlPrologue (levelDepth (C m a))) := by
  have c : C m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt m (a.node + 56)
  have b := Ssz.Proofs.Reference.MerkleWalkBounds.bitLength_le (C m a - 1) (by omega)
  have : levelDepth (C m a) < 2 ^ 64 := by unfold levelDepth; omega
  unfold W1 WP; rw [rcx, rdx]
  exact pre_prologue _ _ _ this

/-- A load of the `PartRef` field at `x + d`, readable, through memory changed only in `level`. -/
theorem load_at {M : Mem} (hk : Keep e a M) (x : Nat) (d : Val) (fit : x + d.toNat + 8 ≤ 2 ^ 64)
    (r : ∀ j < 8, readable m a (BitVec.ofNat 64 (x + d.toNat + j))) :
    M.readSize .q (nv x + d) = nv (u64At m (x + d.toNat)) := h.load hk x d fit r

theorem load_atN {M : Mem} (hk : Keep e a M) (x k : Nat) (hk64 : k < 2 ^ 64) (fit : x + k + 8 ≤ 2 ^ 64)
    (r : ∀ j < 8, readable m a (BitVec.ofNat 64 (x + k + j))) :
    M.readSize .q (nv x + nv k) = nv (u64At m (x + k)) := by
  have := h.load hk x (nv k) (by rw [toNat_ofNat_lt hk64]; exact fit) (by rw [toNat_ofNat_lt hk64]; exact r)
  rw [toNat_ofNat_lt hk64] at this; exact this

end Setup

end Ssz.X86_64.ssz_value_level
