import SszProofs.X86_64.ssz_subtree_root.Code
import SszProofs.X86_64.ssz_level_root.Entry
import SszProofs.Reference.SubtreeContract
import SszProofs.Reference.CallSiteSubtree2
import SszProofs.Reference.MerkleWalkBounds
import SszProofs.Reference.CallSiteBounds

/-! What an admissible entry of `ssz_subtree_root` gives, at a stack bound `N ≥ 704` (its
128-byte frame and the 576 bytes of `ssz_hash_pair`): the argument registers, the stack
region `[R + 8 - N, R + 8)` (R the entry RSP), the frame `SP = R - 120` with its slots
`fs k = SP + k`, and the work area split (frontier at `work + 8`, `h` at `hN`, the leaf
work at `lw`).

`Setup.sha` (`ShaSafe`): the descriptor bytes and the value's bytes are apart from the 64 input
bytes of the `sha` ByteList, which every `ssz_hash_pair` call writes (entry conjuncts 26, 27);
`Setup.wend`: the work area ends below 2^64 (entry conjunct 28). -/
namespace Ssz.X86_64.ssz_subtree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SubtreeRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

/-- The descriptor bytes and the value's bytes are apart from the `sha` input bytes. -/
def ShaSafeOf (m : Bytes) (ctx desc node : Nat) (slot : SlotRef) : Prop :=
  (∀ p, descriptorBytes m desc p → ¬shaInput m ctx p) ∧
  (∀ p, slotSpan (descriptorAt m desc) m node slot p → ¬shaInput m ctx p)

abbrev ShaSafe (m : Bytes) (a : Args) : Prop := ShaSafeOf m a.ctx a.desc a.node a.slot

/-- An entry that meets the contract and the admissible assumptions, at stack bound `N`. -/
structure Setup (e : Env) (m : Bytes) (a : Args) (N : Nat) : Prop where
  entry : Ssz.Contract.SubtreeRoot.entry m a
  adm : Admissible st (Sub.args a) (readable m a) (writable m a) e m
  bound : e.bound = N
  big : 704 ≤ N

/-- The bytes an access of direction `w` may touch outside the stack and the code. -/
def Allowed (m : Bytes) (a : Args) (w : Bool) (p : Address) : Prop :=
  if w = true then writable m a p else readable m a p ∨ writable m a p

def CallOk (c : String) : Prop := c ∈ closure

abbrev SPiece (e : Env) (m : Bytes) (a : Args) (N : Nat) := Piece e N (Allowed m a) CallOk

/-- RSP after ENTER: `R - 120`. -/
def SP (e : Env) : Val := nv ((e.cpu.regs.get .rsp).toNat - 120)

/-- Frame slot `k`. -/
abbrev fs (e : Env) (k : Nat) : Val := nv ((e.cpu.regs.get .rsp).toNat - 120 + k)

/-- The leaf range start, the depth, the level's leaf count, the leaves with data. -/
abbrev lo0 (m : Bytes) (a : Args) : Nat := Ssz.Contract.SubtreeRoot.lo m a
abbrev dp (m : Bytes) (a : Args) : Nat := Ssz.Contract.SubtreeRoot.depth m a
abbrev cnt (m : Bytes) (a : Args) : Nat := (L m a).count
abbrev mm (m : Bytes) (a : Args) : Nat := subtreeLeaves (cnt m a) (lo0 m a) (dp m a)

/-- The node `h`, the leaf work and its size field. -/
abbrev hN (m : Bytes) (a : Args) : Nat := subtreeNodeAt a.work (dp m a)
abbrev lw (m : Bytes) (a : Args) : Nat := subtreeLeafWorkAt a.work (dp m a)
abbrev lws (m : Bytes) (a : Args) : Nat := subtreeLeafWorkSize (workSize m a.work) a.work (dp m a)

/-- The reference leaves. -/
abbrev leafF (m : Bytes) (a : Args) : Nat → ByteArray := leafRoot (D m a) m (valueFuel (D m a)) (L m a)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem sha : ShaSafe m a := by
  obtain ⟨⟨d1, d2⟩, _⟩ := Ssz.Proofs.Reference.CallSite.Bounds.sub_shaWork h.entry
  refine ⟨fun p hp hs => ?_, fun p hp hs => d2 p hp ?_⟩
  · unfold descriptorBytes Within at hp; unfold shaInput Within at hs; unfold Apart at d1; omega
  · unfold shaInput Within at hs; unfold Within; omega

/-- The work area ends below 2^64, so the leaf work address is a 64-bit argument. -/
theorem wend : a.work + workSize m a.work < 2 ^ 64 :=
  (Ssz.Proofs.Reference.CallSite.Bounds.sub_shaWork h.entry).2

theorem rdi : e.cpu.regs.get .rdi = nv a.ctx := h.adm.argValues 0 (by simp [Sub.args])
theorem rsi : e.cpu.regs.get .rsi = nv a.level := h.adm.argValues 1 (by simp [Sub.args])
theorem rdx : e.cpu.regs.get .rdx = nv a.range := h.adm.argValues 2 (by simp [Sub.args])
theorem rcx : e.cpu.regs.get .rcx = nv a.work := h.adm.argValues 3 (by simp [Sub.args])
theorem r8 : e.cpu.regs.get .r8 = nv a.out := h.adm.argValues 4 (by simp [Sub.args])

theorem room : N ≤ (e.cpu.regs.get .rsp).toNat + 8 ∧ (e.cpu.regs.get .rsp).toNat + 8 ≤ 2 ^ 64 := by
  have := h.adm.stackFits; rw [h.bound] at this; exact this

theorem aligned : (e.cpu.regs.get .rsp).toNat % 16 = 8 := h.adm.aligned

theorem stack_iff (p : Address) :
    stack e p ↔ (e.cpu.regs.get .rsp).toNat + 8 - N ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat + 8 := by
  have r := h.room
  rw [stack_iff_gen e (by rw [h.bound]; exact r.1) r.2, h.bound]

theorem rsp_sub (k : Nat) (hk : k ≤ 696) :
    e.cpu.regs.get .rsp - BitVec.ofNat 64 k = nv ((e.cpu.regs.get .rsp).toNat - k) := by
  have := h.room
  have := h.big
  have := (e.cpu.regs.get .rsp).isLt
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show (e.cpu.regs.get .rsp).toNat - k < 2 ^ 64 by omega)]
  omega

theorem readable_not_stack {p : Val} (hp : readable m a p) : ¬stack e p :=
  fun st => (h.adm.stackApart p st).2.1 hp

theorem writable_not_stack {p : Val} (hp : writable m a p) : ¬stack e p :=
  fun st => (h.adm.stackApart p st).2.2 hp

/-- The bytes `[R - 696, R + 8)` are stack bytes. -/
theorem stack_frame (p : Val) (lo : (e.cpu.regs.get .rsp).toNat - 696 ≤ p.toNat)
    (hi : p.toNat < (e.cpu.regs.get .rsp).toNat + 8) : stack e p := by
  have := h.room; have := h.big
  rw [h.stack_iff]; omega

theorem stack_not_code (p : Val) (lo : (e.cpu.regs.get .rsp).toNat - 696 ≤ p.toNat)
    (hi : p.toNat < (e.cpu.regs.get .rsp).toNat + 8) : ¬code e.link p :=
  (h.adm.stackApart p (h.stack_frame p lo hi)).1

theorem textApart_stack (A : Nat) (lo : (e.cpu.regs.get .rsp).toNat - 696 ≤ A)
    (hi : A + 8 ≤ (e.cpu.regs.get .rsp).toNat + 8) : TextApart e.link (nv A) := by
  have := h.room
  apply textApart_nat _ _ (by omega)
  intro p plo phi
  exact h.stack_not_code p (by omega) (by omega)

theorem textApart_writable (A : Nat) (fit : A + 8 ≤ 2 ^ 64) (hw : ∀ p : Val, A ≤ p.toNat → p.toNat < A + 8 → writable m a p) :
    TextApart e.link (nv A) := by
  apply textApart_nat _ _ fit
  intro p plo phi c
  exact h.adm.dataApart p (hw p plo phi) c

theorem keep0_M1 : Keep0 e (M1 e) := by
  intro p hp
  have r := h.room
  have := h.big
  rw [h.stack_iff] at hp
  exact pushMem_outside _ _ _ (by omega) _ (by omega)

theorem depth_le (x : Val) (k : Nat) (hk : k ≤ 128) (hx : x = e.cpu.regs.get .rsp - BitVec.ofNat 64 k) :
    (e.cpu.regs.get .rsp + 8 - x).toNat ≤ N := by
  have := h.room; have := h.big
  rw [hx, h.rsp_sub k (by omega), show e.cpu.regs.get .rsp + 8 - nv ((e.cpu.regs.get .rsp).toNat - k) =
    BitVec.ofNat 64 (k + 8) by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_sub, BitVec.toNat_add, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega),
        show (8 : Val).toNat = 8 from rfl]
      have := (e.cpu.regs.get .rsp).isLt
      omega, toNat_ofNat_lt (by omega)]
  omega

theorem depth_sp : (e.cpu.regs.get .rsp + 8 - SP e).toNat = 128 := by
  have := h.room; have := h.big
  unfold SP
  rw [BitVec.toNat_sub, BitVec.toNat_add, toNat_ofNat_lt (by omega), show (8 : Val).toNat = 8 from rfl]
  have := (e.cpu.regs.get .rsp).isLt
  omega

theorem dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ N := by rw [h.depth_sp]; have := h.big; omega

/-- The frame slot at `SP + d`. -/
theorem sp_add (d : Val) : SP e + d = fs e d.toNat := by unfold SP fs; rw [nv_add]

/-- The bytes of a frame slot `fs k + j` (k + j < 128) are stack bytes. -/
theorem fs_stack (k j : Nat) (hk : k + j < 128) : stack e (fs e k + BitVec.ofNat 64 j) := by
  have := h.room; have := h.big
  unfold fs; rw [nv_add, toNat_ofNat_lt (by omega)]
  apply h.stack_frame <;> rw [toNat_ofNat_lt (by omega)] <;> omega

/-! ## Entry facts -/

theorem levelFits : a.level + 96 ≤ 2 ^ 64 := h.entry.2.2.2.1
theorem rangeFits : a.range + 16 ≤ 2 ^ 64 := h.entry.2.2.2.2.2.1
theorem outFits : a.out + 32 ≤ 2 ^ 64 := h.entry.2.2.2.2.2.2.2.2.2.1.2
theorem ctxFits : a.ctx + 64 ≤ 2 ^ 64 := h.entry.1.2.2.1
theorem workFits : a.work + workSize m a.work ≤ 2 ^ 64 := h.entry.2.2.2.2.2.2.2.2.1.2.2
theorem work8 : a.work % 8 = 0 := h.entry.2.2.2.2.2.2.2.2.1.1

theorem within_level (k : Nat) (hk : k < 96) : readable m a (nv (a.level + k)) := by
  have lf := h.levelFits
  right; left
  show a.level ≤ (nv (a.level + k)).toNat ∧ (nv (a.level + k)).toNat < a.level + levelSize
  rw [toNat_ofNat_lt (by omega)]; unfold levelSize; omega

theorem within_range (k : Nat) (hk : k < 16) : readable m a (nv (a.range + k)) := by
  have lf := h.rangeFits
  right; right; left
  show a.range ≤ (nv (a.range + k)).toNat ∧ (nv (a.range + k)).toNat < a.range + 16
  rw [toNat_ofNat_lt (by omega)]; omega

theorem within_ctx (k : Nat) (hk : k < 64) : readable m a (nv (a.ctx + k)) := by
  have cf := h.ctxFits
  left; right; left
  show a.ctx ≤ (nv (a.ctx + k)).toNat ∧ (nv (a.ctx + k)).toNat < a.ctx + 64
  rw [toNat_ofNat_lt (by omega)]; omega

theorem within_work (k : Nat) (hk : k < workSize m a.work) : writable m a (nv (a.work + k)) := by
  have wf := h.workFits
  right; left
  show a.work ≤ (nv (a.work + k)).toNat ∧ (nv (a.work + k)).toNat < a.work + workSize m a.work
  rw [toNat_ofNat_lt (by omega)]; omega

theorem within_out (k : Nat) (hk : k < 32) : writable m a (nv (a.out + k)) := by
  have of := h.outFits
  left
  show a.out ≤ (nv (a.out + k)).toNat ∧ (nv (a.out + k)).toNat < a.out + 32
  rw [toNat_ofNat_lt (by omega)]; omega

/-- The work split (`SubtreeContract.subtree_work`) as plain inequalities. -/
theorem work_split :
    a.work + 8 + 32 * (dp m a + 2) ≤ a.work + workSize m a.work ∧
    hN m a = a.work + 8 + 32 * (dp m a + 1) ∧ lw m a = hN m a + 32 ∧
    lw m a + lws m a = a.work + workSize m a.work ∧ lws m a + 8 + 32 * (dp m a + 2) = workSize m a.work := by
  obtain ⟨w1, w2, w3, w4, w5, w6, w7⟩ := Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot.subtree_work m a h.entry
  simp only [hN, lw, lws, dp, subtreeLeafWorkSize, subtreeLeafWorkAt, subtreeNodeAt, subtreeOwnBytes] at w1 w2 w6 ⊢
  refine ⟨by omega, trivial, trivial, by omega, by omega⟩

theorem depth_le64 : dp m a ≤ 64 := by
  have hld := Ssz.Proofs.Reference.SubtreeContract.SubtreeRoot.level_depth m a h.entry
  have hdep : dp m a ≤ (L m a).depth := h.entry.2.2.2.2.2.2.1
  rw [hld] at hdep
  have := Ssz.Proofs.Reference.MerkleWalkBounds.node_chunks_lt (D m a) a.node
  have := EthLib.Serialization.Ssz.depthFor_le_of_le_two_pow (depth := 64) (Nat.le_of_lt this)
  omega

end Setup

end Ssz.X86_64.ssz_subtree_root
