import SszProofs.X86_64.ssz_decode_value.PathC0
import SszProofs.X86_64.ssz_value_level.Steps

/-! Group (c) on x86-64, label 20 (offsets 244 to 284): the scope check and the loop's locals.

- `Setup.node_word`: a word of a node record, at every label.
- `Setup.c_scope`: 244 `cmp %rdx, %rbp`, 247 `jne 2001`; 2001 `mov $2, %eax`, 2006 `jmp 2104`
  (`SCOPE`).
- `Setup.c_locals`: 253 to 280: the element's node address (local 0x48), the count (0x50) and
  the entry address (0x58). -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_get_generalized_index (ne_sub imul_eq imulRI_step)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- A word of a node record, at every label. -/
theorem node_word {u : Cpu} {st : DState} (c : CurAt e m a u st) {j : Nat} (hj : j < (D m a).nodesCount)
    (k : Nat) (hk : k + 8 ≤ 72) :
    u.mem.readSize .q (nv ((D m a).nodeAddr j + k)) = nv (u64At m ((D m a).nodeAddr j + k)) := by
  obtain ⟨h1, h2, h3⟩ : a.desc ≤ (D m a).nodeAddr j ∧ (D m a).nodeAddr j + 72 ≤ a.desc + (D m a).size ∧
      a.desc + (D m a).size ≤ 2 ^ 64 := node_fit (descValid_of_entry h.entry) j hj
  apply h.shared_word c _ (by omega)
  intro q hq
  left
  show a.desc ≤ q.toNat ∧ q.toNat < a.desc + (D m a).size
  unfold Within at hq; omega

/-- The node words read at a node address are readable. -/
theorem node_safe {j : Nat} (hj : j < (D m a).nodesCount) (k : Nat) (hk : k + 8 ≤ 72) (i : Nat) (hi : i < 8) :
    readable m a (nv ((D m a).nodeAddr j + k) + BitVec.ofNat 64 i) := by
  obtain ⟨h1, h2, h3⟩ : a.desc ≤ (D m a).nodeAddr j ∧ (D m a).nodeAddr j + 72 ≤ a.desc + (D m a).size ∧
      a.desc + (D m a).size ≤ 2 ^ 64 := node_fit (descValid_of_entry h.entry) j hj
  left; left
  show a.desc ≤ _ ∧ _ < a.desc + (D m a).size
  rw [← BitVec.ofNat_add, toNat_ofNat_lt (by omega)]; omega

/-- 2001: `SCOPE` to label 280, then the exit. -/
theorem c_refuse {SB : Bytes → Args → Nat} {u : Cpu} {n : Nat} (hr : Reach e m a u n) (hn : n + 14 ≤ SB m a)
    (hf : Fr e a u) (pc : u.rip = pcOf dv e.link 2028) (hk : KeepM e m a u.mem)
    (hwk : walk m a = .error Ssz.Status.SCOPE) : Fin SB e m a := by
  have ds := h.dsp
  have st1 := Ssz.X86_64.ssz_get_generalized_index.movImmD_step u hf.live .rax 0x2#64 5
  have p1 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member 2028 i2028 i2028_l u pc
    hf.live hf.text rfl rfl (by
      rw [show accessOf i2028 u = _ from accessOf_movImmD u 5 0x2#64]; exact safeAcc_nil _ _)
    (by rw [hf.rsp]; exact ds)
  generalize hs1 : X86.step i2028 u = s1 at p1 st1
  have l1 : s1.ms = none := by rw [st1]; exact hf.live
  have r1 : s1.rip = pcOf dv e.link 2033 := by rw [st1]; show u.rip + _ = _; rw [pc, pcOf_next]
  have sp1 : s1.regs.get .rsp = SP e := by rw [st1]; simp [Regs.get_set_ne, hf.rsp]
  have f1 : Fr e a s1 := ⟨l1, by rw [st1]; exact hf.text, by rw [st1]; exact hf.df, sp1,
    by rw [st1]; simp [Regs.get_set_ne, hf.r13], by rw [st1]; exact hf.saved, by rw [st1]; exact hf.pos0,
    by rw [st1]; exact hf.next0⟩
  have pj := jmp_piece (m := m) (a := a) 2033 0x60#64 2 i2033_l 2131 (by decide) (by rw [offset_eq]; rfl)
    s1 r1 l1 f1.text (by rw [sp1]; exact ds) h.adm.valid
  have R := (hr.append p1).append pj
  have hk1 : KeepM e m a s1.mem := by rw [st1]; exact hk
  have x1 : s1.regs.get .rax = nv Ssz.Status.SCOPE := by
    rw [st1]; simp only [Regs.get_set_same]; decide
  exact refuse_fin h R (by omega) ⟨f1.live, f1.text, f1.df, f1.rsp, f1.r13, f1.saved, f1.pos0, f1.next0⟩ rfl hk1
    (by decide) x1 hwk

end Setup

end Ssz.X86_64.ssz_decode_value
