import SszProofs.X86_64.ssz_encode_value.PubVC

/-! Public trace of the variable size elements, two runs: the child slot and the call
arguments (offsets 878 to 910), and the status check after a call at site 913 (offsets 918 to
921). -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.X86_64.MerkleRec (SameObs SameEnv SameRun)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody nestBefore nestPre nestSlot nestStep InSpan)
open Crypto.ARM64.Imported (DataAccess)
set_option maxHeartbeats 4000000

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 8000000 in
/-- The path of `var_slot`. -/
theorem var_slot_ok {ee c A k : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A)
    (hs : (nodeRec (D m a) ee).sszSize = 0) {u : Cpu} (V : MidV e m a u 878 ee c A k) : PathOk e m a pV4 u := by
  have r := h.rR
  have hb := V.base
  have dsp := h.depth_sub 136 (by decide)
  obtain ⟨_, _, _, hfit⟩ := h.var_span hbd hs V.hk
  set X := walkFrom m k A with hX
  have hXf : X < 2 ^ 64 := by omega
  have P48 : u.mem.readSize .q (nv (R e - 136 + 48)) = nv X := by
    rw [h.local_read u.mem 48 (by decide), V.ptr, Nat.mod_eq_of_lt hXf]
  simp only [pV4]
  ev_path [hb.live, V.rip, hb.rsp, SP, dsp, P48, h.text_of hb.mem]
  have m1 := h.memOK_storeX hb.mem (R e - 136) (by omega) (by omega) (nv X)
  have m2 := h.memOK_storeX m1 (R e - 136 + 8) (by omega) (by omega) (nv X)
  have m3 := h.memOK_storeX m2 (R e - 136 + 16) (by omega) (by omega) 1#64
  refine ⟨h.safe_frameX false _ 8 (by omega) (by omega), h.safe_frameX true _ 8 (by omega) (by omega),
    h.text_of m1, h.safe_frameX true _ 8 (by omega) (by omega), h.text_of m2,
    h.safe_frameX true _ 8 (by omega) (by omega), ?_⟩
  repeat' apply And.intro
  all_goals exact h.text_of m3

/-- The test after a call at site 913: the state after `test`. -/
theorem check_facts {f : Cpu} (hb : Base e m a f) (pc : f.rip = pcAt e.link 918) :
    (X86.step i501 f).ms = none ∧ (X86.step i501 f).rip = pcAt e.link (918 + 3) ∧
      (X86.step i501 f).mem = f.mem := by
  have st := Ssz.X86_64.testRR_step f hb.live .rax 3
  refine ⟨by rw [st]; exact hb.live, ?_, by rw [st]⟩
  rw [st]; show f.rip + _ = _; rw [pc, pc_next]

end Setup

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- Offsets 878 to 910 in both runs: the child slot and the call arguments. -/
theorem two_var_slot (P : Pr e₁ e₂ m₁ m₂ a) {ee c A k : Nat}
    (hbd : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .elems ee c A)
    (hs : (nodeRec (D m₁ a) ee).sszSize = 0) {u₁ u₂ : Cpu}
    (V₁ : MidV e₁ m₁ a u₁ 878 ee c A k) (V₂ : MidV e₂ m₂ a u₂ 878 ee c A k) :
    ∃ t₁ t₂, Two e₁ e₂ u₁ t₁ u₂ t₂ ∧
      (AtCall e₁ m₁ a t₁ 913 ee (nestSlot m₁ A k) (nestPre m₁ (cw m₁ a) ee c A k .empty) (holesV (k + 1) c) ∧
        t₁.regs.get .rbp = u₁.regs.get .rbp ∧
        (∀ d, 24 ≤ d → d + 8 ≤ 144 → u64At t₁.mem.read (R e₁ - 136 + d) = u64At u₁.mem.read (R e₁ - 136 + d))) ∧
      (AtCall e₂ m₂ a t₂ 913 ee (nestSlot m₂ A k) (nestPre m₂ (cw m₂ a) ee c A k .empty) (holesV (k + 1) c) ∧
        t₂.regs.get .rbp = u₂.regs.get .rbp ∧
        (∀ d, 24 ≤ d → d + 8 ≤ 144 → u64At t₂.mem.read (R e₂ - 136 + d) = u64At u₂.mem.read (R e₂ - 136 + d))) := by
  have hR := P.hR
  obtain ⟨hbd₂, hs₂⟩ := P.body₂ hbd hs
  obtain ⟨tr₁, t₁, p₁, f₁⟩ := P.h₁.var_slot hbd hs V₁
  obtain ⟨tr₂, t₂, p₂, f₂⟩ := P.h₂.var_slot hbd₂ hs₂ V₂
  have pa : PathAcc pV4 u₁ u₂ := by
    simp only [pV4]
    ev_path [PathAcc, V₁.base.live, V₁.rip, V₁.base.rsp, V₂.base.live, V₂.rip, V₂.base.rsp, SP, hR]
  have T := pathN_two P.E pV4 u₁ u₂ l_pV4 (P.h₁.var_slot_ok hbd hs V₁) (P.h₂.var_slot_ok hbd₂ hs₂ V₂) pa
  exact ⟨t₁, t₂, (T.cast rfl).of_piece p₁ p₂, f₁, f₂⟩

/-- The status check after a call at site 913 (offsets 918 to 921) in both runs. -/
theorem two_call_check (P : Pr e₁ e₂ m₁ m₂ a) {f₁ f₂ : Cpu} (b₁ : Base e₁ m₁ a f₁) (b₂ : Base e₂ m₂ a f₂)
    (r₁ : f₁.rip = pcAt e₁.link 918) (r₂ : f₂.rip = pcAt e₂.link 918)
    (hr : f₂.regs.get .rax = f₁.regs.get .rax) :
    ∃ g₁ g₂, Two e₁ e₂ f₁ g₁ f₂ g₂ ∧
      (Base e₁ m₁ a g₁ ∧ g₁.mem = f₁.mem ∧ g₁.regs = f₁.regs ∧
        g₁.rip = pcAt e₁.link (if f₁.regs.get .rax = 0 then 913 + chk 913 else 952)) ∧
      (Base e₂ m₂ a g₂ ∧ g₂.mem = f₂.mem ∧ g₂.regs = f₂.regs ∧
        g₂.rip = pcAt e₂.link (if f₂.regs.get .rax = 0 then 913 + chk 913 else 952)) := by
  obtain ⟨tr₁, g₁, p₁, G₁⟩ := P.h₁.call_check (J := 913) (Or.inr (Or.inr (Or.inr rfl))) b₁ (by rw [r₁])
  obtain ⟨tr₂, g₂, p₂, G₂⟩ := P.h₂.call_check (J := 913) (Or.inr (Or.inr (Or.inr rfl))) b₂ (by rw [r₂])
  obtain ⟨l₁, q₁, m₁'⟩ := P.h₁.check_facts b₁ r₁
  obtain ⟨l₂, q₂, m₂'⟩ := P.h₂.check_facts b₂ r₂
  have X := twoN_one P.E 918 i501 (by decide +kernel) r₁ r₂ b₁.live b₂.live (P.h₁.text_of b₁.mem)
    (P.h₂.text_of b₂.mem) rfl rfl (by simp [accessOf_binRegReg])
  have J := twoN_jcc P.E (918 + 3) .ne 0x1d#64 2 (by decide +kernel) 952 (by decide) (by rw [ev_offset]; decide)
    q₁ q₂ l₁ l₂ (by rw [m₁']; exact P.h₁.text_of b₁.mem) (by rw [m₂']; exact P.h₂.text_of b₂.mem)
    P.h₁.adm.valid P.h₂.adm.valid
  exact ⟨g₁, g₂, ((X.append J).cast rfl).of_piece p₁ p₂, G₁, G₂⟩

end

end Ssz.X86_64.ssz_encode_value
