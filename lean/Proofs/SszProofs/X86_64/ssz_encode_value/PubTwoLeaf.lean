import SszProofs.X86_64.ssz_encode_value.PubTwoCopy

/-! `TwoLeaf`. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.X86_64.MerkleRec (SameObs SameEnv SameRun)
set_option maxHeartbeats 4000000

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The `mov %r14, %rsi` of the leaf copy. -/
theorem leaf_step {u : Cpu} {p n : Nat} (at_ : AtLeaf e m a u p n) :
    Base e m a (X86.step i101 u) ∧ (X86.step i101 u).rip = pcAt e.link 104 ∧
      (X86.step i101 u).regs.get .rsi = nv p ∧ (X86.step i101 u).regs.get .rdx = nv n ∧
      Out m a (X86.step i101 u).mem ByteArray.empty := by
  have hb := at_.base
  have st := movReg_step u hb.live .rsi .r14 3
  have e1 : X86.step i101 u = {u with regs := u.regs.set .rsi (u.regs.get .r14), rip := u.rip + BitVec.ofNat 64 3} := st
  rw [e1]
  refine ⟨⟨hb.live, hb.df, by simp [hb.rsp], by simp [hb.rbx], by simp [hb.r12], by simp [hb.r13], hb.mem, hb.kind,
    hb.saved⟩, ?_, by simp [at_.r14], by simp [at_.rdx], at_.out0⟩
  show u.rip + _ = _; rw [at_.rip, pc_next]

end Setup

theorem two_leaf : TwoLeaf := by
  intro e₁ e₂ m₁ m₂ a P hf hs hk hv u₁ u₂ A₁ A₂
  obtain ⟨b₁, p₁, r₁, d₁, o₁⟩ := P.h₁.leaf_step A₁
  obtain ⟨b₂, p₂, r₂, d₂, o₂⟩ := P.h₂.leaf_step A₂
  have hw : ∀ {e : Env} {m : Bytes}, Setup e m a → (sl m a).form = 0 → (nd m a).sszSize ≠ 0 →
      (nd m a).kind ≠ kindContainer → (nd m a).kind ≠ kindVector →
      W0 m a = ByteArray.empty ++ bytesAt m (sl m a).p (nd m a).sszSize := by
    intro e m h hf hs hk hv
    exact Ssz.Proofs.Reference.EncodeWalk.step_place_bytes _ m _ _ _ _ hf hs hk hv
  have hw₁ := hw P.h₁ hf hs hk hv
  have mem := leaf_mem _ P.h₁.allValid _ _ P.h₁.node_some hs hk hv
  obtain ⟨fit, sp⟩ := P.h₁.place_span hf hs
  rw [mem] at fit sp
  have hroom : (ByteArray.empty : ByteArray).size + (nd m₁ a).sszSize ≤ encodedLength m₁ a := by
    rw [P.h₁.len_eq, hw₁]; simp [Ssz.Layout.bytesAt_size]
  have X1 := two_one P.E 101 i101 Setup.l_leaf.1 A₁.rip A₂.rip A₁.base.live A₂.base.live (P.h₁.text_of A₁.base.mem)
    (P.h₂.text_of A₂.base.mem) rfl rfl (by simp [accessOf_movReg])
  obtain ⟨t₁, t₂, C, bb₁, bb₂, pc₁, pc₂, out₁, out₂, -, -, -, -⟩ := two_copy e₁ e₂ m₁ m₂ a P 104 (Or.inl rfl)
    (X86.step i101 u₁) (X86.step i101 u₂) b₁ b₂ p₁ p₂ (sl m₁ a).p (nd m₁ a).sszSize ByteArray.empty r₁ r₂ d₁ d₂ o₁ o₂ hroom
    (P.h₁.span_src _ _ (by omega) sp) sp (by omega)
  have J := two_jmp P.E 128 0x32a 5 Setup.l_leaf.2 943 (by decide) (by rw [ev_offset]; decide) pc₁ pc₂ bb₁.live bb₂.live
    (P.h₁.text_of bb₁.mem) (P.h₂.text_of bb₂.mem) P.h₁.adm.valid P.h₂.adm.valid
  refine ⟨_, _, (X1.append C).append J, ⟨bb₁.rip _, rfl, ?_⟩, ⟨bb₂.rip _, rfl, ?_⟩⟩
  · rw [hw₁]; exact out₁
  · rw [hw P.h₂ (by rw [P.slEq]; exact hf) (by rw [P.ndEq]; exact hs) (by rw [P.ndEq]; exact hk)
      (by rw [P.ndEq]; exact hv)]
    rw [P.slEq, P.ndEq]; exact out₂

end Ssz.X86_64.ssz_encode_value
