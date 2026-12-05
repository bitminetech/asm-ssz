import SszProofs.X86_64.ssz_decode_value.DecodePubBitListZero
import SszProofs.X86_64.ssz_decode_value.DecodePubListLimit
import SszProofs.X86_64.ssz_decode_value.PathB11

/-! A nonzero delimiter selects its bit index and checks the resulting bit length. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)

def bitLength (m : Bytes) (a : Args) (s : DState) : Nat :=
  Nat.log2 (lastB m a s) + 8 * (scope m a - 1)

structure BitSizeState (e : Env) (m : Bytes) (a : Args) (v : Cpu) (s : DState) (j : Nat) : Prop where
  core : Core e m a v
  pc : v.rip = pcOf dv e.link j
  cursor : CurAt e m a v s
  stop : v.regs.get .rdi = nv (s.pos + scope m a)
  total : v.regs.get .rax = nv (bitLength m a s)
  delimiter : v.mem.readSize .q (nv (rE e - 168 + 0x60)) = nv (Nat.log2 (lastB m a s))

set_option maxHeartbeats 2500000 in
theorem bit_size_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {r b : Nat} {s : DState} (L : BitListLabel e m a u r b s 677)
    (rax : u.regs.get .rax = nv (lastB m a s)) (nz : lastB m a s ≠ 0)
    (scopeNz : scope m a ≠ 0) (span : ¬endAddr m a < s.pos + scope m a) :
    ∃ t v, DPiece e m a u v t 6 ∧ BitSizeState e m a v s (if (nd m a).length < bitLength m a s then 2056 else 704) ∧
      (∀ g, g ≠ .rax → g ≠ .rcx → v.regs.get g = u.regs.get g) ∧
      t.map Prod.snd = [i677, i680, i685, i689, i693, i698] ∧
      accessList (observe u (t.map Prod.snd)) = [⟨true, SP e + 0x60#64, 8⟩, ⟨false, nv a.node + 8#64, 8⟩] := by
  have byteFit : lastB m a s < 256 := (byteAt m (s.pos + scope m a - 1)).toBitVec.isLt
  obtain ⟨value, nonzero⟩ := bsrD_val nz byteFit
  obtain ⟨reg₁, ip₁, mem₁, live₁⟩ := bsrD_facts u L.label.core.fr.live .rcx .rax 3 (by rw [rax]; exact nonzero)
  rw [rax, value] at reg₁
  have access₁ : accessOf i677 u = [] := by
    simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses]
  obtain ⟨t₁, v₁, P₁, C₁, M₁, pc₁, regs₁, _⟩ := h.pa_regstep L.label.core i677_l L.label.pc rfl rfl
    access₁ (dst := .rcx) (len := 3) (by decide) reg₁
    (by rw [ip₁, L.label.pc, pcOf_next]) mem₁ live₁
  have I₁ := mapped_one P₁ L.label.core L.label.pc i677_l
  have Z₁ : accessList (observe u (t₁.map Prod.snd)) = [] := by simp [I₁, observe, accessList, access₁]
  have rcx : v₁.regs.get .rcx = nv (Nat.log2 (lastB m a s)) := by rw [regs₁, Regs.get_set_same]
  obtain ⟨t₂, v₂, P₂, C₂, U₂, pc₂, regs₂, _, local60, _, I₂, Z₂⟩ :=
    h.stLocal_piece C₁ (CurAt.same L.label.cursor M₁) (d := 0x60) (by decide) i680_l pc₁
  have rbp : v₂.regs.get .rbp = nv (scope m a) := by
    rw [regs₂, regs₁, Regs.get_set_ne _ _ _ _ (by decide), L.label.scope]
  have scopeFit : scope m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have st₃ := lea_step v₂ C₂.fr.live .rax .rbp 0xffffffffffffffff#64 4
  obtain ⟨t₃, v₃, P₃, C₃, M₃, pc₃, regs₃, _⟩ := h.pa_regstep C₂ i685_l pc₂ rfl rfl
    (accessOf_lea v₂ 4 .rax _) (dst := .rax) (len := 4) (by decide) (v := nv (scope m a - 1))
    (by rw [st₃]; show v₂.regs.set .rax (v₂.regs.get .rbp + 0xffffffffffffffff#64) = _;
        rw [rbp, nv_pred (by omega) scopeFit])
    (by rw [st₃]; show v₂.rip + _ = _; rw [pc₂, pcOf_next]) (by rw [st₃]) (by rw [st₃]; exact C₂.fr.live)
  have I₃ := mapped_one P₃ C₂ pc₂ i685_l
  have Z₃ : accessList (observe v₂ (t₃.map Prod.snd)) = [] := by simp [I₃, observe, accessList, accessOf_lea]
  obtain ⟨reg₄, ip₄, mem₄, live₄⟩ := lea8_facts v₃ C₃.fr.live .rax .rcx .rax 4
  have x₃ : v₃.regs.get .rax = nv (scope m a - 1) := by rw [regs₃, Regs.get_set_same]
  have cx₃ : v₃.regs.get .rcx = nv (Nat.log2 (lastB m a s)) := by
    rw [regs₃, Regs.get_set_ne _ _ _ _ (by decide), regs₂, rcx]
  have B₄ : v₃.regs.get .rcx + v₃.regs.get .rax * 8#64 = nv (bitLength m a s) := by
    rw [cx₃, x₃]
    unfold bitLength
    bv_omega
  rw [B₄] at reg₄
  obtain ⟨t₄, v₄, P₄, C₄, M₄, pc₄, regs₄, _⟩ := h.pa_regstep C₃ i689_l pc₃ rfl rfl
    (accessOf_lea v₃ 4 .rax _) (dst := .rax) (len := 4) (by decide) reg₄
      (by rw [ip₄, pc₃, pcOf_next]) mem₄ live₄
  have I₄ := mapped_one P₄ C₃ pc₃ i689_l
  have Z₄ : accessList (observe v₃ (t₄.map Prod.snd)) = [] := by simp [I₄, observe, accessList, accessOf_lea]
  have ax₄ : v₄.regs.get .rax = nv (bitLength m a s) := by rw [regs₄, Regs.get_set_same]
  have endBound := e56_of_entry h.entry
  have logBound : Nat.log2 (lastB m a s) < 8 := (Nat.log2_lt nz).mpr (by omega)
  have nfit : bitLength m a s < 2 ^ 64 := by unfold bitLength; omega
  obtain ⟨t₅, v₅, P₅, C₅, pc₅, M₅, regs₅, I₅, Z₅⟩ :=
    list_limit_run h C₄ (CurAt.same U₂ (M₄.trans M₃)) ax₄ nfit i693_l i698_l (by rw [offset_eq]; rfl) pc₄
  have cu := CurAt.same U₂ (M₅.trans (M₄.trans M₃))
  have stop : v₅.regs.get .rdi = nv (s.pos + scope m a) := by
    rw [regs₅, regs₄, Regs.get_set_ne _ _ _ _ (by decide), regs₃, Regs.get_set_ne _ _ _ _ (by decide),
      regs₂, regs₁, Regs.get_set_ne _ _ _ _ (by decide), L.stop]
  have tot : v₅.regs.get .rax = nv (bitLength m a s) := by rw [regs₅, ax₄]
  have delim : v₅.mem.readSize .q (nv (rE e - 168 + 0x60)) = nv (Nat.log2 (lastB m a s)) := by
    rw [M₅, M₄, M₃, local60, rcx]
  have P₁₂ := P₁.append P₂
  have Z₁₂ := piece_access_append P₁ P₂ Z₁ Z₂
  have P₁₂₃ := P₁₂.append P₃
  have Z₁₂₃ := piece_access_append P₁₂ P₃ Z₁₂ Z₃
  have P₁₂₃₄ := P₁₂₃.append P₄
  have Z₁₂₃₄ := piece_access_append P₁₂₃ P₄ Z₁₂₃ Z₄
  refine ⟨_, _, P₁₂₃₄.append P₅, ⟨C₅, pc₅, cu, stop, tot, delim⟩, ?_, ?_, ?_⟩
  · intro g ha hc
    rw [regs₅, regs₄, Regs.get_set_ne _ _ _ _ ha.symm, regs₃, Regs.get_set_ne _ _ _ _ ha.symm,
      regs₂, regs₁, Regs.get_set_ne _ _ _ _ hc.symm]
  · change ((((t₁ ++ t₂) ++ t₃) ++ t₄) ++ t₅).map Prod.snd = _
    rw [List.map_append, List.map_append, List.map_append, List.map_append, I₁, I₂, I₃, I₄, I₅] <;> rfl
  · simpa only [List.append_nil, List.nil_append, List.cons_append] using piece_access_append P₁₂₃₄ P₅ Z₁₂₃₄ Z₅

def BitListStoreAt (m₁ : Bytes) (a : Args) : Prop :=
  ∀ {e₁ e₂ : Env} {m₂ : Bytes} {u₁ u₂ : Cpu} {s₁ s₂ : DState},
    Setup e₁ m₁ a → Setup e₂ m₂ a → SameEnv e₁ e₂ →
    ctxWrite m₁ a.ctx = 0 → ctxWrite m₂ a.ctx = 0 → lastB m₂ a s₂ = lastB m₁ a s₁ →
    BitSizeState e₁ m₁ a u₁ s₁ 704 → BitSizeState e₂ m₂ a u₂ s₂ 704 →
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂

set_option maxHeartbeats 2000000 in
theorem bit_list_nonzero_of_store {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (mode₁ : ctxWrite m₁ a.ctx = 0) (mode₂ : ctxWrite m₂ a.ctx = 0)
    (kind : (nd m₁ a).kind = kindBitList) (span : ¬endAddr m₁ a < s₁.pos + scope m₁ a)
    (nz : scope m₁ a ≠ 0) (last : lastB m₁ a s₁ ≠ 0)
    (at₁ : PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁)
    (at₂ : PartAt (D m₂ a) (nodeIndex m₂ a) (slotRef m₂ a) (st0 m₂ a) r b s₂)
    (L₁ : BitListLabel e₁ m₁ a u₁ r b s₁ 677) (L₂ : BitListLabel e₂ m₂ a u₂ r b s₂ 677)
    (rax₁ : u₁.regs.get .rax = nv (lastB m₁ a s₁)) (rax₂ : u₂.regs.get .rax = nv (lastB m₁ a s₁))
    (store : BitListStoreAt m₁ a) : PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have pos₁ := (partAt_facts h₁.entry at₁).2.1
  have pos₂ := (partAt_facts h₂.entry at₂).2.1
  have posEq : s₂.pos = s₁.pos := pos₂.trans (A.cursorPos.trans pos₁.symm)
  have span₂ : ¬endAddr m₂ a < s₂.pos + scope m₂ a := by rwa [A.endAddr, posEq, A.scope]
  have nz₂ : scope m₂ a ≠ 0 := by rwa [A.scope]
  have lookup := last_byte_same A pos₁ pos₂ span nz
  have last₂ : lastB m₂ a s₂ ≠ 0 := by rwa [lookup]
  have ax₂ : u₂.regs.get .rax = nv (lastB m₂ a s₂) := by rwa [lookup]
  obtain ⟨t₁, v₁, P₁, C₁, _, I₁, O₁⟩ := bit_size_run h₁ L₁ rax₁ last nz span
  obtain ⟨t₂, v₂, P₂, C₂, _, I₂, O₂⟩ := bit_size_run h₂ L₂ ax₂ last₂ nz₂ span₂
  have S : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [I₁] at O₁
      rw [I₂] at O₂
      have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
      rw [O₁, O₂, sp]
  apply paired_prefix P₁ P₂ S
  have sizeEq : bitLength m₂ a s₂ = bitLength m₁ a s₁ := by unfold bitLength; rw [lookup, A.scope]
  rw [node, sizeEq] at C₂
  by_cases limit : (nd m₁ a).length < bitLength m₁ a s₁
  · exact paired_refusal_stub h₁ h₂ E A C₁.core C₂.core C₁.cursor C₂.cursor mode₁ mode₂
      (by simpa [limit] using C₁.pc) (by simpa [limit] using C₂.pc) (step_bits_limit at₁ kind span nz last limit)
      (by decide) i2056_l i2061_l (by decide) (by rw [offset_eq]; rfl)
  · exact store h₁ h₂ E mode₁ mode₂ lookup (by simpa [limit] using C₁) (by simpa [limit] using C₂)

end Ssz.X86_64.ssz_decode_value.DecodePub
