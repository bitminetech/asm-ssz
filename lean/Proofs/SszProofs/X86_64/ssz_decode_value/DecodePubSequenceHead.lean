import SszProofs.X86_64.ssz_decode_value.DecodePubRemaining
import SszProofs.X86_64.ssz_decode_value.PathE4

/-! The sequence part selects its element's descriptor and dispatches by the element size. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_get_generalized_index (imulRI_step imul_eq testRR_step e_logic)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)
open Ssz.Proofs.Reference.Frame (descSame_of_agree nodeRec_same)

structure SequenceHead (e : Env) (m : Bytes) (a : Args) (u : Cpu) (r b : Nat) (s : DState) (j : Nat) : Prop where
  core : Core e m a u
  pc : u.rip = pcOf dv e.link j
  cursor : CurAt e m a u s
  kind : (nd m a).kind = kindVector ∨ (nd m a).kind = kindList
  element : (nd m a).element < (D m a).nodesCount
  dest : u.regs.get .r14 = nv r
  base : u.regs.get .r15 = nv b
  scope : u.regs.get .rbp = nv (scope m a)
  nodeAddr : u.regs.get .rax = nv ((D m a).nodeAddr (nd m a).element)
  elementSize : u.regs.get .rcx = nv (el m a).sszSize
  localElement : u.mem.readSize .q (nv (rE e - 168 + 0x48)) = nv ((D m a).nodeAddr (nd m a).element)

set_option maxHeartbeats 3000000 in
private theorem sequence_head_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {r b : Nat} {s : DState} (L : PartLabel e m a u r b s 1360)
    (kind : (nd m a).kind = kindVector ∨ (nd m a).kind = kindList) :
    ∃ t v, DPiece e m a u v t 7 ∧ SequenceHead e m a v r b s (if (el m a).sszSize = 0 then 1619 else 1390) ∧
      t.map Prod.snd = [i1360, i1365, i1369, i1372, i1377, i1381, i1384] ∧
      accessList (observe u (t.map Prod.snd)) =
        [⟨false, nv a.node + 0x10#64, 8⟩, ⟨false, nv a.ctx + 0#64, 8⟩, ⟨true, SP e + 0x48#64, 8⟩,
          ⟨false, nv ((D m a).nodeAddr (nd m a).element) + 0x18#64, 8⟩] := by
  have hi := pe_elem h.entry kind
  obtain ⟨t₁, v₁, P₁, C₁, M₁, pc₁, regs₁⟩ := h.pa_load (X := (D m a).nodeAddr (nodeIndex m a)) (k := 16)
    (V := (nd m a).element) L.core i1360_l L.pc (by decide) (by rw [L.core.r12, node_self h.entry])
    (fun i hk => h.pa_node_allowed 16 (by decide) i hk) (h.pa_node_read L.core L.cursor 16 (by decide))
  have I₁ := mapped_one P₁ L.core L.pc i1360_l
  have A₁ : accessList (observe u (t₁.map Prod.snd)) = [⟨false, nv a.node + 0x10#64, 8⟩] := by
    simp [I₁, observe, accessList, accessOf_load, L.core.r12]
  have x₁ : v₁.regs.get .rax = nv (nd m a).element := by rw [regs₁, Regs.get_set_same]
  have step₂ := imulRI_step v₁ C₁.fr.live .rax .rax 0x48#64 4
  have access₂ : accessOf i1365 v₁ = [] := Ssz.X86_64.Machine.accessOf_imulr v₁ 4 .rax .rax (some 0x48#64)
  obtain ⟨t₂, v₂, P₂, C₂, M₂, pc₂, regs₂, _⟩ := h.pa_regstep C₁ i1365_l pc₁ rfl rfl access₂
    (len := 4) (dst := .rax) (by decide) (v := nv ((nd m a).element * 72))
    (by
      rw [step₂]
      show v₁.regs.set .rax (Value.imulPair .q (v₁.regs.get .rax) 0x48#64).1 = _
      rw [imul_eq, x₁, ← BitVec.ofNat_mul])
    (by rw [step₂]; show v₁.rip + _ = _; rw [pc₁, pcOf_next])
    (by rw [step₂]) (by rw [step₂]; exact C₁.fr.live)
  have I₂ := mapped_one P₂ C₁ pc₁ i1365_l
  have A₂ : accessList (observe v₁ (t₂.map Prod.snd)) = [] := by simp [I₂, observe, accessList, access₂]
  have cu₂ := CurAt.same L.cursor (M₂.trans M₁)
  have nodeWord : v₂.mem.readSize .q (v₂.regs.get .rbx) = nv (ctxNodes m a.ctx) := by
    rw [C₂.rbx]
    simpa only [Nat.add_zero, ctxNodes] using h.pa_ctx_read cu₂ 0 (by decide)
  have addStep := Ssz.X86_64.addRM_step v₂ C₂.fr.live .rax .rbx 3
  have x₂ : v₂.regs.get .rax = nv ((nd m a).element * 72) := by rw [regs₂, Regs.get_set_same]
  let v₃ := X86.step i1369 v₂
  have regs₃ : v₃.regs = v₂.regs.set .rax (nv ((D m a).nodeAddr (nd m a).element)) := by
    rw [show v₃ = _ from addStep]
    show v₂.regs.set .rax (v₂.regs.get .rax + v₂.mem.readSize .q (v₂.regs.get .rbx)) = _
    rw [x₂, nodeWord, ← BitVec.ofNat_add]
    apply congrArg (v₂.regs.set .rax)
    apply congrArg nv
    show (nd m a).element * 72 + ctxNodes m a.ctx = (D m a).base + (D m a).nodesOffset + nodeStride * (nd m a).element
    rw [ctxNodes_of_entry h.entry, show (D m a).base = a.desc from rfl, show nodeStride = 72 from rfl]
    omega
  have M₃ : v₃.mem = v₂.mem := by rw [show v₃ = _ from addStep]
  have access₃ : accessOf i1369 v₂ = [⟨false, nv a.ctx + 0#64, 8⟩] := by
    rw [show accessOf i1369 v₂ = _ from Ssz.X86_64.Machine.accessOf_addRM v₂ 3 .rax .rbx, C₂.rbx] <;> rfl
  obtain ⟨t₃, P₃, C₃⟩ := h.pa_gstep C₂ i1369_l pc₂ rfl rfl (by
    rw [access₃]
    intro acc mem i hk
    simp only [List.mem_singleton] at mem
    subst acc
    right
    right
    simpa using h.pa_ctx_allowed 0 (by decide) i hk)
    M₃ (by change v₃.ms = none; rw [show v₃ = _ from addStep]; exact C₂.fr.live)
    (by intro g hg; change v₃.regs.get g = _; rw [regs₃]; exact pa_hg (dst := .rax) (by decide) g hg)
  have pc₃ : v₃.rip = pcOf dv e.link 1372 := by
    rw [show v₃ = _ from addStep]
    show v₂.rip + _ = _
    rw [pc₂, pcOf_next]
  have I₃ := mapped_one P₃ C₂ pc₂ i1369_l
  have A₃ : accessList (observe v₂ (t₃.map Prod.snd)) = [⟨false, nv a.ctx + 0#64, 8⟩] := by
    simp [I₃, observe, accessList, access₃]
  have x₃ : v₃.regs.get .rax = nv ((D m a).nodeAddr (nd m a).element) := by rw [regs₃, Regs.get_set_same]
  obtain ⟨t₄, v₄, P₄, C₄, U₄, pc₄, regs₄, _, localValue, _, I₄, A₄⟩ :=
    h.stLocal_piece C₃ (CurAt.same cu₂ M₃) (d := 0x48) (by decide) i1372_l pc₃
  have x₄ : v₄.regs.get .rax = nv ((D m a).nodeAddr (nd m a).element) := (regs₄ _).trans x₃
  obtain ⟨t₅, v₅, P₅, C₅, M₅, pc₅, regs₅⟩ := h.pa_load (X := (D m a).nodeAddr (nd m a).element) (k := 24)
    (V := (el m a).sszSize) C₄ i1377_l pc₄ (by decide) x₄
    (fun i hk => allowed_rd (Or.inl (h.node_safe hi 24 (by decide) i hk))) (h.node_word U₄ hi 24 (by decide))
  have I₅ := mapped_one P₅ C₄ pc₄ i1377_l
  have A₅ : accessList (observe v₄ (t₅.map Prod.snd)) = [⟨false, nv ((D m a).nodeAddr (nd m a).element) + 0x18#64, 8⟩] := by
    simp [I₅, observe, accessList, accessOf_load, x₄]
  have sz : v₅.regs.get .rcx = nv (el m a).sszSize := by rw [regs₅, Regs.get_set_same]
  obtain ⟨t₆, v₆, P₆, C₆, M₆, regs₆, pc₆, I₆⟩ := compare_dispatch h C₅ i1381_l pc₅ rfl rfl
    (accessOf_binRegReg v₅ 3 .test .q .rcx .rcx) (testRR_step v₅ C₅.fr.live .rcx 3)
    i1384_l (T := 1619) (by decide) (by rw [offset_eq]; rfl)
  have fit : (el m a).sszSize < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have flag : Cc.e.eval (Flags.logic .q (v₅.regs.get .rcx) (v₅.oracle.bits v₅.oracle.cursor) v₅.flags) =
      decide ((el m a).sszSize = 0) := by
    rw [e_logic, sz]
    exact decide_eq_decide.mpr (nv_eq_lit fit (by decide))
  rw [flag] at pc₆
  have ip : v₆.rip = pcOf dv e.link (if (el m a).sszSize = 0 then 1619 else 1390) := by simpa using pc₆
  have A₆ : accessList (observe v₅ (t₆.map Prod.snd)) = [] := by simp [I₆, observe, accessList, accessOf_binRegReg, accessOf_jcc]
  have keep : ∀ g, g ≠ .rax → g ≠ .rcx → v₆.regs.get g = u.regs.get g := by
    intro g ax cx
    rw [regs₆, regs₅, Regs.get_set_ne _ _ _ _ cx.symm, regs₄, regs₃, Regs.get_set_ne _ _ _ _ ax.symm,
      regs₂, Regs.get_set_ne _ _ _ _ ax.symm, regs₁, Regs.get_set_ne _ _ _ _ ax.symm]
  have mem := M₆.trans M₅
  have pp₂ := P₁.append P₂
  have pp₃ := pp₂.append P₃
  have pp₄ := pp₃.append P₄
  have pp₅ := pp₄.append P₅
  have aa₂ := piece_access_append P₁ P₂ A₁ A₂
  have aa₃ := piece_access_append pp₂ P₃ aa₂ A₃
  have aa₄ := piece_access_append pp₃ P₄ aa₃ A₄
  have aa₅ := piece_access_append pp₄ P₅ aa₄ A₅
  refine ⟨_, _, pp₅.append P₆, ⟨C₆, ip, CurAt.same U₄ mem, kind, hi,
    (keep _ (by decide) (by decide)).trans L.dest, (keep _ (by decide) (by decide)).trans L.base,
    (keep _ (by decide) (by decide)).trans L.scope, ?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [regs₆, regs₅, Regs.get_set_ne _ _ _ _ (by decide), x₄]
  · rw [regs₆, sz]
  · rw [mem, localValue, x₃]
  · change (((((t₁ ++ t₂) ++ t₃) ++ t₄) ++ t₅) ++ t₆).map Prod.snd = _
    simp only [List.map_append, I₁, I₂, I₃, I₄, I₅, I₆, List.cons_append, List.nil_append]
  · simpa only [List.append_nil, List.nil_append, List.cons_append] using piece_access_append pp₅ P₆ aa₅ A₆

theorem sequence_head_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (other : (nd m₁ a).kind ≠ kindContainer) (byte : (nd m₁ a).kind ≠ kindByteList) (bit : (nd m₁ a).kind ≠ kindBitList)
    (at₁ : PartAt (D m₁ a) (nodeIndex m₁ a) (slotRef m₁ a) (st0 m₁ a) r b s₁)
    (L₁ : PartLabel e₁ m₁ a u₁ r b s₁ 1360) (L₂ : PartLabel e₂ m₂ a u₂ r b s₂ 1360) :
    ∃ t₁ v₁ t₂ v₂, DPiece e₁ m₁ a u₁ v₁ t₁ 7 ∧ DPiece e₂ m₂ a u₂ v₂ t₂ 7 ∧
      SequenceHead e₁ m₁ a v₁ r b s₁ (if (el m₁ a).sszSize = 0 then 1619 else 1390) ∧
      SequenceHead e₂ m₂ a v₂ r b s₂ (if (el m₁ a).sszSize = 0 then 1619 else 1390) ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have kind₁ := pe_seq h₁.entry at₁ other byte bit
  have kind₂ : (nd m₂ a).kind = kindVector ∨ (nd m₂ a).kind = kindList := by rwa [node]
  have elem : el m₂ a = el m₁ a := by
    unfold el
    rw [node]
    exact nodeRec_same (descSame_of_agree h₁.entry.1.1 A.descriptor) (pe_elem h₁.entry kind₁)
  obtain ⟨t₁, v₁, P₁, C₁, I₁, O₁⟩ := sequence_head_run h₁ L₁ kind₁
  obtain ⟨t₂, v₂, P₂, C₂, I₂, O₂⟩ := sequence_head_run h₂ L₂ kind₂
  rw [elem] at C₂
  refine ⟨_, _, _, _, P₁, P₂, C₁, C₂, ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂ ?_ ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [I₁] at O₁
    rw [I₂] at O₂
    have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
    rw [O₁, O₂, sp, A.elementAddr h₁.entry]

end Ssz.X86_64.ssz_decode_value.DecodePub
