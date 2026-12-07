import SszProofs.X86_64.ssz_decode_value.DecodePubLeafCases

/-! The fixed-size bit-vector leaf dispatches on the public bit length. An aligned bit
length takes the acceptance branch without inspecting the payload. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Crypto.ARM64.Imported (DataAccess)
open Ssz.X86_64.ssz_level_root (nv)

private def maskCode : List Instr := [i172, i176, i180, i193, i197, i199, i204, i207]

private theorem mapped_one {e : Env} {m : Bytes} {a : Args} {u v : Cpu} {t : List (Val × Instr)}
    (P : DPiece e m a u v t 1) (C : Core e m a u) {j : Nat} {i : Instr}
    (pc : u.rip = pcOf dv e.link j) (code : listed dv j [i] = true) : t.map Prod.snd = [i] := by
  obtain rfl := DeSer.piece_trace_eq P (one_run dv member e.link j i code u pc C.fr.live C.fr.text) rfl
  rfl

set_option maxHeartbeats 2000000 in
private theorem bitvector_mask_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu}
    (L : LeafBoundsState e m a u) (enough : ¬endAddr m a - pos m a < (nd m a).sszSize)
    (bv : (nd m a).kind = kindBitVector) :
    ∃ t v, DPiece e m a u v t 8 ∧ Core e m a v ∧
      v.rip = pcOf dv e.link (if (nd m a).length % 8 = 0 then 223 else 209) ∧
      CurAt e m a v (st0 m a) ∧ LRegs m a v ∧
      v.regs.get .rcx = nv ((nd m a).length % 8) ∧ t.map Prod.snd = maskCode ∧
      accessList (observe u (t.map Prod.snd)) = [⟨false, nv a.node + 8, 8⟩] := by
  obtain ⟨t₁, s₁, p₁, c₁, m₁, pc₁, r₁, i₁⟩ := leaf_end_address h L enough
  have rcx₁ : s₁.regs.get .rcx = nv (nd m a).kind := by rw [r₁, Regs.get_set_ne _ _ _ _ (by decide), L.kind]
  obtain ⟨t₂, s₂, p₂, c₂, m₂, r₂, pc₂, i₂⟩ := compare_dispatch h c₁ i176_l pc₁ rfl rfl
    (accessOf_binRegImm s₁ 4 .cmp .q .rcx 2) (cmpRegImm_step s₁ c₁.fr.live .rcx 2 4)
    i180_l (T := 193) (by decide) (by rw [offset_eq]; rfl)
  have flag₂ : Cc.ne.eval (Flags.sub .q (nv (nd m a).kind) 2 s₁.flags) =
      !decide ((nd m a).kind = kindBoolean) := pa_ne_cmp (kind_lt m a) (by decide : 2 < 2 ^ 64) _
  rw [rcx₁, flag₂] at pc₂
  have nb : (nd m a).kind ≠ kindBoolean := by rw [bv]; decide
  have pc₂' : s₂.rip = pcOf dv e.link 193 := by simpa [nb] using pc₂
  have rcx₂ : s₂.regs.get .rcx = nv (nd m a).kind := by rw [r₂, rcx₁]
  obtain ⟨t₃, s₃, p₃, c₃, m₃, r₃, pc₃, i₃⟩ := compare_dispatch h c₂ i193_l pc₂' rfl rfl
    (accessOf_binRegImm s₂ 4 .cmp .q .rcx 5) (cmpRegImm_step s₂ c₂.fr.live .rcx 5 4)
    i197_l (T := 223) (by decide) (by rw [offset_eq]; rfl)
  have flag₃ : Cc.ne.eval (Flags.sub .q (nv (nd m a).kind) 5 s₂.flags) =
      !decide ((nd m a).kind = kindBitVector) := pa_ne_cmp (kind_lt m a) (by decide : 5 < 2 ^ 64) _
  rw [rcx₂, flag₃] at pc₃
  have pc₃' : s₃.rip = pcOf dv e.link 199 := by simpa [bv] using pc₃
  have m₃' : s₃.mem = u.mem := m₃.trans (m₂.trans m₁)
  obtain ⟨t₄, s₄, p₄, c₄, m₄, pc₄, r₄⟩ := h.pa_load (X := (D m a).nodeAddr (nodeIndex m a)) (k := 8)
    (V := (nd m a).length) c₃ i199_l pc₃' (by decide) (by rw [c₃.r12, node_self h.entry])
    (fun i hi => h.pa_node_allowed 8 (by omega) i hi) (by rw [m₃']; exact h.pa_node_read L.core L.cursor 8 (by omega))
  have i₄ := mapped_one p₄ c₃ pc₃' i199_l
  have rcx₄ : s₄.regs.get .rcx = nv (nd m a).length := by rw [r₄, Regs.get_set_same]
  have st₅ := Ssz.X86_64.MerkleSteps.andRId_step s₄ c₄.fr.live .rcx 0x7#64 3
  obtain ⟨t₅, s₅, p₅, c₅, m₅, pc₅, r₅, es₅⟩ := h.pa_regstep c₄ i204_l pc₄ rfl rfl
    (accessOf_binRegImm s₄ 3 .and .d .rcx 0x7#64) (len := 3) (dst := .rcx) (by decide)
    (v := nv ((nd m a).length % 8))
    (by
      rw [st₅]
      show s₄.regs.set .rcx (s₄.regs.get .rcx &&& Size.d.mask &&& (0x7#64 &&& Size.d.mask) &&&
        Size.d.mask &&& Size.d.mask) = _
      rw [rcx₄, pa_and7])
    (by rw [st₅]; show s₄.rip + _ = _; rw [pc₄, pcOf_next]) (by rw [st₅]) (by rw [st₅]; exact c₄.fr.live)
  have i₅ := mapped_one p₅ c₄ pc₄ i204_l
  have flag₅ : Cc.e.eval s₅.flags = decide ((nd m a).length % 8 = 0) := by
    rw [es₅, st₅]
    show Cc.e.eval (Flags.logic .d (s₄.regs.get .rcx &&& Size.d.mask &&& (0x7#64 &&& Size.d.mask) &&&
      Size.d.mask) _ s₄.flags) = _
    rw [pa_e_logic_d, rcx₄, pa_and7, pa_nv_zero (by omega)]
  have front := (((p₁.append p₂).append p₃).append p₄).append p₅
  have finish₅ : s₅.regs.get .rdi = nv (pos m a + (nd m a).sszSize) := by
    rw [r₅, Regs.get_set_ne _ _ _ _ (by decide), r₄, Regs.get_set_ne _ _ _ _ (by decide), r₃, r₂, r₁, Regs.get_set_same]
  have regs₅ : LRegs m a s₅ := by
    refine ⟨?_, ?_, finish₅, ?_⟩
    · rw [r₅, Regs.get_set_ne _ _ _ _ (by decide), r₄, Regs.get_set_ne _ _ _ _ (by decide), r₃, r₂, r₁,
        Regs.get_set_ne _ _ _ _ (by decide), L.dst]
    · rw [r₅, Regs.get_set_ne _ _ _ _ (by decide), r₄, Regs.get_set_ne _ _ _ _ (by decide), r₃, r₂, r₁,
        Regs.get_set_ne _ _ _ _ (by decide), L.pos]
    · rw [r₅, Regs.get_set_ne _ _ _ _ (by decide), r₄, Regs.get_set_ne _ _ _ _ (by decide), r₃, r₂, r₁,
        Regs.get_set_ne _ _ _ _ (by decide), L.size]
  have remain₅ : s₅.regs.get .rcx = nv ((nd m a).length % 8) := by rw [r₅, Regs.get_set_same]
  have obs₁ : accessList (observe u (t₁.map Prod.snd)) = [] := by rw [i₁]; simp [observe, accessList, accessOf_lea]
  have obs₂ : accessList (observe s₁ (t₂.map Prod.snd)) = [] := by
    rw [i₂]; simp [observe, accessList, accessOf_binRegImm, accessOf_jcc]
  have obs₃ : accessList (observe s₂ (t₃.map Prod.snd)) = [] := by
    rw [i₃]; simp [observe, accessList, accessOf_binRegImm, accessOf_jcc]
  have obs₄ : accessList (observe s₃ (t₄.map Prod.snd)) = [⟨false, nv a.node + 8, 8⟩] := by
    rw [i₄]; simp [observe, accessList, accessOf_load, c₃.r12]
  have obs₅ : accessList (observe s₄ (t₅.map Prod.snd)) = [] := by
    rw [i₅]; simp [observe, accessList, accessOf_binRegImm]
  have obsFront : accessList (observe u (((((t₁ ++ t₂) ++ t₃) ++ t₄) ++ t₅).map Prod.snd)) =
      [⟨false, nv a.node + 8, 8⟩] := by
    rw [List.map_append, observe_append, Run.final (((p₁.append p₂).append p₃).append p₄).run, accessList_append, obs₅,
      List.append_nil, List.map_append, observe_append, Run.final ((p₁.append p₂).append p₃).run, accessList_append, obs₄,
      List.map_append, observe_append, Run.final (p₁.append p₂).run, accessList_append, obs₃, List.append_nil,
      List.map_append, observe_append, Run.final p₁.run, accessList_append, obs₁, obs₂]
    rfl
  by_cases z : (nd m a).length % 8 = 0
  · obtain ⟨t₆, s₆, p₆, c₆, m₆, r₆, pc₆⟩ := h.pa_jcc_taken c₅ i207_l pc₅ 223 (by decide)
      (by rw [offset_eq]; rfl) (by rw [flag₅]; exact decide_eq_true z)
    have i₆ := mapped_one p₆ c₅ pc₅ i207_l
    refine ⟨_, s₆, front.append p₆, c₆, ?_, CurAt.same L.cursor (m₆.trans (m₅.trans (m₄.trans m₃'))),
      ?_, ?_, ?_, ?_⟩
    · simpa [z] using pc₆
    · exact regs₅.eq r₆
    · rw [r₆, remain₅]
    · simp [maskCode, i₁, i₂, i₃, i₄, i₅, i₆]
    · rw [List.map_append, observe_append, Run.final front.run, accessList_append, obsFront, i₆]
      simp [observe, accessList, accessOf_jcc]
  · obtain ⟨t₆, s₆, p₆, c₆, m₆, r₆, pc₆⟩ := h.pa_jcc_fall c₅ i207_l pc₅ (by rw [flag₅]; exact decide_eq_false z)
    have i₆ := mapped_one p₆ c₅ pc₅ i207_l
    refine ⟨_, s₆, front.append p₆, c₆, ?_, CurAt.same L.cursor (m₆.trans (m₅.trans (m₄.trans m₃'))),
      ?_, ?_, ?_, ?_⟩
    · simpa [z] using pc₆
    · exact regs₅.eq r₆
    · rw [r₆, remain₅]
    · simp [maskCode, i₁, i₂, i₃, i₄, i₅, i₆]
    · rw [List.map_append, observe_append, Run.final front.run, accessList_append, obsFront, i₆]
      simp [observe, accessList, accessOf_jcc]

private def lastByteAddr (m : Bytes) (a : Args) : Nat := pos m a + (nd m a).sszSize - 1

private abbrev badPadding (m : Bytes) (a : Args) : Prop :=
  (byteAt m (lastByteAddr m a)).toNat >>> ((nd m a).length % 8) ≠ 0

private def paddingCode : List Instr := [i209, i213, i215, i217]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem padding_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu}
    (C : Core e m a u) (pc : u.rip = pcOf dv e.link 209) (cur : CurAt e m a u (st0 m a))
    (LR : LRegs m a u) (mask : u.regs.get .rcx = nv ((nd m a).length % 8))
    (long : (nd m a).length % 8 ≠ 0) (fixed : (nd m a).sszSize ≠ 0)
    (bound : pos m a + (nd m a).sszSize ≤ endAddr m a) :
    ∃ t v, DPiece e m a u v t 4 ∧ Core e m a v ∧ v.rip = pcOf dv e.link (if badPadding m a then 2049 else 223) ∧
      CurAt e m a v (st0 m a) ∧ LRegs m a v ∧
      t.map Prod.snd = paddingCode ∧
      accessList (observe u (t.map Prod.snd)) = [⟨false, nv (lastByteAddr m a), 1⟩] := by
  have last : lastByteAddr m a < endAddr m a := by unfold lastByteAddr; omega
  have left : pos m a ≤ lastByteAddr m a := by unfold lastByteAddr; omega
  have endFit : endAddr m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have address : u.regs.get .rdi + 0xffffffffffffffff#64 = nv (lastByteAddr m a) := by
    unfold lastByteAddr
    rw [LR.rdi]
    bv_omega
  have load : u.mem.readSize .b (nv (lastByteAddr m a)) = nv (byteAt m (lastByteAddr m a)).toNat :=
    h.pa_enc_read cur rfl left last endFit
  let s₁ := X86.step i209 u
  have st₁ : s₁ = _ := pa_movzxb_step u C.fr.live .rdi 0xffffffffffffffff#64 4
  obtain ⟨t₁, p₁, c₁⟩ := h.pa_gstep C i209_l pc rfl rfl (by
      rw [show accessOf i209 u = _ from Machine.accessOf_movzxb u 4 .rdi 0xffffffffffffffff#64]
      intro acc hacc j hj
      simp only [List.mem_singleton] at hacc
      subst acc
      right; right
      simp only at hj ⊢
      have zero : j = 0 := by omega
      subst j
      rw [address, show nv (lastByteAddr m a) + BitVec.ofNat 64 0 = nv (lastByteAddr m a) by bv_omega]
      exact h.pa_enc_allowed left last endFit)
    (by change s₁.mem = u.mem; rw [st₁])
    (by change s₁.ms = none; rw [st₁]; exact C.fr.live)
    (by
      intro g hg
      change s₁.regs.get g = u.regs.get g
      rw [st₁]
      exact pa_hg (dst := .rax) (by decide) g hg)
  have i₁ := mapped_one p₁ C pc i209_l
  have pc₁ : s₁.rip = pcOf dv e.link 213 := by
    rw [st₁]
    show u.rip + BitVec.ofNat 64 4 = _
    rw [pc, pcOf_next]
  have mem₁ : s₁.mem = u.mem := by rw [st₁]
  have byte := pa_byte_lt m (lastByteAddr m a)
  have r₁ : s₁.regs = u.regs.set .rax (nv (byteAt m (lastByteAddr m a)).toNat) := by
    rw [st₁]
    show u.regs.set .rax (u.mem.readSize .b (u.regs.get .rdi + 0xffffffffffffffff#64) &&& Size.b.mask &&&
      Size.d.mask) = _
    rw [address, load, pa_nvb byte]
  have rax₁ : s₁.regs.get .rax = nv (byteAt m (lastByteAddr m a)).toNat := by rw [r₁, Regs.get_set_same]
  have rcx₁ : s₁.regs.get .rcx = nv ((nd m a).length % 8) := by rw [r₁, Regs.get_set_ne _ _ _ _ (by decide), mask]
  have hi : (nd m a).length % 8 < 8 := Nat.mod_lt _ (by decide)
  obtain ⟨r₂, rip₂, mem₂, live₂⟩ := pa_shrClD_step s₁ c₁.fr.live 2 ((nd m a).length % 8)
    (Nat.pos_of_ne_zero long) hi rcx₁
  obtain ⟨t₂, p₂, c₂⟩ := h.pa_gstep c₁ i213_l pc₁ rfl rfl
    (by rw [show accessOf i213 s₁ = [] from Machine.accessOf_shrCl s₁ 2]; exact safeAcc_nil _ _)
    mem₂ live₂ (by intro g hg; rw [r₂]; exact pa_hg (dst := .rax) (by decide) g hg)
  let s₂ := X86.step i213 s₁
  have i₂ := mapped_one p₂ c₁ pc₁ i213_l
  have pc₂ : s₂.rip = pcOf dv e.link 215 := by
    change (X86.step i213 s₁).rip = _
    rw [rip₂, pc₁, pcOf_next]
  have rax₂ : s₂.regs.get .rax = nv ((byteAt m (lastByteAddr m a)).toNat >>> ((nd m a).length % 8)) := by
    change (X86.step i213 s₁).regs.get .rax = _
    rw [r₂, Regs.get_set_same, rax₁, pa_shr_val byte]
  have small : (byteAt m (lastByteAddr m a)).toNat >>> ((nd m a).length % 8) < 2 ^ 32 := by
    rw [Nat.shiftRight_eq_div_pow]
    have le := Nat.div_le_self (byteAt m (lastByteAddr m a)).toNat (2 ^ ((nd m a).length % 8))
    omega
  obtain ⟨t₃, s₃, p₃, c₃, mem₃, r₃, pc₃, i₃⟩ := compare_dispatch h c₂ i215_l pc₂ rfl rfl
    (accessOf_binRegReg s₂ 2 .test .d .rax .rax) (pa_testD_step s₂ live₂ 2)
    i217_l (T := 2049) (by decide) (by rw [offset_eq]; rfl)
  have flag : Cc.ne.eval (Flags.logic .d (s₂.regs.get .rax &&& Size.d.mask &&& Size.d.mask)
      (s₂.oracle.bits s₂.oracle.cursor) s₂.flags) =
      !decide ((byteAt m (lastByteAddr m a)).toNat >>> ((nd m a).length % 8) = 0) := by
    rw [pa_ne_logic_d, rax₂, pa_mask_nv small, pa_mask_nv small, pa_mask_nv small, pa_nv_zero (by omega)]
  rw [flag] at pc₃
  refine ⟨_, s₃, (p₁.append p₂).append p₃, c₃, ?_, CurAt.same cur (mem₃.trans (mem₂.trans mem₁)), ?_, ?_, ?_⟩
  · by_cases z : (byteAt m (lastByteAddr m a)).toNat >>> ((nd m a).length % 8) = 0 <;>
      simpa [badPadding, z] using pc₃
  · have keep (g : GPR) (ne : g ≠ .rax) : s₃.regs.get g = u.regs.get g := by
      rw [r₃]
      change (X86.step i213 s₁).regs.get g = _
      rw [r₂, Regs.get_set_ne _ _ _ _ (Ne.symm ne), r₁, Regs.get_set_ne _ _ _ _ (Ne.symm ne)]
    exact ⟨by rw [keep _ (by decide)]; exact LR.r14,
      by rw [keep _ (by decide)]; exact LR.rsi,
      by rw [keep _ (by decide)]; exact LR.rdi,
      by rw [keep _ (by decide)]; exact LR.rdx⟩
  · simp [paddingCode, i₁, i₂, i₃]
  · have acc₁ : accessList (observe u (t₁.map Prod.snd)) = [⟨false, nv (lastByteAddr m a), 1⟩] := by
      rw [i₁]
      simp [observe, accessList, Machine.accessOf_movzxb, address]
    have acc₂ : accessList (observe s₁ (t₂.map Prod.snd)) = [] := by
      rw [i₂]
      simp [observe, accessList, Machine.accessOf_shrCl]
    have acc₃ : accessList (observe s₂ (t₃.map Prod.snd)) = [] := by
      rw [i₃]
      simp [observe, accessList, accessOf_binRegReg, accessOf_jcc]
    rw [List.map_append, observe_append, Run.final (p₁.append p₂).run, accessList_append, acc₃, List.append_nil,
      List.map_append, observe_append, Run.final p₁.run, accessList_append, acc₁, acc₂]
    rfl

set_option maxHeartbeats 2000000 in
private theorem padding_of_finish {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (C₁ : Core e₁ m₁ a u₁) (C₂ : Core e₂ m₂ a u₂) (pc₁ : u₁.rip = pcOf dv e₁.link 209)
    (pc₂ : u₂.rip = pcOf dv e₂.link 209) (cu₁ : CurAt e₁ m₁ a u₁ (st0 m₁ a)) (cu₂ : CurAt e₂ m₂ a u₂ (st0 m₂ a))
    (d₁ : LRegs m₁ a u₁) (d₂ : LRegs m₂ a u₂)
    (mask₁ : u₁.regs.get .rcx = nv ((nd m₁ a).length % 8)) (mask₂ : u₂.regs.get .rcx = nv ((nd m₂ a).length % 8))
    (long : (nd m₁ a).length % 8 ≠ 0) (place : (slotRef m₁ a).form = formPlace)
    (fixed : (nd m₁ a).sszSize ≠ 0) (kind : (nd m₁ a).kind = kindBitVector)
    (sc : scope m₁ a = (nd m₁ a).sszSize) (bound : pos m₁ a + (nd m₁ a).sszSize ≤ endAddr m₁ a)
    (close : LeafFinishPair e₁ e₂ m₁ m₂ a) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have long₂ : (nd m₂ a).length % 8 ≠ 0 := by rwa [node]
  have fixed₂ : (nd m₂ a).sszSize ≠ 0 := by rwa [node]
  have bound₂ : pos m₂ a + (nd m₂ a).sszSize ≤ endAddr m₂ a := by rwa [A.cursorPos, A.endAddr, node]
  have addr : lastByteAddr m₂ a = lastByteAddr m₁ a := by unfold lastByteAddr; rw [node, A.cursorPos]
  have byte : byteAt m₂ (lastByteAddr m₂ a) = byteAt m₁ (lastByteAddr m₁ a) := by
    rw [addr]
    have idx : (nd m₁ a).sszSize - 1 < endAddr m₁ a - pos m₁ a := by omega
    have bytes := Ssz.Proofs.Reference.Frame.byteAt_same A.payload _ idx
    rw [show pos m₁ a + ((nd m₁ a).sszSize - 1) = lastByteAddr m₁ a by unfold lastByteAddr; omega] at bytes
    exact bytes
  obtain ⟨t₁, v₁, p₁, A₁, r₁, cur₁, end₁, i₁, a₁⟩ := padding_run h₁ C₁ pc₁ cu₁ d₁ mask₁ long fixed bound
  obtain ⟨t₂, v₂, p₂, A₂, r₂, cur₂, end₂, i₂, a₂⟩ := padding_run h₂ C₂ pc₂ cu₂ d₂ mask₂ long₂ fixed₂ bound₂
  have pad : badPadding m₂ a ↔ badPadding m₁ a := by unfold badPadding; rw [byte, node]
  have S : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E i₁ i₂ ?_ ?_
    · intro i hi
      simp only [paddingCode, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> rfl
    · rw [i₁] at a₁
      rw [i₂] at a₂
      rw [a₁, a₂, addr]
  by_cases bad : badPadding m₁ a
  · rw [if_pos bad] at r₁
    rw [if_pos (pad.mpr bad)] at r₂
    have bad₁ : walk m₁ a = .error Ssz.Status.PADDING_BITS := by
      have cont : (nd m₁ a).kind ≠ kindContainer := by rw [kind]; decide
      have vec : (nd m₁ a).kind ≠ kindVector := by rw [kind]; decide
      have nb : (nd m₁ a).kind ≠ kindBoolean := by rw [kind]; decide
      have bytesOk : ¬endAddr m₁ a < (st0 m₁ a).pos + (nd m₁ a).sszSize := Nat.not_lt.mpr bound
      rw [walk_step, pa_step_leaf place fixed cont vec]
      unfold decLeaf
      rw [if_neg (fun hb => hb sc), if_neg bytesOk, if_neg (fun hb => nb hb.1),
        if_pos (show (nd m₁ a).kind = kindBitVector ∧ (nd m₁ a).length % 8 ≠ 0 ∧
          (byteAt m₁ ((st0 m₁ a).pos + (nd m₁ a).sszSize - 1)).toNat >>> ((nd m₁ a).length % 8) ≠ 0 from
          ⟨kind, long, bad⟩)]
      rfl
    have bad₂ : walk m₂ a = .error Ssz.Status.PADDING_BITS := by
      rw [walk_eq] at bad₁ ⊢
      exact ((walk_same A h₁.entry).1 _).mpr bad₁
    obtain ⟨x₁, z₁, x₂, z₂, q₁, q₂, F₁, F₂, r₁', r₂', mem₁, mem₂, ax₁, ax₂, T⟩ :=
      refusal_code_same h₁ h₂ E A₁.fr A₂.fr (c := Ssz.Status.PADDING_BITS) i2049_l i2054_l (by decide)
        (by rw [offset_eq]; rfl) r₁ r₂
    have k₁ : KeepM e₁ m₁ a z₁.mem := by rw [mem₁]; exact cur₁.keepM (pa_meas_of_err h₁.entry bad₁)
    have k₂ : KeepM e₂ m₂ a z₂.mem := by rw [mem₂]; exact cur₂.keepM (pa_meas_of_err h₂.entry bad₂)
    exact ⟨_, _, _, _, _, p₁.append q₁, p₂.append q₂, BodyEnd.refusal F₁ F₂ r₁' r₂' k₁ k₂ (by decide) ax₁ ax₂ bad₁ bad₂,
      SameObs.run_app p₁.run p₂.run S T⟩
  · rw [if_neg bad] at r₁
    rw [if_neg (fun h => bad (pad.mp h))] at r₂
    obtain ⟨k, x₁, z₁, x₂, z₂, q₁, q₂, last, T⟩ := close A₁ A₂ r₁ r₂ cur₁ cur₂ end₁ end₂
    exact ⟨_, _, _, _, _, p₁.append q₁, p₂.append q₂, last, SameObs.run_app p₁.run p₂.run S T⟩

set_option maxHeartbeats 2000000 in
theorem bitvector_of_finish {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (L₁ : LeafBoundsState e₁ m₁ a u₁) (L₂ : LeafBoundsState e₂ m₂ a u₂)
    (place : (slotRef m₁ a).form = formPlace) (fixed : (nd m₁ a).sszSize ≠ 0) (kind : (nd m₁ a).kind = kindBitVector)
    (sc : scope m₁ a = (nd m₁ a).sszSize) (enough : ¬endAddr m₁ a - pos m₁ a < (nd m₁ a).sszSize)
    (close : LeafFinishPair e₁ e₂ m₁ m₂ a) : PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have enough₂ : ¬endAddr m₂ a - pos m₂ a < (nd m₂ a).sszSize := by rwa [node, A.endAddr, A.cursorPos]
  have kind₂ : (nd m₂ a).kind = kindBitVector := by rwa [node]
  obtain ⟨t₁, v₁, p₁, c₁, pc₁, cu₁, d₁, x₁, i₁, a₁⟩ := bitvector_mask_run h₁ L₁ enough kind
  obtain ⟨t₂, v₂, p₂, c₂, pc₂, cu₂, d₂, x₂, i₂, a₂⟩ := bitvector_mask_run h₂ L₂ enough₂ kind₂
  have S : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E i₁ i₂ ?_ ?_
    · intro i hi
      simp only [maskCode, List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [i₁] at a₁
      rw [i₂] at a₂
      rw [a₁, a₂]
  have p : pos m₁ a ≤ endAddr m₁ a := h₁.entry.2.2.2.2.2.2.1
  have bound : pos m₁ a + (nd m₁ a).sszSize ≤ endAddr m₁ a := by omega
  rw [node] at pc₂
  have rest : PairedRest e₁ e₂ m₁ m₂ a v₁ v₂ := by
    by_cases z : (nd m₁ a).length % 8 = 0
    · rw [if_pos z] at pc₁ pc₂
      exact close c₁ c₂ pc₁ pc₂ cu₁ cu₂ d₁ d₂
    · rw [if_neg z] at pc₁ pc₂
      exact padding_of_finish h₁ h₂ E A c₁ c₂ pc₁ pc₂ cu₁ cu₂ d₁ d₂ x₁ x₂ z place fixed kind sc bound close
  obtain ⟨k, x₁, z₁, x₂, z₂, q₁, q₂, last, T⟩ := rest
  exact ⟨_, _, _, _, _, p₁.append q₁, p₂.append q₂, last, SameObs.run_app p₁.run p₂.run S T⟩

theorem bitvector_case : BitVectorCase := by
  intro e₁ e₂ m₁ m₂ a u₁ u₂ h₁ h₂ E A L₁ L₂ place fixed kind sc enough w₁ w₂
  have p : pos m₁ a ≤ endAddr m₁ a := h₁.entry.2.2.2.2.2.2.1
  have endFit : endAddr m₁ a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have fit : pos m₁ a + (nd m₁ a).sszSize < 2 ^ 64 := by omega
  exact bitvector_of_finish h₁ h₂ E A L₁ L₂ place fixed kind sc enough
    (fun c₁ c₂ pc₁ pc₂ cu₁ cu₂ r₁ r₂ => leaf_finish_same h₁ h₂ E A c₁ c₂ pc₁ pc₂ cu₁ cu₂ fit r₁.rdi r₂.rdi w₁ w₂)

end Ssz.X86_64.ssz_decode_value.DecodePub
