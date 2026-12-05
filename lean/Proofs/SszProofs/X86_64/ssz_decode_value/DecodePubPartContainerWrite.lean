import SszProofs.X86_64.ssz_decode_value.DecodePubPartContainer
import SszProofs.X86_64.ssz_decode_value.DecodePubCallPair

/-! The in-place container uses a nested write call, then stores the enclosing PartRef. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)

private theorem finish_container_write {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {call f v : Cpu} {r : DState}
    (ac : AfterCall e m a call f 442 (nodeIndex m a) (tC m a) (scope m a) (st0 m a))
    (c : Core e m a v) (mem : v.mem = f.mem) (pc : v.rip = pcOf dv e.link 456)
    (l48 : call.mem.readSize .q (nv (rE e - 168 + 0x48)) = nv (next m a))
    (cur : CurAt e m a f r) (write : writes m a = true)
    (dest : v.regs.get .r14 = nv (slotRef m a).p) (base : v.regs.get .r15 = nv (slotRef m a).b)
    (place : (slotRef m a).form = formPlace) (fixed : (nd m a).sszSize = 0)
    (walked : walk m a = .ok (r.store (wC m a))) :
    ∃ tr z, DPiece e m a v z tr 9 ∧ Core e m a z ∧ z.rip = pcOf dv e.link 1994 ∧
      CurAt e m a z (r.store (wC m a)) ∧ tr.map Prod.snd = [i456, i461, i467, i472, i474, i477, i480, i483, i487] ∧
      accessList (observe v (tr.map Prod.snd)) =
        [⟨false, SP e + 0x48#64, 8⟩, ⟨false, nv a.ctx + 0x10#64, 8⟩,
          ⟨true, nv (slotRef m a).p, 8⟩, ⟨true, nv (slotRef m a).p + 8#64, 8⟩] := by
  obtain ⟨_, _, _, _⟩ := h.rE_facts
  have local48 : v.mem.readSize .q (nv (rE e - 168 + 0x48)) = nv (next m a) := by
    rw [mem, ← l48]
    apply load_congr
    intro j hj
    rw [← BitVec.ofNat_add]
    apply ac.frame
    · exact h.stack_nat _ (by omega) (by omega)
    · rw [h.sp_toNat, toNat_ofNat_lt (by omega)]
      omega
  obtain ⟨_, w, P, live, ip, memory, regs, x8, x9, flag, code, access⟩ :=
    h.d_pre_observed c (CurAt.same cur mem) pc local48
  have core := Core.same c memory live (by rw [P.run.df]; exact c.fr.df)
    (regs _ (by decide) (by decide)) (regs _ (by decide) (by decide))
    (regs _ (by decide) (by decide)) (regs _ (by decide) (by decide))
  have hold : Cc.e.eval w.flags = false := by rw [flag, (writes_iff m a).mp write]; rfl
  have J := jcc_fall_piece (m := m) (a := a) 472 .e 0xd#64 2 i472_l w ip live core.fr.text hold
    (by rw [core.fr.rsp]; exact h.dsp)
  have branchCore : Core e m a {w with rip := pcOf dv e.link (472 + 2)} :=
    Core.same core rfl live core.fr.df rfl rfl rfl rfl
  obtain ⟨_, z, Q, CZ, RZ, KZ, codeQ, accessQ⟩ := h.d_write_observed branchCore
    (CurAt.same (CurAt.same cur mem) memory) rfl live
    (by show w.regs.get .r14 = _; rw [regs .r14 (by decide) (by decide)]; exact dest)
    (by show w.regs.get .r15 = _; rw [regs .r15 (by decide) (by decide)]; exact base)
    x8 x9 write place fixed walked
  have noAccess : accessList (observe w [i472]) = [] := by simp [observe, accessList, accessOf_jcc]
  have prefixAccess := piece_access_append P J access noAccess
  have fullAccess := piece_access_append (P.append J) Q prefixAccess accessQ
  exact ⟨_, z, (P.append J).append Q, CZ, RZ, KZ,
    by rw [List.map_append, List.map_append, code, codeQ]; rfl,
    by simpa only [List.append_nil, List.cons_append, List.nil_append] using fullAccess⟩

set_option maxHeartbeats 5500000 in
theorem part_container_write_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (functional : specW.Equal .x86_64 stepBound machineW) (pair : SelfCallPairAt m₁ a)
    (write₁ : writes m₁ a = true) (write₂ : writes m₂ a = true)
    (L₁ : PartHead e₁ m₁ a u₁ r b s₁) (L₂ : PartHead e₂ m₂ a u₂ r b s₂)
    (kind₁ : (nd m₁ a).kind = kindContainer) :
    PairedRest e₁ e₂ m₁ m₂ a u₁ u₂ := by
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have kind₂ : (nd m₂ a).kind = kindContainer := by rwa [node]
  have ⟨place₁, fixed₁, dest₁, base₁, Z₁⟩ :
      (slotRef m₁ a).form = formPlace ∧ (nd m₁ a).sszSize = 0 ∧ r = (slotRef m₁ a).p ∧
        b = (slotRef m₁ a).b ∧ s₁ = st0 m₁ a := by
    rcases L₁.atPart with ⟨_, diff, _, _, _⟩ | ⟨p, f, dest, base, eq⟩
    · exact (diff kind₁).elim
    · exact ⟨p, f, dest, base, eq⟩
  have ⟨place₂, fixed₂, dest₂, base₂, Z₂⟩ :
      (slotRef m₂ a).form = formPlace ∧ (nd m₂ a).sszSize = 0 ∧ r = (slotRef m₂ a).p ∧
        b = (slotRef m₂ a).b ∧ s₂ = st0 m₂ a := by
    rcases L₂.atPart with ⟨_, diff, _, _, _⟩ | ⟨p, f, dest, base, eq⟩
    · exact (diff kind₂).elim
    · exact ⟨p, f, dest, base, eq⟩
  subst s₁ s₂
  have top₁ := top_cont place₁ fixed₁ kind₁
  have top₂ := top_cont place₂ fixed₂ kind₂
  have pc₁ : u₁.rip = pcOf dv e₁.link 398 := by simpa [partTarget, kind₁] using L₁.pc
  have pc₂ : u₂.rip = pcOf dv e₂.link 398 := by simpa [partTarget, kind₂] using L₂.pc
  obtain ⟨t₁, v₁, P₁, C₁, l₁, v14₁, v15₁, i₁, a₁⟩ := h₁.d_setup_observed h₁.regionOffStack L₁.core pc₁ L₁.cursor L₁.scope top₁
  obtain ⟨t₂, v₂, P₂, C₂, l₂, v14₂, v15₂, i₂, a₂⟩ := h₂.d_setup_observed h₂.regionOffStack L₂.core pc₂ L₂.cursor L₂.scope top₂
  have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
  have start : SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E i₁ i₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [i₁] at a₁
      rw [i₂] at a₂
      rw [a₁, a₂, sp]
  have ih (m : Bytes) : IH stepBound m a :=
    fun mc ca _ ent e adm => functional e mc ca ent adm
  obtain ⟨tr₁, f₁, n₁, Q₁, _, AC₁, O₁⟩ := h₁.self_call_observed h₁.regionOffStack (ih m₁)
    (K := 2 ^ (72 * rank m₁ a)) (fun _ _ less => stepBound_child less) (J := 442) (Or.inr (Or.inl rfl))
    C₁ (childIn_cont place₁ fixed₁ kind₁)
  obtain ⟨tr₂, f₂, n₂, Q₂, _, AC₂, O₂⟩ := h₂.self_call_observed h₂.regionOffStack (ih m₂)
    (K := 2 ^ (72 * rank m₂ a)) (fun _ _ less => stepBound_child less) (J := 442) (Or.inr (Or.inl rfl))
    C₂ (childIn_cont place₂ fixed₂ kind₂)
  have jEq : nodeIndex m₂ a = nodeIndex m₁ a := A.nodeIndex h₁.entry
  have tEq : tC m₂ a = tC m₁ a := by
    change (⟨next m₂ a, next m₂ a, formNested⟩ : SlotRef) = ⟨next m₁ a, next m₁ a, formNested⟩
    rw [A.cursorNext place₁]
  have C₂' : CallAt e₂ m₂ a v₂ 442 (nodeIndex m₂ a) (tC m₂ a) (scope m₂ a) (st0 m₂ a) := C₂
  rw [jEq, tEq, A.scope] at C₂'
  rw [jEq] at O₂
  have nextEq : (tC m₁ a).form = formPlace → (st0 m₂ a).next % 2 ^ 64 = (st0 m₁ a).next % 2 ^ 64 := by
    intro _
    change next m₂ a % 2 ^ 64 = next m₁ a % 2 ^ 64
    rw [A.cursorNext place₁]
  obtain ⟨call, length, _, _⟩ := pair h₁ h₂ E A (J := 442) (Or.inr (Or.inl rfl))
    C₁ C₂' A.cursorPos nextEq O₁ O₂
  have nEq : n₁ = n₂ := by rwa [Q₁.len, Q₂.len] at length
  have left := P₁.append Q₁
  have right := P₂.append (nEq.symm ▸ Q₂)
  have H := SameObs.run_app P₁.run P₂.run start call
  obtain ⟨post₁, x₁, R₁, c₁, m₁', g₁, r₁, i₁'⟩ := container_return h₁ AC₁.core AC₁.rip
  obtain ⟨post₂, x₂, R₂, c₂, m₂', g₂, r₂, i₂'⟩ := container_return h₂ AC₂.core AC₂.rip
  have ret : SameObs e₁ e₂ (observe f₁ (post₁.map Prod.snd)) (observe f₂ (post₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := f₁) (s₂ := f₂) E i₁' i₂' ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl <;> rfl
    · simp [observe, accessList, accessOf_binRegReg, accessOf_jcc]
  have before₁ := left.append R₁
  have before₂ := right.append R₂
  have O := SameObs.run_app left.run right.run H ret
  obtain ⟨value₁, K₁⟩ := kid_ok_of_write h₁.entry write₁ top₁
  obtain ⟨value₂, K₂⟩ := kid_ok_of_write h₂.entry write₂ top₂
  have res₁ := AC₁.res
  have res₂ := AC₂.res
  rw [K₁] at res₁
  rw [K₂] at res₂
  rw [if_pos res₁.1] at r₁
  rw [if_pos res₂.1] at r₂
  have f14₁ : f₁.regs.get .r14 = nv (slotRef m₁ a).p := by
    rw [AC₁.regs .r14 (by simp [calleeSaved]), v14₁, L₁.dest, dest₁]
  have f14₂ : f₂.regs.get .r14 = nv (slotRef m₂ a).p := by
    rw [AC₂.regs .r14 (by simp [calleeSaved]), v14₂, L₂.dest, dest₂]
  have f15₁ : f₁.regs.get .r15 = nv (slotRef m₁ a).b := by
    rw [AC₁.regs .r15 (by simp [calleeSaved]), v15₁, L₁.base, base₁]
  have f15₂ : f₂.regs.get .r15 = nv (slotRef m₂ a).b := by
    rw [AC₂.regs .r15 (by simp [calleeSaved]), v15₂, L₂.base, base₂]
  obtain ⟨y₁, z₁, S₁, core₁, pc₁', cur₁, code₁, access₁⟩ := finish_container_write h₁ AC₁ c₁ m₁' r₁ l₁ res₁.2
    write₁ (by rw [g₁]; exact f14₁) (by rw [g₁]; exact f15₁) place₁ fixed₁ (walk_cont_ok place₁ fixed₁ kind₁ K₁)
  obtain ⟨y₂, z₂, S₂, core₂, pc₂', cur₂, code₂, access₂⟩ := finish_container_write h₂ AC₂ c₂ m₂' r₂ l₂ res₂.2
    write₂ (by rw [g₂]; exact f14₂) (by rw [g₂]; exact f15₂) place₂ fixed₂ (walk_cont_ok place₂ fixed₂ kind₂ K₂)
  have T : SameObs e₁ e₂ (observe x₁ (y₁.map Prod.snd)) (observe x₂ (y₂.map Prod.snd)) := by
    refine ssz_subtree_root.sameObs_block (s₁ := x₁) (s₂ := x₂) E code₁ code₂ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
    · rw [code₁] at access₁
      rw [code₂] at access₂
      rw [access₁, access₂, sp, A.slot]
  exact ⟨_, _, _, _, _, before₁.append S₁, before₂.append S₂,
    BodyEnd.success core₁ core₂ pc₁' pc₂' cur₁ cur₂, SameObs.run_app before₁.run before₂.run O T⟩

end Ssz.X86_64.ssz_decode_value.DecodePub
