import SszProofs.X86_64.ssz_decode_value.DecodePubBody

/-! A placed value dispatches on its public size and kind. The only data access in this
dispatch reads the node's fixed size. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.DeSer (piece_trace_eq)
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_get_generalized_index (testRR_step)

theorem compare_dispatch {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu} (C : Core e m a u)
    {j len : Nat} {i : Instr} (ok : listed dv j [i] = true) (pc : u.rip = pcOf dv e.link j)
    (nr : Crypto.X86_64.isReturn i = false) (nc : isCall i = false) (na : accessOf i u = [])
    {f : Flags} {o : Oracle} (step : X86.step i u = {u with rip := u.rip + BitVec.ofNat 64 len, flags := f, oracle := o})
    {cc : Cc} {d : Val} {jl T : Nat} (known : listed dv (j + len) [⟨.jcc cc d, jl⟩] = true)
    (fit : T < 2164)
    (target : BitVec.ofNat 64 (dv.offset + (j + len)) + BitVec.ofNat 64 jl + d = BitVec.ofNat 64 (dv.offset + T)) :
    ∃ t v, DPiece e m a u v t 2 ∧ Core e m a v ∧ v.mem = u.mem ∧ v.regs = u.regs ∧
      v.rip = pcOf dv e.link (if cc.eval f then T else j + len + jl) ∧
      t.map Prod.snd = [i, ⟨.jcc cc d, jl⟩] := by
  have pc' : (X86.step i u).rip = pcOf dv e.link (j + len) := by
    rw [step]
    show u.rip + BitVec.ofNat 64 len = _
    rw [pc, pcOf_next]
  have live' : (X86.step i u).ms = none := by rw [step]; exact C.fr.live
  have text' : TextLoaded e.link (X86.step i u).mem := by rw [step]; exact C.fr.text
  have ran := (one_run dv member e.link j i ok u pc C.fr.live C.fr.text).append
    (one_run dv member e.link (j + len) _ known (X86.step i u) pc' live' text')
  cases eq : cc.eval f
  · obtain ⟨t, v, p, cv, m', r', pcv⟩ := h.pa_cj_fall C ok pc nr nc na step known eq
    obtain rfl := piece_trace_eq p ran rfl
    exact ⟨_, _, p, cv, m', r', by simpa only [eq, Bool.false_eq_true, ite_false] using pcv, rfl⟩
  · obtain ⟨t, v, p, cv, m', r', pcv⟩ := h.pa_cj_taken C ok pc nr nc na step known T fit target eq
    obtain rfl := piece_trace_eq p ran rfl
    exact ⟨_, _, p, cv, m', r', by simpa only [eq, ite_true] using pcv, rfl⟩

def placedTarget (node : TypeNode) : Nat :=
  if node.sszSize = 0 then 387 else if node.kind = kindContainer then 842
  else if node.kind = kindVector then 250 else 143

private def placedCode (node : TypeNode) : List Instr :=
  [i113, i118, i121] ++ if node.sszSize = 0 then [] else
    [i127, i131] ++ if node.kind = kindContainer then [] else [i137, i141]

private theorem placed_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu}
    (B : BodyStart e m a u) (place : (slotRef m a).form = formPlace) :
    ∃ n t v, DPiece e m a u v t n ∧ Core e m a v ∧ v.mem = u.mem ∧
      v.regs = u.regs.set .rdx (nv (nd m a).sszSize) ∧
      v.rip = pcOf dv e.link (placedTarget (nd m a)) ∧ t.map Prod.snd = placedCode (nd m a) := by
  have pc : u.rip = pcOf dv e.link 113 := by
    have H := B.rip
    unfold bodyStart at H
    rwa [if_pos place] at H
  have sc64 : (nd m a).sszSize < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have k64 := kind_lt m a
  obtain ⟨t₁, s₁, p₁, c₁, m₁, pc₁, r₁⟩ := h.pa_load (X := (D m a).nodeAddr (nodeIndex m a)) (k := 24)
    (V := (nd m a).sszSize) B.core i113_l pc (by decide) (by rw [B.core.r12, node_self h.entry])
    (fun i hi => h.pa_node_allowed 24 (by omega) i hi) (h.pa_node_read B.core B.cursor 24 (by omega))
  have itr₁ : t₁.map Prod.snd = [i113] := by
    obtain rfl := piece_trace_eq p₁ (one_run dv member e.link 113 i113 i113_l u pc B.core.fr.live B.core.fr.text) rfl
    rfl
  have x₁ : s₁.regs.get .rdx = nv (nd m a).sszSize := by rw [r₁, Regs.get_set_same]
  have tr₁ := testRR_step s₁ c₁.fr.live .rdx 3
  obtain ⟨t₂, s₂, p₂, c₂, m₂, r₂, pc₂, itr₂⟩ := compare_dispatch h c₁ i118_l pc₁ rfl rfl
    (accessOf_binRegReg s₁ 3 .test .q .rdx .rdx) tr₁ i121_l (T := 387)
    (by decide) (by rw [offset_eq]; rfl)
  rw [x₁, pa_e_test sc64] at pc₂
  by_cases z : (nd m a).sszSize = 0
  · exact ⟨_, _, _, p₁.append p₂, c₂, m₂.trans m₁, r₂.trans r₁,
      by simpa [placedTarget, z] using pc₂, by simp [placedCode, z, itr₁, itr₂]⟩
  have pc₂' : s₂.rip = pcOf dv e.link 127 := by simpa [z] using pc₂
  have x₂ : s₂.regs.get .rcx = nv (nd m a).kind := by
    rw [r₂, r₁, Regs.get_set_ne _ _ _ _ (by decide)]
    exact B.kind
  obtain ⟨t₃, s₃, p₃, c₃, m₃, r₃, pc₃, itr₃⟩ := compare_dispatch h c₂ i127_l pc₂' rfl rfl
    (accessOf_binRegImm s₂ 4 .cmp .q .rcx 9) (cmpRegImm_step s₂ c₂.fr.live .rcx 9 4)
    i131_l (T := 842) (by decide) (by rw [offset_eq]; rfl)
  have flag₃ : Cc.e.eval (Flags.sub .q (nv (nd m a).kind) 9 s₂.flags) =
      decide ((nd m a).kind = kindContainer) := pa_e_cmp k64 (by decide : 9 < 2 ^ 64) _
  rw [x₂, flag₃] at pc₃
  by_cases k : (nd m a).kind = kindContainer
  · exact ⟨_, _, _, (p₁.append p₂).append p₃, c₃, m₃.trans (m₂.trans m₁), r₃.trans (r₂.trans r₁),
      by simpa [placedTarget, z, k] using pc₃, by simp [placedCode, z, k, itr₁, itr₂, itr₃]⟩
  have pc₃' : s₃.rip = pcOf dv e.link 137 := by simpa [k] using pc₃
  have x₃ : s₃.regs.get .rcx = nv (nd m a).kind := by rw [r₃, x₂]
  obtain ⟨t₄, s₄, p₄, c₄, m₄, r₄, pc₄, itr₄⟩ := compare_dispatch h c₃ i137_l pc₃' rfl rfl
    (accessOf_binRegImm s₃ 4 .cmp .q .rcx 7) (cmpRegImm_step s₃ c₃.fr.live .rcx 7 4)
    i141_l (T := 250) (by decide) (by rw [offset_eq]; rfl)
  have flag₄ : Cc.e.eval (Flags.sub .q (nv (nd m a).kind) 7 s₃.flags) =
      decide ((nd m a).kind = kindVector) := pa_e_cmp k64 (by decide : 7 < 2 ^ 64) _
  rw [x₃, flag₄] at pc₄
  refine ⟨_, _, _, ((p₁.append p₂).append p₃).append p₄, c₄, m₄.trans (m₃.trans (m₂.trans m₁)),
    r₄.trans (r₃.trans (r₂.trans r₁)), ?_, by simp [placedCode, z, k, itr₁, itr₂, itr₃, itr₄]⟩
  simpa [placedTarget, z, k] using pc₄

private theorem placed_access (s : Cpu) (node : TypeNode) :
    accessList (observe s (placedCode node)) = [⟨false, s.regs.get .r12 + 24, 8⟩] := by
  by_cases z : node.sszSize = 0 <;> by_cases k : node.kind = kindContainer <;>
    simp [placedCode, z, k, observe, accessList, accessOf_load, accessOf_binRegReg, accessOf_binRegImm, accessOf_jcc]

theorem placed_dispatch_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (B₁ : BodyStart e₁ m₁ a u₁) (B₂ : BodyStart e₂ m₂ a u₂)
    (place : (slotRef m₁ a).form = formPlace) :
    ∃ n t₁ v₁ t₂ v₂, DPiece e₁ m₁ a u₁ v₁ t₁ n ∧ DPiece e₂ m₂ a u₂ v₂ t₂ n ∧
      Core e₁ m₁ a v₁ ∧ Core e₂ m₂ a v₂ ∧ v₁.mem = u₁.mem ∧ v₂.mem = u₂.mem ∧
      v₁.regs = u₁.regs.set .rdx (nv (nd m₁ a).sszSize) ∧ v₂.regs = u₂.regs.set .rdx (nv (nd m₁ a).sszSize) ∧
      v₁.rip = pcOf dv e₁.link (placedTarget (nd m₁ a)) ∧ v₂.rip = pcOf dv e₂.link (placedTarget (nd m₁ a)) ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  obtain ⟨n₁, t₁, v₁, p₁, c₁, m₁', r₁, pc₁, i₁⟩ := placed_run h₁ B₁ place
  obtain ⟨n₂, t₂, v₂, p₂, c₂, m₂', r₂, pc₂, i₂⟩ := placed_run h₂ B₂ (by rw [A.slot]; exact place)
  have q : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  rw [q] at r₂ pc₂ i₂
  have n : n₁ = n₂ := by
    rw [← p₁.len, ← p₂.len, ← List.length_map (f := Prod.snd) (as := t₁),
      ← List.length_map (f := Prod.snd) (as := t₂), i₁, i₂]
  refine ⟨_, _, _, _, _, p₁, n.symm ▸ p₂, c₁, c₂, m₁', m₂', r₁, r₂, pc₁, pc₂,
    ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E i₁ i₂ ?_ ?_⟩
  · intro i hi
    unfold placedCode at hi
    by_cases z : (nd m₁ a).sszSize = 0
    · simp [z] at hi
      rcases hi with rfl | rfl | rfl <;> rfl
    · by_cases k : (nd m₁ a).kind = kindContainer
      · simp [z, k] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl <;> rfl
      · simp [z, k] at hi
        rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [placed_access, placed_access, B₁.core.r12, B₂.core.r12]

end Ssz.X86_64.ssz_decode_value.DecodePub
