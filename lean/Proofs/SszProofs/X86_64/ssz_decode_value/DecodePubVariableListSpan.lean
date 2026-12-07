import SszProofs.X86_64.ssz_decode_value.DecodePubVariableTable

/-! A nonempty variable list first bounds the four-byte offset read. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_get_generalized_index (a_sub)

structure VariableListSpan (e : Env) (m : Bytes) (a : Args) (u : Cpu) (r b : Nat) (s : DState) (j : Nat) : Prop where
  state : VariableSeqState e m a u r b s j
  tableReg : u.regs.get .rsi = nv s.pos

set_option maxHeartbeats 2500000 in
theorem variable_list_span_run {e : Env} {m : Bytes} {a : Args} {u : Cpu} {r b : Nat} {s : DState}
    (h : Setup e m a) (L : VariableSeqState e m a u r b s 1708) (valid : s.pos ≤ endAddr m a) :
    ∃ t v, DPiece e m a u v t 4 ∧ VariableListSpan e m a v r b s (if endAddr m a < s.pos + 4 then 2035 else 1726) ∧
      t.map Prod.snd = [i1708, i1712, i1716, i1720] ∧ accessList (observe u (t.map Prod.snd)) =
        [⟨false, nv a.cursor + 0#64, 8⟩, ⟨false, nv a.ctx + 0x18#64, 8⟩] := by
  have encEnd := (enc_fit h.entry).2
  have cursor : u.mem.readSize .q (nv (a.cursor + 0)) = nv s.pos := by
    rw [Nat.add_zero, u64_read u.mem.read u.mem (fun _ => rfl), L.cursor.pos]
  have readable : ∀ i < 8, Allowed m a false (nv (a.cursor + 0) + BitVec.ofNat 64 i) :=
    fun i hi => allowed_rd (Or.inl (h.cursor_readable _ (by
      simpa only [Nat.add_zero, BitVec.add_zero] using h.cursor_byte 0 i (Or.inl rfl) hi)))
  obtain ⟨t₁, w₁, P₁, F₁, M₁, ip₁, R₁⟩ := h.pa_load (X := a.cursor) (k := 0) (V := s.pos)
    L.core i1708_l L.pc (by decide) L.core.fr.r13 readable cursor
  have G : TracePoint e m a w₁ 1712 s := ⟨F₁, CurAt.same L.cursor M₁, ip₁⟩
  have lea : accessOf i1712 w₁ = [] := accessOf_lea w₁ 4 .rdx _
  obtain ⟨w₂, P₂, F₂, R₂, M₂, _⟩ := h.piece_adv G i1712_l rfl rfl
    (by rw [lea]; exact safeAcc_nil _ _)
    (lea_step w₁ F₁.fr.live .rdx .rsi 0x4#64 4) (keepR .rdx (by decide) _ _) rfl
  have y₁ : w₁.regs.get .rsi = nv s.pos := by rw [R₁, Regs.get_set_same]
  have x₂ : w₂.regs.get .rdx = nv (s.pos + 4) := by rw [R₂, Regs.get_set_same, y₁, ← BitVec.ofNat_add]
  have rd : w₂.mem.readSize .q (nv (a.ctx + 0x18)) = nv (endAddr m a) := h.pa_ctx_read F₂.cur 0x18 (by decide)
  have addr : w₂.regs.get .rbx + 0x18#64 = nv (a.ctx + 0x18) := by rw [F₂.core.rbx, ← BitVec.ofNat_add]
  have safe : SafeAcc e (Allowed m a) (accessOf i1716 w₂) := by
    rw [Acc2.cmpRM w₂ 4 .rdx .rbx 0x18#64, addr]
    exact h.sf1 (fun i hi => Or.inr (Or.inr (h.pa_ctx_allowed 0x18 (by decide) i hi)))
  obtain ⟨w₃, P₃, F₃, R₃, M₃, fl₃⟩ := h.piece_adv F₂ i1716_l rfl rfl safe
    (cmpRMq_step w₂ F₂.core.fr.live .rdx .rbx 0x18#64 4) (keepR0 _) (df_sub _ _ _ _)
  have flag : Cc.a.eval w₃.flags = decide (endAddr m a < s.pos + 4) := by
    rw [fl₃, a_sub, x₂, addr, rd, toNat_ofNat_lt (show endAddr m a < 2 ^ 64 by omega),
      toNat_ofNat_lt (show s.pos + 4 < 2 ^ 64 by omega)]
  let j := if endAddr m a < s.pos + 4 then 2035 else 1726
  have join : ∃ t v, DPiece e m a w₃ v t 1 ∧ TracePoint e m a v j s ∧
      v.regs = w₃.regs ∧ v.mem = w₃.mem ∧ t.map Prod.snd = [i1720] := by
    by_cases short : endAddr m a < s.pos + 4
    · obtain ⟨P, C⟩ := h.piece_jt F₃ i1720_l 2035 (by decide) (by rw [offset_eq]; rfl) (by rw [flag]; simp [short])
      exact ⟨_, _, P, by simpa only [j, if_pos short] using C, rfl, rfl, rfl⟩
    · obtain ⟨P, C⟩ := h.piece_jf F₃ i1720_l (by rw [flag]; simp [short])
      exact ⟨_, _, P, by simpa only [j, if_neg short] using C, rfl, rfl, rfl⟩
  obtain ⟨t₄, v, P₄, F₄, R₄, M₄, I₄⟩ := join
  have reg (g : GPR) (h₁ : g ≠ .rsi) (h₂ : g ≠ .rdx) : v.regs.get g = u.regs.get g := by
    rw [R₄, R₃, R₂, Regs.get_set_ne _ _ _ _ h₂.symm, R₁, Regs.get_set_ne _ _ _ _ h₁.symm]
  have mem := M₄.trans (M₃.trans (M₂.trans M₁))
  have I₁ := mapped_one P₁ L.core L.pc i1708_l
  have A₁ : accessList (observe u (t₁.map Prod.snd)) = [⟨false, nv a.cursor + 0#64, 8⟩] := by
    simp [I₁, observe, accessList, accessOf_load, L.core.fr.r13]
  have A₂ : accessList (observe w₁ [i1712]) = [] := by simp [observe, accessList, lea]
  have A₃ : accessList (observe w₂ [i1716]) = [⟨false, nv a.ctx + 0x18#64, 8⟩] := by
    simp [observe, accessList, Acc2.cmpRM, F₂.core.rbx]
  have A₄ : accessList (observe w₃ (t₄.map Prod.snd)) = [] := by simp [I₄, observe, accessList, accessOf_jcc]
  have Q := P₁.append P₂
  have Q' := Q.append P₃
  refine ⟨_, _, Q'.append P₄, ⟨⟨F₄.core, F₄.rip, F₄.cur, (reg _ (by decide) (by decide)).trans L.dest,
    (reg _ (by decide) (by decide)).trans L.base, (reg _ (by decide) (by decide)).trans L.scope,
    by rw [mem, L.localElement]⟩, by rw [R₄, R₃, R₂, Regs.get_set_ne _ _ _ _ (by decide), y₁]⟩, ?_, ?_⟩
  · simp only [List.map_append, I₁, I₄, List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  · simpa only [List.append_nil, List.nil_append, List.cons_append] using
      piece_access_append Q' P₄ (piece_access_append Q P₃ (piece_access_append P₁ P₂ A₁ A₂) A₃) A₄

end Ssz.X86_64.ssz_decode_value.DecodePub
