import SszProofs.X86_64.ssz_decode_value.DecodePubBitListNonzero
import SszProofs.X86_64.ssz_decode_value.DecodePubByteListStore

/-! The bit-list stores its public size locally, advances the input cursor, and skips output writes. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_get_generalized_index (shrI_step)

theorem stack_load {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu}
    (C : Core e m a u) {j len d : Nat} {dst : GPR} (fit : d + 8 ≤ 168)
    (hd : dst ≠ .rsp ∧ dst ≠ .r12 ∧ dst ≠ .r13 ∧ dst ≠ .rbx)
    (code : listed dv j [⟨.mov .q (.reg dst) (.mem {base := some .rsp, disp := nv d}), len⟩] = true)
    (pc : u.rip = pcOf dv e.link j) :
    ∃ t v, DPiece e m a u v t 1 ∧ Core e m a v ∧ v.rip = pcOf dv e.link (j + len) ∧ v.mem = u.mem ∧
      t.map Prod.snd = [⟨.mov .q (.reg dst) (.mem {base := some .rsp, disp := nv d}), len⟩] ∧
      accessList (observe u (t.map Prod.snd)) = [⟨false, SP e + nv d, 8⟩] := by
  let i : Instr := ⟨.mov .q (.reg dst) (.mem {base := some .rsp, disp := nv d}), len⟩
  have step : X86.step i u = _ := movLoad_step u C.fr.live dst .rsp (nv d) len
  have access : accessOf i u = [⟨false, SP e + nv d, 8⟩] := by rw [accessOf_load, C.fr.rsp]
  obtain ⟨t, P, Cv⟩ := h.pa_gstep C code pc rfl rfl (by
    rw [access]
    intro acc mem k hk
    simp only [List.mem_singleton] at mem
    subst acc
    left
    exact h.stack_local d fit k hk) (by rw [step]) (by rw [step]; exact C.fr.live)
      (by intro g hg; rw [step]; exact pa_hg hd g hg)
  have codes := mapped_one P C pc code
  refine ⟨_, _, P, Cv, ?_, by rw [step], codes, ?_⟩
  · rw [step]
    show u.rip + nv len = _
    rw [pc, pcOf_next]
  · rw [codes]
    change accessList (observe u [i]) = _
    simp [observe, accessList, access]

structure BitStoreEnd (e : Env) (m : Bytes) (a : Args) (v : Cpu) (s : DState) (delim j : Nat) : Prop where
  core : Core e m a v
  pc : v.rip = pcOf dv e.link j
  cursor : CurAt e m a v s
  delimiter : v.mem.readSize .q (nv (rE e - 168 + 0x60)) = nv delim

set_option maxHeartbeats 3000000 in
theorem bit_store_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu} {s : DState}
    (L : BitSizeState e m a u s 704) (mode : ctxWrite m a.ctx = 0) :
    ∃ t v s', DPiece e m a u v t 12 ∧ BitStoreEnd e m a v s' (Nat.log2 (lastB m a s)) 778 ∧
      t.map Prod.snd = [i704, i709, i713, i717, i721, i726, i730, i735, i740, i755, i760, i765] ∧
      accessList (observe u (t.map Prod.snd)) =
        [⟨true, SP e + 0x48#64, 8⟩, ⟨true, nv a.cursor + 0#64, 8⟩, ⟨true, SP e + 0x50#64, 8⟩,
          ⟨false, nv a.cursor + 8#64, 8⟩, ⟨false, SP e + 0x48#64, 8⟩, ⟨false, nv a.ctx + 0x10#64, 8⟩,
          ⟨false, SP e + 0x50#64, 8⟩, ⟨false, nv a.ctx + 0x10#64, 8⟩] := by
  obtain ⟨t₁, v₁, P₁, C₁, U₁, pc₁, _, _, _, keep₁, I₁, Z₁⟩ :=
    h.stLocal_piece L.core L.cursor (d := 0x48) (by decide) i704_l L.pc
  have dl₁ : v₁.mem.readSize .q (nv (rE e - 168 + 0x60)) = nv (Nat.log2 (lastB m a s)) := by
    rw [keep₁ _ (by decide) (by decide)]
    exact L.delimiter
  obtain ⟨t₂, v₂, P₂, C₂, pc₂, _, M₂⟩ := h.pa_store_cur (d := 0) C₁ (Or.inl rfl) i709_l pc₁
  have I₂ := mapped_one P₂ C₁ pc₁ i709_l
  have posMem : v₂.mem = v₁.mem.writeSize .q (nv a.cursor) (v₁.regs.get .rdi) := by simpa using M₂
  have U₂ := cursor_pos_after h U₁ posMem
  have stack₂ := h.hstk_cur (Or.inl rfl) posMem
  have dl₂ : v₂.mem.readSize .q (nv (rE e - 168 + 0x60)) = nv (Nat.log2 (lastB m a s)) := by
    rw [h.loc_keep stack₂ 0x60 (by decide), dl₁]
  have Z₂ : accessList (observe v₁ (t₂.map Prod.snd)) = [⟨true, nv a.cursor + 0#64, 8⟩] := by
    simp [I₂, observe, accessList, accessOf_store, C₁.fr.r13]
  have st₃ := addRI_step' v₂ C₂.fr.live .rax 7#64 4
  obtain ⟨t₃, v₃, P₃, C₃, M₃, pc₃, _, _⟩ := h.pa_regstep C₂ i713_l pc₂ rfl rfl
    (accessOf_binRegImm v₂ 4 .add .q .rax 7#64) (len := 4) (dst := .rax) (by decide)
    (by rw [st₃]) (by rw [st₃]; show v₂.rip + _ = _; rw [pc₂, pcOf_next])
    (by rw [st₃]) (by rw [st₃]; exact C₂.fr.live)
  have I₃ := mapped_one P₃ C₂ pc₂ i713_l
  have Z₃ : accessList (observe v₂ (t₃.map Prod.snd)) = [] := by simp [I₃, observe, accessList, accessOf_binRegImm]
  have st₄ := shrI_step v₃ C₃.fr.live .rax 3#8 4 (by decide)
  obtain ⟨t₄, v₄, P₄, C₄, M₄, pc₄, _, _⟩ := h.pa_regstep C₃ i717_l pc₃ rfl rfl
    (accessOf_shift v₃ 4 .rax 3#8) (len := 4) (dst := .rax) (by decide)
    (by rw [st₄]) (by rw [st₄]; show v₃.rip + _ = _; rw [pc₃, pcOf_next])
    (by rw [st₄]) (by rw [st₄]; exact C₃.fr.live)
  have I₄ := mapped_one P₄ C₃ pc₃ i717_l
  have Z₄ : accessList (observe v₃ (t₄.map Prod.snd)) = [] := by simp [I₄, observe, accessList, accessOf_shift]
  obtain ⟨t₅, v₅, P₅, C₅, U₅, pc₅, _, _, _, keep₅, I₅, Z₅⟩ :=
    h.stLocal_piece C₄ (CurAt.same U₂ (M₄.trans M₃)) (d := 0x50) (by decide) i721_l pc₄
  have dl₅ : v₅.mem.readSize .q (nv (rE e - 168 + 0x60)) = nv (Nat.log2 (lastB m a s)) := by
    rw [keep₅ _ (by decide) (by decide), M₄, M₃, dl₂]
  have w8 : v₅.mem.readSize .q (nv (a.cursor + 8)) = nv s.next := by
    rw [show nv (a.cursor + 8) = nv a.cursor + 8#64 by rw [← BitVec.ofNat_add]]
    simpa only [C₅.fr.r13] using h.cur8_word C₅ U₅
  obtain ⟨t₆, v₆, P₆, C₆, M₆, pc₆, _⟩ := h.pa_load (X := a.cursor) (k := 8) (V := s.next)
    C₅ i726_l pc₅ (by decide) C₅.fr.r13
    (fun i hi => allowed_rd (Or.inl (h.cursor_readable _ (h.cur_within 8 i (Or.inr rfl) hi)))) w8
  have I₆ := mapped_one P₆ C₅ pc₅ i726_l
  have Z₆ : accessList (observe v₅ (t₆.map Prod.snd)) = [⟨false, nv a.cursor + 8#64, 8⟩] := by
    simp [I₆, observe, accessList, accessOf_load, C₅.fr.r13]
  obtain ⟨t₇, v₇, P₇, C₇, pc₇, M₇, I₇, Z₇⟩ := stack_load h C₆ (d := 0x48) (by decide) (by decide) i730_l pc₆
  obtain ⟨t₈, v₈, P₈, C₈, pc₈, M₈, _, I₈, Z₈⟩ := mode_jump h C₇ (CurAt.same U₅ (M₇.trans M₆)) pc₇ mode
    (d := 13) i735_l i740_l (T := 755) (by decide) (by rw [offset_eq]; rfl)
  obtain ⟨t₉, v₉, P₉, C₉, pc₉, M₉, I₉, Z₉⟩ := stack_load h C₈ (d := 0x50) (by decide) (by decide) i755_l pc₈
  obtain ⟨t₁₀, v₁₀, P₁₀, C₁₀, pc₁₀, M₁₀, _, I₁₀, Z₁₀⟩ :=
    mode_jump h C₉ (CurAt.same U₅ (M₉.trans (M₈.trans (M₇.trans M₆)))) pc₉ mode
      (d := 11) i760_l i765_l (T := 778) (by decide) (by rw [offset_eq]; rfl)
  have mem := M₁₀.trans (M₉.trans (M₈.trans (M₇.trans M₆)))
  have P₁₂ := P₁.append P₂
  have O₁₂ := piece_access_append P₁ P₂ Z₁ Z₂
  have P₁₂₃ := P₁₂.append P₃
  have O₁₂₃ := piece_access_append P₁₂ P₃ O₁₂ Z₃
  have P₁₂₃₄ := P₁₂₃.append P₄
  have O₁₂₃₄ := piece_access_append P₁₂₃ P₄ O₁₂₃ Z₄
  have P₁₂₃₄₅ := P₁₂₃₄.append P₅
  have O₁₂₃₄₅ := piece_access_append P₁₂₃₄ P₅ O₁₂₃₄ Z₅
  have P₁₂₃₄₅₆ := P₁₂₃₄₅.append P₆
  have O₁₂₃₄₅₆ := piece_access_append P₁₂₃₄₅ P₆ O₁₂₃₄₅ Z₆
  have P₁₂₃₄₅₆₇ := P₁₂₃₄₅₆.append P₇
  have O₁₂₃₄₅₆₇ := piece_access_append P₁₂₃₄₅₆ P₇ O₁₂₃₄₅₆ Z₇
  have P₁₂₃₄₅₆₇₈ := P₁₂₃₄₅₆₇.append P₈
  have O₁₂₃₄₅₆₇₈ := piece_access_append P₁₂₃₄₅₆₇ P₈ O₁₂₃₄₅₆₇ Z₈
  have P₁₂₃₄₅₆₇₈₉ := P₁₂₃₄₅₆₇₈.append P₉
  have O₁₂₃₄₅₆₇₈₉ := piece_access_append P₁₂₃₄₅₆₇₈ P₉ O₁₂₃₄₅₆₇₈ Z₉
  refine ⟨_, _, _, P₁₂₃₄₅₆₇₈₉.append P₁₀, ⟨C₁₀, pc₁₀, CurAt.same U₅ mem, by rw [mem, dl₅]⟩, ?_, ?_⟩
  · change (((((((((t₁ ++ t₂) ++ t₃) ++ t₄) ++ t₅) ++ t₆) ++ t₇) ++ t₈) ++ t₉) ++ t₁₀).map Prod.snd = _
    simp only [List.map_append, I₁, I₂, I₃, I₄, I₅, I₆, I₇, I₈, I₉, I₁₀, List.cons_append, List.nil_append]
  · simpa only [List.append_nil, List.nil_append, List.cons_append] using piece_access_append P₁₂₃₄₅₆₇₈₉ P₁₀ O₁₂₃₄₅₆₇₈₉ Z₁₀

end Ssz.X86_64.ssz_decode_value.DecodePub
