import SszProofs.X86_64.ssz_decode_value.DecodePubBitListStore
import SszProofs.X86_64.ssz_decode_value.PathB11
import SszProofs.X86_64.ssz_decode_value.PathE0

/-! Bit-list write accounting before the first output store. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_get_generalized_index (shrI_step)

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

theorem write_stack_load {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu}
    (C : Core e m a u) {j len d : Nat} {dst : GPR} (fit : d + 8 ≤ 168)
    (hd : dst ≠ .rsp ∧ dst ≠ .r12 ∧ dst ≠ .r13 ∧ dst ≠ .rbx)
    (code : listed dv j [⟨.mov .q (.reg dst) (.mem {base := some .rsp, disp := nv d}), len⟩] = true)
    (pc : u.rip = pcOf dv e.link j) :
    ∃ t v, DPiece e m a u v t 1 ∧ Core e m a v ∧ v.rip = pcOf dv e.link (j + len) ∧ v.mem = u.mem ∧
      v.regs = u.regs.set dst (lw e u d) ∧
      t.map Prod.snd = [⟨.mov .q (.reg dst) (.mem {base := some .rsp, disp := nv d}), len⟩] ∧
      accessList (observe u (t.map Prod.snd)) = [⟨false, SP e + nv d, 8⟩] := by
  obtain ⟨t, v, P, C', ip, M, I, A⟩ := stack_load h C fit hd code pc
  refine ⟨_, _, P, C', ip, M, ?_, I, A⟩
  rw [← Run.final P.run, I]
  change (X86.step ⟨.mov .q (.reg dst) (.mem {base := some .rsp, disp := nv d}), len⟩ u).regs = _
  rw [movLoad_step u C.fr.live dst .rsp (nv d) len]
  show u.regs.set dst (u.mem.readSize .q (u.regs.get .rsp + nv d)) = _
  rw [C.fr.rsp, h.sp_add]

theorem bit_write_prefix {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {s : DState} (L : BitSizeState e m a u s 704) (span : s.pos + scope m a ≤ endAddr m a) :
    ∃ t v, DPiece e m a u v t 7 ∧
      BitStoreEnd e m a v {s with pos := s.pos + scope m a} (Nat.log2 (lastB m a s)) 735 ∧
      (∀ g, g ≠ .rax → g ≠ .r8 → g ≠ .r9 → v.regs.get g = u.regs.get g) ∧
      v.regs.get .r8 = nv s.next ∧ v.regs.get .r9 = nv (bitLength m a s) ∧
      lw e v 0x50 = nv ((bitLength m a s + 7) / 8) ∧
      t.map Prod.snd = [i704, i709, i713, i717, i721, i726, i730] ∧
      accessList (observe u (t.map Prod.snd)) =
        [⟨true, SP e + 0x48#64, 8⟩, ⟨true, nv a.cursor + 0#64, 8⟩, ⟨true, SP e + 0x50#64, 8⟩,
          ⟨false, nv a.cursor + 8#64, 8⟩, ⟨false, SP e + 0x48#64, 8⟩] := by
  obtain ⟨t₁, v₁, P₁, C₁, U₁, pc₁, R₁, _, W₁, keep₁, I₁, Z₁⟩ :=
    h.stLocal_piece L.core L.cursor (d := 0x48) (by decide) i704_l L.pc
  have dl₁ : v₁.mem.readSize .q (nv (rE e - 168 + 0x60)) = nv (Nat.log2 (lastB m a s)) := by
    rw [keep₁ _ (by decide) (by decide)]
    exact L.delimiter
  obtain ⟨t₂, v₂, P₂, C₂, pc₂, R₂, M₂⟩ := h.pa_store_cur (d := 0) C₁ (Or.inl rfl) i709_l pc₁
  have I₂ := mapped_one P₂ C₁ pc₁ i709_l
  have posMem : v₂.mem = v₁.mem.writeSize .q (nv a.cursor) (v₁.regs.get .rdi) := by simpa using M₂
  have U₂ := cursor_pos_after h U₁ posMem
  have stop : v₁.regs.get .rdi = nv (s.pos + scope m a) := by rw [R₁, L.stop]
  have sizeFit := e56_of_entry h.entry
  rw [stop, toNat_ofNat_lt (show s.pos + scope m a < 2 ^ 64 by omega)] at U₂
  have total₂ : v₂.regs.get .rax = nv (bitLength m a s) := by rw [R₂, R₁, L.total]
  have countFit : bitLength m a s + 7 < 2 ^ 64 := by
    have := Nat.log2_le_self (lastB m a s)
    have : lastB m a s < 256 := (byteAt m (s.pos + scope m a - 1)).toBitVec.isLt
    unfold bitLength
    omega
  have stack₂ := h.hstk_cur (Or.inl rfl) posMem
  have dl₂ : v₂.mem.readSize .q (nv (rE e - 168 + 0x60)) = nv (Nat.log2 (lastB m a s)) := by
    rw [h.loc_keep stack₂ 0x60 (by decide), dl₁]
  have Z₂ : accessList (observe v₁ (t₂.map Prod.snd)) = [⟨true, nv a.cursor + 0#64, 8⟩] := by
    simp [I₂, observe, accessList, accessOf_store, C₁.fr.r13]
  have st₃ := addRI_step' v₂ C₂.fr.live .rax 7#64 4
  obtain ⟨t₃, v₃, P₃, C₃, M₃, pc₃, R₃, _⟩ := h.pa_regstep C₂ i713_l pc₂ rfl rfl
    (accessOf_binRegImm v₂ 4 .add .q .rax 7#64) (len := 4) (dst := .rax) (by decide)
    (by rw [st₃]) (by rw [st₃]; show v₂.rip + _ = _; rw [pc₂, pcOf_next])
    (by rw [st₃]) (by rw [st₃]; exact C₂.fr.live)
  have I₃ := mapped_one P₃ C₂ pc₂ i713_l
  have Z₃ : accessList (observe v₂ (t₃.map Prod.snd)) = [] := by simp [I₃, observe, accessList, accessOf_binRegImm]
  have st₄ := shrI_step v₃ C₃.fr.live .rax 3#8 4 (by decide)
  obtain ⟨t₄, v₄, P₄, C₄, M₄, pc₄, R₄, _⟩ := h.pa_regstep C₃ i717_l pc₃ rfl rfl
    (accessOf_shift v₃ 4 .rax 3#8) (len := 4) (dst := .rax) (by decide)
    (by rw [st₄]) (by rw [st₄]; show v₃.rip + _ = _; rw [pc₃, pcOf_next])
    (by rw [st₄]) (by rw [st₄]; exact C₃.fr.live)
  have ax₄ : v₄.regs.get .rax = nv ((bitLength m a s + 7) / 8) := by
    rw [R₄, Regs.get_set_same, R₃, Regs.get_set_same, total₂, ← BitVec.ofNat_add]
    exact shr3_nv countFit
  have I₄ := mapped_one P₄ C₃ pc₃ i717_l
  have Z₄ : accessList (observe v₃ (t₄.map Prod.snd)) = [] := by simp [I₄, observe, accessList, accessOf_shift]
  obtain ⟨t₅, v₅, P₅, C₅, U₅, pc₅, R₅, _, W₅, keep₅, I₅, Z₅⟩ :=
    h.stLocal_piece C₄ (CurAt.same U₂ (M₄.trans M₃)) (d := 0x50) (by decide) i721_l pc₄
  have dl₅ : v₅.mem.readSize .q (nv (rE e - 168 + 0x60)) = nv (Nat.log2 (lastB m a s)) := by
    rw [keep₅ _ (by decide) (by decide), M₄, M₃, dl₂]
  have w8 : v₅.mem.readSize .q (nv (a.cursor + 8)) = nv s.next := by
    rw [show nv (a.cursor + 8) = nv a.cursor + 8#64 by rw [← BitVec.ofNat_add]]
    simpa only [C₅.fr.r13] using h.cur8_word C₅ U₅
  obtain ⟨t₆, v₆, P₆, C₆, M₆, pc₆, R₆⟩ := h.pa_load (X := a.cursor) (k := 8) (V := s.next)
    C₅ i726_l pc₅ (by decide) C₅.fr.r13
    (fun i hi => allowed_rd (Or.inl (h.cursor_readable _ (h.cur_within 8 i (Or.inr rfl) hi)))) w8
  have I₆ := mapped_one P₆ C₅ pc₅ i726_l
  have Z₆ : accessList (observe v₅ (t₆.map Prod.snd)) = [⟨false, nv a.cursor + 8#64, 8⟩] := by
    simp [I₆, observe, accessList, accessOf_load, C₅.fr.r13]
  obtain ⟨t₇, v₇, P₇, C₇, pc₇, M₇, R₇, I₇, Z₇⟩ := write_stack_load h C₆ (d := 0x48) (by decide) (by decide) i730_l pc₆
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
  have keep (g : GPR) (ha : g ≠ .rax) (hx : g ≠ .r8) (hy : g ≠ .r9) : v₇.regs.get g = u.regs.get g := by
    rw [R₇, Regs.get_set_ne _ _ _ _ hy.symm, R₆, Regs.get_set_ne _ _ _ _ hx.symm, R₅, R₄,
      Regs.get_set_ne _ _ _ _ ha.symm, R₃, Regs.get_set_ne _ _ _ _ ha.symm, R₂, R₁]
  refine ⟨_, _, P₁₂₃₄₅₆₇, ⟨C₇, pc₇, CurAt.same U₅ (M₇.trans M₆), by rw [M₇, M₆, dl₅]⟩, keep, ?_, ?_, ?_, ?_, ?_⟩
  · rw [R₇, Regs.get_set_ne _ _ _ _ (by decide), R₆, Regs.get_set_same]
  · rw [R₇, Regs.get_set_same, lw, M₆, keep₅ 0x48 (by decide) (by decide), M₄, M₃,
      h.loc_keep stack₂ 0x48 (by decide), W₁, L.total]
  · rw [lw, M₇, M₆, W₅, ax₄]
  · simp only [List.map_append, I₁, I₂, I₃, I₄, I₅, I₆, I₇, List.cons_append, List.nil_append]
  · simpa only [List.append_nil, List.nil_append, List.cons_append] using O₁₂₃₄₅₆₇

end Ssz.X86_64.ssz_decode_value.DecodePub
