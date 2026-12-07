import SszProofs.X86_64.ssz_decode_value.DecodePubFieldsNextRecord

/-! Advancing NEXT_END compares the candidate record against the end of the descriptor's fields. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_decode_value.PF

def neAdvanceCode : List Instr :=
  neAdvCode ++ [⟨.jcc .ae 0x18#64, 2⟩]

set_option maxHeartbeats 3000000 in
theorem next_advance_run {e : Env} {m : Bytes} {a : Args} {u : Cpu} {V : Nat → Val} {s : DState}
    {N c : Nat} (h : Setup e m a) (ne : NE N) (kind : (nd m a).kind = kindContainer)
    (F : FSt e m a u V s) (pc : u.rip = pcOf dv e.link (N + 5)) (current : u.regs.get .r8 = nv (fa m a c))
    (lt : c < (nd m a).length) (l68 : V 0x68 = nv (fa m a (nd m a).length)) :
    ∃ t v, DPiece e m a u v t 3 ∧ FSt e m a v V s ∧
      v.rip = pcOf dv e.link (if c + 1 = (nd m a).length then N + 40 else N + 16) ∧
      v.regs.get .r8 = nv (fa m a (c + 1)) ∧ (∀ g, g ≠ .r8 → v.regs.get g = u.regs.get g) ∧
      t.map Prod.snd = neAdvanceCode ∧ accessList (observe u (t.map Prod.snd)) = [⟨false, SP e + 0x68#64, 8⟩] := by
  obtain ⟨t, w, P, C, ip, r8, regs, flag, I, A⟩ := h.pf_ne_adv_observed ne kind F pc current lt l68
  by_cases last : c + 1 = (nd m a).length
  · have hold : Cc.ae.eval w.flags = true := by rw [flag, decide_eq_true_iff, last]
    obtain ⟨q, v, Q, D, ip', R, _, _⟩ := h.pf_jt C (j := N + 14) (T := N + 40) ne.i14
      (by have := ne.lt; omega) ne.t14 ip hold
    have J := PF.mapped_piece Q C.core ip ne.i14
    have B : accessList (observe w (q.map Prod.snd)) = [] := by simp [J, observe, accessList, accessOf_jcc]
    exact ⟨_, _, P.append Q, D, by simpa only [if_pos last] using ip', by rw [R, r8], fun g ne => by rw [R, regs g ne],
      by rw [List.map_append, I, J]; rfl, by simpa only [List.append_nil] using piece_access_append P Q A B⟩
  · have before : c + 1 < (nd m a).length := by omega
    have ha := PF.fa_lt_end h.entry kind before
    have hold : Cc.ae.eval w.flags = false := by rw [flag, decide_eq_false_iff_not]; omega
    obtain ⟨q, v, Q, D, ip', R, _, _⟩ := h.pf_jf C (j := N + 14) ne.i14 ip hold
    have J := PF.mapped_piece Q C.core ip ne.i14
    have B : accessList (observe w (q.map Prod.snd)) = [] := by simp [J, observe, accessList, accessOf_jcc]
    exact ⟨_, _, P.append Q, D, by simpa only [if_neg last] using ip', by rw [R, r8], fun g ne => by rw [R, regs g ne],
      by rw [List.map_append, I, J]; rfl, by simpa only [List.append_nil] using piece_access_append P Q A B⟩

end Ssz.X86_64.ssz_decode_value.DecodePub
