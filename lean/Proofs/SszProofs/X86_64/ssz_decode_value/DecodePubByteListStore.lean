import SszProofs.X86_64.ssz_decode_value.DecodePubByteListSpan

/-! In measurement mode the byte-list updates the cursor while skipping both payload stores. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_get_generalized_index (leaIdx_step e_sub)

theorem cursor_pos_after {e : Env} {m : Bytes} {a : Args} {u v : Cpu} {s : DState} {w : Val}
    (h : Setup e m a) (cur : CurAt e m a u s)
    (mem : v.mem = u.mem.writeSize .q (nv a.cursor) w) : CurAt e m a v {s with pos := w.toNat} := by
  have fit := h.cursor_fits
  refine h.curAt_cursor cur ?_ ?_ rfl ?_
  · rw [mem, u64_st_same]
  · rw [mem, u64_st_other _ _ _ (by omega) (by omega) (Or.inr (by omega))]
    exact cur.next
  · intro p outside
    rw [mem]
    apply store_nat_outside _ _ (by omega)
    by_contra inWord
    push_neg at inWord
    apply outside
    unfold Within
    omega

theorem cursor_next_after {e : Env} {m : Bytes} {a : Args} {u v : Cpu} {s : DState} {w : Val}
    (h : Setup e m a) (cur : CurAt e m a u s)
    (mem : v.mem = u.mem.writeSize .q (nv (a.cursor + 8)) w) : CurAt e m a v {s with next := w.toNat} := by
  have fit := h.cursor_fits
  refine h.curAt_cursor cur ?_ ?_ rfl ?_
  · rw [mem, u64_st_other _ _ _ (by omega) (by omega) (Or.inl (by omega))]
    exact cur.pos
  · rw [mem, u64_st_same, Nat.mod_eq_of_lt w.isLt]
  · intro p outside
    rw [mem]
    apply store_nat_outside _ _ (by omega)
    by_contra inWord
    push_neg at inWord
    apply outside
    unfold Within
    omega

theorem mode_jump {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {s : DState} (C : Core e m a u) (cur : CurAt e m a u s)
    {j d T : Nat} (pc : u.rip = pcOf dv e.link j) (mode : ctxWrite m a.ctx = 0)
    (cmp : listed dv j [⟨.bin .cmp .q (.mem {base := some .rbx, disp := 0x10#64}) (.imm 0#64), 5⟩] = true)
    (jump : listed dv (j + 5) [⟨.jcc .e (nv d), 2⟩] = true)
    (fit : T < 2164) (target : nv (dv.offset + (j + 5)) + nv 2 + nv d = nv (dv.offset + T)) :
    ∃ tr v, DPiece e m a u v tr 2 ∧ Core e m a v ∧ v.rip = pcOf dv e.link T ∧
      v.mem = u.mem ∧ v.regs = u.regs ∧
      tr.map Prod.snd = [⟨.bin .cmp .q (.mem {base := some .rbx, disp := 0x10#64}) (.imm 0#64), 5⟩,
        ⟨.jcc .e (nv d), 2⟩] ∧ accessList (observe u (tr.map Prod.snd)) = [⟨false, nv a.ctx + 0x10#64, 8⟩] := by
  let i : Instr := ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 0x10#64}) (.imm 0#64), 5⟩
  let w := X86.step i u
  have step : w = _ := ssz_get_generalized_index.cmpMI_step u C.fr.live .rbx 0x10#64 0#64 5
  have access : accessOf i u = [⟨false, u.regs.get .rbx + 0x10#64, 8⟩] := accessOf_cmpMI .rbx 0x10#64 0#64 5 u
  have P := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member j i cmp u pc
    C.fr.live C.fr.text rfl rfl (by
      rw [access]
      intro acc mem k hk
      simp only [List.mem_singleton] at mem
      subst acc
      rcases h.ctx_safe C 16 (by omega) k hk with s | s
      · exact Or.inl s
      · exact Or.inr (Or.inr s))
    (by rw [C.fr.rsp]; exact h.dsp)
  have live : w.ms = none := by rw [step]; exact C.fr.live
  have ip : w.rip = pcOf dv e.link (j + 5) := by
    rw [step]
    show u.rip + nv 5 = _
    rw [pc, pcOf_next]
  have mem : w.mem = u.mem := by rw [step]
  have regs : w.regs = u.regs := by rw [step]
  have f : Cc.e.eval w.flags = true := by
    rw [step]
    show Cc.e.eval (Flags.sub .q (u.mem.readSize .q (u.regs.get .rbx + 0x10#64)) 0#64 u.flags) = _
    rw [e_sub, h.wr_word C cur, mode]
    rfl
  have Q := jcc_taken_piece (m := m) (a := a) (j + 5) .e (nv d) 2 jump T fit target w ip live
    (by rw [mem]; exact C.fr.text) f (by rw [regs, C.fr.rsp]; exact h.dsp) h.adm.valid
  let v : Cpu := {w with rip := pcOf dv e.link T}
  have c : Core e m a v := Core.same C mem live (by rw [Q.run.df, P.run.df]; exact C.fr.df)
    (congrArg (fun R => R.get .rsp) regs) (congrArg (fun R => R.get .r13) regs)
    (congrArg (fun R => R.get .rbx) regs) (congrArg (fun R => R.get .r12) regs)
  refine ⟨_, v, P.append Q, c, rfl, mem, regs, rfl, ?_⟩
  change accessList (observe u [i, ⟨.jcc .e (nv d), 2⟩]) = _
  simp [observe, accessList, access, accessOf_jcc, C.rbx]

set_option maxHeartbeats 2000000 in
theorem byte_list_store_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {r b : Nat} {s : DState} (C : PartLabel e m a u r b s 529) (mode : ctxWrite m a.ctx = 0) :
    ∃ t v s', DPiece e m a u v t 7 ∧ Core e m a v ∧ v.rip = pcOf dv e.link 579 ∧ CurAt e m a v s' ∧
      t.map Prod.snd = [i529, i533, i537, i541, i546, i561, i566] ∧
      accessList (observe u (t.map Prod.snd)) =
        [⟨true, nv a.cursor + 0#64, 8⟩, ⟨false, nv a.cursor + 8#64, 8⟩,
          ⟨false, nv a.ctx + 0x10#64, 8⟩, ⟨false, nv a.ctx + 0x10#64, 8⟩] := by
  have step := leaIdx_step u C.core.fr.live .rax .rsi .rbp 0#64 4
  obtain ⟨t₁, v₁, p₁, c₁, m₁, pc₁, _, _⟩ := h.pa_regstep C.core i529_l C.pc rfl rfl
    (accessOf_lea u 4 .rax _) (len := 4) (dst := .rax) (by decide)
    (by rw [step]) (by rw [step]; show u.rip + _ = _; rw [C.pc, pcOf_next])
    (by rw [step]) (by rw [step]; exact C.core.fr.live)
  have i₁ := mapped_one p₁ C.core C.pc i529_l
  obtain ⟨t₂, v₂, p₂, c₂, pc₂, _, m₂⟩ := h.pa_store_cur (d := 0) c₁ (Or.inl rfl) i533_l pc₁
  have i₂ := mapped_one p₂ c₁ pc₁ i533_l
  have posMem : v₂.mem = v₁.mem.writeSize .q (nv a.cursor) (v₁.regs.get .rax) := by simpa using m₂
  have cu₂ := cursor_pos_after h (CurAt.same C.cursor m₁) posMem
  have w8 : v₂.mem.readSize .q (nv (a.cursor + 8)) = nv s.next := by
    rw [show nv (a.cursor + 8) = nv a.cursor + 8#64 by rw [← BitVec.ofNat_add]]
    simpa only [c₂.fr.r13] using h.cur8_word c₂ cu₂
  obtain ⟨t₃, v₃, p₃, c₃, m₃, pc₃, _⟩ := h.pa_load (X := a.cursor) (k := 8) (V := s.next)
    c₂ i537_l pc₂ (by decide) c₂.fr.r13
    (fun i hi => allowed_rd (Or.inl (h.cursor_readable _ (h.cur_within 8 i (Or.inr rfl) hi)))) w8
  have i₃ := mapped_one p₃ c₂ pc₂ i537_l
  obtain ⟨t₄, v₄, p₄, c₄, pc₄, m₄, _, i₄, o₄⟩ := mode_jump h c₃ (CurAt.same cu₂ m₃) pc₃ mode
    (d := 13) i541_l i546_l (T := 561) (by decide) (by rw [offset_eq]; rfl)
  obtain ⟨t₅, v₅, p₅, c₅, pc₅, m₅, _, i₅, o₅⟩ := mode_jump h c₄ (CurAt.same cu₂ (m₄.trans m₃)) pc₄ mode
    (d := 11) i561_l i566_l (T := 579) (by decide) (by rw [offset_eq]; rfl)
  have o₁ : accessList (observe u (t₁.map Prod.snd)) = [] := by simp [i₁, observe, accessList, accessOf_lea]
  have o₂ : accessList (observe v₁ (t₂.map Prod.snd)) = [⟨true, nv a.cursor + 0#64, 8⟩] := by
    simp [i₂, observe, accessList, accessOf_store, c₁.fr.r13]
  have o₃ : accessList (observe v₂ (t₃.map Prod.snd)) = [⟨false, nv a.cursor + 8#64, 8⟩] := by
    simp [i₃, observe, accessList, accessOf_load, c₂.fr.r13]
  have o₁₂ := piece_access_append p₁ p₂ o₁ o₂
  have p₁₂ := p₁.append p₂
  have o₁₂₃ := piece_access_append p₁₂ p₃ o₁₂ o₃
  have p₁₂₃ := p₁₂.append p₃
  have o₁₂₃₄ := piece_access_append p₁₂₃ p₄ o₁₂₃ o₄
  have p₁₂₃₄ := p₁₂₃.append p₄
  refine ⟨_, _, _, p₁₂₃₄.append p₅, c₅, pc₅, CurAt.same cu₂ (m₅.trans (m₄.trans m₃)), ?_,
    piece_access_append p₁₂₃₄ p₅ o₁₂₃₄ o₅⟩
  change ((((t₁ ++ t₂) ++ t₃) ++ t₄) ++ t₅).map Prod.snd = _
  rw [List.map_append, List.map_append, List.map_append, List.map_append, i₁, i₂, i₃, i₄, i₅] <;> rfl

end Ssz.X86_64.ssz_decode_value.DecodePub
