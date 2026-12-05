import SszProofs.X86_64.ssz_decode_value.DecodePubPartOther
import SszProofs.X86_64.ssz_decode_value.PathB4

/-! The common list length limit comparison against the descriptor. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)

theorem list_limit_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {s : DState} (C : Core e m a u) (cur : CurAt e m a u s)
    {j x : Nat} {r : GPR} {d : Val} (word : u.regs.get r = nv x) (fit : x < 2 ^ 64)
    (cmp : listed dv j [⟨.bin .cmp .q (.reg r) (.mem {base := some .r12, disp := 8#64}), 5⟩] = true)
    (jump : listed dv (j + 5) [⟨.jcc .a d, 6⟩] = true)
    (target : nv (dv.offset + (j + 5)) + nv 6 + d = nv (dv.offset + 2056))
    (pc : u.rip = pcOf dv e.link j) :
    ∃ t v, DPiece e m a u v t 2 ∧ Core e m a v ∧
      v.rip = pcOf dv e.link (if (nd m a).length < x then 2056 else j + 11) ∧
      v.mem = u.mem ∧ v.regs = u.regs ∧
      t.map Prod.snd = [⟨.bin .cmp .q (.reg r) (.mem {base := some .r12, disp := 8#64}), 5⟩, ⟨.jcc .a d, 6⟩] ∧
      accessList (observe u (t.map Prod.snd)) = [⟨false, nv a.node + 8#64, 8⟩] := by
  let ic : Instr := ⟨.bin .cmp .q (.reg r) (.mem {base := some .r12, disp := 8#64}), 5⟩
  let ij : Instr := ⟨.jcc .a d, 6⟩
  let w := X86.step ic u
  have st : w = _ := cmpRM_step' u C.fr.live r .r12 8#64 5
  have access : accessOf ic u = [⟨false, u.regs.get .r12 + 8#64, 8⟩] := by
    simp [ic, accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, Size.bytes]
  have P := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member j ic cmp
    u pc C.fr.live C.fr.text rfl rfl (by
      rw [access]
      intro acc hh k hk
      simp only [List.mem_singleton] at hh
      subst acc
      rcases h.len_safe C k hk with z | z
      · exact Or.inl z
      · exact Or.inr (Or.inr z))
    (by rw [C.fr.rsp]; exact h.dsp)
  have ip : w.rip = pcOf dv e.link (j + 5) := by
    rw [st]
    show u.rip + nv 5 = _
    rw [pc, pcOf_next]
  have live : w.ms = none := by rw [st]; exact C.fr.live
  have mem : w.mem = u.mem := by rw [st]
  have regs : w.regs = u.regs := by rw [st]
  have text : TextLoaded e.link w.mem := by rw [mem]; exact C.fr.text
  have dep : (e.cpu.regs.get .rsp + 8 - w.regs.get .rsp).toNat ≤ e.bound := by
    rw [regs, C.fr.rsp]
    exact h.dsp
  have condition : Cc.a.eval w.flags = decide ((nd m a).length < x) := by
    rw [st]
    show Cc.a.eval (Flags.sub .q (u.regs.get r) (u.mem.readSize .q (u.regs.get .r12 + 8#64)) u.flags) = _
    rw [a_sub', word, h.len_word C cur, toNat_ofNat_lt fit,
      toNat_ofNat_lt (nd_length_lt m a)]
  obtain ⟨v, Q, pcv, g, mm, l⟩ :
      ∃ v, DPiece e m a w v [(w.rip, ij)] 1 ∧
        v.rip = pcOf dv e.link (if (nd m a).length < x then 2056 else j + 11) ∧
        v.regs = w.regs ∧ v.mem = w.mem ∧ v.ms = w.ms := by
    by_cases limit : (nd m a).length < x
    · have yes : Cc.a.eval w.flags = true := by simp [condition, limit]
      exact ⟨_, jcc_taken_piece (m := m) (a := a) (j + 5) .a d 6 jump 2056 (by decide)
        target w ip live text yes dep h.adm.valid, by simp [limit], rfl, rfl, rfl⟩
    · have no : Cc.a.eval w.flags = false := by simp [condition, limit]
      exact ⟨_, jcc_fall_piece (m := m) (a := a) (j + 5) .a d 6 jump w ip live text no dep,
        by simp [limit], rfl, rfl, rfl⟩
  have mem' := mm.trans mem
  have regs' := g.trans regs
  have c := Core.same C mem' (l.trans live) (by rw [Q.run.df, P.run.df]; exact C.fr.df)
    (congrArg (fun R => R.get .rsp) regs') (congrArg (fun R => R.get .r13) regs')
    (congrArg (fun R => R.get .rbx) regs') (congrArg (fun R => R.get .r12) regs')
  refine ⟨_, _, P.append Q, c, pcv, mem', regs', rfl, ?_⟩
  change accessList (observe u [ic, ij]) = _
  rw [show accessList (observe u [ic, ij]) = accessOf ic u by
    simp [ij, accessList, observe, accessOf_jcc], access, C.r12]

end Ssz.X86_64.ssz_decode_value.DecodePub
