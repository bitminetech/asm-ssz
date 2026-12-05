import SszProofs.X86_64.ssz_decode_value.DecodePubByteListStore
import SszProofs.X86_64.ssz_decode_value.PathA4

/-! Plain register moves and the memory-based write-mode branch. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Crypto.ARM64.Imported (DataAccess)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem mode_write_fall {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {s : DState} (C : Core e m a u) (cur : CurAt e m a u s)
    {j d : Nat} (pc : u.rip = pcOf dv e.link j) (mode : ctxWrite m a.ctx ≠ 0)
    (cmp : listed dv j [⟨.bin .cmp .q (.mem {base := some .rbx, disp := 0x10#64}) (.imm 0#64), 5⟩] = true)
    (jump : listed dv (j + 5) [⟨.jcc .e (nv d), 2⟩] = true) :
    ∃ tr v, DPiece e m a u v tr 2 ∧ Core e m a v ∧ v.rip = pcOf dv e.link (j + 5 + 2) ∧
      v.mem = u.mem ∧ v.regs = u.regs ∧
      tr.map Prod.snd = [⟨.bin .cmp .q (.mem {base := some .rbx, disp := 0x10#64}) (.imm 0#64), 5⟩,
        ⟨.jcc .e (nv d), 2⟩] ∧ accessList (observe u (tr.map Prod.snd)) = [⟨false, nv a.ctx + 0x10#64, 8⟩] := by
  let i : Instr := ⟨.bin .cmp .q (.mem {base := some .rbx, disp := 0x10#64}) (.imm 0#64), 5⟩
  have st := ssz_get_generalized_index.cmpMI_step u C.fr.live .rbx 0x10#64 0#64 5
  have safe : SafeAcc e (Allowed m a) (accessOf i u) := by
    rw [show accessOf i u = _ from accessOf_cmpMI .rbx 0x10#64 0#64 5 u]
    intro acc mem k hk
    simp only [List.mem_singleton] at mem
    subst acc
    rcases h.ctx_safe C 16 (by omega) k hk with ok | ok
    · exact Or.inl ok
    · exact Or.inr (Or.inr ok)
  have eq : Cc.e.eval (Flags.sub .q (u.mem.readSize .q (u.regs.get .rbx + 0x10#64)) 0#64 u.flags) = false := by
    rw [ssz_get_generalized_index.e_sub, h.wr_word C cur]
    have fit : ctxWrite m a.ctx < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
    have no : nv (ctxWrite m a.ctx) ≠ 0#64 := by
      intro z
      apply mode
      exact (toNat_ofNat_lt fit).symm.trans (congrArg BitVec.toNat z)
    exact decide_eq_false no
  obtain ⟨t, v, P, c, mem, regs, rip⟩ := h.pa_cjs_fall C cmp pc rfl rfl safe st jump eq
  have ran := (one_run dv member e.link j i cmp u pc C.fr.live C.fr.text).append
    (one_run dv member e.link (j + 5) _ jump (X86.step i u)
      (by rw [st]; show u.rip + _ = _; rw [pc, pcOf_next])
      (by rw [st]; exact C.fr.live) (by rw [st]; exact C.fr.text))
  obtain rfl := DeSer.piece_trace_eq P ran rfl
  refine ⟨_, v, P, c, rip, mem, regs, rfl, ?_⟩
  change accessList (observe u [i, ⟨.jcc .e (nv d), 2⟩]) = _
  simp [i, observe, accessList, accessOf_cmpMI, accessOf_jcc, C.rbx]

theorem mov_piece3 {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} (C : Core e m a u) {j : Nat} {dst src : GPR}
    (ok : listed dv j [⟨.mov .q (.reg dst) (.reg src), 3⟩] = true)
    (pc : u.rip = pcOf dv e.link j)
    (hd : dst ≠ .rsp ∧ dst ≠ .r12 ∧ dst ≠ .r13 ∧ dst ≠ .rbx) :
    ∃ tr v, DPiece e m a u v tr 1 ∧ Core e m a v ∧ v.rip = pcOf dv e.link (j + 3) ∧
      v.mem = u.mem ∧ v.regs = u.regs.set dst (u.regs.get src) ∧
      tr.map Prod.snd = [⟨.mov .q (.reg dst) (.reg src), 3⟩] ∧ accessList (observe u (tr.map Prod.snd)) = [] := by
  have st := movReg_step u C.fr.live dst src 3
  obtain ⟨tr, v, P, c, mem, rip, regs, _⟩ := h.pa_regstep C ok pc rfl rfl
    (accessOf_movReg u 3 dst src) (len := 3) hd
    (by rw [st]) (by rw [st]; show u.rip + _ = _; rw [pc, pcOf_next]) (by rw [st]) (by rw [st]; exact C.fr.live)
  have code := mapped_one P C pc ok
  exact ⟨tr, v, P, c, rip, mem, regs, code, by simp [code, observe, accessList, accessOf_movReg]⟩

theorem sub_piece3 {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} (C : Core e m a u) {j : Nat} {dst src : GPR}
    (ok : listed dv j [⟨.bin .sub .q (.reg dst) (.reg src), 3⟩] = true)
    (pc : u.rip = pcOf dv e.link j)
    (hd : dst ≠ .rsp ∧ dst ≠ .r12 ∧ dst ≠ .r13 ∧ dst ≠ .rbx) :
    ∃ tr v, DPiece e m a u v tr 1 ∧ Core e m a v ∧ v.rip = pcOf dv e.link (j + 3) ∧
      v.mem = u.mem ∧ v.regs = u.regs.set dst (u.regs.get dst - u.regs.get src) ∧
      tr.map Prod.snd = [⟨.bin .sub .q (.reg dst) (.reg src), 3⟩] ∧ accessList (observe u (tr.map Prod.snd)) = [] := by
  have st := subRR_step u C.fr.live dst src 3
  obtain ⟨tr, v, P, c, mem, rip, regs, _⟩ := h.pa_regstep C ok pc rfl rfl
    (accessOf_binRegReg u 3 .sub .q dst src) (len := 3) hd
    (by rw [st]) (by rw [st]; show u.rip + _ = _; rw [pc, pcOf_next]) (by rw [st]) (by rw [st]; exact C.fr.live)
  have code := mapped_one P C pc ok
  exact ⟨tr, v, P, c, rip, mem, regs, code, by simp [code, observe, accessList, accessOf_binRegReg]⟩

end Ssz.X86_64.ssz_decode_value.DecodePub
