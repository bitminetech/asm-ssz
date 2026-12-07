import SszProofs.X86_64.ssz_deserialize.Site
import SszProofs.X86_64.ssz_deserialize.ZeroFill

namespace Ssz.X86_64.ssz_deserialize

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.Deserialize MerkleRec
open Ssz.X86_64.DeSer (dsr l_wr_r)
open Ssz.X86_64.ssz_level_root (nv stI movR)
open Ssz.X86_64.ssz_hash_tree_root (rd_over)

set_option maxRecDepth 100000
set_option maxHeartbeats 2500000

theorem writeWordOff {a : Args} {p : Val} (notCtx : ¬CtxBytes a p) :
    p.toNat < a.scratch + 112 ∨ a.scratch + 120 ≤ p.toNat := by
  unfold CtxBytes Within at notCtx
  omega

theorem CtxWords.enable {e : Env} {m : Bytes} {a : Args} {M : Mem}
    (old : CtxWords e m a 0 M) (fit : a.scratch + 144 ≤ 2 ^ 64) :
    CtxWords e m a 1 (M.writeSize .q (nv (a.scratch + 112)) 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp (disch := omega) only [rd_over, load_store]
  · exact old.nodes
  · exact old.fields
  · rfl
  · exact old.sha
  · exact old.zero
  · exact old.s0
  · exact old.s8
  · exact old.s16

open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem writeHeadObserved {X : Address → Prop} {M0 : Mem} {s0 hi : Nat} {u : Cpu} (hb : Big m a)
    (state : ZL e m a X M0 s0 hi 0x1c7 hi hi u)
    (hnc : ∀ p : Val, s0 ≤ p.toNat → p.toNat < hi → ¬CtxBytes a p) :
    ∃ tr t, SPiece e m a u t tr 2 ∧ TIn dsr e m a 0x147 1 X a.value t ∧
      (∀ p : Val, s0 ≤ p.toNat → p.toNat < hi → t.mem.read p = 0) ∧
      (∀ p : Val, ¬CtxBytes a p → t.mem.read p = u.mem.read p) ∧
      FillObs e u tr [⟨true, nv (a.scratch + 112), 8⟩] := by
  obtain ⟨s256, sfit, align⟩ := h.scr_big hb
  have room := h.room
  have dsp := h.dsp
  let i := stI .rbx 0x10 1 8
  let j := movR .r15 .r14
  have listed1 : listed dsr 0x1c7 [i] = true := by decide +kernel
  have listed2 : listed dsr 0x1cf [j] = true := by decide +kernel
  have addr : u.regs.get .rbx + 0x10 = nv (a.scratch + 112) := by rw [state.rbx, ofNat_add_lit]
  have step1 : X86.step i u =
      { u with
        mem := u.mem.writeSize .q (nv (a.scratch + 112)) 1
        rip := u.rip + BitVec.ofNat 64 8 } := by
    unfold i
    rw [stI, stImm_step u state.live, addr]
  have p1 := one_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) dsr (by simp [routines])
    0x1c7 i listed1 u state.rip state.live (h.mm_text state.mm) rfl rfl (by
      rw [show accessOf i u = [⟨true, u.regs.get .rbx + 0x10, 8⟩] from accessOf_stImm _ _ _ _ _, addr]
      intro acc ha k hk
      obtain rfl := List.mem_singleton.mp ha
      have hk8 : k < 8 := hk
      right; right
      simp only [Allowed, if_pos rfl]
      rw [← BitVec.ofNat_add]
      exact h.scr_w _ (by omega) (by omega))
    (by rw [state.rsp]; exact dsp)
  let v := X86.step i u
  have vs : v = _ := step1
  have vLive : v.ms = none := by rw [vs]; exact state.live
  have vRip : v.rip = pcOf dsr e.link 0x1cf := by
    rw [vs]
    show u.rip + _ = _
    rw [state.rip, pcOf_next]
  have vregs : v.regs = u.regs := by rw [vs]
  have vMem : Mm e m a 1 X v.mem := by
    rw [vs]
    refine ⟨state.mm.xw, state.mm.hX, ?_, ?_, state.mm.ctx.enable (by omega)⟩
    · intro p ns nx
      have no : ¬CtxBytes a p := fun h => nx (state.mm.hX p h)
      rw [store_nat_outside _ _ (by omega) _ _ (by have := writeWordOff no; omega)]
      exact state.mm.keep p ns nx
    · intro p lo hi
      have off := h.scr_off (a.scratch + 112) (by omega) (by omega)
      have off' := h.scr_off (a.scratch + 119) (by omega) (by omega)
      rw [store_nat_outside _ _ (by omega) _ _ (by omega)]
      exact state.mm.saved p lo hi
  have vz : ∀ p : Val, s0 ≤ p.toNat → p.toNat < hi → v.mem.read p = 0 := by
    intro p lo lim
    have off := writeWordOff (hnc p lo lim)
    rw [vs, store_nat_outside _ _ (by omega) _ _ (by omega)]
    exact (state.zf p).1 ⟨lo, lim⟩
  have p2 := one_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) dsr (by simp [routines])
    0x1cf j listed2 v vRip vLive (h.mm_text vMem) rfl rfl (by simp [j, movR, accessOf_movReg, safeAcc_nil])
    (by rw [vregs, state.rsp]; exact dsp)
  have step2 : X86.step j v = {v with regs := v.regs.set .r15 (v.regs.get .r14), rip := v.rip + BitVec.ofNat 64 3} :=
    movReg_step v vLive .r15 .r14 3
  have o1 : FillObs e u [(u.rip, i)] [⟨true, nv (a.scratch + 112), 8⟩] := by
    apply FillObs.one
    · rw [show accessOf i u = [⟨true, u.regs.get .rbx + 0x10, 8⟩] from accessOf_stImm _ _ _ _ _, addr]
    · rfl
  have o2 : FillObs e v [(v.rip, j)] [] :=
    .one (by simp [j, movR, accessOf_movReg]) (by rfl)
  refine ⟨_, _, p1.append p2, ?_, ?_, ?_, FillObs.append p1 p2 o1 o2⟩
  · rw [step2]
    refine ⟨vLive, by rw [vs]; exact state.df, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, vMem⟩
    · show v.rip + _ = _; rw [vRip, pcOf_next]
    · rw [Regs.get_set_ne _ _ _ _ (by decide), vregs]; exact state.rsp
    · rw [Regs.get_set_ne _ _ _ _ (by decide), vregs]; exact state.rbx
    · rw [Regs.get_set_ne _ _ _ _ (by decide), vregs]; exact state.r12
    · rw [Regs.get_set_ne _ _ _ _ (by decide), vregs]; exact state.r13
    · rw [Regs.get_set_ne _ _ _ _ (by decide), vregs]; exact state.r14
    · rw [Regs.get_set_same, vregs]; exact state.r14
    · rw [Regs.get_set_ne _ _ _ _ (by decide), vregs]; exact state.rbp
  · rw [step2]; exact vz
  · intro p no
    have off := writeWordOff no
    rw [step2]
    change v.mem.read p = _
    rw [vs, store_nat_outside _ _ (by omega) _ _ (by omega)]

theorem writeHead {X : Address → Prop} {M0 : Mem} {s0 hi : Nat} {u : Cpu} (hb : Big m a)
    (state : ZL e m a X M0 s0 hi 0x1c7 hi hi u)
    (hnc : ∀ p : Val, s0 ≤ p.toNat → p.toNat < hi → ¬CtxBytes a p) :
    ∃ tr t, SPiece e m a u t tr 2 ∧ TIn dsr e m a 0x147 1 X a.value t ∧
      (∀ p : Val, s0 ≤ p.toNat → p.toNat < hi → t.mem.read p = 0) ∧
      (∀ p : Val, ¬CtxBytes a p → t.mem.read p = u.mem.read p) := by
  obtain ⟨tr, t, run, out, zero, keep, _⟩ := h.writeHeadObserved hb state hnc
  exact ⟨tr, t, run, out, zero, keep⟩

end Setup
end Ssz.X86_64.ssz_deserialize
