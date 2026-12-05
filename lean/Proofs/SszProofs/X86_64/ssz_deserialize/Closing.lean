import SszProofs.X86_64.ssz_deserialize.WritePass

namespace Ssz.X86_64.ssz_deserialize

open X86 Ssz.X86_64 Machine MerkleRec Ssz.Layout Ssz.Contract.Deserialize Ssz.Reference
open Ssz.X86_64.DeSer (dsr)
open Ssz.Contract.L2 (scratchNeed)
open Ssz.X86_64.ssz_hash_tree_root (movE)
open Ssz.X86_64.ssz_level_root (nv)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem smallExit {u : Cpu} (hu : Mid dsr e m a 0x2bc u) :
    ∃ tr g, SPiece e m a u g tr 1 ∧ Exit e 0x2c1 g ∧ g.regs.get .rax = 1 ∧ g.mem = u.mem := by
  have text : TextLoaded e.link u.mem := by rw [hu.mem]; exact h.keep0_text h.keep0_M1
  have p := one_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) dsr (by simp [routines]) 0x2bc movE l_err1 u hu.rip
    hu.live text rfl rfl (by simp [movE, accessOf_movImmD, safeAcc_nil]) (by rw [hu.rsp]; exact h.dsp)
  have st : X86.step movE u = {u with regs := u.regs.set .rax ((1 : Val) &&& Size.d.mask &&& Size.d.mask), rip := u.rip + BitVec.ofNat 64 5} :=
    ssz_get_generalized_index.movImmD_step u hu.live .rax 1 5
  have one : ((1 : Val) &&& Size.d.mask &&& Size.d.mask) = 1 := by decide
  rw [st, one] at p
  refine ⟨_, _, p, ⟨hu.live, text, hu.df, ?_, ?_, ?_⟩, ?_, rfl⟩
  · show u.rip + _ = _
    rw [hu.rip, pcOf_next]
  · show (u.regs.set .rax _).get .rsp = _
    rw [Regs.get_set_ne _ _ _ _ (by decide)]
    exact hu.rsp
  · rw [show ({u with regs := u.regs.set .rax 1, rip := u.rip + BitVec.ofNat 64 5} : Cpu).mem = u.mem from rfl,
      hu.mem]
    exact fun _ _ _ => rfl
  · change (u.regs.set .rax 1).get .rax = 1
    rw [Regs.get_set_same]

private theorem memKeep {X : Address → Prop} {M : Mem} (hm : Mm e m a 0 X M) :
    ∀ p, ¬stack e p → ¬writable m a p → M.read p = m p :=
  fun p ns nw => hm.keep p ns (fun hp => nw (hm.xw p hp))

set_option maxHeartbeats 1000000 in
theorem toExit :
    ∃ tr g n, n ≤ 242 + 2 * 2 ^ (72 * 23) + 7 * valueExtent m a ∧
      SPiece e m a e.cpu g tr n ∧ Exit e 0x2c1 g ∧
      result m a (g.regs.get .rax).toNat g.mem.read ∧
      (∀ p, ¬stack e p → ¬writable m a p → g.mem.read p = m p) := by
  obtain ⟨_, u, start, hu⟩ := h.head hcode
  have scr : scratchNeed m a.type = (rootNode m a.type).scratch := rfl
  by_cases hs : scratchSize m a.scratch < (rootNode m a.type).scratch
  · rw [if_pos hs] at hu
    obtain ⟨_, g, run, out, ax, gm⟩ := h.smallExit hu
    refine ⟨_, g, _, by omega, start.append run, out, ?_, ?_⟩
    · unfold result
      rw [scr, if_pos hs, ax]
      rfl
    · intro p ns _
      rw [gm, hu.mem, h.keep0_M1 p ns, h.adm.memory]
  · rw [if_neg hs] at hu
    have big : Big m a := hs
    obtain ⟨_, c, crun, hc⟩ := h.ctx_part dcode hu big
    obtain ⟨_, d, drun, hd⟩ := h.zero_piece (by simp [routines]) l_zero15_r hc big
    obtain ⟨_, z, k, kb, zrun, hz⟩ := h.measureTop hd big
    have first := ((start.append crun).append drun).append zrun
    rcases hz with ⟨code, code64, nz, err, ex⟩ | ⟨st, size, ok, size64, zs⟩
    · have link := Ssz.Proofs.Reference.DecodeStores.topComposes m a.type 0 (startOf m a) (countOf m a)
        h.desc_valid (encodingFits h.entry)
      have href : reference m a = .error code := by
        unfold reference
        exact (link.1 code).mpr err
      refine ⟨_, z, _, by omega, first, ex.bad nz, ?_, h.memKeep ex.mm⟩
      unfold result
      rw [scr, if_neg hs, href, ex.rax, toNat_ofNat_lt code64]
    · by_cases hv : (rootNode m a.type).sszSize = 0
      · have nctx (j : Nat) (hj : j < 8) : ¬CtxBytes a (nv (a.value + j)) := by
          have v8 := (h.val8 hv).1
          have hs8 := h.entry.2.2.2.2.1 hv
          have va := h.entry.2.2.2.2.2.2.1
          have ve := (h.val8 hv).2
          rw [ve] at va
          unfold Apart at va
          have jn : (nv (a.value + j)).toNat = a.value + j := toNat_ofNat_lt (by omega)
          have sf := h.scratch_fits
          obtain ⟨sb, _, _⟩ := h.scr_big big
          unfold CtxBytes Within
          rw [jn]
          omega
        by_cases room : u64At m a.value < size
        · obtain ⟨_, w, wrun, ws⟩ := h.sc_small zs big hv nctx size64 room
          obtain ⟨_, g, run, out, ax, gm⟩ := h.err1Mem ws
          obtain ⟨v, _, href, _⟩ := measureToWrite h.entry ok
          refine ⟨_, g, _, by omega, (first.append wrun).append run, out, ?_, ?_⟩
          · unfold result
            rw [scr, if_neg hs, href]
            change (if (root m a).sszSize = 0 ∧ u64At m a.value < size then
              (g.regs.get .rax).toNat = Status.BUFFER_TOO_SMALL else _)
            rw [if_pos (show (root m a).sszSize = 0 ∧ u64At m a.value < size from ⟨hv, room⟩), ax]
            rfl
          · rw [gm]
            exact h.memKeep ws.mm
        · obtain ⟨_, w, wrun, ws⟩ := h.sc_big zs big hv nctx size64 room
          have ws' : ZE e m a (CtxBytes a) (if (root m a).sszSize = 0 then a.value + 8 else a.value) size w := by
            rw [if_pos (show (root m a).sszSize = 0 from hv)]
            exact ws
          obtain ⟨_, g, n, nb, run, out, res, keep⟩ := h.writePass big ok (fun _ => Nat.le_of_not_gt room) ws'
          exact ⟨_, g, _, by omega, (first.append wrun).append run, out, res, keep⟩
      · obtain ⟨_, w, wrun, ws⟩ := h.sc_fixed zs big hv
        have ws' : ZE e m a (CtxBytes a) (if (root m a).sszSize = 0 then a.value + 8 else a.value) size w := by
          rw [if_neg (show (root m a).sszSize ≠ 0 from hv)]
          exact ws
        obtain ⟨_, g, n, nb, run, out, res, keep⟩ := h.writePass big ok (fun z => (hv z).elim) ws'
        exact ⟨_, g, _, by omega, (first.append wrun).append run, out, res, keep⟩

end Setup
end Ssz.X86_64.ssz_deserialize
