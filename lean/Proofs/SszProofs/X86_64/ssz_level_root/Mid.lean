import SszProofs.X86_64.ssz_level_root.CallSRun

/-! After `ssz_subtree_root` returns: `cmpq $0, mixin(%r12)` and `je 90f`. With no mix-in
the run goes to label 90 (offset 0x80), else to the mix block (offset 0x48). -/
namespace Ssz.X86_64.ssz_level_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelRoot Ssz.Contract.L0 MerkleRec
  Ssz.Proofs.Reference Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

/-- The level bytes below the walk fields are not writable. -/
theorem level_low_not_writable (k : Nat) (hk : k < 64) : ¬writable m a (nv (a.level + k)) := by
  have lf := h.levelFits
  obtain ⟨_, _, _, _, _, _, _, hwl, hol, _, _, ⟨_, _, hsl, _⟩, _⟩ := h.entry
  intro w
  rcases w with w | w | w | w
  · unfold Within at w; rw [toNat_ofNat_lt (by omega)] at w; unfold Apart levelSize at hol; omega
  · unfold Within at w; rw [toNat_ofNat_lt (by omega)] at w; unfold Apart levelSize at hwl; omega
  · unfold walkBytes Within at w; rw [toNat_ofNat_lt (by omega)] at w; omega
  · unfold shaInput Within at w; rw [toNat_ofNat_lt (by omega)] at w; unfold Apart levelSize at hsl; omega

/-- A level word below the walk fields, read after the callee. -/
theorem level_low_u64 {f : Cpu} (hf : AfterS e m a f) (d : Nat) (hd : d + 8 ≤ 64) :
    f.mem.readSize .q (nv a.level + nv d) = nv (u64At m (a.level + d)) := by
  have lf := h.levelFits
  rw [nv_add, toNat_ofNat_lt (by omega)]
  exact u64_read_local m f.mem _ (fun j hj => by
    rw [show a.level + d + j = a.level + (d + j) by omega]
    exact hf.keep _ (h.readable_not_stack (h.within_level (d + j) (by omega)))
      (h.level_low_not_writable (d + j) (by omega)))

theorem mid {f : Cpu} (hf : AfterS e m a f) :
    ∃ tr, RPiece e m a N f {f with rip := if (L m a).mixin = 0 then pcAt e.link 0x80 else pcAt e.link 0x48, flags := Flags.sub .q (nv (L m a).mixin) 0 f.flags} tr 2 := by
  have r := h.room; have := h.big
  have lf := h.levelFits
  have dep : (e.cpu.regs.get .rsp + 8 - f.regs.get .rsp).toNat ≤ N := by rw [hf.rsp, h.depth_sp]; omega
  have rd : f.mem.readSize .q (f.regs.get .r12 + 0x30) = nv (L m a).mixin := by
    rw [hf.r12, show (0x30 : Val) = nv 48 from rfl, h.level_low_u64 hf 48 (by decide)]; rfl
  have p1 := one_piece (N := N) (Al := Allowed m a) (C := CallOk) lr member 0x40 (cmpMI .r12 0x30 0 6) l_cmp f
    hf.rip hf.live hf.text rfl rfl (by
      rw [accessOf_cmpMId]
      intro acc hacc j hj
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      simp only at hj
      right; right
      simp only [Allowed, Bool.false_eq_true, if_false]
      left
      rw [hf.r12, show (0x30 : Val) = nv 48 from rfl, nv_add, nv_add, toNat_ofNat_lt (by omega),
        toNat_ofNat_lt (by omega)]
      have w := h.within_level (48 + j) (by omega)
      rw [← Nat.add_assoc] at w; exact w) dep
  rw [cmpMId_step f hf.live, rd] at p1
  generalize hg : ({f with rip := f.rip + BitVec.ofNat 64 6, flags := Flags.sub .q (nv (L m a).mixin) 0 f.flags} : Cpu) = g at p1
  have gl : g.ms = none := by rw [← hg]; exact hf.live
  have gp : g.rip = pcAt e.link 0x46 := by rw [← hg]; show f.rip + _ = _; rw [hf.rip, pcOf_next]
  have gt : TextLoaded e.link g.mem := by rw [← hg]; exact hf.text
  have gd : (e.cpu.regs.get .rsp + 8 - g.regs.get .rsp).toNat ≤ N := by rw [← hg]; exact dep
  have ge : Cc.e.eval g.flags = decide ((L m a).mixin = 0) := by
    rw [← hg]
    show Cc.e.eval (Flags.sub .q (nv (L m a).mixin) 0 f.flags) = _
    rw [ssz_value_level.e_sub]
    have := ssz_child_level.u64_lt m (a.level + 48)
    apply decide_eq_decide.mpr
    constructor
    · intro q; exact ssz_child_level.nv_inj this (by decide) q
    · intro q; rw [show (L m a).mixin = u64At m (a.level + 48) from rfl] at q ⊢; rw [q]; rfl
  by_cases hm : (L m a).mixin = 0
  · have st : X86.step jeI g = {g with rip := pcAt e.link 0x80} := by
      rw [jeI, jcc_taken g gl .e 0x38 2 (by rw [ge]; simp [hm])
        (by rw [gp, je_target]; exact pcOf_canonical lr member e.link h.adm.valid _ (by rw [size_eq]; decide)), gp,
        je_target]
    have p2 := one_piece (N := N) (Al := Allowed m a) (C := CallOk) lr member 0x46 jeI l_je g gp gl gt rfl rfl
      (by simp [jeI, accessOf_jcc, safeAcc_nil]) gd
    rw [st] at p2
    refine ⟨_, (p1.append p2).congr ?_ rfl⟩
    rw [← hg, if_pos hm]
  · have st : X86.step jeI g = {g with rip := pcAt e.link 0x48} := by
      rw [jeI, jcc_not g gl .e 0x38 2 (by rw [ge]; simp [hm]), gp, pcOf_next]
    have p2 := one_piece (N := N) (Al := Allowed m a) (C := CallOk) lr member 0x46 jeI l_je g gp gl gt rfl rfl
      (by simp [jeI, accessOf_jcc, safeAcc_nil]) gd
    rw [st] at p2
    refine ⟨_, (p1.append p2).congr ?_ rfl⟩
    rw [← hg, if_neg hm]

end Setup

end Ssz.X86_64.ssz_level_root
