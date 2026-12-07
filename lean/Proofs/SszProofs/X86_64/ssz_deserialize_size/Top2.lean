import SszProofs.X86_64.ssz_deserialize_size.Top

/-! DE_TOP, first part as pieces: `xor %r15d, %r15d`, then `topT` and `je`. -/
namespace Ssz.X86_64.DeSer
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 Ssz.Contract.DeserializeSize MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI)
open Ssz.X86_64.ssz_hash_tree_root (rd_over u64_of_read read_same)

/-- A DE_TOP at offset `0x8b + o` of `r`: the listed blocks and the `je` target. -/
structure TopSite (r : Routine) (o : Nat) where
  member : r ∈ routines
  l_top : listed r (0x8b + o) topT = true
  l_je : listed r (0xbd + o) [jcc8 .e 0x64] = true
  var_lt : 0x123 + o < r.bytes.size
  je_t : BitVec.ofNat 64 (r.offset + (0xbd + o)) + BitVec.ofNat 64 2 + 0x64 = BitVec.ofNat 64 (r.offset + (0x123 + o))

theorem l_zero15_s : listed dsz 0x88 [zeroR15] = true := by decide +kernel
theorem l_topT_s : listed dsz 0x8b topT = true := by decide +kernel

def topSite : TopSite dsz 0 where
  member := by simp [routines]
  l_top := l_topT_s
  l_je := l_je_s
  var_lt := by decide +kernel
  je_t := by decide

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem mm_text {wr : Nat} {X : Address → Prop} {M : Mem} (hM : Mm e m a wr X M) : TextLoaded e.link M :=
  h.adm.loaded.text.frame (fun p hp => by
    have cd : code e.link p := Or.inl hp
    rw [hM.keep p (h.code_not_stack cd) (fun x => h.adm.dataApart p (hM.xw p x) cd), h.adm.memory])

theorem hdr_word {wr : Nat} {X : Address → Prop} {M : Mem} (hM : Mm e m a wr X M) (k : Nat) (hk : k = 8 ∨ k = 16) :
    M.readSize .q (nv (a.serialized + k)) = nv (u64At m (a.serialized + k)) := by
  obtain ⟨c1, c2, c3⟩ := h.hdrOk
  apply h.u64_mm hM
  intro j hj
  have hv : (nv (a.serialized + k + j)).toNat = a.serialized + k + j := toNat_ofNat_lt (by omega)
  refine ⟨fun st => h.readable_not_stack (p := nv (a.serialized + k + j)) (Or.inr (Or.inl ?_)) st,
    fun x => h.ser_nw (p := nv (a.serialized + k + j)) ?_ (hM.xw _ x)⟩
  · unfold Within; rw [hv]; omega
  · rw [hv]; omega

theorem root_word {wr : Nat} {X : Address → Prop} {M : Mem} (hM : Mm e m a wr X M) (k : Nat) (hk : k ≤ 64) :
    M.readSize .q (nv (rootAddr m a + k)) = nv (u64At m (rootAddr m a + k)) := by
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  apply h.u64_mm hM
  intro j hj
  have hv : (nv (rootAddr m a + k + j)).toNat = rootAddr m a + k + j := toNat_ofNat_lt (by omega)
  refine ⟨fun st => h.readable_not_stack (p := nv (rootAddr m a + k + j)) (h.desc_r _ (by omega) (by omega)) st,
    fun x => h.desc_nw (p := nv (rootAddr m a + k + j)) ?_ (hM.xw _ x)⟩
  rw [hv]; omega

/-- The first instruction of the first DE_TOP: `r15 := 0`. -/
theorem zero_piece {r : Routine} (hm : r ∈ routines) (l : listed r 0x88 [zeroR15] = true) {u : Cpu}
    (hu : AtC r e m a u) (hb : Big m a) :
    ∃ tr w, SPiece e m a u w tr 1 ∧ TIn r e m a 0 0 (CtxBytes a) 0 w := by
  have mm := h.atc_mm hu hb
  have p := one_piece (N := 4000) (Al := Allowed e m a) (C := CallOk) r hm 0x88 zeroR15 l u hu.rip hu.live
    (h.mm_text mm) rfl rfl (by simp [zeroR15, accessOf_binRegReg, safeAcc_nil]) (by rw [hu.rsp]; exact h.dsp)
  have st := zeroD_step u hu.live .r15 3
  generalize hw : X86.step zeroR15 u = w at p
  rw [show X86.step zeroR15 u = _ from st] at hw
  have gr (g : GPR) (hg : g ≠ .r15) : w.regs.get g = u.regs.get g := by
    rw [← hw]; show (u.regs.set .r15 0).get g = _; rw [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have l1 : w.ms = none := by rw [← hw]; exact hu.live
  have d1 : w.flags.df = false := by
    rw [← hw]; show (Flags.logic .d 0 _ u.flags).df = false
    rw [Ssz.X86_64.df_logic]; exact hu.df
  have p1 : w.rip = pcOf r e.link (0x8b + 0) := by
    rw [← hw]; show u.rip + _ = _; rw [hu.rip, pcOf_next]
  have r15 : w.regs.get .r15 = nv 0 := by
    rw [← hw]; show (u.regs.set .r15 0).get .r15 = _; rw [Regs.get_set_same]; rfl
  have mw : Mm e m a 0 (CtxBytes a) w.mem := by
    have : w.mem = u.mem := by rw [← hw]
    rw [this]; exact h.atc_mm hu hb
  exact ⟨_, w, p, ⟨l1, d1, p1, by rw [gr _ (by decide), hu.rsp], by rw [gr _ (by decide), hu.rbx],
    by rw [gr _ (by decide), hu.r12], by rw [gr _ (by decide), hu.r13], by rw [gr _ (by decide), hu.r14], r15,
    by rw [gr _ (by decide), hu.rbp], mw⟩⟩

end Setup

end Ssz.X86_64.DeSer
