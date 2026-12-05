import SszProofs.X86_64.ssz_decode_value.PathD1

/-! Group (d), label 30 on x86-64, the branch at 390 and the call setup.

- `Setup.reach_df`: every reached state has the direction flag clear.
- `Setup.d_other`: kind not a container: 390 `jne 486` to label 31 (`J486P`).
- `Setup.d_cont`: container: 390 falls to 392.
- `Setup.d_setup`: 392 to 435 (11 steps): the child slot `(c, c, nested, scope)` at `SP`
  (`c` the cursor's `next`, also in the local 0x48) and the four arguments: `CallAt` at
  436 for the `contPart` child. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt PartAt)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)
open Crypto.ARM64.Imported (DataAccess)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem reach_df {v : Cpu} {n : Nat} (R : Reach e m a v n) : v.flags.df = false := by
  obtain ⟨_, P⟩ := R; rw [P.run.df]; exact h.adm.direction

/-- Label 30, a part that is not a container: to label 31. -/
theorem d_other {SB : Bytes → Args → Nat} {u : Cpu} {n r b : Nat} {stp : DState} (hr : Reach e m a u n)
    (hn : n ≤ 64) (hc : Core e m a u) (pc : u.rip = pcOf dv e.link 387)
    (hp : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp)
    (r14 : u.regs.get .r14 = nv r) (r15 : u.regs.get .r15 = nv b) (rbp : u.regs.get .rbp = nv (scope m a))
    (cur : CurAt e m a u stp) (hk : (nd m a).kind ≠ kindContainer) (j486 : J486P SB e m a) : Fin SB e m a := by
  obtain ⟨tr, s, P, l, rp, hm, hg, hx, hf⟩ := h.d_head hc pc
  have hold : Cc.ne.eval s.flags = true := by
    rw [hf]; simp only [Bool.not_eq_true', decide_eq_false_iff_not]
    intro c; apply hk; exact (nv_eq_lit (kind_lt m a) (by decide)).mp c
  have pj := jcc_taken_piece (m := m) (a := a) 396 .ne 0x5e#64 2 i396_l 492 (by decide) (by rw [offset_eq]; rfl)
    s rp l (by rw [hm]; exact hc.fr.text) hold (by rw [hg _ (by decide), hc.fr.rsp]; exact h.dsp) h.adm.valid
  have R := (hr.append P).append pj
  have df := h.reach_df R
  refine j486 _ _ r b stp R (by omega)
    (Core.same hc hm l df (hg _ (by decide)) (hg _ (by decide)) (hg _ (by decide)) (hg _ (by decide))) rfl hp hk
    (by show s.regs.get .r14 = _; rw [hg _ (by decide)]; exact r14)
    (by show s.regs.get .r15 = _; rw [hg _ (by decide)]; exact r15)
    (by show s.regs.get .rbp = _; rw [hg _ (by decide)]; exact rbp)
    hx (CurAt.same cur hm)

/-- Label 30, a container: 390 falls to 392. -/
theorem d_cont {u : Cpu} {n : Nat} (hr : Reach e m a u n) (hc : Core e m a u) (pc : u.rip = pcOf dv e.link 387)
    (hk : (nd m a).kind = kindContainer) :
    ∃ s, Reach e m a s (n + 3) ∧ Core e m a s ∧ s.rip = pcOf dv e.link 398 ∧ s.mem = u.mem ∧
      (∀ g, g ≠ .rcx → s.regs.get g = u.regs.get g) := by
  obtain ⟨tr, s, P, l, rp, hm, hg, hx, hf⟩ := h.d_head hc pc
  have hold : Cc.ne.eval s.flags = false := by
    rw [hf, (nv_eq_lit (kind_lt m a) (by decide)).mpr hk]; rfl
  have pf := jcc_fall_piece (m := m) (a := a) 396 .ne 0x5e#64 2 i396_l s rp l (by rw [hm]; exact hc.fr.text) hold
    (by rw [hg _ (by decide), hc.fr.rsp]; exact h.dsp)
  have R := (hr.append P).append pf
  have df := h.reach_df R
  exact ⟨_, R, Core.same hc hm l df (hg _ (by decide)) (hg _ (by decide)) (hg _ (by decide)) (hg _ (by decide)),
    rfl, hm, fun g hg' => hg g hg'⟩

theorem cur8' : nv a.cursor + 0x8#64 = nv (a.cursor + 8) := by rw [← BitVec.ofNat_add]

/-- An 8-byte store to the frame at `SP + d` (`d + 8 ≤ 0x20` or `0x48 ≤ d`, `d + 8 ≤ 0x78`): the
facts of a label survive. -/
theorem frame_store {u v : Cpu} (d : Nat) (hd : d + 8 ≤ 0x20 ∨ 0x48 ≤ d ∧ d + 8 ≤ 0x78) (w : Val)
    (hv : v.mem = u.mem.writeSize .q (nv (rE e - 168 + d)) w) :
    (∀ q, ¬stack e q → v.mem.read q = u.mem.read q) ∧
      (∀ c, c + 8 ≤ 176 → (c + 8 ≤ d ∨ d + 8 ≤ c) →
        v.mem.readSize .q (nv (rE e - 168 + c)) = u.mem.readSize .q (nv (rE e - 168 + c))) ∧
      v.mem.readSize .q (nv (rE e - 168 + d)) = w ∧
      (∀ q : Address, rE e - 48 ≤ q.toNat → v.mem.read q = u.mem.read q) := by
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  rw [hv]
  refine ⟨fun q ns => store_nat_outside _ _ (by omega) _ _ ?_, fun c hc hap => read_other _ _ _ (by omega)
    (by omega) (by omega) _, load_store _ _ _, fun q hq => store_nat_outside _ _ (by omega) _ _ (by omega)⟩
  by_contra c0
  apply ns
  have : q = nv q.toNat := by simp
  rw [this]; exact h.stack_nat _ (by omega) (by omega)

/-- The facts of every label survive a step that keeps the locals `0x20` to `0x47`, the saved
registers and the text. -/
theorem core_keep {u v : Cpu} (c : Core e m a u) (live : v.ms = none) (df : v.flags.df = false)
    (rsp : v.regs.get .rsp = u.regs.get .rsp) (r13 : v.regs.get .r13 = u.regs.get .r13)
    (rbx : v.regs.get .rbx = u.regs.get .rbx) (r12 : v.regs.get .r12 = u.regs.get .r12)
    (text' : TextLoaded e.link v.mem)
    (loc : ∀ c, c = 0x20 ∨ c = 0x28 ∨ c = 0x30 ∨ c = 0x38 ∨ c = 0x40 →
      v.mem.readSize .q (nv (rE e - 168 + c)) = u.mem.readSize .q (nv (rE e - 168 + c)))
    (hi : ∀ q : Address, rE e - 48 ≤ q.toNat → q.toNat < rE e + 8 → v.mem.read q = u.mem.read q) :
    Core e m a v := by
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  obtain ⟨⟨_, _, _, crsp, cr13, sv, p0, n0⟩, crbx, cr12, sp, sf, sk⟩ := c
  have L : ∀ c, c = 0x20 ∨ c = 0x28 ∨ c = 0x30 ∨ c = 0x38 ∨ c = 0x40 →
      v.mem.readSize .q (SP e + BitVec.ofNat 64 c) = u.mem.readSize .q (SP e + BitVec.ofNat 64 c) := by
    intro c hc; rw [h.sp_add]; exact loc c hc
  refine ⟨⟨live, text', df,
    by rw [rsp]; exact crsp, by rw [r13]; exact cr13, fun p lo hi' => by rw [hi p (by omega) (by omega)]; exact sv p lo hi',
    ?_, ?_⟩, by rw [rbx]; exact crbx, by rw [r12]; exact cr12, ?_, ?_, ?_⟩
  · show v.mem.readSize .q (SP e + BitVec.ofNat 64 0x20) = _; rw [L _ (by simp)]; exact p0
  · show v.mem.readSize .q (SP e + BitVec.ofNat 64 0x28) = _; rw [L _ (by simp)]; exact n0
  · show v.mem.readSize .q (SP e + BitVec.ofNat 64 0x30) = _; rw [L _ (by simp)]; exact sp
  · show v.mem.readSize .q (SP e + BitVec.ofNat 64 0x38) = _; rw [L _ (by simp)]; exact sf
  · show v.mem.readSize .q (SP e + BitVec.ofNat 64 0x40) = _; rw [L _ (by simp)]; exact sk

end Setup

end Ssz.X86_64.ssz_decode_value
