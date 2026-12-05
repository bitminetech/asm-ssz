import SszProofs.X86_64.ssz_encode_value.PubC4

/-! Public trace of the container, part 5: the calls of pass 1 and pass 2 (with `TwoCall`). -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.X86_64.MerkleRec (SameObs SameEnv SameRun)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody fixedPre fixedStep varBefore varPre varStep fieldSlot ChildOk EncCall)
open Crypto.ARM64.Imported (DataAccess)
set_option maxHeartbeats 16000000

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- The step to the next field after a variable field's call in pass 2 (offsets 661 and 666). -/
theorem pc_tail2 {v k : Nat} {u f : Cpu} (V : MidF e m a u v k) {cb : ByteArray} (hbf : Base e m a f)
    (frip : f.rip = pcAt e.link 661)
    (lf : ∀ d, 24 ≤ d → d + 8 ≤ 144 → u64At f.mem.read (R e - 136 + d) = u64At u.mem.read (R e - 136 + d))
    (rg : ∀ g ∈ calleeSaved, f.regs.get g = u.regs.get g)
    (fout : OutH m a f.mem (varPre (cw m a) v (FS m a) k .empty ++ cb) (holes2 (FS m a) (k + 1)))
    (hroom : (varPre (cw m a) v (FS m a) k .empty ++ cb).size ≤ encodedLength m a)
    (succ : varBefore (cw m a) v (FS m a) (k + 1) .empty = varPre (cw m a) v (FS m a) k .empty ++ cb) :
    PathOk e m a pG4 f ∧ Base e m a (runPath pG4 f) ∧ (runPath pG4 f).rip = pcAt e.link 666 ∧
      ∃ tr t, Piece e m a f t tr (pG4.length + 1) ∧ LoopF2 e m a t v (k + 1) := by
  have r0 := h.rR
  have dsp := h.depth_sub 136 (by decide)
  have I56 : f.mem.readSize .q (nv (R e - 136 + 56)) = nv k := by
    rw [h.local_read _ 56 (by decide), lf 56 (by decide) (by decide), V.idx]
  have pB : PathOk e m a pG4 f := by
    simp only [pG4]
    ev_path [hbf.live, frip, hbf.rsp, SP, dsp, I56, h.text_of hbf.mem, Acc.incM]
    exact safeAcc_append (h.safe_frame false 56 8 (by decide)) (h.safe_frame true 56 8 (by decide))
  obtain ⟨trB, qB⟩ := path_piece _ f l_pG4 pB
  set uc2 := runPath pG4 f with huc2
  set M2 := f.mem.writeSize .q (nv (R e - 136 + 56)) (nv (k + 1)) with hM2
  have fc : uc2.rip = pcAt e.link 666 ∧ uc2.mem = M2 ∧ uc2.regs = f.regs ∧ uc2.ms = none ∧ uc2.flags.df = false := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pG4, huc2, hbf.live, frip, hbf.rsp, SP, I56, hbf.df, df_inc]
    all_goals rfl
  have ok2 : MemOK e m a M2 := h.memOK_store hbf.mem 56 (by decide) _
  have hbc : Base e m a uc2 := ⟨fc.2.2.2.1, fc.2.2.2.2, by rw [fc.2.2.1]; exact hbf.rsp,
    by rw [fc.2.2.1]; exact hbf.rbx, by rw [fc.2.2.1]; exact hbf.r12, by rw [fc.2.2.1]; exact hbf.r13,
    by rw [fc.2.1]; exact ok2, by rw [fc.2.1, hM2, h.local_other _ 56 32 (by omega) (by omega) (by omega)]; exact hbf.kind,
      by rw [fc.2.1, hM2, h.local_other _ 56 72 (by omega) (by omega) (by omega)]; exact hbf.saved⟩
  have pE := h.jmp_base hbc 666 0xffffffffffffff6f 5 l_666 526 (by decide) (by rw [ev_offset]; decide) fc.1
  have rg' : ∀ g ∈ calleeSaved, uc2.regs.get g = u.regs.get g := fun g hg => by
    rw [fc.2.2.1, rg g hg]
  have lo : ∀ d, 24 ≤ d → d + 8 ≤ 144 → (d + 8 ≤ 56 ∨ 64 ≤ d) →
      u64At uc2.mem.read (R e - 136 + d) = u64At u.mem.read (R e - 136 + d) := by
    intro d d1 hd hn
    rw [fc.2.1, hM2, h.local_other _ 56 d (by omega) hd (by omega), lf d d1 hd]
  have cl : (FS m a).length < 2 ^ 64 := by rw [← V.cnt]; exact u64_lt _ _
  refine ⟨pB, hbc, fc.1, _, _, qB.append pE, ⟨hbc.rip _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, by have := V.hk; omega⟩⟩
  · show uc2.regs.get .rbp = _; rw [rg' _ (by simp [calleeSaved])]; exact V.rbp
  · show uc2.regs.get .r14 = _; rw [rg' _ (by simp [calleeSaved])]; exact V.r14
  · show u64At uc2.mem.read _ = _; rw [lo 40 (by decide) (by decide) (by decide)]; exact V.cnt
  · show u64At uc2.mem.read _ = _
    rw [fc.2.1, hM2, h.local_same _ 56 (by decide), nv_toNat (by have := V.hk; omega)]
  · show u64At uc2.mem.read _ = _; rw [lo 64 (by decide) (by decide) (by decide)]; exact V.start
  · show OutH m a uc2.mem _ _
    rw [succ, fc.2.1, hM2]
    exact h.outH_frameX fout hroom _ (by omega) (by omega) _

end Setup

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- Pass 1 for a fixed field `k`: the call and the step to the next field. -/
theorem pc_two_f1fixed (hc : TwoCall) (P : Pr e₁ e₂ m₁ m₂ a) (ihp : ChildPub m₁ a) {v k : Nat}
    (hbd : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .fields v)
    {u₁ u₂ : Cpu} (L₁ : LoopF1 e₁ m₁ a u₁ v k) (L₂ : LoopF1 e₂ m₂ a u₂ v k) (hk₁ : k < (FS m₁ a).length)
    (hk₂ : k < (FS m₂ a).length) (hv₁ : fieldVariable ((FS m₁ a)[k]'hk₁) = false)
    (hpre : fixedPre (cw m₂ a) v (FS m₂ a) k .empty = fixedPre (cw m₁ a) v (FS m₁ a) k .empty) :
    ∃ t₁ t₂, Two e₁ e₂ u₁ t₁ u₂ t₂ ∧ LoopF1 e₁ m₁ a t₁ v (k + 1) ∧ LoopF1 e₂ m₂ a t₂ v (k + 1) ∧
      fixedPre (cw m₂ a) v (FS m₂ a) (k + 1) .empty = fixedPre (cw m₁ a) v (FS m₁ a) (k + 1) .empty := by
  have hbd₂ := P.bodyEq hbd
  have e1 := P.fieldEq hbd hk₁ hk₂
  have hv₂ : fieldVariable ((FS m₂ a)[k]'hk₂) = false := by rw [e1]; exact hv₁
  obtain ⟨s₁, s₂, Tt, ⟨hb₁, rip₁, mem₁, rcx₁, rg₁⟩, ⟨hb₂, rip₂, mem₂, rcx₂, rg₂⟩⟩ := pc_two_f1test P hbd L₁ L₂ hk₁ hk₂
  rw [hv₁] at rip₁
  rw [hv₂] at rip₂
  simp only [Bool.false_eq_true, if_false] at rip₁ rip₂
  have olen₁ := P.h₁.fixed_le_w0 hbd k
  have olen₂ := P.h₂.fixed_le_w0 hbd₂ k
  obtain ⟨t₁, t₂, Ts, ⟨atc₁, sv₁, lc₁⟩, ⟨atc₂, sv₂, lc₂⟩⟩ := pc_two_slot P (S := 449) (Or.inl rfl) hbd hk₁ hk₂ hb₁ hb₂
    rip₁ rip₂ rcx₁ rcx₂ (by rw [rg₁ _ (by decide) (by decide)]; exact L₁.r14)
    (by rw [rg₂ _ (by decide) (by decide)]; exact L₂.r14) (by rw [mem₁]; exact L₁.out) (by rw [mem₂]; exact L₂.out)
    olen₁ olen₂
  have pc₁ : PCall m₁ a ((FS m₁ a)[k]'hk₁).node (fieldSlot v ((FS m₁ a)[k]'hk₁)) (fixedPre (cw m₁ a) v (FS m₁ a) k .empty) :=
    .fieldFixed hbd hk₁ hv₁
  have pc₂ : PCall m₂ a ((FS m₂ a)[k]'hk₂).node (fieldSlot v ((FS m₂ a)[k]'hk₂)) (fixedPre (cw m₂ a) v (FS m₂ a) k .empty) :=
    .fieldFixed hbd₂ hk₂ hv₂
  rw [e1, hpre] at pc₂
  rw [e1, hpre, P.fsEq hbd] at atc₂
  obtain ⟨f₁, f₂, cb, ok, Tcall, co₁, co₂⟩ := hc e₁ e₂ m₁ m₂ a P ihp t₁ t₂ (449 + 47) _ _ _ _ (Or.inl rfl) atc₁ atc₂
    pc₁ pc₂
  obtain ⟨hcb₁, hwo₁, hfx₁, hwalk₁, hroom₁, hlv₁, elen₁, aft₁, okc₁, rfc₁⟩ := co₁
  obtain ⟨hcb₂, hwo₂, hfx₂, hwalk₂, hroom₂, hlv₂, elen₂, aft₂, okc₂, rfc₂⟩ := co₂
  have hok : ok = true := hfx₁ (P.h₁.field_fixed_sz hbd hk₁ hv₁)
  subst hok
  obtain ⟨g₁, g₂, Tchk, ⟨gb₁, gm₁, gr₁, grip₁⟩, ⟨gb₂, gm₂, gr₂, grip₂⟩⟩ :=
    pc_two_check P (J := 449 + 47) (Or.inl rfl) aft₁.base aft₂.base aft₁.rip aft₂.rip
  rw [(okc₁ rfl).1, if_pos rfl] at grip₁
  rw [(okc₂ rfl).1, if_pos rfl] at grip₂
  have frip₁ : g₁.rip = pcAt e₁.link 510 := by rw [grip₁]; rfl
  have frip₂ : g₂.rip = pcAt e₂.link 510 := by rw [grip₂]; rfl
  have succ₁ : fixedPre (cw m₁ a) v (FS m₁ a) (k + 1) .empty = fixedPre (cw m₁ a) v (FS m₁ a) k .empty ++ cb := by
    rw [fixed_succ _ _ _ _ hk₁]; unfold fixedStep; rw [if_neg (by rw [hv₁]; decide)]; exact hwalk₁
  have succ₂ : fixedPre (cw m₂ a) v (FS m₂ a) (k + 1) .empty = fixedPre (cw m₂ a) v (FS m₂ a) k .empty ++ cb := by
    rw [fixed_succ _ _ _ _ hk₂]; unfold fixedStep; rw [if_neg (by rw [hv₂]; decide), e1, hpre]; exact hwalk₂
  have lf₁ : ∀ d, 24 ≤ d → d + 8 ≤ 144 → u64At g₁.mem.read (R e₁ - 136 + d) = u64At u₁.mem.read (R e₁ - 136 + d) :=
    fun d d1 d2 => by rw [gm₁, aft₁.locals d d2, lc₁ d d1 d2, mem₁]
  have lf₂ : ∀ d, 24 ≤ d → d + 8 ≤ 144 → u64At g₂.mem.read (R e₂ - 136 + d) = u64At u₂.mem.read (R e₂ - 136 + d) :=
    fun d d1 d2 => by rw [gm₂, aft₂.locals d d2, lc₂ d d1 d2, mem₂]
  have rgg₁ : ∀ g ∈ calleeSaved, g₁.regs.get g = u₁.regs.get g := fun g hg => by
    have n1 : g ≠ .rax := by rintro rfl; simp [calleeSaved] at hg
    have n2 : g ≠ .rcx := by rintro rfl; simp [calleeSaved] at hg
    rw [gr₁, aft₁.saved g hg, sv₁ g hg, rg₁ g n1 n2]
  have rgg₂ : ∀ g ∈ calleeSaved, g₂.regs.get g = u₂.regs.get g := fun g hg => by
    have n1 : g ≠ .rax := by rintro rfl; simp [calleeSaved] at hg
    have n2 : g ≠ .rcx := by rintro rfl; simp [calleeSaved] at hg
    rw [gr₂, aft₂.saved g hg, sv₂ g hg, rg₂ g n1 n2]
  obtain ⟨pk₁, bt₁, rt₁, o₁⟩ := P.h₁.pc_tail1 L₁ hk₁ hv₁ gb₁ frip₁ lf₁ rgg₁ (by rw [gm₁]; exact (okc₁ rfl).2)
    (by rw [ByteArray.size_append]; exact hroom₁) succ₁
  obtain ⟨pk₂, bt₂, rt₂, o₂⟩ := P.h₂.pc_tail1 L₂ hk₂ hv₂ gb₂ frip₂ lf₂ rgg₂
    (by rw [hpre, P.fsEq hbd, gm₂]; exact (okc₂ rfl).2) (by rw [hpre, ByteArray.size_append]; exact hroom₂) succ₂
  have pa : PathAcc pF5 g₁ g₂ := by
    ev_path [PathAcc, pF5, gb₁.live, gb₂.live, gb₁.rsp, gb₂.rsp, P.cR, P.cSP, SP]
  have Tl := (pc_path P.E pF5 g₁ g₂ l_pF5 pk₁ pk₂ pa).append
    (pc_jmp P.E 515 0xffffffffffffff96 2 l_515 411 (by decide) (by rw [ev_offset]; decide) rt₁ rt₂ bt₁.live bt₂.live
      (P.h₁.text_of bt₁.mem) (P.h₂.text_of bt₂.mem) P.h₁.adm.valid P.h₂.adm.valid)
  obtain ⟨Tl, c₁, c₂⟩ := pc_lift (C₁ := fun t => LoopF1 e₁ m₁ a t v (k + 1)) (C₂ := fun t => LoopF1 e₂ m₂ a t v (k + 1))
    Tl o₁ o₂
  exact ⟨_, _, ((Tt.append Ts).two.append Tcall).append ((Tchk.append Tl).two), c₁, c₂, by rw [succ₂, succ₁, hpre]⟩

/-- The conclusion of the call of pass 2 for a variable field, as in the one-run `f2_call`. -/
def PcCallC (e : Env) (m : Bytes) (a : Args) (v k : Nat) (hk : k < (FS m a).length) (cb : ByteArray) (ok : Bool)
    (t : Cpu) : Prop :=
  ChildOk (D m a) m ((FS m a)[k]'hk).node (fieldSlot v ((FS m a)[k]'hk)) cb ok ∧
    varBefore (cw m a) v (FS m a) (k + 1) .empty = varPre (cw m a) v (FS m a) k .empty ++ cb ∧
    (varBefore (cw m a) v (FS m a) (k + 1) .empty).size = (varBefore (cw m a) v (FS m a) k .empty).size + cb.size ∧
    ((ok = true ∧ LoopF2 e m a t v (k + 1)) ∨ (ok = false ∧ Refused e m a t 31))

set_option maxHeartbeats 32000000 in
/-- Pass 2 for a variable field `k`, from offset 600: the call, and the next index or the refusal. -/
theorem pc_two_f2call (hc : TwoCall) (P : Pr e₁ e₂ m₁ m₂ a) (ihp : ChildPub m₁ a) {v k : Nat}
    (hbd : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .fields v)
    (hk₁ : k < (FS m₁ a).length) (hk₂ : k < (FS m₂ a).length) (hv₁ : fieldVariable ((FS m₁ a)[k]'hk₁) = true)
    {u₁ u₂ : Cpu} (V₁ : MidF e₁ m₁ a u₁ v k) (V₂ : MidF e₂ m₂ a u₂ v k)
    (hpre : varBefore (cw m₂ a) v (FS m₂ a) k .empty = varBefore (cw m₁ a) v (FS m₁ a) k .empty) :
    ∃ t₁ t₂ cb ok, Two e₁ e₂ u₁ t₁ u₂ t₂ ∧ PcCallC e₁ m₁ a v k hk₁ cb ok t₁ ∧ PcCallC e₂ m₂ a v k hk₂ cb ok t₂ := by
  have hbd₂ := P.bodyEq hbd
  have e1 := P.fieldEq hbd hk₁ hk₂
  have hv₂ : fieldVariable ((FS m₂ a)[k]'hk₂) = true := by rw [e1]; exact hv₁
  obtain ⟨o64₁, hat₁⟩ := P.h₁.pc_o64 hbd hk₁ hv₁
  obtain ⟨o64₂, hat₂⟩ := P.h₂.pc_o64 hbd₂ hk₂ hv₂
  have hp₁ := var_pre_eq (cw m₁ a) v (FS m₁ a) k hk₁
  have hp₂ := var_pre_eq (cw m₂ a) v (FS m₂ a) k hk₂
  have psz₁ : (varPre (cw m₁ a) v (FS m₁ a) k .empty).size = (varBefore (cw m₁ a) v (FS m₁ a) k .empty).size := by
    rw [hp₁]; exact Ssz.Proofs.Reference.CallSite.EncodeChild.patch_size_eq _ _ _ hat₁
  have psz₂ : (varPre (cw m₂ a) v (FS m₂ a) k .empty).size = (varBefore (cw m₂ a) v (FS m₂ a) k .empty).size := by
    rw [hp₂]; exact Ssz.Proofs.Reference.CallSite.EncodeChild.patch_size_eq _ _ _ hat₂
  have olen₁ : (varPre (cw m₁ a) v (FS m₁ a) k .empty).size ≤ encodedLength m₁ a := by
    rw [psz₁]; exact P.h₁.var_le_w0 hbd k
  have olen₂ : (varPre (cw m₂ a) v (FS m₂ a) k .empty).size ≤ encodedLength m₂ a := by
    rw [psz₂]; exact P.h₂.var_le_w0 hbd₂ k
  have hvp : varPre (cw m₂ a) v (FS m₂ a) k .empty = varPre (cw m₁ a) v (FS m₁ a) k .empty := by
    rw [hp₂, hp₁, hpre, e1]
  obtain ⟨t₁, t₂, Ts, ⟨atc₁, sv₁, lc₁⟩, ⟨atc₂, sv₂, lc₂⟩⟩ := pc_two_slot P (S := 600) (Or.inr rfl) hbd hk₁ hk₂
    V₁.base V₂.base V₁.rip V₂.rip V₁.rcx V₂.rcx V₁.r14 V₂.r14 V₁.out V₂.out olen₁ olen₂
  have pc₁ : PCall m₁ a ((FS m₁ a)[k]'hk₁).node (fieldSlot v ((FS m₁ a)[k]'hk₁)) (varPre (cw m₁ a) v (FS m₁ a) k .empty) :=
    EncCall.fieldVar (D := D m₁ a) (m := m₁) (child := cw m₁ a)
      (i := nodeIndex m₁ a) (s := slotRef m₁ a) (out := ByteArray.empty) hbd hk₁ hv₁
  have pc₂ : PCall m₂ a ((FS m₂ a)[k]'hk₂).node (fieldSlot v ((FS m₂ a)[k]'hk₂)) (varPre (cw m₂ a) v (FS m₂ a) k .empty) :=
    EncCall.fieldVar (D := D m₂ a) (m := m₂) (child := cw m₂ a)
      (i := nodeIndex m₂ a) (s := slotRef m₂ a) (out := ByteArray.empty) hbd₂ hk₂ hv₂
  rw [e1, hvp] at pc₂
  rw [e1, hvp, P.fsEq hbd] at atc₂
  obtain ⟨f₁, f₂, cb, ok, Tcall, co₁, co₂⟩ := hc e₁ e₂ m₁ m₂ a P ihp t₁ t₂ (600 + 47) _ _ _ _
    (Or.inr (Or.inl rfl)) atc₁ atc₂ pc₁ pc₂
  obtain ⟨hcb₁, hwo₁, hfx₁, hwalk₁, hroom₁, hlv₁, elen₁, aft₁, okc₁, rfc₁⟩ := co₁
  obtain ⟨hcb₂, hwo₂, hfx₂, hwalk₂, hroom₂, hlv₂, elen₂, aft₂, okc₂, rfc₂⟩ := co₂
  have hw₂' : encWalk (D m₂ a) m₂ (fuelW m₂ a) ((FS m₂ a)[k]'hk₂).node (fieldSlot v ((FS m₂ a)[k]'hk₂))
      (varPre (cw m₂ a) v (FS m₂ a) k .empty) = varPre (cw m₂ a) v (FS m₂ a) k .empty ++ cb := by
    rw [e1, hvp]; exact hwalk₂
  have succ₁ : varBefore (cw m₁ a) v (FS m₁ a) (k + 1) .empty = varPre (cw m₁ a) v (FS m₁ a) k .empty ++ cb := by
    rw [var_succ _ _ _ _ hk₁]; unfold varStep; rw [if_pos hv₁, ← hwalk₁, hp₁]
    simp only [ByteArray.size_empty, Nat.zero_add, Nat.sub_zero]
  have succ₂ : varBefore (cw m₂ a) v (FS m₂ a) (k + 1) .empty = varPre (cw m₂ a) v (FS m₂ a) k .empty ++ cb := by
    rw [var_succ _ _ _ _ hk₂]; unfold varStep; rw [if_pos hv₂, ← hw₂', hp₂]
    simp only [ByteArray.size_empty, Nat.zero_add, Nat.sub_zero]
  have sz₁ : (varBefore (cw m₁ a) v (FS m₁ a) (k + 1) .empty).size =
      (varBefore (cw m₁ a) v (FS m₁ a) k .empty).size + cb.size := by
    rw [succ₁, ByteArray.size_append, psz₁]
  have sz₂ : (varBefore (cw m₂ a) v (FS m₂ a) (k + 1) .empty).size =
      (varBefore (cw m₂ a) v (FS m₂ a) k .empty).size + cb.size := by
    rw [succ₂, ByteArray.size_append, psz₂]
  have cb₁ : ChildOk (D m₁ a) m₁ ((FS m₁ a)[k]'hk₁).node (fieldSlot v ((FS m₁ a)[k]'hk₁)) cb ok := hcb₁
  have cb₂ : ChildOk (D m₂ a) m₂ ((FS m₂ a)[k]'hk₂).node (fieldSlot v ((FS m₂ a)[k]'hk₂)) cb ok := by
    rw [e1]; exact hcb₂
  obtain ⟨g₁, g₂, Tchk, ⟨gb₁, gm₁, gr₁, grip₁⟩, ⟨gb₂, gm₂, gr₂, grip₂⟩⟩ :=
    pc_two_check P (J := 600 + 47) (Or.inr rfl) aft₁.base aft₂.base aft₁.rip aft₂.rip
  cases ok
  · have r₁ := rfc₁ rfl
    have r₂ := rfc₂ rfl
    have n31 : ¬ (nv 31 : Val) = 0 := by decide
    rw [r₁, if_neg n31] at grip₁
    rw [r₂, if_neg n31] at grip₂
    have R₁ : Refused e₁ m₁ a g₁ 31 := ⟨gb₁, grip₁, by rw [gr₁]; exact r₁, by decide, by decide⟩
    have R₂ : Refused e₂ m₂ a g₂ 31 := ⟨gb₂, grip₂, by rw [gr₂]; exact r₂, by decide, by decide⟩
    exact ⟨g₁, g₂, cb, false, (Ts.two.append Tcall).append Tchk.two, ⟨cb₁, succ₁, sz₁, Or.inr ⟨rfl, R₁⟩⟩,
      ⟨cb₂, succ₂, sz₂, Or.inr ⟨rfl, R₂⟩⟩⟩
  · have x₁ := okc₁ rfl
    have x₂ := okc₂ rfl
    rw [x₁.1, if_pos rfl] at grip₁
    rw [x₂.1, if_pos rfl] at grip₂
    have frip₁ : g₁.rip = pcAt e₁.link 661 := by rw [grip₁]; rfl
    have frip₂ : g₂.rip = pcAt e₂.link 661 := by rw [grip₂]; rfl
    have lf₁ : ∀ d, 24 ≤ d → d + 8 ≤ 144 → u64At g₁.mem.read (R e₁ - 136 + d) = u64At u₁.mem.read (R e₁ - 136 + d) :=
      fun d d1 d2 => by rw [gm₁, aft₁.locals d d2, lc₁ d d1 d2]
    have lf₂ : ∀ d, 24 ≤ d → d + 8 ≤ 144 → u64At g₂.mem.read (R e₂ - 136 + d) = u64At u₂.mem.read (R e₂ - 136 + d) :=
      fun d d1 d2 => by rw [gm₂, aft₂.locals d d2, lc₂ d d1 d2]
    have rgg₁ : ∀ g ∈ calleeSaved, g₁.regs.get g = u₁.regs.get g := fun g hg => by
      rw [gr₁, aft₁.saved g hg, sv₁ g hg]
    have rgg₂ : ∀ g ∈ calleeSaved, g₂.regs.get g = u₂.regs.get g := fun g hg => by
      rw [gr₂, aft₂.saved g hg, sv₂ g hg]
    obtain ⟨pk₁, bt₁, rt₁, o₁⟩ := P.h₁.pc_tail2 V₁ gb₁ frip₁ lf₁ rgg₁ (by rw [gm₁]; exact x₁.2)
      (by rw [ByteArray.size_append]; exact hroom₁) succ₁
    obtain ⟨pk₂, bt₂, rt₂, o₂⟩ := P.h₂.pc_tail2 V₂ gb₂ frip₂ lf₂ rgg₂ (by rw [hvp, P.fsEq hbd, gm₂]; exact x₂.2)
      (by rw [hvp, ByteArray.size_append]; exact hroom₂) succ₂
    have pa : PathAcc pG4 g₁ g₂ := by
      ev_path [PathAcc, pG4, gb₁.live, gb₂.live, gb₁.rsp, gb₂.rsp, P.cR, P.cSP, SP]
    have Tl := (pc_path P.E pG4 g₁ g₂ l_pG4 pk₁ pk₂ pa).append
      (pc_jmp P.E 666 0xffffffffffffff6f 5 l_666 526 (by decide) (by rw [ev_offset]; decide) rt₁ rt₂ bt₁.live bt₂.live
        (P.h₁.text_of bt₁.mem) (P.h₂.text_of bt₂.mem) P.h₁.adm.valid P.h₂.adm.valid)
    obtain ⟨Tl, c₁, c₂⟩ := pc_lift (C₁ := fun t => LoopF2 e₁ m₁ a t v (k + 1)) (C₂ := fun t => LoopF2 e₂ m₂ a t v (k + 1))
      Tl o₁ o₂
    exact ⟨_, _, cb, true, (Ts.two.append Tcall).append (Tchk.append Tl).two, ⟨cb₁, succ₁, sz₁, Or.inl ⟨rfl, c₁⟩⟩,
      ⟨cb₂, succ₂, sz₂, Or.inl ⟨rfl, c₂⟩⟩⟩

end

end Ssz.X86_64.ssz_encode_value
