import SszProofs.RISCV64.ssz_level_root.PubX
import SszProofs.RISCV64.ssz_level_root.CallTW
import SszProofs.RISCV64.MerkleRecPub3

/-! `ssz_level_root` pieces with exact access lists, for the two-run proof (`Pub.lean`).

- `firstSubT`, `firstProgT`: ENTER to the first call (`ssz_subtree_root` below the spine,
  `ssz_progressive_root` on it) and the call, with the callee's entry, admissible entry and run.
- `pathZeroT`, `afCallT`, `pathHashT`: the mixin paths with the callee traces.
- `af_same`: two runs of `ssz_active_fields_word` with agreeing readable bytes have the same trace.
- `af_call`: the readable bytes of the active fields call are the caller's. -/

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

namespace Ssz.RISCV64.ssz_active_fields_word

open Crypto.RISCV64
open Ssz.Contract.ActiveFieldsWord
open Ssz.RISCV64 (runCall)
open Ssz.RISCV64.Machine (Env)

/-- **Raw trace of `ssz_active_fields_word`.** -/
theorem af_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (ent₁ : entry m₁ a) (ent₂ : entry m₂ a)
    (adm₁ : Adm e₁ m₁ a) (adm₂ : Adm e₂ m₂ a) (hb : e₁.base = e₂.base)
    (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) {n₁ n₂ : Nat} {o₁ o₂ : CPU}
    {t₁ t₂ : List Ssz.RISCV64.Event}
    (h₁ : runCall e₁.base e₁.cpu 0 n₁ = some (o₁, t₁)) (h₂ : runCall e₂.base e₂.cpu 0 n₂ = some (o₂, t₂)) :
    MerkleRec.SameT e₁.base t₁ t₂ := by
  obtain ⟨u₁, ⟨evs₁, run₁, acc₁, len₁, calls₁⟩, O₁, -⟩ := run ent₁ adm₁
  obtain ⟨u₂, ⟨evs₂, run₂, acc₂, len₂, calls₂⟩, O₂, -⟩ := run ent₂ adm₂
  have v₁ := Ssz.RISCV64.runWith_unique run₁ h₁
  have v₂ := Ssz.RISCV64.runWith_unique run₂ h₂
  simp only [Prod.mk.injEq] at v₁ v₂
  obtain ⟨-, rfl⟩ := v₁
  obtain ⟨-, rfl⟩ := v₂
  obtain ⟨hn, hB, hp⟩ := words_agree ent₁ ent₂ adm₁ adm₂ agree
  refine ⟨?_, ?_, ?_⟩
  · show evs₁.flatMap (·.1) = evs₂.flatMap (·.1)
    rw [acc₁, acc₂]
    unfold accRun accAll
    rw [hb, hB, hp]
  · rw [calls₁, hb, calls₂]
  · rw [len₁, len₂, hn]

end Ssz.RISCV64.ssz_active_fields_word

namespace Ssz.RISCV64.ssz_level_root

open Crypto.RISCV64
open Ssz.Contract.LevelRoot
open Ssz.Layout
open Ssz.RISCV64 (localAt routineBase Op Event runCall)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.MachineL (EqualAt Admissible)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_level_root.Listed
open Ssz.RISCV64.FrameMacros (slot)
open Ssz.Reference (valueLevel)
open Ssz.Proofs.Reference.Frame (AgreeOn u64At_same)
open Ssz.Proofs.Reference.CallSite.LevelRootCall (RangeSetup ProgSetup ActiveSetup MixSetup stArgs afArgs hpArgs
  subtreeRoot_call progressiveRoot_call activeFields_call hashPair_call kept_agree)

local notation "ofN" => BitVec.ofNat 64

/-- The readable bytes of the active fields call are the caller's, and equal to them. -/
theorem af_call {m m' : Bytes} {a : Args} {x : Nat} (ent : entry m a) (AS : ActiveSetup m m' a x) :
    (∀ p, Ssz.Contract.ActiveFieldsWord.readable m' (afArgs m a x) p ↔
      (Within (a.ctx + 8) 8 p ∨ descriptorBytes m a.desc p)) ∧
    ∀ p, (Within (a.ctx + 8) 8 p ∨ descriptorBytes m a.desc p) → m' p = m p := by
  obtain ⟨hag, -⟩ := kept_agree ent (fun p hr hw => AS.agree p ⟨hr, hw⟩)
  have hS := Ssz.Proofs.Reference.Frame.descSame_of_agree ent.1.1 hag.desc
  have hd : ∀ p, descriptorBytes m' a.desc p ↔ descriptorBytes m a.desc p := by
    intro p
    unfold descriptorBytes
    rw [hS.size]
  refine ⟨fun p => ?_, fun p hp => ?_⟩
  · show (Within (a.ctx + 8) 8 p ∨ descriptorBytes m' a.desc p) ↔ _
    rw [hd]
  · rcases hp with hp | hp
    · have h64 : Within a.ctx 64 p := by
        have := hp.1; have := hp.2; unfold Within; omega
      exact AS.agree p ⟨Or.inl (Or.inr (Or.inl h64)), ctx_notW ent h64⟩
    · exact hag.desc p hp

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {u v : CPU}

/-- ENTER to the call of `ssz_subtree_root` (the depth is not 64), the call, and the `j` after it:
the callee's entry, admissible entry and run, and the exact accesses. -/
theorem firstSubT (ent : entry m a) (adm : Adm b e m a) (hb : 144 + 576 ≤ b) (hd : (L m a).depth ≠ 64)
    {sbS : Bytes → Ssz.Contract.SubtreeRoot.Args → Nat}
    (eqS : ∀ mc, Ssz.Contract.SubtreeRoot.entry mc (subArgs e a) → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbS (Sub.machine (b - 144)) mc (subArgs e a)) :
    ∃ (s u out : CPU) (ec : Env) (tr : List Event),
      s.mem = writes e.cpu.mem (W1 e.cpu (L m a).depth) ∧ ec.base = e.base ∧ ec.cpu.reg 2 = sp1 e ∧
      Admissible Image.ssz_subtree_root (Sub.args (subArgs e a)) (b - 144)
        (Ssz.Contract.SubtreeRoot.spec.readable (mcOf s) (subArgs e a))
        (Ssz.Contract.SubtreeRoot.spec.writable (mcOf s) (subArgs e a)) ec (mcOf s) ∧
      Ssz.Contract.SubtreeRoot.entry (mcOf s) (subArgs e a) ∧ RangeSetup m (mcOf s) a (sp1 e).toNat ∧
      runCall e.base ec.cpu 0 tr.length = some (out, tr) ∧ After1 b e m a u ∧
      Seg e.base e.cpu.mem e.cpu 0 u 0
        (pre_acc_A (e := e) (a := a) ++ subPath_acc_A (e := e) ++
          ([.fetch (e.base + ofN 0x44a) 4] ++ Machine.accesses tr) ++ [.fetch (e.base + ofN 0x44e) 2])
        (24 + 2 + (1 + tr.length) + 1)
        ([] ++ [] ++ (Machine.calleeName e.base (routineBase e.base Image.ssz_subtree_root) ::
          Machine.calls e.base tr) ++ []) := by
  have F := facts ent adm
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  obtain ⟨-, R0⟩ := pre_acc ent adm (by omega)
  obtain ⟨s0, g0, st0'⟩ := R0.1 adm.placed e.cpu (st0 ent adm)
  have R1 := subPath_acc ent adm (by omega) hd
  obtain ⟨s, g1, st⟩ := R1.1 adm.placed s0 st0'
  have hR := rangeSetup ent adm (by omega) st
  obtain ⟨hE, hres, hRd, hWr⟩ := subtreeRoot_call ent hR hd
  have hD : AgreeOn (descriptorBytes m a.desc) m (mcOf s) := fun p hp => hR.agree p (Or.inl (Or.inl hp))
  have K := viewJ_known st.known
  have hw := work_ge ent
  have ent0 := ent
  obtain ⟨⟨_, ⟨_, cF, _⟩⟩, _, _, lF, ⟨_, _, wF⟩, ⟨_, oF⟩, _⟩ := ent
  unfold Fits at cF lF wF oF
  have hsp : (sp1 e) = ofN (sp1 e).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨out, ec, tr, hec, heb, admc, hrun, seg, P⟩ := callTrace (eqS _ hE hD) adm st.auth st.pc Listed.at_3a (by imgR)
    (by decide) (by decide) (fun _ => rfl) (by rw [st.mem]; exact Chg.writes (Chg.entry adm) (w1_stack adm (by omega) _)) (by rw [K.2.2.2.2.1]; exact sp1_eq) (by omega) (by decide)
    (argRegs5 K.2.2.2.2.2.1 K.2.2.2.2.2.2.1 (by rw [K.2.2.2.2.2.2.2.1]; exact hsp) K.2.2.2.2.2.2.2.2.1
      K.2.2.2.2.2.2.2.2.2)
    (by
      intro x hx
      simp only [Sub.args, subArgs, stArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h | h | h | h <;> rw [h]
      · omega
      · unfold levelSize at lF; omega
      · exact (sp1 e).isLt
      · omega
      · omega)
    (by simp only [Sub.args, List.length_cons, List.length_nil]; omega)
    (fun p hp => by
      rcases hRd p hp with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (frame_of_range adm (by omega) h)))
    hWr
  obtain ⟨hst, hroot, hwalk, hzero⟩ := hres _ _ P.res
  have hws : workSize (fun p => out.mem.read8 p) a.work = workSize m a.work :=
    P.res.2.2.2.trans (u64At_same hR.work)
  have hcs : out.pc = e.base + ofN 0x44e := by
    rw [P.pc, st.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  obtain ⟨u, gj, jpc, jreg, jmem⟩ := Ssz.RISCV64.ssz_verify_merkle_proof.Ops2.jump (N := 0x44e) (k := 2)
    (M := 0x456) (imm := 0x8) 0 adm.placed P.auth hcs (by imgR) (by decide) Listed.at_3e (by decide)
  have csp : ec.cpu.reg 2 = sp1 e := by
    rw [hec, jal_reg' _ _ (by decide) (by decide)]; exact st.known 2 _ rfl
  rw [st.pc] at seg
  refine ⟨s, u, out, ec, tr, st.mem, heb, csp, admc, hE, hR, hrun,
    mkAfter1 ent0 adm hb st jpc jreg jmem P.sp P.saved P.auth P.placed P.chg
      (fun p hw hcst => P.keep p (fun hcw => hw (hWr p hcw)) hcst) P.fkeep hroot hwalk hzero hws, ?_⟩
  exact ((g0.trans g1).trans seg).trans gj

/-- ENTER to the call of `ssz_progressive_root` (the depth is 64) and the call. -/
theorem firstProgT (ent : entry m a) (adm : Adm b e m a) (hb : 144 + 576 ≤ b) (hd : (L m a).depth = 64)
    {sbP : Bytes → Ssz.Contract.ProgressiveRoot.Args → Nat}
    (eqP : ∀ mc, Ssz.Contract.ProgressiveRoot.entry mc (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (sp1 e).toNat) →
      AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.ProgressiveRoot.spec .riscv64 sbP (Prog.machine (b - 144)) mc
        (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (sp1 e).toNat)) :
    ∃ (s u out : CPU) (ec : Env) (tr : List Event),
      s.mem = writes e.cpu.mem (W1 e.cpu 0) ∧ ec.base = e.base ∧ ec.cpu.reg 2 = sp1 e ∧
      Admissible Image.ssz_progressive_root
        (Prog.args (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (sp1 e).toNat)) (b - 144)
        (Ssz.Contract.ProgressiveRoot.spec.readable (mcOf s) (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (sp1 e).toNat))
        (Ssz.Contract.ProgressiveRoot.spec.writable (mcOf s) (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (sp1 e).toNat))
        ec (mcOf s) ∧
      Ssz.Contract.ProgressiveRoot.entry (mcOf s) (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (sp1 e).toNat) ∧
      ProgSetup m (mcOf s) a (sp1 e).toNat ∧
      runCall e.base ec.cpu 0 tr.length = some (out, tr) ∧ After1 b e m a u ∧
      Seg e.base e.cpu.mem e.cpu 0 u 0
        (pre_acc_A (e := e) (a := a) ++ progPath_acc_A (e := e) ++
          ([.fetch (e.base + ofN 0x452) 4] ++ Machine.accesses tr))
        (24 + 2 + (1 + tr.length))
        ([] ++ [] ++ (Machine.calleeName e.base (routineBase e.base Image.ssz_progressive_root) ::
          Machine.calls e.base tr)) := by
  have F := facts ent adm
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  obtain ⟨-, R0⟩ := pre_acc ent adm (by omega)
  obtain ⟨s0, g0, st0'⟩ := R0.1 adm.placed e.cpu (st0 ent adm)
  have R1 := progPath_acc ent adm (by omega) hd
  obtain ⟨s, g1, st⟩ := R1.1 adm.placed s0 st0'
  have hR := progSetup ent adm (by omega) st
  have hsd : (L m a).depth = depthSpine := by rw [hd]; rfl
  obtain ⟨hE, hres, hRd, hWr⟩ := progressiveRoot_call ent hR hsd
  have hD : AgreeOn (descriptorBytes m a.desc) m (mcOf s) := fun p hp => hR.agree p (Or.inl (Or.inl hp))
  have K := viewJ_known st.known
  have hw := work_ge ent
  have ent0 := ent
  obtain ⟨⟨_, ⟨_, cF, _⟩⟩, _, _, lF, ⟨_, _, wF⟩, ⟨_, oF⟩, _⟩ := ent
  unfold Fits at cF lF wF oF
  have hsp : (sp1 e) = ofN (sp1 e).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨out, ec, tr, hec, heb, admc, hrun, seg, P⟩ := callTrace (eqP _ hE hD) adm st.auth st.pc Listed.at_42 (by imgR)
    (by decide) (by decide) (fun _ => rfl) (by rw [st.mem]; exact Chg.writes (Chg.entry adm) (w1_stack adm (by omega) _)) (by rw [K.2.2.2.2.1]; exact sp1_eq) (by omega) (by decide)
    (argRegs5 K.2.2.2.2.2.1 K.2.2.2.2.2.2.1 (by rw [K.2.2.2.2.2.2.2.1]; exact hsp) K.2.2.2.2.2.2.2.2.1
      K.2.2.2.2.2.2.2.2.2)
    (by
      intro x hx
      simp only [Prog.args, Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with h | h | h | h | h <;> rw [h]
      · omega
      · unfold levelSize at lF; omega
      · exact (sp1 e).isLt
      · omega
      · omega)
    (by simp only [Prog.args, List.length_cons, List.length_nil]; omega)
    (fun p hp => by
      rcases hRd p hp with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (frame_of_range adm (by omega) h)))
    hWr
  obtain ⟨hst, hroot, hwalk, hws0, hzero⟩ := hres _ _ P.res
  have hws : workSize (fun p => out.mem.read8 p) a.work = workSize m a.work := hws0
  have hpc : out.pc = e.base + ofN 0x456 := by
    rw [P.pc, st.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  have csp : ec.cpu.reg 2 = sp1 e := by
    rw [hec, jal_reg' _ _ (by decide) (by decide)]; exact st.known 2 _ rfl
  rw [st.pc] at seg
  exact ⟨s, out, out, ec, tr, st.mem, heb, csp, admc, hE, hR, hrun,
    mkAfter1 ent0 adm hb st hpc (fun _ => rfl) rfl P.sp P.saved P.auth P.placed P.chg
      (fun p hw hcst => P.keep p (fun hcw => hw (hWr p hcw)) hcst) P.fkeep hroot hwalk hzero hws,
    (g0.trans g1).trans seg⟩

/-- The path with nothing mixed in, with the exact accesses. -/
theorem pathZeroT (ent : entry m a) (adm : Adm b e m a) (h : After1 b e m a u)
    (h0 : (L m a).mixin = 0) :
    ∃ t, Seg e.base e.cpu.mem u 0 t 0 ([.fetch (e.base + ofN 0x456) 4, .read (ofN a.level + 0x30) .double] ++
      [.fetch (e.base + ofN 0x45a) 4]) 2 [] ∧ AtFin b e m a t := by
  have R := (mixinLoad ent adm h).trans (q1 (fun _ _ => Footprint.ok_fetch _ _)
    (brT (c := .eq) (vx := ofN (L m a).mixin) (vy := 0) at_4a (by imgR) (by decide) rfl rfl
      (by rw [h0]; rfl) (T := 0x48a) (by decide)))
  obtain ⟨t, g, su⟩ := R.1 h.placed u (st1 h)
  exact ⟨t, Seg.lift h.auth g, atFin_of h su.pc (su.known 2 _ rfl) (su.frame 8 rfl) (su.frame 27 rfl) su.mem h0⟩

/-- The call of `ssz_active_fields_word` (mixin 2) with its trace: the state at 0x47e. -/
theorem afCallT (ent : entry m a) (adm : Adm b e m a) (hb : 144 + 576 ≤ b) (h : After1 b e m a u)
    (hm2 : (L m a).mixin = 2) :
    ∃ (t s2 out : CPU) (ec : Env) (tr : List Event),
      s2.mem = u.mem ∧ ec.base = e.base ∧ ec.cpu.reg 2 = sp1 e ∧
      ssz_active_fields_word.Adm ec (mcOf s2) (afArgs m a (xOf e)) ∧
      Ssz.Contract.ActiveFieldsWord.entry (mcOf s2) (afArgs m a (xOf e)) ∧ ActiveSetup m (mcOf s2) a (xOf e) ∧
      runCall e.base ec.cpu 0 tr.length = some (out, tr) ∧
      Seg e.base e.cpu.mem u 0 t 0 (mix2_acc_A (e := e) (a := a) ++
        ([.fetch (e.base + ofN 0x47a) 4] ++ Machine.accesses tr)) (7 + (1 + tr.length))
        ([] ++ (Machine.calleeName e.base (routineBase e.base Image.ssz_active_fields_word) ::
          Machine.calls e.base tr)) ∧ AtMix b e m a t := by
  have hbA : ssz_active_fields_word.bound = 0 := rfl
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hx0 := xOf_eq adm (by omega) (e := e)
  have R := mix2_acc ent adm hb h hm2
  obtain ⟨s2, g2, st2⟩ := R.1 h.placed u (st1 h)
  have e2 : s2.mem = u.mem := st2.mem
  have AS := activeSetup ent adm hb h e2
  obtain ⟨hE, hres, hRd, hWr⟩ := activeFields_call ent AS hm2
  have eqA : EqualAt Ssz.Contract.ActiveFieldsWord.spec .riscv64 ssz_active_fields_word.stepBound
      (MachineL.machine Image.ssz_active_fields_word ssz_active_fields_word.args ssz_active_fields_word.bound
        Ssz.Contract.ActiveFieldsWord.spec.readable Ssz.Contract.ActiveFieldsWord.spec.writable)
      (mcOf s2) (afArgs m a (xOf e)) :=
    (MachineL.equal_iff _ _ _ _).mp ssz_active_fields_word.equal _ _ hE
  have k10 : s2.reg 10 = ofN a.ctx := st2.known 10 _ rfl
  have k11 : s2.reg 11 = ofN (u64At m (a.level + 16)) := st2.known 11 _ rfl
  have k12 : s2.reg 12 = sp1 e + 0x10 := st2.known 12 _ rfl
  have k2 : s2.reg 2 = sp1 e := st2.known 2 _ rfl
  have cF := ent.1.2.2.1
  unfold Fits at cF
  have lA : (L m a).a < 2 ^ 64 := u64_lt m _
  obtain ⟨out2, ec, tr, hec, heb, admc, hrun, seg, P⟩ := callTraceFW eqA adm (LocalCallL.Auth.trans h.auth st2.auth)
    st2.pc at_6a (by imgR) (by decide) (by decide) (fun _ => rfl)
    (by rw [e2]; exact h.chg) (by rw [k2]; exact sp1_eq)
    (show ssz_active_fields_word.bound + 144 ≤ b by omega) (by decide)
    (argRegs3 k10 k11 (by rw [k12, ← x_eq]; rfl))
    (by
      intro y hy
      simp only [ssz_active_fields_word.args, afArgs, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with h' | h' | h' <;> rw [h'] <;> omega)
    (by simp only [ssz_active_fields_word.args, List.length_cons, List.length_nil]; omega)
    (fun p hp => Or.inl (hRd p hp))
    (fun p hp => Or.inr (x_frame adm (by omega) (hWr p hp)))
  have kpW : ∀ p, ¬Machine.stack b e p → out2.mem.read8 p = u.mem.read8 p := by
    intro p ns
    rw [P.keep p (fun hw => ns (frame_stack (by omega) (x_frame adm (by omega) (hWr p hw))))
      (fun hc => ns (cstack_stack (by omega) hc))]
    show s2.mem.read8 p = _
    rw [e2]
  have lF : a.level + 96 ≤ 2 ^ 64 := ent.2.2.2.1
  have oF := ent.2.2.2.2.2.1.2
  unfold Fits at oF
  rw [st2.pc] at seg
  refine ⟨out2, s2, out2, ec, tr, e2, heb, by rw [hec, jal_reg' _ _ (by decide) (by decide), k2], admc, hE, AS, hrun,
    (Seg.lift h.auth g2).trans seg,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, P.auth, P.placed, P.chg, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [P.pc, st2.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  · rw [P.sp, k2]
  · rw [P.saved 8 (by decide), st2.frame 8 rfl, h.r8]
  · rw [P.saved 27 (by decide), st2.frame 27 rfl, h.r27]
  · rw [P.saved 9 (by decide)]; exact st2.known 9 _ rfl
  · rw [P.saved 18 (by decide)]; exact st2.known 18 _ rfl
  · rw [P.saved 19 (by decide)]; exact st2.known 19 _ rfl
  · rw [P.saved 20 (by decide)]; exact st2.known 20 _ rfl
  · intro p hrd hnw
    rw [kpW p (fun hst => (adm.stackApart p hst).2.1 hrd)]
    exact h.keep p hrd hnw
  · intro k hk
    rw [← h.slots k hk]
    refine Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => ?_)
    rw [P.fkeep _ (slot_frame adm (by omega) hk hi) (fun hw => ?_)]
    · show s2.mem.read8 _ = _
      rw [e2]
    · have h1 := x_far adm (by omega) (hWr _ hw)
      have h2 := slot_near adm (show 144 ≤ b by omega) hk hi
      omega
  · refine (Ssz.Proofs.Reference.Frame.rootAt_same (m := fun p => u.mem.read8 p) (fun i hi => ?_)).trans h.root
    have hw : writable m a (addr (a.out + i)) := Or.inl (by unfold Within addr; rw [toNat_of (by omega)]; omega)
    exact kpW _ (fun hst => (adm.stackApart _ hst).2.2 hw)
  · rw [Ssz.Proofs.Reference.Frame.levelAt_same (m := fun p => u.mem.read8 p) (fun i hi => ?_)]
    · exact h.walk
    · have hw : Within a.level 96 (addr (a.level + i)) := by unfold Within addr; rw [toNat_of (by omega)]; omega
      exact kpW _ (fun hst => (adm.stackApart _ hst).2.1 (Or.inr (Or.inl hw)))
  · exact (hres _ _ P.res).2

/-- The call of `ssz_hash_pair` from `AtMix`, with its trace, to `AtFin`. -/
theorem pathHashT (ent : entry m a) (adm : Adm b e m a) (hb : 144 + 576 ≤ b) (h : AtMix b e m a v)
    (hm : (L m a).mixin ≠ 0) :
    ∃ (t s3 : CPU) (ec : Env) (tr : List Event), ec.base = e.base ∧ ec.cpu.reg 2 = sp1 e ∧
      ssz_hash_pair.Adm ec (mcOf s3) (hpArgs a (xOf e)) ∧ Ssz.Contract.HashPair.entry (mcOf s3) (hpArgs a (xOf e)) ∧
      Ssz.Contract.HashPair.sha (mcOf s3) (hpArgs a (xOf e)) = ctxSha m a.ctx ∧
      runCall e.base ec.cpu 0 tr.length = some (t, tr) ∧
      Seg e.base e.cpu.mem v 0 t 0 (moves_acc_A (e := e) ++ ([.fetch (e.base + ofN 0x486) 4] ++ Machine.accesses tr))
        (4 + (1 + tr.length))
        ([] ++ (Machine.calleeName e.base (routineBase e.base Image.ssz_hash_pair) :: Machine.calls e.base tr)) ∧
      AtFin b e m a t := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hx0 := xOf_eq adm (by omega) (e := e)
  have R := moves_acc adm h
  obtain ⟨s3, g3, st3⟩ := R.1 h.placed v (stMix h)
  have e3 : s3.mem = v.mem := st3.mem
  have MS := mixSetup ent adm hb h e3
  obtain ⟨hE2, hres2, hRd2, hWr2⟩ := hashPair_call ent MS hm
  have eqH : EqualAt Ssz.Contract.HashPair.spec .riscv64 ssz_hash_pair.stepBound
      (MachineL.machine Image.ssz_hash_pair ssz_hash_pair.args ssz_hash_pair.bound
        Ssz.Contract.HashPair.spec.readable Ssz.Contract.HashPair.spec.writable) (mcOf s3) (hpArgs a (xOf e)) :=
    (MachineL.equal_iff _ _ _ _).mp ssz_hash_pair.equal _ _ hE2
  have k10 : s3.reg 10 = ofN a.ctx := st3.known 10 _ rfl
  have k11 : s3.reg 11 = ofN a.out := st3.known 11 _ rfl
  have k12 : s3.reg 12 = sp1 e + 0x10 := st3.known 12 _ rfl
  have k13 : s3.reg 13 = ofN a.out := st3.known 13 _ rfl
  have k2 : s3.reg 2 = sp1 e := st3.known 2 _ rfl
  have cF := ent.1.2.2.1
  have oF := ent.2.2.2.2.2.1.2
  unfold Fits at cF oF
  obtain ⟨out2, ec, tr, hec, heb, admc, hrun, seg, P2⟩ := callTrace eqH adm (LocalCallL.Auth.trans h.auth st3.auth)
    st3.pc at_76 (by imgR) (by decide) (by decide) (fun _ => rfl)
    (by rw [e3]; exact h.chg) (by rw [k2]; exact sp1_eq)
    (show ssz_hash_pair.bound + 144 ≤ b by unfold ssz_hash_pair.bound; omega) (by decide)
    (argRegs4 k10 k11 (by rw [k12, ← x_eq]; rfl) k13)
    (by
      intro y hy
      simp only [ssz_hash_pair.args, hpArgs, List.mem_cons, List.not_mem_nil, or_false] at hy
      rcases hy with h' | h' | h' | h' <;> rw [h'] <;> omega)
    (by simp only [ssz_hash_pair.args, List.length_cons, List.length_nil]; omega)
    (fun p hp => by
      rcases hRd2 p hp with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (x_frame adm (by omega) h')))
    hWr2
  have hshaE : ctxSha (mcOf s3) a.ctx = ctxSha m a.ctx :=
    (Ssz.Proofs.Reference.Frame.ctx_fields_frame MS.ctxSame).2.2.2.2.1
  have lF : a.level + 96 ≤ 2 ^ 64 := ent.2.2.2.1
  have lvl : Ssz.Contract.L0.WalkOf m (valueLevel (D m a) m a.node a.slot) (levelAt (fun p => out2.mem.read8 p) a.level) := by
    rw [Ssz.Proofs.Reference.Frame.levelAt_same (m := fun p => v.mem.read8 p) (fun i hi => ?_)]
    · exact h.walk
    · have hw : Within a.level 96 (addr (a.level + i)) := by unfold Within addr; rw [toNat_of (by omega)]; omega
      have hrd : readable m a (addr (a.level + i)) := Or.inr (Or.inl hw)
      have ns : ¬Machine.stack b e (addr (a.level + i)) := fun hst => (adm.stackApart _ hst).2.1 hrd
      rw [P2.keep _ ?_ (fun hcs => ns (cstack_stack (show 576 + 144 ≤ b by omega) hcs))]
      · show s3.mem.read8 _ = _
        rw [e3]
      · obtain ⟨_, _, _, _, _, _, _, _, h3, _, _, h6, _⟩ := ent
        have h6' := h6.2.2.1
        intro hw2
        rcases hw2 with hw2 | hw2
        · have hw2' : Within a.out 32 (addr (a.level + i)) := hw2
          unfold Apart at h3; unfold Within at hw hw2'; unfold levelSize at h3; omega
        · have hw2' : Within (ctxSha (mcOf s3) a.ctx + 24) 64 (addr (a.level + i)) := hw2
          rw [hshaE] at hw2'
          unfold Apart at h6'; unfold Within at hw hw2'; unfold levelSize at h6'; omega
  rw [st3.pc] at seg
  refine ⟨out2, s3, ec, tr, heb, by rw [hec, jal_reg' _ _ (by decide) (by decide), k2], admc, hE2, hshaE, hrun,
    (Seg.lift h.auth g3).trans seg, ⟨?_, ?_, ?_, ?_, ?_, P2.auth, P2.placed, P2.chg, ?_⟩⟩
  · rw [P2.pc, st3.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  · rw [P2.sp, k2]
  · rw [P2.saved 8 (by decide), st3.frame 8 rfl, h.r8]
  · rw [P2.saved 27 (by decide), st3.frame 27 rfl, h.r27]
  · intro k hk
    rw [← h.slots k hk]
    refine Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => ?_)
    rw [P2.fkeep _ (slot_frame adm (by omega) hk hi)]
    show s3.mem.read8 _ = _
    rw [e3]
  · exact (hres2 _ _ P2.res).2.2 lvl

end

end Ssz.RISCV64.ssz_level_root
