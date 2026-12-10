import SszProofs.RISCV64.ssz_level_root.PubA

/-! `ssz_level_root` as one run with exact accesses, for the two-run proof (`Pub.lean`).

- `FirstOK`, `MidOK`: the first call and the middle (the mixin paths) of one run, with the callees'
  entries, admissible entries and runs, and the exact access lists, step counts and calls.
- `oneRun`: every run from an admissible entry is the first call, the middle and the end (`finAcc`). -/

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000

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
open Ssz.Proofs.Reference.CallSite.LevelRootCall (RangeSetup ProgSetup ActiveSetup stArgs afArgs hpArgs mixWordOf)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {u v : CPU}

/-- The state at 0x47e for mixin 1, with the exact accesses. -/
theorem atMix1T (ent : entry m a) (adm : Adm b e m a) (hb : 144 + 576 ≤ b) (h : After1 b e m a u)
    (hm1 : (L m a).mixin = 1) :
    ∃ t, Seg e.base e.cpu.mem u 0 t 0 (mix1_acc_A (e := e) (a := a)) 10 [] ∧ AtMix b e m a t := by
  have R := mix1_acc ent adm hb h hm1
  obtain ⟨t, g, su⟩ := R.1 h.placed u (st1 h)
  have hx0 := xOf_eq adm (by omega) (e := e)
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have kp : ∀ {p : Address}, ¬Machine.stack b e p → t.mem.read8 p = u.mem.read8 p :=
    fun hp => keep2 adm (by omega) _ su.mem hp
  have au : Auth e.cpu.mem t.mem := LocalCallL.Auth.trans h.auth su.auth
  have chg : Chg b e (writable m a) m t.mem := by
    rw [su.mem]; exact Chg.writes h.chg (w2_stack adm (by omega) _)
  have oF := ent.2.2.2.2.2.1.2
  unfold Fits at oF
  have lF : a.level + 96 ≤ 2 ^ 64 := ent.2.2.2.1
  refine ⟨t, Seg.lift h.auth g, su.pc, su.known 2 _ rfl, ?_, ?_, ?_, ?_, ?_, ?_, au,
    placed_of_chg adm au chg, chg, ?_, ?_, ?_, ?_, ?_⟩
  · rw [su.frame 8 rfl, h.r8]
  · rw [su.frame 27 rfl, h.r27]
  · exact su.known 9 _ rfl
  · exact su.known 18 _ rfl
  · exact su.known 19 _ rfl
  · exact su.known 20 _ rfl
  · intro p hrd hnw
    rw [kp (fun hst => (adm.stackApart p hst).2.1 hrd)]
    exact h.keep p hrd hnw
  · intro k hk
    rw [← h.slots k hk]
    refine Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => ?_)
    rw [su.mem]
    apply writes_read8_keep
    intro w hw j hj he
    have hfar := w2_far adm (by omega) (L m a).length w hw j hj
    rw [← he] at hfar
    have hf := slot_near adm (show 144 ≤ b by omega) hk hi
    omega
  · refine (Ssz.Proofs.Reference.Frame.rootAt_same (m := fun p => u.mem.read8 p) (fun i hi => ?_)).trans h.root
    have hw : writable m a (addr (a.out + i)) := Or.inl (by unfold Within addr; rw [toNat_of (by omega)]; omega)
    exact kp (fun hst => (adm.stackApart _ hst).2.2 hw)
  · rw [Ssz.Proofs.Reference.Frame.levelAt_same (m := fun p => u.mem.read8 p) (fun i hi => ?_)]
    · exact h.walk
    · have hw : Within a.level 96 (addr (a.level + i)) := by unfold Within addr; rw [toNat_of (by omega)]; omega
      exact kp (fun hst => (adm.stackApart _ hst).2.1 (Or.inr (Or.inl hw)))
  · show rootAt (fun p => t.mem.read8 p) (xOf e) = _
    rw [su.mem]
    unfold W2 mixWordOf
    rw [if_pos hm1]
    exact rootAt_mixin_nested u.mem (by rw [hx0]; have := (e.cpu.reg 2).isLt; omega) (u64_lt m _)
      x_eq.symm (by rw [x_eq]; exact (add_lit _).symm) (by rw [x_eq]; exact (add_lit2 _).symm)
      (by rw [x_eq]; exact (add_lit3 _).symm)


/-- The call of `ssz_hash_pair` of one run. -/
def HashI (e : Env) (m : Bytes) (a : Args) (tr : List Event) : Prop :=
  ∃ (s3 t : CPU) (ec : Env), ec.base = e.base ∧ ec.cpu.reg 2 = sp1 e ∧
    ssz_hash_pair.Adm ec (mcOf s3) (hpArgs a (xOf e)) ∧ Ssz.Contract.HashPair.entry (mcOf s3) (hpArgs a (xOf e)) ∧
    Ssz.Contract.HashPair.sha (mcOf s3) (hpArgs a (xOf e)) = ctxSha m a.ctx ∧
    runCall e.base ec.cpu 0 tr.length = some (t, tr)

/-- The call of `ssz_active_fields_word` of one run. -/
def AfI (e : Env) (m : Bytes) (a : Args) (tr : List Event) : Prop :=
  ∃ (s2 t : CPU) (ec : Env), ec.base = e.base ∧ ec.cpu.reg 2 = sp1 e ∧
    ssz_active_fields_word.Adm ec (mcOf s2) (afArgs m a (xOf e)) ∧
    Ssz.Contract.ActiveFieldsWord.entry (mcOf s2) (afArgs m a (xOf e)) ∧ ActiveSetup m (mcOf s2) a (xOf e) ∧
    runCall e.base ec.cpu 0 tr.length = some (t, tr)

/-- The middle of one run: the zero path, or the length mix (mixin 1) or the active fields word mix
(mixin 2) with the `ssz_hash_pair` call. -/
def MidOK (e : Env) (m : Bytes) (a : Args) (M : List Access) (N : Nat) (CS : List String) : Prop :=
  ((L m a).mixin = 0 ∧ M = [.fetch (e.base + ofN 0x456) 4, .read (ofN a.level + 0x30) .double] ++
      [.fetch (e.base + ofN 0x45a) 4] ∧ N = 2 ∧ CS = []) ∨
  ((L m a).mixin = 1 ∧ ∃ trH, HashI e m a trH ∧
    M = mix1_acc_A (e := e) (a := a) ++ (moves_acc_A (e := e) ++
      ([.fetch (e.base + ofN 0x486) 4] ++ Machine.accesses trH)) ∧
    N = 10 + (4 + (1 + trH.length)) ∧
    CS = [] ++ ([] ++ (Machine.calleeName e.base (routineBase e.base Image.ssz_hash_pair) ::
      Machine.calls e.base trH))) ∨
  ((L m a).mixin = 2 ∧ ∃ trA trH, AfI e m a trA ∧ HashI e m a trH ∧
    M = (mix2_acc_A (e := e) (a := a) ++ ([.fetch (e.base + ofN 0x47a) 4] ++ Machine.accesses trA)) ++
      (moves_acc_A (e := e) ++ ([.fetch (e.base + ofN 0x486) 4] ++ Machine.accesses trH)) ∧
    N = (7 + (1 + trA.length)) + (4 + (1 + trH.length)) ∧
    CS = ([] ++ (Machine.calleeName e.base (routineBase e.base Image.ssz_active_fields_word) ::
        Machine.calls e.base trA)) ++
      ([] ++ (Machine.calleeName e.base (routineBase e.base Image.ssz_hash_pair) :: Machine.calls e.base trH)))

/-- The middle of every run from `After1`. -/
theorem midT (ent : entry m a) (adm : Adm b e m a) (hb : 144 + 576 ≤ b) (h : After1 b e m a u) :
    ∃ (t : CPU) (M : List Access) (N : Nat) (CS : List String),
      MidOK e m a M N CS ∧ Seg e.base e.cpu.mem u 0 t 0 M N CS ∧ AtFin b e m a t := by
  have hmix : (L m a).mixin = 0 ∨ (L m a).mixin = 1 ∨ (L m a).mixin = 2 := by
    have := Ssz.Proofs.Reference.LevelWalk.level_mixin _ m a.node a.slot _ ent.2.1
    omega
  rcases hmix with h0 | h1 | h2
  · obtain ⟨t, g, hu⟩ := pathZeroT ent adm h h0
    exact ⟨t, _, 2, [], Or.inl ⟨h0, rfl, rfl, rfl⟩, g, hu⟩
  · obtain ⟨t, g, hAt⟩ := atMix1T ent adm hb h h1
    obtain ⟨t', s3, ec, tr, heb, csp, adm', ent', hsha, hrun, g', hF⟩ := pathHashT ent adm hb hAt (by omega)
    exact ⟨t', _, _, _, Or.inr (Or.inl ⟨h1, tr, ⟨s3, t', ec, heb, csp, adm', ent', hsha, hrun⟩, rfl, rfl, rfl⟩),
      g.trans g', hF⟩
  · obtain ⟨t, s2, o2, ec2, tr2, hs2, heb2, csp2, adm2, ent2, AS, hrun2, g, hAt⟩ := afCallT ent adm hb h h2
    obtain ⟨t', s3, ec, tr, heb, csp, adm', ent', hsha, hrun, g', hF⟩ := pathHashT ent adm hb hAt (by omega)
    exact ⟨t', _, _, _, Or.inr (Or.inr ⟨h2, tr2, tr, ⟨s2, o2, ec2, heb2, csp2, adm2, ent2, AS, hrun2⟩,
      ⟨s3, t', ec, heb, csp, adm', ent', hsha, hrun⟩, rfl, rfl, rfl⟩), g.trans g', hF⟩

/-- The first call of one run: below the spine `ssz_subtree_root`, on it `ssz_progressive_root`. -/
def FirstOK (b : Nat) (e : Env) (m : Bytes) (a : Args) (F : List Access) (N : Nat) (CS : List String) : Prop :=
  ((L m a).depth ≠ 64 ∧ ∃ (s out : CPU) (ec : Env) (tr : List Event),
      s.mem = writes e.cpu.mem (W1 e.cpu (L m a).depth) ∧ ec.base = e.base ∧ ec.cpu.reg 2 = sp1 e ∧
      Admissible Image.ssz_subtree_root (Sub.args (subArgs e a)) (b - 144)
        (Ssz.Contract.SubtreeRoot.spec.readable (mcOf s) (subArgs e a))
        (Ssz.Contract.SubtreeRoot.spec.writable (mcOf s) (subArgs e a)) ec (mcOf s) ∧
      Ssz.Contract.SubtreeRoot.entry (mcOf s) (subArgs e a) ∧ RangeSetup m (mcOf s) a (sp1 e).toNat ∧
      runCall e.base ec.cpu 0 tr.length = some (out, tr) ∧
      F = pre_acc_A (e := e) (a := a) ++ subPath_acc_A (e := e) ++
          ([.fetch (e.base + ofN 0x44a) 4] ++ Machine.accesses tr) ++ [.fetch (e.base + ofN 0x44e) 2] ∧
      N = 24 + 2 + (1 + tr.length) + 1 ∧
      CS = [] ++ [] ++ (Machine.calleeName e.base (routineBase e.base Image.ssz_subtree_root) ::
          Machine.calls e.base tr) ++ []) ∨
  ((L m a).depth = 64 ∧ ∃ (s out : CPU) (ec : Env) (tr : List Event),
      s.mem = writes e.cpu.mem (W1 e.cpu 0) ∧ ec.base = e.base ∧ ec.cpu.reg 2 = sp1 e ∧
      Admissible Image.ssz_progressive_root
        (Prog.args (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (sp1 e).toNat)) (b - 144)
        (Ssz.Contract.ProgressiveRoot.spec.readable (mcOf s) (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (sp1 e).toNat))
        (Ssz.Contract.ProgressiveRoot.spec.writable (mcOf s) (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (sp1 e).toNat))
        ec (mcOf s) ∧
      Ssz.Contract.ProgressiveRoot.entry (mcOf s) (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (sp1 e).toNat) ∧
      ProgSetup m (mcOf s) a (sp1 e).toNat ∧
      runCall e.base ec.cpu 0 tr.length = some (out, tr) ∧
      F = pre_acc_A (e := e) (a := a) ++ progPath_acc_A (e := e) ++
          ([.fetch (e.base + ofN 0x452) 4] ++ Machine.accesses tr) ∧
      N = 24 + 2 + (1 + tr.length) ∧
      CS = [] ++ [] ++ (Machine.calleeName e.base (routineBase e.base Image.ssz_progressive_root) ::
          Machine.calls e.base tr))

/-- **One run** with exact accesses. -/
theorem oneRun (ent : entry m a) (adm : Adm b e m a) (hb : 144 + 576 ≤ b)
    {sbS : Bytes → Ssz.Contract.SubtreeRoot.Args → Nat}
    (eqS : ∀ mc, Ssz.Contract.SubtreeRoot.entry mc (subArgs e a) → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbS (Sub.machine (b - 144)) mc (subArgs e a))
    {sbP : Bytes → Ssz.Contract.ProgressiveRoot.Args → Nat}
    (eqP : ∀ mc, Ssz.Contract.ProgressiveRoot.entry mc (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (sp1 e).toNat) →
      AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.ProgressiveRoot.spec .riscv64 sbP (Prog.machine (b - 144)) mc
        (Ssz.Proofs.Reference.CallSite.ProgressiveCall.prArgs a (sp1 e).toNat)) :
    ∃ (out : CPU) (F M : List Access) (FN MN : Nat) (FC MC : List String),
      FirstOK b e m a F FN FC ∧ MidOK e m a M MN MC ∧
      Done e.base e.cpu out (F ++ M ++ finAcc e.base (e.cpu.reg 2)) (FN + MN + 14) (FC ++ MC ++ []) := by
  by_cases hd : (L m a).depth = 64
  · obtain ⟨s, u, o, ec, tr, hsm, heb, csp, admc, hE, hR, hrun, h1, g1⟩ := firstProgT ent adm hb hd eqP
    obtain ⟨t, M, MN, MC, hmid, g2, hu⟩ := midT ent adm hb h1
    obtain ⟨t', d, -, -, -⟩ := finish adm (by omega) hu
    exact ⟨t', _, M, _, MN, _, MC, Or.inr ⟨hd, s, o, ec, tr, hsm, heb, csp, admc, hE, hR, hrun, rfl, rfl, rfl⟩,
      hmid, (g1.trans g2).done d⟩
  · obtain ⟨s, u, o, ec, tr, hsm, heb, csp, admc, hE, hR, hrun, h1, g1⟩ := firstSubT ent adm hb hd eqS
    obtain ⟨t, M, MN, MC, hmid, g2, hu⟩ := midT ent adm hb h1
    obtain ⟨t', d, -, -, -⟩ := finish adm (by omega) hu
    exact ⟨t', _, M, _, MN, _, MC, Or.inl ⟨hd, s, o, ec, tr, hsm, heb, csp, admc, hE, hR, hrun, rfl, rfl, rfl⟩,
      hmid, (g1.trans g2).done d⟩

end

end Ssz.RISCV64.ssz_level_root
