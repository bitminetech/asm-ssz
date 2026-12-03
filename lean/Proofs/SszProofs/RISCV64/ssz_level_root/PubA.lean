import SszProofs.RISCV64.MerkleRecPubX
import SszProofs.RISCV64.MerkleRecPub3
import SszProofs.RISCV64.ssz_level_root.Mix

/-! `ssz_level_root` pieces with exact access lists, for the two-run proof (`Pub.lean`).

- `pre_acc`, `mixPre_acc`: `pre` and `mixPre` with the access list written out (`extract_witness`).
- `callSubT`, `pathZeroT`, `pathMixT`: `callSub`, `pathZero`, `pathMix` with the callee entry,
  its finished run and the exact accesses (copies of those proofs, through `callTrace`). -/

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
open Ssz.Proofs.Reference.CallSite.LevelRootCall (RangeSetup MixSetup stArgs hpArgs subtreeRoot_call hashPair_call)

local notation "ofN" => BitVec.ofNat 64

extract_witness pre as pre_acc
extract_witness mixPre as mixPre_acc

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {s out : CPU}

/-- `callSub` with the callee trace. -/
theorem callSubT (ent : entry m a) (adm : Adm b e m a) (hb : 144 + 576 ≤ b)
    {sbS : Bytes → Ssz.Contract.SubtreeRoot.Args → Nat}
    (eqS : ∀ mc, Ssz.Contract.SubtreeRoot.entry mc (subArgs e a) → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbS (Sub.machine (b - 144)) mc (subArgs e a))
    {s : CPU} (st : St Tr e.base e.cpu 0x13c2 (W1 e.cpu (L m a).depth) (viewJ a (sp1 e)) s) :
    ∃ (out : CPU) (ec : Env) (trace : List Event), ec.cpu = (Op.base (.jal 1 0x4e)).step s ∧ ec.base = e.base ∧
      Admissible Image.ssz_subtree_root (Sub.args (subArgs e a)) (b - 144)
        (Ssz.Contract.SubtreeRoot.spec.readable (mcOf s) (subArgs e a))
        (Ssz.Contract.SubtreeRoot.spec.writable (mcOf s) (subArgs e a)) ec (mcOf s) ∧
      Ssz.Contract.SubtreeRoot.entry (mcOf s) (subArgs e a) ∧ AgreeOn (descriptorBytes m a.desc) m (mcOf s) ∧
      runCall e.base ec.cpu 0 trace.length = some (out, trace) ∧
      Seg e.base e.cpu.mem s 0 out 0 ([.fetch s.pc 4] ++ Machine.accesses trace) (1 + trace.length)
        (Machine.calleeName e.base (routineBase e.base Image.ssz_subtree_root) :: Machine.calls e.base trace) ∧
      Post Ssz.Contract.SubtreeRoot.spec b e (writable m a) m 144 (b - 144) (mcOf s) (subArgs e a) s out ∧
      RangeSetup m (mcOf s) a (sp1 e).toNat := by
  have F := facts ent adm
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hR := rangeSetup ent adm (by omega) st
  obtain ⟨hE, -, hRd, hWr⟩ := subtreeRoot_call ent hR
  have hD : AgreeOn (descriptorBytes m a.desc) m (mcOf s) := fun p hp => hR.agree p (Or.inl (Or.inl hp))
  have K := viewJ_known st.known
  have hw := work_ge ent
  obtain ⟨⟨_, ⟨_, cF, _⟩⟩, _, _, lF, ⟨_, _, wF⟩, ⟨_, oF⟩, _⟩ := ent
  unfold Fits at cF lF wF oF
  have hsp : (sp1 e) = ofN (sp1 e).toNat := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  obtain ⟨out, ec, trace, hec, heb, admc, hrun, seg, P⟩ := callTrace (eqS _ hE hD) adm st.auth st.pc Listed.at_32 (by imgR)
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
  exact ⟨out, ec, trace, hec, heb, admc, hE, hD, hrun, seg, P, hR⟩

/-- `pathZero` with the exact accesses. -/
theorem pathZeroT (ent : entry m a) (adm : Adm b e m a) (hb : 144 + 576 ≤ b) (h : After1 b e m a s out)
    (h0 : (L m a).mixin = 0) :
    ∃ u, Seg e.base e.cpu.mem out 0 u 0 ([.fetch (e.base + ofN 0x13c6) 4, .read (ofN a.level + 0x30) .double] ++
      [.fetch (e.base + ofN 0x13ca) 4]) 2 [] ∧ AtFin b e m a u := by
  have R := (mixinLoad ent adm hb h).trans (q1 (fun _ _ => Footprint.ok_fetch _ _)
    (brT (c := .eq) (vx := ofN (L m a).mixin) (vy := 0) at_3a (by imgR) (by decide) rfl rfl
      (by rw [h0]; rfl) (T := 0x13e6) (by decide)))
  obtain ⟨u, g, su⟩ := R.1 h.post.placed out (st1 h)
  have P := h.post
  have mu : u.mem = out.mem := su.mem
  obtain ⟨_, hres, _, _⟩ := subtreeRoot_call ent h.rs
  have R1 := hres _ _ P.res
  refine ⟨u, Seg.lift P.auth g, ⟨su.pc, su.known 2 _ rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [su.frame 8 rfl, P.saved 8 (by decide), h.st.frame 8 rfl]
  · rw [su.frame 27 rfl, P.saved 27 (by decide), h.st.frame 27 rfl]
  · intro k hk; rw [mu]; exact slots1 adm hb h hk
  · exact LocalCallL.Auth.trans P.auth su.auth
  · rw [mu]; exact P.placed
  · rw [mu]; exact P.chg
  · have := R1.2.2.2 h0
    rw [mu]; exact this

/-- `pathMix` with the hash call trace. -/
theorem pathMixT (ent : entry m a) (adm : Adm b e m a) (hb : 144 + 576 ≤ b) (h : After1 b e m a s out)
    (hm : (L m a).mixin ≠ 0) :
    ∃ (u s2 : CPU) (ec : Env) (trace : List Event), ec.base = e.base ∧
      ssz_hash_pair.Adm ec (mcOf s2) (hpArgs a (xOf e)) ∧ Ssz.Contract.HashPair.entry (mcOf s2) (hpArgs a (xOf e)) ∧
      Ssz.Contract.HashPair.sha (mcOf s2) (hpArgs a (xOf e)) = ctxSha m a.ctx ∧
      runCall e.base ec.cpu 0 trace.length = some (u, trace) ∧ ec.cpu.reg 2 = (sp1 e) ∧
      Seg e.base e.cpu.mem out 0 u 0 (mixPre_acc_A (e := e) (a := a) ++ ([.fetch (e.base + ofN 0x13e2) 4] ++
        Machine.accesses trace)) (11 + (1 + trace.length))
        ([] ++ (Machine.calleeName e.base (routineBase e.base Image.ssz_hash_pair) :: Machine.calls e.base trace)) ∧
      AtFin b e m a u := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hx0 := xOf_eq adm (by omega) (e := e)
  have P := h.post
  have R := mixPre_acc ent adm hb h hm
  obtain ⟨s2, g2, st2⟩ := R.1 P.placed out (st1 h)
  have MS := mixSetup ent adm hb h st2.mem
  obtain ⟨hE2, hres2, hRd2, hWr2⟩ := hashPair_call ent MS hm
  have eqH : EqualAt Ssz.Contract.HashPair.spec .riscv64 ssz_hash_pair.stepBound
      (MachineL.machine Image.ssz_hash_pair ssz_hash_pair.args ssz_hash_pair.bound
        Ssz.Contract.HashPair.spec.readable Ssz.Contract.HashPair.spec.writable) (mcOf s2) (hpArgs a (xOf e)) :=
    (MachineL.equal_iff _ _ _ _).mp ssz_hash_pair.equal _ _ hE2
  have k10 : s2.reg 10 = ofN a.ctx := st2.known 10 _ rfl
  have k11 : s2.reg 11 = ofN a.out := st2.known 11 _ rfl
  have k12 : s2.reg 12 = sp1 e + 0x10 := st2.known 12 _ rfl
  have k13 : s2.reg 13 = ofN a.out := st2.known 13 _ rfl
  have k2 : s2.reg 2 = sp1 e := st2.known 2 _ rfl
  have cF := ent.1.2.2.1
  have oF := ent.2.2.2.2.2.1.2
  unfold Fits at cF oF
  obtain ⟨out2, ec, trace, hec, heb, admc, hrun, seg, P2⟩ := callTrace eqH adm (LocalCallL.Auth.trans P.auth st2.auth)
    st2.pc at_52 (by imgR) (by decide) (by decide) (fun _ => rfl)
    (by rw [st2.mem]; exact Chg.writes P.chg (w2_stack adm (by omega) _)) (by rw [k2]; exact sp1_eq)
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
  have hshaE : ctxSha (mcOf s2) a.ctx = ctxSha m a.ctx :=
    (Ssz.Proofs.Reference.Frame.ctx_fields_frame MS.ctxSame).2.2.2.2.1
  obtain ⟨_, hres, _, _⟩ := subtreeRoot_call ent h.rs
  have R1 := hres _ _ P.res
  have lF : a.level + 96 ≤ 2 ^ 64 := ent.2.2.2.1
  have lvl : Ssz.Contract.L0.WalkOf m (valueLevel (D m a) m a.node a.slot) (levelAt (fun p => out2.mem.read8 p) a.level) := by
    rw [Ssz.Proofs.Reference.Frame.levelAt_same (m := fun p => out.mem.read8 p) (fun i hi => ?_)]
    · exact R1.2.2.1
    · have hw : Within a.level 96 (addr (a.level + i)) := by unfold Within addr; rw [toNat_of (by omega)]; omega
      have hrd : readable m a (addr (a.level + i)) := Or.inr (Or.inl hw)
      have ns : ¬Machine.stack b e (addr (a.level + i)) := fun hst => (adm.stackApart _ hst).2.1 hrd
      rw [P2.keep _ ?_ (fun hcs => ns (cstack_stack (show 576 + 144 ≤ b by omega) hcs))]
      · exact keep2 adm (by omega) st2.mem ns
      · obtain ⟨_, _, _, _, _, _, _, _, h3, _, _, h6, _⟩ := ent
        have h6' := h6.2.2.1
        intro hw2
        rcases hw2 with hw2 | hw2
        · have hw2' : Within a.out 32 (addr (a.level + i)) := hw2
          unfold Apart at h3; unfold Within at hw hw2'; unfold levelSize at h3; omega
        · have hw2' : Within (ctxSha (mcOf s2) a.ctx + 24) 64 (addr (a.level + i)) := hw2
          rw [hshaE] at hw2'
          unfold Apart at h6'; unfold Within at hw hw2'; unfold levelSize at h6'; omega
  rw [st2.pc] at seg
  refine ⟨out2, s2, ec, trace, heb, admc, hE2, hshaE, hrun, by rw [hec, jal_reg' _ _ (by decide) (by decide), k2],
    (Seg.lift P.auth g2).trans seg, ⟨?_, ?_, ?_, ?_, ?_, P2.auth, P2.placed, P2.chg, ?_⟩⟩
  · rw [P2.pc, st2.pc, show (4#64 : Addr) = ofN 4 from rfl, Ssz.RISCV64.Ops.pc_add]
  · rw [P2.sp, k2]
  · rw [P2.saved 8 (by decide), st2.frame 8 rfl, P.saved 8 (by decide), h.st.frame 8 rfl]
  · rw [P2.saved 27 (by decide), st2.frame 27 rfl, P.saved 27 (by decide), h.st.frame 27 rfl]
  · intro k hk
    rw [← slots1 adm hb h hk]
    refine Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => ?_)
    rw [P2.fkeep _ (slot_frame adm (by omega) hk hi)]
    show s2.mem.read8 _ = _
    rw [st2.mem]
    apply writes_read8_keep
    intro w hw j hj he
    have hfar := w2_far adm (by omega) (L m a).length w hw j hj
    rw [← he] at hfar
    have hf := slot_near adm (show 144 ≤ b by omega) hk hi
    omega
  · exact (hres2 _ _ P2.res).2.2 lvl

end

end Ssz.RISCV64.ssz_level_root
