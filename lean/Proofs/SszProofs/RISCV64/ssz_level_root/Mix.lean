import SszProofs.RISCV64.ssz_level_root.MixPre
import SszProofs.RISCV64.ssz_hash_pair.Main
import SszProofs.RISCV64.MerkleRecBytes

/-! `ssz_level_root` with a length mixed in: the call of `ssz_hash_pair` at 0x13e2 through its
`equal`, to the state at 0x13e6. -/

namespace Ssz.RISCV64.ssz_level_root

open Crypto.RISCV64
open Ssz.Contract.LevelRoot
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.MachineL (EqualAt)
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

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {s out : CPU}

/-- The length word's address. -/
abbrev xOf (e : Env) : Nat := (sp1 e).toNat + 16

theorem xOf_eq (adm : Adm b e m a) (hb : 144 ≤ b) : xOf e = (e.cpu.reg 2).toNat - 128 := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  unfold xOf; rw [sp1_toNat (by omega)]; omega

theorem x_frame (adm : Adm b e m a) (hb : 144 ≤ b) {p : Address} (hp : Within (xOf e) 32 p) : Frame e 144 p := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  rw [xOf_eq adm hb] at hp
  unfold Within at hp; unfold Frame
  generalize e.cpu.reg 2 = S at big hp
  constructor <;> bv_omega

theorem w2_stack (adm : Adm b e m a) (hb : 144 ≤ b) (len : Nat) :
    ∀ w ∈ W2 (sp1 e) len, ∀ i < 8, Machine.stack b e (w.1 + ofN i) := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  intro w hw i hi
  simp only [W2, List.nil_append, List.mem_append, List.mem_singleton] at hw
  rcases hw with ((rfl | rfl) | rfl) | rfl
  · exact stack_below (128 - i) (by omega) (by omega) big (by unfold sp1; generalize e.cpu.reg 2 = S at big; bv_omega)
  · exact stack_below (120 - i) (by omega) (by omega) big (by unfold sp1; generalize e.cpu.reg 2 = S at big; bv_omega)
  · exact stack_below (112 - i) (by omega) (by omega) big (by unfold sp1; generalize e.cpu.reg 2 = S at big; bv_omega)
  · exact stack_below (104 - i) (by omega) (by omega) big (by unfold sp1; generalize e.cpu.reg 2 = S at big; bv_omega)

theorem w2_far (adm : Adm b e m a) (hb : 144 ≤ b) (len : Nat) :
    ∀ w ∈ W2 (sp1 e) len, ∀ i < 8, 96 < (e.cpu.reg 2 - (w.1 + ofN i)).toNat := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  intro w hw i hi
  simp only [W2, List.nil_append, List.mem_append, List.mem_singleton] at hw
  unfold sp1 at hw
  generalize e.cpu.reg 2 = S at big hw
  rcases hw with ((rfl | rfl) | rfl) | rfl <;> bv_omega

theorem add_lit (S : Addr) : S + 0x10 + ofN 8 = S + 0x18 := by bv_omega
theorem add_lit2 (S : Addr) : S + 0x10 + ofN 16 = S + 0x20 := by bv_omega
theorem add_lit3 (S : Addr) : S + 0x10 + ofN 24 = S + 0x28 := by bv_omega

theorem x_eq : ofN (xOf e) = sp1 e + 0x10 := by
  unfold xOf; rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl

theorem slot_near (adm : Adm b e m a) (hb : 144 ≤ b) {k i : Nat} (hk : k < 11) (hi : i < 8) :
    (e.cpu.reg 2 - (Ssz.RISCV64.FrameMacros.slot (e.cpu.reg 2) k + ofN i)).toNat ≤ 96 := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  unfold Ssz.RISCV64.FrameMacros.slot
  generalize e.cpu.reg 2 = S at big
  bv_omega

theorem argRegs4 {t : CPU} {x0 x1 x2 x3 : Nat} (h0 : t.reg 10 = ofN x0) (h1 : t.reg 11 = ofN x1)
    (h2 : t.reg 12 = ofN x2) (h3 : t.reg 13 = ofN x3) :
    ∀ i (h : i < [x0, x1, x2, x3].length), t.reg (BitVec.ofNat 5 (10 + i)) = ofN [x0, x1, x2, x3][i] := by
  intro i h
  simp only [List.length_cons, List.length_nil] at h
  match i, h with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3

/-- A byte the stores of the length word leave, after the first call. -/
theorem keep2 {s2 : CPU} (adm : Adm b e m a) (hb : 144 ≤ b) (hs : s2.mem = writes out.mem (W2 (sp1 e) (L m a).length))
    {p : Address} (hp : ¬Machine.stack b e p) : s2.mem.read8 p = out.mem.read8 p := by
  rw [hs]; exact writes_keep_stack (w2_stack adm hb _) hp

/-- The call memory of the hash call is a `MixSetup`. -/
theorem mixSetup (ent : entry m a) (adm : Adm b e m a) (hb : 144 + 576 ≤ b) (h : After1 b e m a s out) {s2 : CPU}
    (hs : s2.mem = writes out.mem (W2 (sp1 e) (L m a).length)) : MixSetup m (mcOf s2) a (xOf e) := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hx0 := xOf_eq adm (by omega) (e := e)
  have cF := ent.1.2.2.1
  have shF := ent.1.2.2.2.2.2.1.2.1
  unfold Fits at cF shF
  obtain ⟨_, hres, _, _⟩ := subtreeRoot_call ent h.rs
  have R1 := hres _ _ h.post.res
  have kp : ∀ p, readable m a p → ¬Ssz.Contract.SubtreeRoot.writable (mcOf s) (subArgs e a) p →
      mcOf s2 p = m p := by
    intro p hp hn
    show s2.mem.read8 p = m p
    rw [keep2 adm (by omega) hs (fun hst => (adm.stackApart p hst).2.1 hp)]
    exact keep1 adm hb h.st h.post hp hn
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi
    have hw : Within a.ctx 64 (addr (a.ctx + i)) := by unfold Within addr; rw [toNat_of (by omega)]; omega
    exact kp _ (Or.inl (Or.inr (Or.inl hw))) (fun hc => ctx_notW ent hw (subW h.rs ent hc))
  · intro i hi
    have hw : Within (ctxSha m a.ctx) 24 (addr (ctxSha m a.ctx + i)) := by
      unfold Within addr; rw [toNat_of (by omega)]; omega
    exact kp _ (Or.inl (Or.inr (Or.inr (Or.inl (by unfold Within at hw ⊢; omega)))))
      (fun hc => sha_notW ent hw (subW h.rs ent hc))
  · refine ⟨by rw [hx0]; have := adm.spAligned; omega, by unfold Fits; rw [hx0]; have := (e.cpu.reg 2).isLt; omega⟩
  · apply apart_of_disj (by omega) (by omega) (by rw [hx0]; have := (e.cpu.reg 2).isLt; omega) shF
    intro p h1 h2
    exact (adm.stackApart p (frame_stack (by omega) (x_frame adm (by omega) h1))).2.1
      (Or.inl (Or.inr (Or.inr (Or.inl h2))))
  · show rootAt (fun p => s2.mem.read8 p) (xOf e) = _
    rw [hs]
    unfold W2
    exact rootAt_mixin_nested out.mem (by rw [hx0]; have := (e.cpu.reg 2).isLt; omega) (u64_lt m _)
      x_eq.symm (by rw [x_eq]; exact (add_lit _).symm) (by rw [x_eq]; exact (add_lit2 _).symm)
      (by rw [x_eq]; exact (add_lit3 _).symm)
  · have oF := ent.2.2.2.2.2.1.2
    unfold Fits at oF
    refine (Ssz.Proofs.Reference.Frame.rootAt_same (m := fun p => out.mem.read8 p) (fun i hi => ?_)).trans R1.2.1
    have hw : writable m a (addr (a.out + i)) := Or.inl (by unfold Within addr; rw [toNat_of (by omega)]; omega)
    exact keep2 adm (by omega) hs (fun hst => (adm.stackApart _ hst).2.2 hw)

theorem slot_away_loc (S : Addr) (big : 144 ≤ S.toNat) {k i j : Nat} (hk : k < 11) (hi : i < 8) (hj : j + 8 ≤ 48) :
    8 ≤ (slot S k + ofN i - (S + -(ofN 144) + ofN j)).toNat := by
  unfold slot; bv_omega


/-- The path with a length mixed in. -/
theorem pathMix (ent : entry m a) (adm : Adm b e m a) (hb : 144 + 576 ≤ b) (h : After1 b e m a s out)
    (hm : (L m a).mixin ≠ 0) :
    ∃ u A n cs, Seg e.base e.cpu.mem out 0 u 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      n ≤ 12 + ssz_hash_pair.steps ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧ AtFin b e m a u := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hx0 := xOf_eq adm (by omega) (e := e)
  have P := h.post
  obtain ⟨A1, R⟩ := mixPre ent adm hb h hm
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
  obtain ⟨out2, A, n, cs, seg, ok, hn, hc, P2⟩ := callStep eqH adm (LocalCallL.Auth.trans P.auth st2.auth)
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
  refine ⟨out2, A1 ++ A, 11 + n, [] ++ cs, (Seg.lift P.auth g2).trans seg,
    fun y hy => (List.mem_append.mp hy).elim (R.2 y) (ok y), ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_, P2.auth, P2.placed, P2.chg, ?_⟩⟩
  · have : ssz_hash_pair.stepBound (mcOf s2) (hpArgs a (xOf e)) = ssz_hash_pair.steps := rfl
    omega
  · intro c hcs
    rw [List.nil_append] at hcs
    rcases hc c hcs with h' | h'
    · rw [h', name_hash]; exact (by decide : "ssz_hash_pair" ∈ spec.callees)
    · exact (by decide : ∀ c ∈ Ssz.Contract.HashPair.spec.callees, c ∈ spec.callees) c h'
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
