import SszProofs.X86_64.ssz_progressive_root.PubBase

/-! One call in both runs of `ssz_progressive_root`: `P2` (two admissible entries that agree on `RdP`,
with the same placement and RSP) and the public numbers of both; the callee facts of the
`ssz_subtree_root` call at measure `n` (`sub_ok`); the two `ssz_subtree_root` call memories agree on
`RdS` (`sub_agree`, given that the `level` bytes of the two states are equal: `LvE`); the two
`ssz_hash_pair` call memories agree on `ctx.sha` (`hash_agree`). -/
namespace Ssz.X86_64.ssz_progressive_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ProgressiveRoot Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.Frame Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.CallSite.ProgressiveCall Ssz.Proofs.Reference.CallSite.MeasureP
  Ssz.Proofs.Reference.CallSite.ProgressiveBounds
open Ssz.X86_64.ssz_level_root (u64_of_read calleeName_st calleeName_hp ld stR stI movR leaI cmpMI zeroD retI)
open Crypto.ARM64.Imported (DataAccess)

/-- One run keeps the first 80 bytes of `level`. -/
def LvK (a : Args) (M N : Mem) : Prop := ∀ i, i < 80 → N.read (addr (a.level + i)) = M.read (addr (a.level + i))

theorem LvK.refl (a : Args) (M : Mem) : LvK a M M := fun _ _ => rfl

theorem LvK.trans {a : Args} {M N O : Mem} (h1 : LvK a M N) (h2 : LvK a N O) : LvK a M O :=
  fun i hi => (h2 i hi).trans (h1 i hi)

theorem LvE.keep {a : Args} {M₁ M₂ N₁ N₂ : Mem} (h : LvE a M₁ M₂) (k₁ : LvK a M₁ N₁) (k₂ : LvK a M₂ N₂) :
    LvE a N₁ N₂ := fun i hi => by rw [k₁ i hi, k₂ i hi]; exact h i hi

theorem within_eq_addr {c n : Nat} {p : Address} (h : Within c n p) (hf : c + n ≤ 2 ^ 64) :
    ∃ i, i < n ∧ p = addr (c + i) := by
  unfold Within at h
  refine ⟨p.toNat - c, by omega, ?_⟩
  apply BitVec.eq_of_toNat_eq
  simp only [addr]
  rw [toNat_ofNat_lt (by omega)]
  omega

/-- Two memories that agree on a state's `pubShared` bytes. -/
theorem l0_ag {m mt : Bytes} {c d : Nat} (hc : c + 64 ≤ 2 ^ 64) (h : L0Agree m mt c d) :
    AgreeOn (pubShared m c d) m mt := by
  intro p hp
  rcases hp with hp | hp | hp
  · exact h.desc p hp
  · obtain ⟨i, hi, rfl⟩ := within_eq_addr hp.1 (by omega)
    exact (h.ctx i (by omega))
  · exact h.zero p hp

theorem pub_eq {m mt : Bytes} {c d : Nat} (hv : DescriptorValid m d) (hc : c + 64 ≤ 2 ^ 64) (h : L0Agree m mt c d) :
    pubShared mt c d = pubShared m c d := pubShared_frame hv hc (l0_ag hc h)

theorem pub_val {m mt : Bytes} {c d : Nat} (hc : c + 64 ≤ 2 ^ 64) (h : L0Agree m mt c d) {p : Address}
    (hp : pubShared m c d p) : mt p = m p := l0_ag hc h p hp

/-- Two admissible entries of `ssz_progressive_root` with the same placement that agree on `RdP`. -/
structure P2 (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) : Prop where
  h₁ : Setup e₁ m₁ a (bProg m₁ a)
  h₂ : Setup e₂ m₂ a (bProg m₂ a)
  E : SameEnv e₁ e₂
  ag : ∀ p, RdP m₁ a p → m₁ p = m₂ p

namespace P2
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (P : P2 e₁ e₂ m₁ m₂ a)
include P

theorem agS : AgreeOn (RdP m₁ a) m₁ m₂ := fun p hp => (P.ag p hp).symm

theorem level80 : SameBytes m₁ m₂ a.level 80 :=
  sameBytes_of_agree (P.agS.mono fun _ hp => Or.inr (Or.inl hp)) (by have := P.h₁.levelFits; omega)

theorem range16 : SameBytes m₁ m₂ a.range 16 :=
  sameBytes_of_agree (P.agS.mono fun _ hp => Or.inr (Or.inr (Or.inl hp))) P.h₁.rangeFits

theorem desc : AgreeOn (descriptorBytes m₁ a.desc) m₁ m₂ := P.agS.mono fun _ hp => Or.inl (Or.inl hp)

theorem lvl_eq : L m₂ a = L m₁ a := levelAt_same P.level80

theorem cnt_eq : cnt m₂ a = cnt m₁ a := by show (L m₂ a).count = (L m₁ a).count; rw [P.lvl_eq]

theorem lo_eq : lo0 m₂ a = lo0 m₁ a :=
  u64At_same (sb_sub P.range16 (Nat.le_refl _) (by omega))

theorem d0_eq : d0 m₂ a = d0 m₁ a := u64_in P.range16 8 (by omega)

theorem hD : DescSame (descriptorAt m₁ a.desc) (descriptorAt m₂ a.desc) := descSame_of_agree P.h₁.entry.1.1 P.desc

theorem lv_eq : progLv m₂ a = progLv m₁ a := by
  unfold progLv; exact levelsOf_same P.hD _

theorem bnd : bProg m₂ a = bProg m₁ a := by unfold bProg; rw [P.lv_eq]

theorem rsp : e₂.cpu.regs.get .rsp = e₁.cpu.regs.get .rsp := P.E.rsp.symm

theorem sp : SP e₂ = SP e₁ := by unfold SP; rw [P.rsp]

theorem rF2 : rF e₂ = rF e₁ := by unfold rF; rw [P.rsp]

theorem tF2 : tF e₂ = tF e₁ := by unfold tF; rw [P.rsp]

theorem fs2 (k : Nat) : fs e₂ k = fs e₁ k := by unfold fs; rw [P.rsp]

theorem mu (n : Nat) (hμ : measure4 (D m₁ a) a.node .progressive < n + 1) :
    measure4 (D m₂ a) a.node .progressive < n + 1 := by
  have := measure4_same P.hD a.node .progressive
  exact this.symm ▸ hμ

end P2

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

theorem pubNW {p : Val} (hp : pubShared m a.ctx a.desc p) : ¬writable m a p := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s16, s17, s18, v19, v20, v21, e1, _, e3, _, c1, c2, _⟩ := h.entry
  obtain ⟨o1, o2, o3, o4⟩ := s17
  obtain ⟨l1, l2, l3, l4⟩ := s18
  obtain ⟨w1, w2, w3, w4⟩ := s16
  intro w
  have e1' : Apart a.ctx 64 (ctxSha m a.ctx) 88 := e1
  have e3' : Apart (ctxZero m a.ctx) (65 * 32) (ctxSha m a.ctx) 88 := e3
  have c1' : Apart a.desc (descriptorAt m a.desc).size (ctxSha m a.ctx) 88 := c1
  rcases hp with q | q | q <;> rcases w with w | w | w | w <;>
    simp only [Within, walkBytes, shaInput, descriptorBytes, ctxRd, levelSize] at q w <;>
    first
    | (simp only [Apart, levelSize] at o1; omega) | (simp only [Apart, levelSize] at o2; omega)
    | (simp only [Apart, levelSize] at o3; omega) | (simp only [Apart, levelSize] at o4; omega)
    | (simp only [Apart, levelSize] at l1; omega) | (simp only [Apart, levelSize] at l2; omega)
    | (simp only [Apart, levelSize] at l3; omega) | (simp only [Apart, levelSize] at l4; omega)
    | (simp only [Apart, levelSize] at w1; omega) | (simp only [Apart, levelSize] at w2; omega)
    | (simp only [Apart, levelSize] at w3; omega) | (simp only [Apart, levelSize] at w4; omega)
    | (simp only [Apart, levelSize] at e1'; omega) | (simp only [Apart, levelSize] at e3'; omega)
    | (simp only [Apart, levelSize] at c1'; omega)

theorem slotNW {p : Val} (hp : slotSpan (D m a) m a.node a.slot p) : ¬writable m a p := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s16, s17, s18, v19, v20, v21, e1, _, e3, _, c1, c2, _⟩ := h.entry
  intro w
  rcases w with w | w | w | w
  · exact v20 p hp w
  · exact v19 p hp w
  · exact v21 p hp (by
      simp only [Within, walkBytes, levelSize] at *; omega)
  · exact c2 p hp (by
      simp only [Within, shaInput] at *; omega)

end Setup

/-- The callee facts of the `ssz_subtree_root` call of `ssz_progressive_root` at measure `n`. -/
theorem sub_ok (J : ∀ n, Joint n) (n : Nat) (m : Bytes) (a : Args) (ent : entry m a)
    (hμ : measure4 (D m a) a.node .progressive < n + 1) (mc : Bytes) (r t lo d : Nat)
    (hs : SubSetup m mc a r t lo d) :
    LocalCall.EqualAt (withBC Ssz.Contract.SubtreeRoot.spec bSub) .x86_64 stSub (Sub.machineAt bSub) mc (stArgs a r t) ∧
    Ssz.Contract.SubtreeRoot.entry mc (stArgs a r t) ∧
    measure4 (Ssz.Contract.SubtreeRoot.D mc (stArgs a r t)) (stArgs a r t).node .subtree < n ∧
    bSub mc (stArgs a r t) = tS (progLv m a) ∧ tS (progLv m a) + 128 ≤ bProg m a ∧
    stSub mc (stArgs a r t) ≤ subStepsP cst K (progLv m a) := by
  obtain ⟨hl1, _⟩ := prog_stackT ent
  have hl : 1 ≤ progLv m a := hl1
  have hv : DescriptorValid m a.desc := ent.1.1
  obtain ⟨entS, _⟩ := ProgressiveCall.subtreeRoot_call ent hs
  obtain ⟨hag, _⟩ := ProgressiveCall.pkept_agree ent (fun p hr hw => hs.agree p ⟨hr, hw⟩)
  have hD := Frame.descSame_of_agree hv hag.desc
  have lvc : subLv mc (ProgressiveCall.stArgs a r t) = progLv m a := levelsOf_same hD _
  have mu : measure4 (Ssz.Contract.SubtreeRoot.D mc (ProgressiveCall.stArgs a r t)) (ProgressiveCall.stArgs a r t).node .subtree < n := by
    have e1 := measure4_same hD a.node .subtree
    have : measure4 (descriptorAt m a.desc) a.node .progressive < n + 1 := hμ
    exact e1.trans_lt (Nat.lt_of_lt_of_le (measure4_prog_sub _ _) (by omega))
  refine ⟨(J n).2.1 mc _ entS mu, entS, mu, by show tS (subLv mc (ProgressiveCall.stArgs a r t)) = _; rw [lvc], ?_,
    by show subStepsP cst K (subLv mc (ProgressiveCall.stArgs a r t)) ≤ _; rw [lvc]⟩
  show tS (progLv m a) + 128 ≤ tP (progLv m a)
  have := stackT_prog_sub hl
  omega

theorem prog_sub_ok (J : ∀ n, Joint n) (n : Nat) (m : Bytes) (a : Args) (ent : entry m a)
    (hμ : measure4 (D m a) a.node .progressive < n + 1) :
    ProgSubOk m a (bProg m a) (subStepsP cst K (progLv m a)) bSub stSub := by
  intro mc r t lo d hs
  obtain ⟨eq, _, _, bv, hb, st⟩ := sub_ok J n m a ent hμ mc r t lo d hs
  exact ⟨eq, by rw [bv]; exact hb, st⟩

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The two `ssz_subtree_root` call memories agree on the callee's `RdS`. -/
theorem sub_agree (P : P2 e₁ e₂ m₁ m₂ a) {v₁ v₂ : Cpu} {lo d : Nat} {acc₁ acc₂ : ByteArray}
    (c₁ : AtS e₁ m₁ a v₁ lo d acc₁) (c₂ : AtS e₂ m₂ a v₂ lo d acc₂) (hsp : SpineStart lo d)
    (hlo : lo < cnt m₁ a) (lv : LvE a v₁.mem v₂.mem) :
    ∀ p, RdS (mcS v₁) (stArgs a (rF e₁) (tF e₁)) p → mcS v₁ p = mcS v₂ p := by
  have hs₁ := P.h₁.sub_setup c₁ hsp hlo
  obtain ⟨hag₁, hspan₁⟩ := ProgressiveCall.pkept_agree P.h₁.entry (fun p hr hw => hs₁.agree p ⟨hr, hw⟩)
  have hv : DescriptorValid m₁ a.desc := P.h₁.entry.1.1
  have cf₁ := P.h₁.ctxFits
  have SA₁ : SlotAgree m₁ (mcS v₁) a.desc a.node a.slot := ⟨hv, P.h₁.entry.2.1.1, hag₁.desc, hspan₁⟩
  have SA₁₂ : SlotAgree m₁ m₂ a.desc a.node a.slot :=
    ⟨hv, P.h₁.entry.2.1.1, P.desc, P.agS.mono fun _ hp => Or.inr (Or.inr (Or.inr hp))⟩
  have span₁ := SA₁.slotSame.span
  have span₁₂ := SA₁₂.slotSame.span
  have ps₂ : pubShared m₂ a.ctx a.desc = pubShared m₁ a.ctx a.desc :=
    pubShared_frame hv cf₁ (P.agS.mono fun _ hp => Or.inl hp)
  have off₁ : ∀ p, ¬stack e₁ p → mcS v₁ p = v₁.mem.read p := fun p ns => P.h₁.mcS_off c₁ p ns
  have off₂ : ∀ p, ¬stack e₂ p → mcS v₂ p = v₂.mem.read p := fun p ns => P.h₂.mcS_off c₂ p ns
  have w1 : v₁.mem.readSize .q (nv (rF e₁)) = nv lo := by rw [← fs0]; exact c₁.ls.lo
  have w2 : v₂.mem.readSize .q (nv (rF e₁)) = nv lo := by
    have := c₂.ls.lo; rw [fs0, P.rF2] at this; exact this
  have z1 : v₁.mem.readSize .q (nv (rF e₁ + 8)) = nv d := c₁.ls.d
  have z2 : v₂.mem.readSize .q (nv (rF e₁ + 8)) = nv d := by
    have := c₂.ls.d
    have e8 : fs e₂ 8 = nv (rF e₂ + 8) := rfl
    rw [e8, P.rF2] at this; exact this
  have r := P.h₁.room
  have bg := P.h₁.big
  intro p hp
  rcases hp with ps | lvp | rg | sp
  · have h1 : pubShared m₁ a.ctx a.desc p := by
      rw [← pub_eq hv cf₁ hag₁]; exact ps
    have h2 : pubShared m₂ a.ctx a.desc p := by rw [ps₂]; exact h1
    have ns₁ : ¬stack e₁ p := P.h₁.readable_not_stack (Or.inl (pubShared_shared h1))
    have ns₂ : ¬stack e₂ p := P.h₂.readable_not_stack (Or.inl (pubShared_shared h2))
    rw [off₁ p ns₁, c₁.ls.core.keep p ns₁ (P.h₁.pubNW h1), off₂ p ns₂, c₂.ls.core.keep p ns₂ (P.h₂.pubNW h2)]
    exact P.ag p (Or.inl h1)
  · have lvp' : Within a.level 80 p := lvp
    obtain ⟨i, hi, rfl⟩ := within_eq_addr lvp' (by have := P.h₁.levelFits; omega)
    show mcS v₁ (addr (a.level + i)) = mcS v₂ (addr (a.level + i))
    rw [off₁ _ (P.h₁.level_not_stack _ (P.h₁.within_lvl i hi)), off₂ _ (P.h₂.level_not_stack _ (P.h₂.within_lvl i hi))]
    exact lv i hi
  · have rg' : rF e₁ ≤ p.toNat ∧ p.toNat < rF e₁ + 16 := rg
    have hR : (e₂.cpu.regs.get .rsp).toNat = (e₁.cpu.regs.get .rsp).toNat := by rw [P.rsp]
    rw [P.h₁.mcS_eq c₁ p (Or.inr (by unfold rF at rg'; omega)),
      P.h₂.mcS_eq c₂ p (Or.inr (by unfold rF at rg'; omega))]
    by_cases lo' : p.toNat < rF e₁ + 8
    · have pe : p = nv (rF e₁) + BitVec.ofNat 64 (p.toNat - rF e₁) := by
        rw [nv_add]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]; unfold rF at *; omega
      rw [pe]
      exact read_of_load (w1.trans w2.symm) _ (by omega)
    · have pe : p = nv (rF e₁ + 8) + BitVec.ofNat 64 (p.toNat - (rF e₁ + 8)) := by
        rw [nv_add]; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_ofNat]; unfold rF at *; omega
      rw [pe]
      exact read_of_load (z1.trans z2.symm) _ (by omega)
  · have e1 : slotSpan (Ssz.Contract.SubtreeRoot.D (mcS v₁) (stArgs a (rF e₁) (tF e₁))) (mcS v₁)
        (stArgs a (rF e₁) (tF e₁)).node (stArgs a (rF e₁) (tF e₁)).slot =
        slotSpan (descriptorAt m₁ a.desc) m₁ a.node a.slot := span₁
    rw [e1] at sp
    have sp₂ : slotSpan (descriptorAt m₂ a.desc) m₂ a.node a.slot p := by rw [span₁₂]; exact sp
    have ns₁ : ¬stack e₁ p := P.h₁.readable_not_stack (Or.inr (Or.inr (Or.inr sp)))
    have ns₂ : ¬stack e₂ p := P.h₂.readable_not_stack (Or.inr (Or.inr (Or.inr sp₂)))
    rw [off₁ p ns₁, c₁.ls.core.keep p ns₁ (P.h₁.slotNW sp), off₂ p ns₂, c₂.ls.core.keep p ns₂ (P.h₂.slotNW sp₂)]
    exact P.ag p (Or.inr (Or.inr (Or.inr sp)))

end


section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The two `ssz_hash_pair` call memories agree on `ctx.sha`. -/
theorem hash_agree (P : P2 e₁ e₂ m₁ m₂ a) {v₁ v₂ : Cpu} {lo d : Nat} {acc₁ acc₂ tr₁ tr₂ : ByteArray}
    (c₁ : AtH e₁ m₁ a v₁ lo d acc₁ tr₁) (c₂ : AtH e₂ m₂ a v₂ lo d acc₂ tr₂) :
    ∀ p, Within (a.ctx + 32) 8 p → mcH v₁ p = mcH v₂ p := by
  intro p hp
  have cf := P.h₁.ctxFits
  have s₁ := (P.h₁.hash_setup c₁).ctxSame
  have s₂ := (P.h₂.hash_setup c₂).ctxSame
  unfold Within at hp
  have pe : p = addr (a.ctx + (p.toNat - a.ctx)) := by
    apply BitVec.eq_of_toNat_eq; simp only [addr]; rw [toNat_ofNat_lt (by omega)]; omega
  rw [pe, s₁ _ (by omega), s₂ _ (by omega), ← pe]
  exact P.ag p (Or.inl (Or.inr (Or.inl ⟨by unfold Within; omega, by unfold Within; omega⟩)))

end

end Ssz.X86_64.ssz_progressive_root
