import SszProofs.X86_64.ssz_value_level.Top

/-! Label 1 to the `ret` from the entry, in contract terms: every path, its accesses
(`trTail`) and the level it writes, against the branch-level reference `valueLevelWalk`. -/
namespace Ssz.X86_64.ssz_value_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ValueLevel Ssz.Contract.L0 Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- Label 1 to the `ret`. -/
def trTail (rd : Nat → Nat) (ctx node slot lv : Nat) (sp : Val) : Nat × List DataAccess :=
  if rd (slot + 16) ≠ 0 then
    if rd node = 9 then ((trL40 rd lv node ctx sp).1 + 10, trA1 lv ++ (trL40 rd lv node ctx sp).2)
    else ((trPart rd lv node ctx sp).1 + 4 + 13,
      trA1 lv ++ ([rd8 (nv (rd slot) + 8 + 0), rd8 (nv (rd slot) + 8 + 8)] ++ (trPart rd lv node ctx sp).2))
  else if rd (node + 24) = 0 then
    ((trPart rd lv node ctx sp).1 + 4 + 3 + 8,
      trA1 lv ++ ([rd8 (nv node + 0x18)] ++ ([rd8 (nv (rd slot) + 0), rd8 (nv (rd slot) + 8)] ++
        (trPart rd lv node ctx sp).2)))
  else if rd node = 9 then
    ((trL40 rd lv node ctx sp).1 + 5 + 8, trA1 lv ++ ([rd8 (nv node + 0x18)] ++ (trL40 rd lv node ctx sp).2))
  else if rd node = 7 then
    ((tr30 rd lv (rd (node + 16) * 72 + rd ctx) sp).1 + 12 + 8,
      trA1 lv ++ ([rd8 (nv node + 0x18), rd8 (nv node + 0x10), rd8 (nv ctx + 0), rd8 (nv node + 8)] ++
        (tr30 rd lv (rd (node + 16) * 72 + rd ctx) sp).2))
  else (8 + 7 + 8, trA1 lv ++ ([rd8 (nv node + 0x18)] ++ tr50 lv sp))

/-- The whole run. -/
def trTop (rd : Nat → Nat) (ctx node slot lv : Nat) (sp : Val) : Nat × List DataAccess :=
  ((trTail rd ctx node slot lv sp).1 + (if rd (node + 56) ≤ 1 then 8 else 10),
    trAP node slot ++ (trTail rd ctx node slot lv sp).2)

/-- The 64-bit sums of the part kinds that the entry conditions do not bound (findings C1, C2):
the part address `b + offset` (or `p + offset` for a nested value) and, for a `BitList`, `count + 7`. -/
def NoWrap (m : Bytes) (a : Args) : Prop :=
  let s := slotRef m a
  let n := ((D m a).node? (nodeIndex m a)).getD default
  (s.form ≠ formPlace → n.kind ≠ kindContainer →
    s.p + partOffset m (s.p + 8) < 2 ^ 64 ∧ (n.kind = kindBitList → partCount m (s.p + 8) + 7 < 2 ^ 64)) ∧
  (s.form = formPlace → n.sszSize = 0 →
    s.b + partOffset m s.p < 2 ^ 64 ∧ (n.kind = kindBitList → partCount m s.p + 7 < 2 ^ 64))

/-- A packed level's length plus 31 is below 2^64. -/
def PackedFits (m : Bytes) (a : Args) : Prop :=
  (valueLevelWalk (D m a) m (nodeIndex m a) (slotRef m a)).mode = modePacked →
    (valueLevelWalk (D m a) m (nodeIndex m a) (slotRef m a)).b + 31 < 2 ^ 64

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem walk_eq : valueLevelWalk (D m a) m (nodeIndex m a) (slotRef m a) =
    if F m a ≠ 0 then
      (if K m a = 9 then vlFields (vlPrologue (levelDepth (C m a))) a.node (u64At m (a.node + 8)) (P m a)
       else vlPart (D m a) (vlPrologue (levelDepth (C m a))) (nodeIndex m a) (P m a + u64At m (P m a + 8))
         (u64At m (P m a + 8 + 8)))
    else if u64At m (a.node + 24) = 0 then
      vlPart (D m a) (vlPrologue (levelDepth (C m a))) (nodeIndex m a) (B m a + u64At m (P m a)) (u64At m (P m a + 8))
    else if K m a = 9 then vlFields (vlPrologue (levelDepth (C m a))) a.node (u64At m (a.node + 8)) (P m a)
    else if K m a = 7 then
      vlElements (D m a) (vlPrologue (levelDepth (C m a))) (u64At m (a.node + 16)) (P m a) (u64At m (a.node + 8))
    else vlPacked (vlPrologue (levelDepth (C m a))) (P m a) (u64At m (a.node + 24)) := by
  unfold valueLevelWalk
  rw [h.node_eq, ← h.node_index.2]
  rfl

omit h in
theorem nv_add_mod (x y : Nat) : nv x + nv y = nv ((x + y) % 2 ^ 64) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

/-- Label 1 to the `ret` for a slot not in place. -/
theorem top_nested {u : Cpu} {R : Regs} (st : At1 (e := e) (m := m) (a := a) u R) (hF : F m a ≠ 0) :
    ∃ Mf, Fin e.link u (trTail (u64At m) a.ctx a.node a.slot a.level (e.cpu.regs.get .rsp)).1
      (trTail (u64At m) a.ctx a.node a.slot a.level (e.cpu.regs.get .rsp)).2 Mf ∧ Keep e a Mf ∧
      (NoWrap m a → PackedFits m a → HoldsLevel Mf.read a.level (valueLevelWalk (D m a) m (nodeIndex m a) (slotRef m a))) := by
  have hn := h.node_index
  have kw : Keep e a (WP R e.cpu.mem) := h.keep_W1 st.rcx
  have pw : Pre (WP R e.cpu.mem) a.level _ := h.pre_W1 st.rcx st.rdx
  have r10 : R.get .r10 ≠ 0 := by
    rw [st.r10]; intro c; have := congrArg BitVec.toNat c
    rw [toNat_ofNat_lt (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _)] at this; exact hF this
  have Kl : K m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have sn := h.slot_nested hF
  by_cases k9 : K m a = 9
  · obtain ⟨u1, k1, t1⟩ := at1_cont st.tt r10 (by rw [st.r11, k9]; rfl)
    obtain ⟨Mf, fin, kf, lf⟩ := h.run40 t1 kw pw st.rcx st.rsp _ hn.1 (by rw [st.rsi, hn.2]) st.rdi (P m a) st.r8
      (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _) (by rw [vlPrologue_depth, ← hn.2])
      (fun _ => by rw [← hn.2]; exact h.container_fields k9)
    refine ⟨Mf, (k1.fin fin).congr (by simp [trTail, hF, k9]) ?_, kf, fun _ _ => ?_⟩
    · simp [trTail, hF, k9, A1, trA1, wr, st.rcx, ← hn.2]
    · rw [h.walk_eq, if_pos hF, if_pos k9]; rw [← hn.2] at lf; exact lf
  · have r11 : R.get .r11 ≠ 9 := by
      rw [st.r11]; intro c; apply k9
      have := congrArg BitVec.toNat c; rwa [toNat_ofNat_lt Kl] at this
    obtain ⟨u1, k1, t1⟩ := at1_part st.tt r10 r11
    obtain ⟨u2, k2, t2⟩ := at20 t1
    obtain ⟨s24, hk⟩ := sn.2.2.2 k9
    have rd : ∀ k j, k + j < 24 → readable m a (BitVec.ofNat 64 (P m a + k + j)) := fun k j hj => by
      rw [Nat.add_assoc]; exact sn.2.2.1 _ (within_of sn.2.1 (by omega) (by omega))
    have o1 : (WP R e.cpu.mem).readSize .q (nv (P m a) + 8 + 0) = nv (u64At m (P m a + 8)) := by
      rw [show nv (P m a) + 8 + 0 = nv (P m a) + nv 8 from BitVec.add_zero _]
      exact h.load_atN kw (P m a) 8 (by decide) (by omega) (fun j hj => rd 8 j (by omega))
    have c1 : (WP R e.cpu.mem).readSize .q (nv (P m a) + 8 + 8) = nv (u64At m (P m a + 8 + 8)) := by
      rw [show nv (P m a) + 8 + 8 = nv (P m a + 8) + nv 8 by
        apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]; try omega]
      exact h.load_atN kw (P m a + 8) 8 (by decide) (by omega) (fun j hj => by
        rw [Nat.add_assoc (P m a)]; exact rd 16 j (by omega))
    have R20e : ∀ g, g ≠ .rax → g ≠ .r10 → g ≠ .r8 → g ≠ .r9 →
        (R20 ((R.set .r9 (R.get .r8)).set .r8 (R.get .r8 + 8)) (WP R e.cpu.mem)).get g = R.get g := by
      intro g h1 h2 h3 h4
      simp only [R20, Regs.get_set_ne _ _ _ _ (Ne.symm h1), Regs.get_set_ne _ _ _ _ (Ne.symm h2),
        Regs.get_set_ne _ _ _ _ (Ne.symm h3), Regs.get_set_ne _ _ _ _ (Ne.symm h4)]
    obtain ⟨Mf, fin, kf, lf⟩ := h.runPart t2 kw pw (by rw [R20e _ (by decide) (by decide) (by decide) (by decide), st.rcx])
      (by rw [R20e _ (by decide) (by decide) (by decide) (by decide), st.rsp])
      (by rw [R20e _ (by decide) (by decide) (by decide) (by decide), st.rsi])
      (by rw [R20e _ (by decide) (by decide) (by decide) (by decide), st.rdi])
      ((u64At m (P m a + 8) + P m a) % 2 ^ 64) (u64At m (P m a + 8 + 8))
      (by simp only [R20, Regs.get_set_same, Regs.get_set_ne _ _ _ _ (show GPR.r8 ≠ .r9 by decide), st.r8, o1]
          rw [nv_add_mod])
      (by unfold R20; rw [Regs.get_set_ne _ _ _ _ (show GPR.r8 ≠ .r10 by decide), Regs.get_set_same,
            Regs.get_set_same, st.r8, c1])
      (by rw [R20e _ (by decide) (by decide) (by decide) (by decide), st.r11]) (Nat.mod_lt _ (by decide))
      (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _) (by omega)
      (by rw [vlPrologue_depth]) (fun k9' _ => h.container_fields k9')
    refine ⟨Mf, ((k1.trans k2).fin fin).congr (by simp [trTail, hF, k9]) ?_, kf, fun nw pk => ?_⟩
    · simp [trTail, hF, k9, A1, trA1, wr, rd8, st.rcx, st.r8]
    · have nw1 := nw.1 hF (by rw [h.node_eq]; exact k9)
      have pa : (u64At m (P m a + 8) + P m a) % 2 ^ 64 = P m a + u64At m (P m a + 8) := by
        have : P m a + u64At m (P m a + 8) < 2 ^ 64 := nw1.1
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [pa] at lf
      rw [h.walk_eq, if_pos hF, if_neg k9]
      refine lf (fun k6 => ?_) (fun hp => ?_)
      · exact nw1.2 (by rw [h.node_eq]; exact k6)
      · have := pk (by rw [h.walk_eq, if_pos hF, if_neg k9]; exact hp)
        rw [h.walk_eq, if_pos hF, if_neg k9] at this; exact this

/-- Label 1 to the `ret` for a slot in place. -/
theorem top_place {u : Cpu} {R : Regs} (st : At1 (e := e) (m := m) (a := a) u R) (hF : F m a = 0) :
    ∃ Mf, Fin e.link u (trTail (u64At m) a.ctx a.node a.slot a.level (e.cpu.regs.get .rsp)).1
      (trTail (u64At m) a.ctx a.node a.slot a.level (e.cpu.regs.get .rsp)).2 Mf ∧ Keep e a Mf ∧
      (NoWrap m a → PackedFits m a → HoldsLevel Mf.read a.level (valueLevelWalk (D m a) m (nodeIndex m a) (slotRef m a))) := by
  have hn := h.node_index
  have kw : Keep e a (WP R e.cpu.mem) := h.keep_W1 st.rcx
  have pw : Pre (WP R e.cpu.mem) a.level _ := h.pre_W1 st.rcx st.rdx
  have r10 : R.get .r10 = 0 := by rw [st.r10, hF]; rfl
  have nF : ¬F m a ≠ 0 := fun c => c hF
  have Kl : K m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have Sl := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt m (a.node + 24)
  obtain ⟨u1, k1, t1⟩ := at1_place st.tt r10
  have ls : (WP R e.cpu.mem).readSize .q (R.get .rsi + 0x18) = nv (u64At m (a.node + 24)) := by
    rw [st.rsi, hn.2]; exact h.load_node kw _ hn.1 0x18 (by decide)
  have ne9 : K m a ≠ 9 → R.get .r11 ≠ 9 := fun k9 c => by
    rw [st.r11] at c; apply k9; have := congrArg BitVec.toNat c; rwa [toNat_ofNat_lt Kl] at this
  by_cases s0 : u64At m (a.node + 24) = 0
  · obtain ⟨u2, k2, t2⟩ := at10_part t1 (by rw [ls, s0]; rfl)
    obtain ⟨u3, k3, t3⟩ := at20 t2
    obtain ⟨pf, rdb, hk⟩ := h.slot_place_part hF (by show u64At m (a.node + 24) = 0; exact s0)
    have rd : ∀ k j, k + j < 16 → readable m a (BitVec.ofNat 64 (P m a + k + j)) := fun k j hj => by
      rw [Nat.add_assoc]; exact rdb _ (within_of pf (by omega) (by omega))
    have o1 : (WP R e.cpu.mem).readSize .q (nv (P m a) + 0) = nv (u64At m (P m a)) := by
      rw [show nv (P m a) + 0 = nv (P m a) + nv 0 from rfl]
      have := h.load_atN kw (P m a) 0 (by decide) (by omega) (fun j hj => rd 0 j (by omega))
      simpa using this
    have c1 : (WP R e.cpu.mem).readSize .q (nv (P m a) + 8) = nv (u64At m (P m a + 8)) :=
      h.load_atN kw (P m a) 8 (by decide) (by omega) (fun j hj => rd 8 j (by omega))
    have R20e : ∀ g, g ≠ .rax → g ≠ .r10 → g ≠ .r8 →
        (R20 (R.set .rax 0) (WP R e.cpu.mem)).get g = R.get g := by
      intro g h1 h2 h3
      simp only [R20, Regs.get_set_ne _ _ _ _ (Ne.symm h1), Regs.get_set_ne _ _ _ _ (Ne.symm h2),
        Regs.get_set_ne _ _ _ _ (Ne.symm h3)]
    obtain ⟨Mf, fin, kf, lf⟩ := h.runPart t3 kw pw (by rw [R20e _ (by decide) (by decide) (by decide), st.rcx])
      (by rw [R20e _ (by decide) (by decide) (by decide), st.rsp])
      (by rw [R20e _ (by decide) (by decide) (by decide), st.rsi])
      (by rw [R20e _ (by decide) (by decide) (by decide), st.rdi])
      ((u64At m (P m a) + B m a) % 2 ^ 64) (u64At m (P m a + 8))
      (by unfold R20; rw [Regs.get_set_same, Regs.get_set_ne _ _ _ _ (show GPR.rax ≠ .r8 by decide),
            Regs.get_set_ne _ _ _ _ (show GPR.rax ≠ .r9 by decide), st.r8, st.r9, o1, nv_add_mod])
      (by unfold R20; rw [Regs.get_set_ne _ _ _ _ (show GPR.r8 ≠ .r10 by decide), Regs.get_set_same,
            Regs.get_set_ne _ _ _ _ (show GPR.rax ≠ .r8 by decide), st.r8, c1])
      (by rw [R20e _ (by decide) (by decide) (by decide), st.r11]) (Nat.mod_lt _ (by decide))
      (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _) hk
      (by rw [vlPrologue_depth]) (fun k9' _ => h.container_fields k9')
    refine ⟨Mf, (((k1.trans k2).trans k3).fin fin).congr (by simp [trTail, hF, s0]) ?_, kf, fun nw pk => ?_⟩
    · simp [trTail, hF, s0, A1, trA1, wr, rd8, st.rcx, st.r8, st.rsi]
    · have nw2 := nw.2 hF (by rw [h.node_eq]; exact s0)
      have pa : (u64At m (P m a) + B m a) % 2 ^ 64 = B m a + u64At m (P m a) := by
        have : B m a + u64At m (P m a) < 2 ^ 64 := nw2.1
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [pa] at lf
      rw [h.walk_eq, if_neg nF, if_pos s0]
      refine lf (fun k6 => ?_) (fun hp => ?_)
      · exact nw2.2 (by rw [h.node_eq]; exact k6)
      · have := pk (by rw [h.walk_eq, if_neg nF, if_pos s0]; exact hp)
        rw [h.walk_eq, if_neg nF, if_pos s0] at this; exact this
  have sv : (WP R e.cpu.mem).readSize .q (R.get .rsi + 0x18) ≠ 0 := by
    rw [ls]; intro c; have := congrArg BitVec.toNat c; rw [toNat_ofNat_lt Sl] at this; exact s0 this
  by_cases k9 : K m a = 9
  · obtain ⟨u2, k2, t2⟩ := at10_cont t1 sv (by rw [st.r11, k9]; rfl)
    obtain ⟨Mf, fin, kf, lf⟩ := h.run40 t2 kw pw (by rw [Regs.get_set_ne _ _ _ _ (by decide), st.rcx])
      (by rw [Regs.get_set_ne _ _ _ _ (by decide), st.rsp]) _ hn.1
      (by rw [Regs.get_set_ne _ _ _ _ (by decide), st.rsi, hn.2])
      (by rw [Regs.get_set_ne _ _ _ _ (by decide), st.rdi]) (P m a)
      (by rw [Regs.get_set_ne _ _ _ _ (by decide), st.r8]) (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _)
      (by rw [vlPrologue_depth, ← hn.2]) (fun _ => by rw [← hn.2]; exact h.container_fields k9)
    refine ⟨Mf, ((k1.trans k2).fin fin).congr (by simp [trTail, hF, s0, k9]) ?_, kf, fun _ _ => ?_⟩
    · simp [trTail, hF, s0, k9, A1, trA1, wr, rd8, st.rcx, st.rsi, ← hn.2]
    · rw [h.walk_eq, if_neg nF, if_neg s0, if_pos k9]; rw [← hn.2] at lf; exact lf
  by_cases k7 : K m a = 7
  · obtain ⟨u2, k2, t2⟩ := at10_vec t1 sv (by rw [st.r11, k7]; rfl)
    have ef := h.elem_facts (Or.inl k7)
    rw [h.elemAddr_eq kw st.rsi st.rdi (Or.inl k7)] at t2
    have ln : (WP R e.cpu.mem).readSize .q (R.get .rsi + 8) = nv (u64At m (a.node + 8)) := by
      rw [st.rsi, hn.2]; exact h.load_node kw _ hn.1 8 (by decide)
    rw [ln] at t2
    obtain ⟨Mf, fin, kf, lf⟩ := h.run30 t2 kw pw (by simp [Regs.get_set_ne, st.rcx]) (by simp [Regs.get_set_ne, st.rsp])
      _ ef.1 (by simp [Regs.get_set_ne]) (u64At m (a.node + 8)) (P m a) (by simp) (by simp [Regs.get_set_ne, st.r8])
      (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _) (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _)
    refine ⟨Mf, ((k1.trans k2).fin fin).congr (by simp [trTail, hF, s0, k9, k7, ef.2]; try omega) ?_, kf,
      fun _ pk => ?_⟩
    · simp [trTail, hF, s0, k9, k7, ef.2, A1, trA1, wr, rd8, st.rcx, st.rsi, st.rdi]
    · rw [h.walk_eq, if_neg nF, if_neg s0, if_neg k9, if_pos k7]
      refine lf (fun hs hb => ?_)
      have := pk (by
        rw [h.walk_eq, if_neg nF, if_neg s0, if_neg k9, if_pos k7]
        unfold vlElements; rw [if_neg hs, if_pos hb]; rfl)
      rw [h.walk_eq, if_neg nF, if_neg s0, if_neg k9, if_pos k7] at this
      unfold vlElements at this; rw [if_neg hs, if_pos hb] at this; simpa [vlPacked] using this
  · have r7 : R.get .r11 ≠ 7 := fun c => by
      rw [st.r11] at c; apply k7; have := congrArg BitVec.toNat c; rwa [toNat_ofNat_lt Kl] at this
    obtain ⟨u2, k2, t2⟩ := at10_flat t1 sv (ne9 k9) r7
    rw [ls] at t2
    obtain ⟨Mf, fin, kf, lf⟩ := h.run50 t2 kw pw (by rw [Regs.get_set_ne _ _ _ _ (by decide), st.rcx])
      (by rw [Regs.get_set_ne _ _ _ _ (by decide), st.rsp]) (P m a) (u64At m (a.node + 24))
      (by rw [Regs.get_set_ne _ _ _ _ (by decide), st.r8]) (by rw [Regs.get_set_same])
      (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _)
    refine ⟨Mf, ((k1.trans k2).fin fin).congr (by simp [trTail, hF, s0, k9, k7]) ?_, kf, fun _ pk => ?_⟩
    · simp [trTail, hF, s0, k9, k7, A1, trA1, wr, rd8, st.rcx, st.rsi]
    · rw [h.walk_eq, if_neg nF, if_neg s0, if_neg k9, if_neg k7]
      refine lf ?_
      have := pk (by rw [h.walk_eq, if_neg nF, if_neg s0, if_neg k9, if_neg k7]; rfl)
      rw [h.walk_eq, if_neg nF, if_neg s0, if_neg k9, if_neg k7] at this; exact this

end Setup

end Ssz.X86_64.ssz_value_level
