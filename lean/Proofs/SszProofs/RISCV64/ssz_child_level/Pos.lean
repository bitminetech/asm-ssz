import SszProofs.RISCV64.ssz_child_level.Fin
import SszProofs.Reference.ValueLevelWalk
import SszProofs.Reference.ChildPositions

/-! POSITIONS mode of `ssz_child_level`, chain free: what the entry says about a level whose
mode is `SSZ_MODE_POSITIONS`, the scan of the field records against `findPosition`, and the
read side conditions of the scan. Nothing here imports the Merkle chain. -/

namespace Ssz.RISCV64.ssz_child_level

open Crypto.Baseline Ssz.Layout Ssz.Reference
open Ssz.Contract.ChildLevel
open Ssz.Contract.L0 (WalkOf)

local notation "ofN" => BitVec.ofNat 64

/-! ## Read side conditions from the entry -/

theorem rd_bytes {m : Bytes} {a : Args} {x B n : Nat} (hx : x % 8 = 0) (hB : B ≤ x) (hn : x + 8 ≤ B + n)
    (hfit : B + n ≤ 2 ^ 64) (hrd : ∀ p, Within B n p → readable m a p) : ReadOk m a x :=
  ⟨hx, by omega, fun i hi => hrd _ (by unfold Within; rw [toNat_of (by omega)]; omega)⟩

theorem rd_desc {m : Bytes} {a : Args} (he : entry m a) {x : Nat} (hx : x % 8 = 0) (hB : a.desc ≤ x)
    (hn : x + 8 ≤ a.desc + (D m a).size) : ReadOk m a x := by
  have hF := he.1.1.2.1
  unfold Fits at hF
  exact rd_bytes hx hB hn hF fun p hp => Or.inl (Or.inl hp)

theorem rd_ctx {m : Bytes} {a : Args} (he : entry m a) {k : Nat} (hk : k ≤ 56) (hk8 : k % 8 = 0) :
    ReadOk m a (a.ctx + k) := by
  obtain ⟨cA, cF, -⟩ := he.1.2
  unfold Fits at cF
  exact rd_bytes (by omega) (by omega) (by omega) cF fun p hp => Or.inl (Or.inr (Or.inl hp))

/-- A word of field record `k` of the table: its offset `t` is at most 24. -/
theorem rd_rec {m : Bytes} {a : Args} (he : entry m a) {k t : Nat} (hk : k < (D m a).fieldsCount) (ht : t ≤ 24)
    (ht8 : t % 8 = 0) : ReadOk m a (a.desc + (D m a).fieldsOffset + 32 * k + t) := by
  obtain ⟨dA, dF, -, noA, h1, foA, h2, -⟩ := he.1.1
  simp only [nodeStride, fieldStride] at h1 h2
  have : 32 * k + 32 ≤ 32 * (D m a).fieldsCount := by omega
  unfold D at *
  have hDs : (D m a).size = (descriptorAt m a.desc).size := rfl
  exact rd_desc he (by omega) (by omega) (by omega)

/-- Every readable byte is in the board's RAM window. -/
theorem perm_some (mem : Crypto.RISCV64.Memory) (p : Crypto.RISCV64.Addr) (hc : mem.canRead p 1 = true) :
    (mem.perm p).isSome = true := by
  cases hp : mem.perm p with
  | none =>
    have : mem.allPerm (·.r) p 1 = true := (Bool.and_eq_true _ _).mp hc |>.1
    simp [Arm64.Memory.allPerm, hp] at this
  | some _ => rfl

theorem ram_of_read {e : Machine.Env} {m : Bytes} {a : Args} (adm : Adm e m a) {p : Crypto.Baseline.Address}
    (h : readable m a p) : p.toNat < 0x100000000 := by
  have h1 := adm.readPerm p h
  have h2 := perm_some _ _ h1
  exact (adm.placed.ram p h2).2

/-! ## Level shape -/

open Ssz.Proofs.Reference.ChildPositions (walkOf_fields elementsLevel_mode partLevel_positions fieldsLevel_spine fieldsLevel_mode_pos valueLevel_positions_aux node_getD_kind nodeIndex_addr pos_facts flags_pos)

/-! ## The scan against `findPosition` -/

theorem posScan_le0 (m : Bytes) (base len idx : Nat) : ∀ n i, len - i = n → posScan m base len idx i ≤ len := by
  intro n
  induction n with
  | zero => intro i h; rw [posScan, if_neg (by omega)]
  | succ n ih =>
    intro i h
    rw [posScan, if_pos (by omega)]
    split_ifs
    · omega
    · exact ih (i + 1) (by omega)

theorem scan_spec {D : Descriptor} {m : Bytes} {base e len idx : Nat}
    (hpos : ∀ j, j < len → u64At m (base + 32 * j + 24) / 256 = ((D.field? (e + j)).getD default).position) :
    ∀ n i, len - i = n → i ≤ len →
      (posScan m base len idx i = len → D.findPosition idx (e + i) n = none) ∧
      (posScan m base len idx i < len →
        D.findPosition idx (e + i) n = some ((D.field? (e + posScan m base len idx i)).getD default) ∧
        i ≤ posScan m base len idx i ∧ posScan m base len idx i < len ∧
        ((D.field? (e + posScan m base len idx i)).getD default).position = idx) := by
  intro n
  induction n with
  | zero =>
    intro i hn hi
    have hps : posScan m base len idx i = len := by rw [posScan, if_neg (by omega)]
    refine ⟨fun _ => by simp [Descriptor.findPosition], fun h => absurd h (by rw [hps]; omega)⟩
  | succ n ih =>
    intro i hn hi
    have hlt : i < len := by omega
    have hp := hpos i hlt
    by_cases hc : u64At m (base + 32 * i + 24) / 256 = idx
    · have hps : posScan m base len idx i = i := by rw [posScan, if_pos hlt, if_pos hc]
      have hfp : D.findPosition idx (e + i) (n + 1) = some ((D.field? (e + i)).getD default) := by
        unfold Descriptor.findPosition
        rw [if_pos (by rw [← hp]; exact hc)]
      refine ⟨fun h => absurd h (by omega), fun _ => ?_⟩
      rw [hps]
      exact ⟨hfp, le_refl _, hlt, by rw [← hp]; exact hc⟩
    · have hps : posScan m base len idx i = posScan m base len idx (i + 1) := by
        rw [posScan, if_pos hlt, if_neg hc]
      have hfp : D.findPosition idx (e + i) (n + 1) = D.findPosition idx (e + (i + 1)) n := by
        have hc' : ¬ (((D.field? (e + i)).getD default).position = idx) := by rw [← hp]; exact hc
        conv_lhs => unfold Descriptor.findPosition
        simp only [hc', ↓reduceIte, Nat.add_assoc]
      obtain ⟨A, B⟩ := ih (i + 1) (by omega) (by omega)
      rw [hps, hfp]
      refine ⟨A, fun h => ?_⟩
      obtain ⟨b1, b2, b3, b4⟩ := B h
      exact ⟨b1, by omega, b3, b4⟩

theorem posAddrs_mem (m : Bytes) (base len idx : Nat) : ∀ n i, len - i = n → ∀ r ∈ posAddrs m base len idx i,
    ∃ j, i ≤ j ∧ j < len ∧ r = base + 32 * j := by
  intro n
  induction n with
  | zero => intro i h r hr; rw [posAddrs, if_neg (by omega)] at hr; simp at hr
  | succ n ih =>
    intro i h r hr
    rw [posAddrs, if_pos (by omega)] at hr
    simp only [List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact ⟨i, le_refl _, by omega, rfl⟩
    · split_ifs at hr with hc
      · simp at hr
      · obtain ⟨j, h1, h2, h3⟩ := ih (i + 1) (by omega) r hr
        exact ⟨j, by omega, h2, h3⟩

/-! ## The machine's quantities in POSITIONS mode -/

/-- The scan's facts in POSITIONS mode. -/
theorem pos_vals {m : Bytes} {a : Args} (he : entry m a) (hm : (L m a).mode = modePositions) :
    ∃ n, (D m a).node? a.node = some n ∧ n.kind = kindContainer ∧ n.chunks = chunksSpine ∧
      a.node < (D m a).nodesCount ∧ (L m a).a = (D m a).nodeAddr a.node ∧
      (L m a).count = (D m a).lastPosition n + 1 ∧ 0 < n.length ∧ n.element + n.length ≤ (D m a).fieldsCount ∧
      lenOf m a = n.length ∧ elemOf m a = n.element ∧ fldsOf m a = a.desc + (D m a).fieldsOffset ∧
      hitOf m a ≤ lenOf m a ∧
      (hitOf m a = lenOf m a → (D m a).positionField n (idx m a) = none) ∧
      (hitOf m a < lenOf m a →
        (D m a).positionField n (idx m a) = some (((D m a).field? (n.element + hitOf m a)).getD default)) ∧
      (∀ r ∈ psOf m a, ∃ j, j < n.length ∧ r = a.desc + (D m a).fieldsOffset + 32 * (n.element + j)) := by
  obtain ⟨n, hn, hk, hs, hi, ha, hnat, hc, hl, hf⟩ := pos_facts he hm
  have hlv : lvOf m a = L m a := lvOf_eq m a
  have hix : idxOf m a = idx m a := idxOf_eq m a
  have hF : IsF m a := ⟨by rw [hlv, hm]; decide, by rw [hlv, hm]; decide⟩
  have hmp : (lvOf m a).mode = modePositions := by rw [hlv]; exact hm
  have hlen : lenOf m a = n.length := by
    unfold lenOf
    rw [if_pos hmp, hlv, ha, hnat]
    rfl
  have hel : elemOf m a = n.element := by
    unfold elemOf
    rw [if_pos hF, hlv, ha, hnat]
    rfl
  have hfl : fldsOf m a = a.desc + (D m a).fieldsOffset := by
    unfold fldsOf
    rw [if_pos hF]
    exact he.1.2.2.2.2.1
  have hbase : fldsOf m a + 32 * elemOf m a = a.desc + (D m a).fieldsOffset + 32 * n.element := by
    rw [hfl, hel]
  have hpos := flags_pos (m := m) (a := a) n hf
  have hpos' : ∀ j, j < lenOf m a →
      u64At m ((fldsOf m a + 32 * elemOf m a) + 32 * j + 24) / 256 =
        (((D m a).field? (n.element + j)).getD default).position := by
    intro j hj
    rw [hlen] at hj
    rw [hbase]
    exact hpos j hj
  have hscan := scan_spec (D := D m a) (m := m) (base := fldsOf m a + 32 * elemOf m a) (e := n.element)
    (len := lenOf m a) (idx := idx m a) hpos' (lenOf m a) 0 (by omega) (by omega)
  have hH : hitOf m a = posScan m (fldsOf m a + 32 * elemOf m a) (lenOf m a) (idx m a) 0 := by
    unfold hitOf; rw [if_pos hmp, hix]
  have hle : hitOf m a ≤ lenOf m a := by
    rw [hH]
    exact posScan_le0 m _ _ _ (lenOf m a - 0) 0 rfl
  refine ⟨n, hn, hk, hs, hi, ha, hc, hl, hf, hlen, hel, hfl, hle, ?_, ?_, ?_⟩
  · intro h
    have := hscan.1 (by rw [← hH]; exact h)
    simpa [Descriptor.positionField, Nat.add_zero, hlen] using this
  · intro h
    have := (hscan.2 (by rw [← hH]; exact h)).1
    rw [← hH] at this
    simpa [Descriptor.positionField, Nat.add_zero, hlen] using this
  · intro r hr
    have hr' : r ∈ posAddrs m (fldsOf m a + 32 * elemOf m a) (lenOf m a) (idx m a) 0 := by
      unfold psOf at hr; rw [if_pos hmp, hix] at hr; exact hr
    obtain ⟨j, -, hj, rfl⟩ := posAddrs_mem m _ _ _ (lenOf m a - 0) 0 rfl r hr'
    have hj' : j < n.length := by rw [← hlen]; exact hj
    refine ⟨j, hj', ?_⟩
    rw [hbase]; omega

/-- The reference gap is the machine's gap. -/
theorem childGap_iff {m : Bytes} {a : Args} (he : entry m a) :
    childGap (D m a) (L m a) (idx m a) = true ↔ IsGap m a := by
  have hlv : lvOf m a = L m a := lvOf_eq m a
  by_cases hm : (L m a).mode = modePositions
  · obtain ⟨n, hn, -, -, -, ha, -, -, -, hlen, -, -, hle, hnone, hsome, -⟩ := pos_vals he hm
    have hnd : (D m a).node? ((D m a).nodeIndex (L m a).a) = some n := by rw [ha, nodeIndex_addr]; exact hn
    unfold childGap
    rw [hnd]
    simp only [Option.getD_some]
    have hb : ((L m a).mode == modePositions) = true := by simp [hm]
    rw [hb, Bool.true_and]
    unfold IsGap
    rw [hlv]
    refine ⟨fun h => ⟨hm, ?_⟩, fun h => ?_⟩
    · by_contra hne
      have hlt : hitOf m a < lenOf m a := by omega
      rw [hsome hlt] at h
      simp at h
    · rw [hnone h.2]
      rfl
  · have h1 : ((L m a).mode == modePositions) = false := by simpa using hm
    unfold childGap
    rw [h1, Bool.false_and]
    unfold IsGap
    rw [hlv]
    simp [hm]

end Ssz.RISCV64.ssz_child_level
