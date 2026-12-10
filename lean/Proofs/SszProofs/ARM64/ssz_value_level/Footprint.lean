import SszProofs.ARM64.ssz_value_level.Top

/-!
The events of `ssz_value_level` stay in its footprint: every event has SP as
its stack base and no call target, every store is inside the first 80 bytes
of the `Level`, and every load reads bytes with the property `P` (the
contract's readable bytes) when `OkR P s` holds. `trOf_len` bounds the number
of events.
-/

namespace Ssz.ARM64.ssz_value_level

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The 8 bytes at `A` have the property `P`. -/
def Rd8 (P : BitVec 64 → Prop) (A : BitVec 64) : Prop := ∀ p, Within A 8 p → P p

/-- An event in the footprint: stack base `S`, no call, stores inside `[L, L + 80)`, loads of `P` bytes. -/
structure Good (base S L : BitVec 64) (P : BitVec 64 → Prop) (ev : Event) : Prop where
  pc : ∃ o, o < 11728 ∧ ev.pc = base + BitVec.ofNat 64 o
  low : ev.low = S
  target : ev.target = none
  acc : ∀ x ∈ ev.accesses, (x.write = true → ∀ p, Within x.address x.bytes p → Within L 80 p) ∧
    (x.write = false → ∀ p, Within x.address x.bytes p → P p)

variable {base S L : BitVec 64} {P : BitVec 64 → Prop}

theorem good_pev (o : Nat) (ho : o < 11728) : Good base S L P (pev base o S) := by
  refine ⟨⟨o, ho, rfl⟩, rfl, rfl, ?_⟩
  intro x hx
  simp [pev, plainEvent] at hx

theorem good_w (o c : Nat) (hc : c + 8 ≤ 80) (ho : o < 11728) :
    Good base S L P (aev base o S true (L + BitVec.ofNat 64 c)) := by
  refine ⟨⟨o, ho, rfl⟩, rfl, rfl, fun x hx => ?_⟩
  simp only [aev, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  exact ⟨fun _ p hp => within_shift_n hc (by omega) hp, fun h => by cases h⟩

theorem good_r (o : Nat) (ho : o < 11728) {A : BitVec 64} (h : Rd8 P A) :
    Good base S L P (aev base o S false A) := by
  refine ⟨⟨o, ho, rfl⟩, rfl, rfl, fun x hx => ?_⟩
  simp only [aev, List.mem_cons, List.not_mem_nil, or_false] at hx
  subst hx
  exact ⟨fun hw => (by cases hw), fun _ p hp => h p hp⟩

/-- Every event of a list is in the footprint. -/
def AllGood (base S L : BitVec 64) (P : BitVec 64 → Prop) (l : List Event) : Prop := ∀ ev ∈ l, Good base S L P ev

theorem ag_nil : AllGood base S L P [] := fun _ h => by cases h

theorem ag_cons {ev : Event} {l : List Event} (h : Good base S L P ev) (t : AllGood base S L P l) :
    AllGood base S L P (ev :: l) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact t x hx

theorem ag_append {l r : List Event} (h : AllGood base S L P l) (t : AllGood base S L P r) : AllGood base S L P (l ++ r) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact h x hx
  · exact t x hx

/-- Closes `AllGood` of a list of plain events and `Level` stores, given the loads. -/
macro "ag" : tactic => `(tactic| (repeat (first
  | assumption
  | exact ag_nil
  | apply ag_append
  | apply ag_cons (good_pev _ (by decide))
  | apply ag_cons (good_w _ _ (by decide) (by decide))
  | apply ag_cons (good_r _ (by decide) (by assumption)))))

theorem g90 : AllGood base S L P (tr90 base S) := by unfold tr90; ag
theorem g50 : AllGood base S L P (tr50 base S L) := by unfold tr50; have := g90 (base := base) (S := S) (L := L) (P := P); ag
theorem g35 : AllGood base S L P (tr35 base S L) := by unfold tr35; have := g90 (base := base) (S := S) (L := L) (P := P); ag
/-- The loads of label 40. -/
structure R40 (P : BitVec 64 → Prop) (N C Ch FA : BitVec 64) : Prop where
  ch : Rd8 P (N + 56#64)
  len : Rd8 P (N + 8#64)
  spine : Ch = spineCh → Rd8 P (N + 16#64) ∧ Rd8 P (C + 8#64) ∧ Rd8 P FA

theorem g40 {N C Ch FA : BitVec 64} (h : R40 P N C Ch FA) : AllGood base S L P (tr40 base S L N C Ch FA) := by
  unfold tr40
  have := g90 (base := base) (S := S) (L := L) (P := P)
  have h1 := h.ch
  have h2 := h.len
  by_cases hs : Ch = spineCh
  · rw [if_pos hs]
    obtain ⟨h3, h4, h5⟩ := h.spine hs
    ag
  · rw [if_neg hs]
    ag
theorem g32 {E : BitVec 64} (h : Rd8 P (E + 32#64)) : AllGood base S L P (tr32 base S L E) := by
  unfold tr32; have := g90 (base := base) (S := S) (L := L) (P := P); ag

/-- The loads of label 30. -/
structure R30 (P : BitVec 64 → Prop) (E esz ekd : BitVec 64) : Prop where
  sz : Rd8 P (E + 24#64)
  kd : esz ≠ 0#64 → Rd8 P (E + 0#64)
  ms : esz ≠ 0#64 → ¬ekd.toNat ≤ 2 → Rd8 P (E + 32#64)

theorem g30 {E esz ekd : BitVec 64} (h : R30 P E esz ekd) : AllGood base S L P (tr30 base S L E esz ekd) := by
  unfold tr30
  have h24 := h.sz
  apply ag_cons (good_r _ (by decide) h24)
  apply ag_cons (good_pev _ (by decide))
  by_cases hz : esz = 0#64
  · rw [if_pos hz]; exact g35
  rw [if_neg hz]
  have h0 := h.kd hz
  apply ag_cons (good_r _ (by decide) h0)
  apply ag_cons (good_pev _ (by decide))
  apply ag_cons (good_pev _ (by decide))
  by_cases hk : ekd.toNat ≤ 2
  · rw [if_pos hk]; have := g50 (base := base) (S := S) (L := L) (P := P); ag
  · rw [if_neg hk]; exact g32 (h.ms hz hk)

theorem g23 {N C E esz ekd : BitVec 64} (h1 : Rd8 P (N + 16#64)) (h2 : Rd8 P (C + 0#64)) (h : R30 P E esz ekd) :
    AllGood base S L P (tr23 base S L N C E esz ekd) := by
  unfold tr23; have := g30 (base := base) (S := S) (L := L) h; ag

theorem g20 {N C R kind E esz ekd Ch FA : BitVec 64} (h0 : Rd8 P (R + 0#64)) (h8 : Rd8 P (R + 8#64))
    (hl : kind = 9#64 → R40 P N C Ch FA) (h1 : Rd8 P (N + 16#64)) (h2 : Rd8 P (C + 0#64))
    (he : kind ≠ 9#64 → kind ≠ 4#64 → kind ≠ 6#64 → R30 P E esz ekd) :
    AllGood base S L P (tr20 base S L N C R kind E esz ekd Ch FA) := by
  unfold tr20
  apply ag_append (by ag)
  by_cases k9 : kind = 9#64
  · rw [if_pos k9]; exact g40 (hl k9)
  rw [if_neg k9]
  apply ag_cons (good_pev _ (by decide)); apply ag_cons (good_pev _ (by decide)); apply ag_cons (good_pev _ (by decide))
  by_cases k4 : kind = 4#64
  · rw [if_pos k4]; have := g50 (base := base) (S := S) (L := L) (P := P); ag
  rw [if_neg k4]
  apply ag_cons (good_pev _ (by decide)); apply ag_cons (good_pev _ (by decide))
  by_cases k6 : kind = 6#64
  · rw [if_pos k6]; have := g50 (base := base) (S := S) (L := L) (P := P); ag
  rw [if_neg k6]
  apply ag_cons (good_pev _ (by decide)); apply ag_cons (good_pev _ (by decide))
  have g := g23 (base := base) (S := S) (L := L) h1 h2 (he k9 k4 k6)
  by_cases k8 : kind = 8#64
  · rw [if_pos k8]; ag
  · rw [if_neg k8]; exact g

/-- The loads of the call, as bytes with the property `P`. -/
structure OkR (P : BitVec 64 → Prop) (s : State) : Prop where
  sl0 : Rd8 P (aS s + 0#64)
  sl8 : Rd8 P (aS s + 8#64)
  sl16 : Rd8 P (aS s + 16#64)
  n0 : Rd8 P (aN s + 0#64)
  n8 : Rd8 P (aN s + 8#64)
  n16 : Rd8 P (aN s + 16#64)
  n24 : Rd8 P (aN s + 24#64)
  n56 : Rd8 P (aN s + 56#64)
  c0 : Rd8 P (aC s + 0#64)
  c40 : vKind s = 9#64 → R40 P (aN s) (aC s) (vCh s) (vFA s)
  partN : vForm s ≠ 0#64 → vKind s ≠ 9#64 → Rd8 P (vP s + 8#64 + 0#64) ∧ Rd8 P (vP s + 8#64 + 8#64)
  partP : vForm s = 0#64 → vSsz s = 0#64 → Rd8 P (vP s + 0#64) ∧ Rd8 P (vP s + 8#64)
  elem : (vForm s = 0#64 → vSsz s ≠ 0#64 → vKind s = 7#64 → R30 P (EA s) (vEsz s) (vEkd s)) ∧
    ((vForm s = 0#64 → vSsz s = 0#64) → vKind s ≠ 9#64 → vKind s ≠ 4#64 → vKind s ≠ 6#64 →
      R30 P (EA s) (vEsz s) (vEkd s))

theorem trOf_good {s : State} (h : OkR P s) : AllGood base s.sp (Lv s) P (trOf base s) := by
  unfold trOf trV
  have := h.sl0; have := h.sl8; have := h.sl16; have := h.n0; have := h.n56; have := h.n24; have := h.n16
  have := h.n8; have := h.c0
  apply ag_append (by unfold trPro; ag)
  apply ag_cons (good_pev _ (by decide))
  by_cases hf : vForm s = 0#64
  · rw [if_neg (not_not.mpr hf)]
    apply ag_cons (good_r _ (by decide) h.n24); apply ag_cons (good_pev _ (by decide))
    by_cases hz : vSsz s = 0#64
    · rw [if_pos hz]
      exact g20 (h.partP hf hz).1 (h.partP hf hz).2 (fun h9 => h.c40 h9) h.n16 h.c0
        (fun k9 k4 k6 => h.elem.2 (fun _ => hz) k9 k4 k6)
    rw [if_neg hz]
    apply ag_cons (good_pev _ (by decide)); apply ag_cons (good_pev _ (by decide))
    by_cases k9 : vKind s = 9#64
    · rw [if_pos k9]; exact g40 (h.c40 k9)
    rw [if_neg k9]
    apply ag_cons (good_pev _ (by decide)); apply ag_cons (good_pev _ (by decide))
    by_cases k7 : vKind s = 7#64
    · rw [if_pos k7]
      have := g30 (base := base) (S := s.sp) (L := Lv s) (h.elem.1 hf hz k7)
      ag
    · rw [if_neg k7]; exact g50
  · rw [if_pos hf]
    apply ag_cons (good_pev _ (by decide)); apply ag_cons (good_pev _ (by decide))
    by_cases k9 : vKind s = 9#64
    · rw [if_pos k9]; exact g40 (h.c40 k9)
    rw [if_neg k9]
    apply ag_append (by ag)
    exact g20 (h.partN hf k9).1 (h.partN hf k9).2 (fun h9 => absurd h9 k9) h.n16 h.c0
      (fun k9 k4 k6 => h.elem.2 (fun h0 => absurd h0 hf) k9 k4 k6)

/-! ## The number of events -/

theorem l30 {base S L E esz ekd : BitVec 64} : (tr30 base S L E esz ekd).length ≤ 16 := by
  unfold tr30; split_ifs <;> simp [tr35, tr50, tr32, tr90]

theorem l23 {base S L N C E esz ekd : BitVec 64} : (tr23 base S L N C E esz ekd).length ≤ 20 := by
  unfold tr23; have := l30 (base := base) (S := S) (L := L) (E := E) (esz := esz) (ekd := ekd)
  simp only [List.length_append, List.length_cons, List.length_nil]; omega

theorem l40 {base S L N C Ch FA : BitVec 64} : (tr40 base S L N C Ch FA).length ≤ 22 := by
  unfold tr40; split_ifs <;> simp only [List.length_append, List.length_cons, List.length_nil, tr90] <;> omega

theorem l20 {base S L N C R kind E esz ekd Ch FA : BitVec 64} :
    (tr20 base S L N C R kind E esz ekd Ch FA).length ≤ 36 := by
  unfold tr20
  have := l23 (base := base) (S := S) (L := L) (N := N) (C := C) (E := E) (esz := esz) (ekd := ekd)
  have h40 := l40 (base := base) (S := S) (L := L) (N := N) (C := C) (Ch := Ch) (FA := FA)
  split_ifs <;> simp only [List.length_append, List.length_cons, List.length_nil, tr50, tr90] <;> omega

theorem trOf_len (base : BitVec 64) (s : State) : (trOf base s).length ≤ 60 := by
  unfold trOf trV
  have h20 := fun R => l20 (base := base) (S := s.sp) (L := Lv s) (N := aN s) (C := aC s) (R := R) (kind := vKind s)
    (E := EA s) (esz := vEsz s) (ekd := vEkd s) (Ch := vCh s) (FA := vFA s)
  have h30 := l30 (base := base) (S := s.sp) (L := Lv s) (E := EA s) (esz := vEsz s) (ekd := vEkd s)
  have h40 := l40 (base := base) (S := s.sp) (L := Lv s) (N := aN s) (C := aC s) (Ch := vCh s) (FA := vFA s)
  have h1 := h20 (vP s); have h2 := h20 (vP s + 8#64)
  split_ifs <;> simp only [List.length_append, List.length_cons, List.length_nil, trPro, tr50, tr90] <;> omega

end Ssz.ARM64.ssz_value_level
