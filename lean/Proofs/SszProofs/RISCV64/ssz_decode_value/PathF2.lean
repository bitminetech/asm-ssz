import SszProofs.RISCV64.ssz_decode_value.PathF1

/-! Group F, memory: the stores of the container passes keep the frame (`Frm`), the cursor
and stores (`CurF`) and the pass locals (`LocW`).

- `frame_rw`: a store to frame word `j` keeps frame word `j'` (apart).
- `Frm.locStore`: a store to a frame word below 96 outside 32..63 keeps `Frm`.
- `CurF.locStore`: a store to a frame word keeps `CurF`.
- `CurF.posStore`: the store of `cursor.pos` gives `CurF` of the state with that `pos`.
- `Frm.posStore`: the store of `cursor.pos` keeps `Frm`.
- `LocW.locStore`, `LocW.away`: the locals after a frame store.
- `Good.fieldW`: word `c` of field record `k` (read only, aligned, its value).
-/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.RISCV64.FrameMacros (InTop)

local notation "ofN" => BitVec.ofNat 64

section
variable {C : Call} (g : Good C)
include g

theorem Good.e1 {j : Nat} (hj : j < 192) : (sp1 C + ofN j - sp1 C).toNat = j := by
  rw [sub_add_cancel', toNat_ofN_small (by omega)]

/-- A store to frame word `j` keeps frame word `j'`. -/
theorem Good.frame_rw (mem : Memory) {j j' : Nat} (hj : j + 8 ≤ 192) (hj' : j' + 8 ≤ 192)
    (hd : j + 8 ≤ j' ∨ j' + 8 ≤ j) (v : Addr) :
    (mem.write64 (sp1 C + ofN j) v).read64 (sp1 C + ofN j') = mem.read64 (sp1 C + ofN j') := by
  rw [read64_away (X := fun q => j ≤ (q - sp1 C).toNat ∧ (q - sp1 C).toNat < j + 8) mem ?_ ?_]
  · intro i hi
    beta_reduce
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, g.e1 (by omega)]; omega
  · intro i hi
    beta_reduce
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, g.e1 (by omega)]; omega

/-- A store to a frame word below 96, outside 32..63, keeps `Frm`. -/
theorem Frm.locStore {mem : Memory} (F : Frm C mem) {j : Nat} (hj : j + 8 ≤ 96) (hj2 : j + 8 ≤ 32 ∨ 64 ≤ j)
    (v : Addr) : Frm C (mem.write64 (sp1 C + ofN j) v) := by
  have hS : ∀ i < 8, Machine.stack C.B C.e (sp1 C + ofN j + ofN i) := fun i hi => g.slotStack (by omega) hi
  have big := g.spBig
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    by_cases hs : Machine.stack C.B C.e p
    · exact Or.inl hs
    · rw [read8_away mem hS hs] at hp; exact F.chg p hp
  · intro k hk
    rw [read64_away (X := fun q => ¬InTop (sp0 C) q) mem ?_ ?_]
    · exact F.saved k hk
    · intro i hi ht
      unfold InTop at ht
      rw [show sp1 C + ofN j + ofN i = sp1 C + ofN (j + i) by rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at ht
      have e := sub_frame (sp0 C) (j := j + i) (by omega)
      unfold sp1 at ht; unfold sp0 at e ht; rw [e, toNat_ofN_small (by omega)] at ht; omega
    · intro i hi hn
      exact hn (FrameMacros.slot_top _ (by omega) hi (by omega))
  · rw [g.frame_rw mem (by omega) (by omega) (by omega)]; exact F.pos0
  · rw [g.frame_rw mem (by omega) (by omega) (by omega)]; exact F.next0
  · rw [g.frame_rw mem (by omega) (by omega) (by omega)]; exact F.p0
  · rw [g.frame_rw mem (by omega) (by omega) (by omega)]; exact F.form0

/-- A stored byte of the walk is not on the stack. -/
theorem Good.storeNS {st : DState} (hs : SIn C st) (hw : writes C.m C.a = true) {p : Nat} {x : UInt8}
    (h : lastStore st.writes p = some x) : ¬Machine.stack C.B C.e (ofN p) :=
  fun hst => g.notW_stack hst (wOf hw (hs hw p x h))

/-- A store to a frame word keeps `CurF`. -/
theorem CurF.locStore {mem : Memory} {st : DState} (cu : CurF C st mem) {j : Nat} (hj : j + 8 ≤ 192) (v : Addr) :
    CurF C st (mem.write64 (sp1 C + ofN j) v) := by
  obtain ⟨⟨hp, hn, hh, hf, hk⟩, hs⟩ := cu
  have hS : ∀ i < 8, Machine.stack C.B C.e (sp1 C + ofN j + ofN i) := fun i hi => g.slotStack hj hi
  have c0 : ∀ i < 8, ¬Machine.stack C.B C.e (cur C + ofN i) := by
    intro i hi; have := g.curNS (k := 0) (by decide) i hi
    have e0 : cur C + ofN 0 = cur C := BitVec.add_zero _
    rwa [e0] at this
  refine ⟨⟨?_, ?_, ?_, hf, ?_⟩, hs⟩
  · rw [read64_away mem hS c0]; exact hp
  · rw [read64_away mem hS (g.curNS (k := 8) (by decide))]; exact hn
  · intro hw p x hx
    have := hh hw p x hx
    show (⟨(mem.write64 (sp1 C + ofN j) v).read8 (addr p)⟩ : UInt8) = x
    rw [read8_away mem hS (g.storeNS hs hw hx)]; exact this
  · intro hw p hpS hc hnStore
    rw [read8_away mem hS hpS]
    exact hk hw p hpS hc hnStore

theorem Good.curNear {p : Addr} (h : (p - cur C).toNat < 16) : Within C.a.cursor 16 p := by
  have hf := g.curFit
  have hc : (cur C).toNat = C.a.cursor := toNat_ofN_small (by omega)
  unfold Within
  rw [BitVec.toNat_sub, hc] at h
  have := p.isLt
  omega

/-- The store of `cursor.pos` gives `CurF` of the state with that `pos`. -/
theorem CurF.posStore {mem : Memory} {st : DState} (cu : CurF C st mem) (q : Nat) :
    CurF C { st with pos := q } (mem.write64 (cur C) (ofN q)) := by
  obtain ⟨⟨hp, hn, hh, hf, hk⟩, hs⟩ := cu
  have hf16 := g.curFit
  have hX : ∀ i < 8, (fun a : Addr => (a - cur C).toNat < 8) (cur C + ofN i) := by
    intro i hi; beta_reduce; rw [sub_add_cancel', toNat_ofN_small (by omega)]; omega
  refine ⟨⟨Ssz.RISCV64.Bytes.read64_write64 _ _ _, ?_, ?_, hf, ?_⟩, hs⟩
  · rw [read64_away (X := fun a : Addr => (a - cur C).toNat < 8) mem hX]
    · exact hn
    · intro i hi
      beta_reduce
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, sub_add_cancel', toNat_ofN_small (by omega)]; omega
  · intro hw p x hx
    have := hh hw p x hx
    show (⟨(mem.write64 (cur C) (ofN q)).read8 (addr p)⟩ : UInt8) = x
    have hnw : ¬(fun a : Addr => (a - cur C).toNat < 8) (addr p) := by
      intro h8
      have h8' : (ofN p - cur C).toNat < 8 := h8
      exact g.regionCursor hw (hs hw p x hx) (g.curNear (p := ofN p) (by omega))
    rw [read8_away (X := fun a : Addr => (a - cur C).toNat < 8) mem hX hnw]; exact this
  · intro hw p hpS hc hnStore
    rw [read8_away (X := fun a : Addr => (a - cur C).toNat < 8) mem hX
      (fun h => hc (g.curNear (Nat.lt_trans h (by decide : 8 < 16))))]
    exact hk hw p hpS hc hnStore

/-- The store of `cursor.pos` keeps `Frm`. -/
theorem Frm.posStore {mem : Memory} (F : Frm C mem) (v : Addr) : Frm C (mem.write64 (cur C) v) := by
  have := Frm.curStore g F (k := 0) (by decide) v
  have e0 : cur C + ofN 0 = cur C := BitVec.add_zero _
  rwa [e0] at this

end

/-! ## The pass locals -/

section
variable {C : Call} (g : Good C)
include g

theorem LocW.away {mem : Memory} {l : List (Nat × Addr)} (h : LocW C l mem) (hl : ∀ jv ∈ l, jv.1 + 8 ≤ 192)
    {j : Nat} (hj : j + 8 ≤ 192) (ha : ∀ jv ∈ l, j + 8 ≤ jv.1 ∨ jv.1 + 8 ≤ j) (v : Addr) :
    LocW C l (mem.write64 (sp1 C + ofN j) v) := by
  intro jv hjv
  rw [g.frame_rw mem hj (hl jv hjv) (ha jv hjv)]; exact h jv hjv

theorem LocW.ofStore {mem : Memory} {l : List (Nat × Addr)} (h : LocW C l mem) (hl : ∀ jv ∈ l, jv.1 + 8 ≤ 192)
    {j : Nat} (hj : j + 8 ≤ 192) (ha : ∀ jv ∈ l, j + 8 ≤ jv.1 ∨ jv.1 + 8 ≤ j) (v : Addr) :
    LocW C ((j, v) :: l) (mem.write64 (sp1 C + ofN j) v) := by
  intro jv hjv
  simp only [List.mem_cons] at hjv
  rcases hjv with rfl | hjv
  · exact Ssz.RISCV64.Bytes.read64_write64 _ _ _
  · exact LocW.away g h hl hj ha v jv hjv

theorem LocW.curStore {mem : Memory} {l : List (Nat × Addr)} (h : LocW C l mem) (hl : ∀ jv ∈ l, jv.1 + 8 ≤ 192)
    (v : Addr) : LocW C l (mem.write64 (cur C) v) := by
  intro jv hjv
  have c0 : ∀ i < 8, ¬Machine.stack C.B C.e (cur C + ofN i) := by
    intro i hi; have := g.curNS (k := 0) (by decide) i hi
    have e0 : cur C + ofN 0 = cur C := BitVec.add_zero _
    rwa [e0] at this
  rw [read64_away (X := fun q => ¬Machine.stack C.B C.e q) mem c0 (fun i hi hn => hn (g.slotStack (hl jv hjv) hi))]
  exact h jv hjv

end

/-! ## Field records -/

section
variable {C : Call} (g : Good C)
include g

theorem Good.ctxFieldsEq : ctxFields C.m C.a.ctx = C.a.desc + (D C.m C.a).fieldsOffset := by
  obtain ⟨⟨-, -, -, -, hf, -⟩, -⟩ := g.ent
  exact hf

theorem Good.ctxNodesEq : ctxNodes C.m C.a.ctx = C.a.desc + (D C.m C.a).nodesOffset := by
  obtain ⟨⟨-, -, -, hn, -, -⟩, -⟩ := g.ent
  exact hn

theorem Good.fAddr_eq (k : Nat) : fAddr C k = C.a.desc + (D C.m C.a).fieldsOffset + 32 * ((nd C).element + k) := rfl

/-- Word `c` of field record `k < length` of a container: read only, aligned, its value. -/
theorem Good.fieldW (hk : (nd C).kind = kindContainer) {k : Nat} (hkl : k < (nd C).length) {c : Nat}
    (hc : c + 8 ≤ 32) (h8 : c % 8 = 0) :
    RO8 C (ofN (fAddr C k) + ofN c) ∧ (ofN (fAddr C k) + ofN c).toNat % 8 = 0 ∧
      C.e.cpu.mem.read64 (ofN (fAddr C k) + ofN c) = ofN (u64At C.m (fAddr C k + c)) := by
  obtain ⟨d8, hf, ho, hoa, hnf, hfa, hff⟩ := g.desc
  have hcnt := (fCount g.ent hk).1
  have ea := g.fAddr_eq k
  have : 32 * ((nd C).element + k) + 32 ≤ 32 * (D C.m C.a).fieldsCount := by omega
  rw [← BitVec.ofNat_add]
  refine ⟨g.descRO (by omega) (by omega), ?_, g.word _⟩
  rw [toNat_ofN_small (by omega)]; omega

/-- The value of field record `k`'s words. -/
theorem fRecs_words {k : Nat} (hk : k < (fRecs C).length) :
    (fRecs C)[k].node = u64At C.m (fAddr C k) ∧ (fRecs C)[k].memOffset = u64At C.m (fAddr C k + 8) ∧
      (fRecs C)[k].sszOffset = u64At C.m (fAddr C k + 16) ∧ (fRecs C)[k].flags = u64At C.m (fAddr C k + 24) := by
  rw [fRecs_get C hk]; unfold fieldAt; exact ⟨rfl, rfl, rfl, rfl⟩

end

end Ssz.RISCV64.ssz_decode_value
