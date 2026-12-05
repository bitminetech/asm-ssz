import SszProofs.X86_64.ssz_decode_value.SelfCall1
import SszProofs.Reference.CallSiteDecodeWrite2

/-! The self call of `ssz_decode_value` on x86-64, part 2: the reference side of a call.

- `Setup.child_setup`: the call memory `mcall` meets `DecodeChild.ChildSetup` with the child
  slot at `SP = R − 168` (in write mode through `RegionOffStack`: the caller's value region
  lies off the stack, so off the child slot).
- `child_entry'` (both modes: `measure_call`, `write_call`), `child_rank`, `child_rd`,
  `child_wr` (the child's `writableW` lies in the caller's, through `ChildIn`). -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall ChildSetup childArgs childFuel)
open Ssz.Proofs.Reference.DecodeMeasureWrap (wrapSlot wrapState ofNat_mod64)

/-- Two ranges, the first off a property and the second on it, are apart. -/
theorem apart_sep (P : Address → Prop) (T n B w : Nat) (hT : T + n ≤ 2 ^ 64) (hB : B + w ≤ 2 ^ 64)
    (ns : ∀ k < n, ¬P (nv (T + k))) (st : ∀ k < w, P (nv (B + k))) (hn : 1 ≤ n) (hw : 1 ≤ w) :
    Apart T n B w := by
  unfold Apart
  by_contra c0
  obtain ⟨M, hM1, hM2, hM3⟩ : ∃ M, B ≤ M ∧ T ≤ M ∧ (M = B ∨ M = T) := by
    by_cases hc : B ≤ T
    · exact ⟨T, hc, le_refl _, Or.inr rfl⟩
    · exact ⟨B, le_refl _, by omega, Or.inl rfl⟩
  have k1 := ns (M - T) (by omega)
  have k2 := st (M - B) (by omega)
  rw [show T + (M - T) = M by omega] at k1
  rw [show B + (M - B) = M by omega] at k2
  exact k1 k2

theorem node_fit {m : Bytes} {d : Nat} (hv : DescriptorValid m d) (j : Nat) (hj : j < (descriptorAt m d).nodesCount) :
    d ≤ (descriptorAt m d).nodeAddr j ∧ (descriptorAt m d).nodeAddr j + 72 ≤ d + (descriptorAt m d).size ∧
      d + (descriptorAt m d).size ≤ 2 ^ 64 := by
  obtain ⟨_, hfit, _, _, h1, _, h2, _⟩ := hv
  have e1 : Ssz.Layout.nodeStride = 72 := rfl
  have e2 : Ssz.Layout.fieldStride = 32 := rfl
  simp only [e1, e2] at h1 h2
  unfold Descriptor.nodeAddr
  rw [e1]
  have : (descriptorAt m d).base = d := rfl
  rw [this]
  refine ⟨by omega, ?_, hfit⟩
  have : 72 * j + 72 ≤ 72 * (descriptorAt m d).nodesCount := by omega
  omega

section
variable {m : Bytes} {a : Args}

/-- The child's numbers at the call: its node, rank, reads and the room-free entry. -/
theorem child_rank_of_form (he : entry m a) {m' : Bytes} {sl j room : Nat} {t t' : SlotRef} {sc : Nat}
    {st st' : DState} (hs : ChildSetup m m' a sl t' sc st') (hform : t'.form = t.form)
    (h : TopCall m a j t sc st) :
    rank m' (childArgs m a j sl room) + 1 ≤ rank m a := by
  obtain ⟨hco, _⟩ := Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk he h
  have hj : j < (D m a).nodesCount := hco.1.1.1
  obtain ⟨hco0, hN, _⟩ := Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry m a he []
  have hco0' : Ssz.Proofs.Reference.DecodeEntry2.CallOk (D m a) (endAddr m a) (pos m a)
      (childFuel (D m a) + 1) (nodeIndex m a) (slotRef m a) (scope m a) ⟨pos m a, next m a, []⟩ := by
    rw [← Ssz.Proofs.Reference.CallSite.DecodeChild.valueFuel_eq]; exact hco0
  have hf := Ssz.Proofs.Reference.CallSite.DecodeBounds.call_frames hN hco0' h hj
  obtain ⟨hS, hi, hr, _⟩ := Ssz.Proofs.Reference.CallSite.DecodeChild.child_nums (j := j) (room := room) he.1 hs
  have hrk : rank m' (childArgs m a j sl room) = Ssz.Proofs.Reference.CallSite.DecodeBounds.decRank (D m a) j t := by
    unfold rank Ssz.Proofs.Reference.CallSite.DecodeBounds.decRank Ssz.Proofs.Reference.CallSite.DecodeBounds.extra
    rw [hi, hr, hform]
    unfold Ssz.Proofs.Reference.CallSite.Measure.levelsOf
    rw [Ssz.Proofs.Reference.Frame.fuel_same hS, Ssz.Proofs.Reference.Frame.info_same hS,
      Ssz.Proofs.Reference.Frame.nodeRec_same hS hj]
  rw [hrk]
  have : rank m a = Ssz.Proofs.Reference.CallSite.DecodeBounds.decRank (D m a) (nodeIndex m a) (slotRef m a) := rfl
  omega

theorem child_rank (he : entry m a) {m' : Bytes} {sl j room : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (hs : ChildSetup m m' a sl t sc st') (h : TopCall m a j t sc st') :
    rank m' (childArgs m a j sl room) + 1 ≤ rank m a :=
  child_rank_of_form he hs rfl h

/-- A call that makes a child call has rank at least 2 (its frame and the child's). -/
theorem rank_two (he : entry m a) {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState} (h : TopCall m a j t sc st') :
    2 ≤ rank m a := by
  obtain ⟨hco, _⟩ := Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk he h
  have hj : j < (D m a).nodesCount := hco.1.1.1
  obtain ⟨hco0, hN, _⟩ := Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry m a he []
  have hco0' : Ssz.Proofs.Reference.DecodeEntry2.CallOk (D m a) (endAddr m a) (pos m a)
      (childFuel (D m a) + 1) (nodeIndex m a) (slotRef m a) (scope m a) ⟨pos m a, next m a, []⟩ := by
    rw [← Ssz.Proofs.Reference.CallSite.DecodeChild.valueFuel_eq]; exact hco0
  have hf := Ssz.Proofs.Reference.CallSite.DecodeBounds.call_frames hN hco0' h hj
  have h1 := frames_pos (Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D m a) j)
    (Ssz.Proofs.Reference.CallSite.DecodeBounds.extra (D m a) j t)
  have : rank m a = Ssz.Proofs.Reference.CallSite.DecodeBounds.decRank (D m a) (nodeIndex m a) (slotRef m a) := rfl
  unfold Ssz.Proofs.Reference.CallSite.DecodeBounds.decRank at hf this
  omega

theorem child_bound (he : entry m a) {m' : Bytes} {sl j room : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (hs : ChildSetup m m' a sl t sc st') (h : TopCall m a j t sc st') :
    boundW m' (childArgs m a j sl room) + 176 ≤ boundW m a := by
  have := child_rank (room := room) he hs h
  rw [boundW_eq, boundW_eq]
  have := Nat.mul_le_mul_right 176 this
  rw [Nat.add_mul, Nat.one_mul] at this
  exact this

-- The reference call lemmas state `writable`, whose value region `whnf` may unfold.
set_option maxHeartbeats 1000000 in
/-- The child's entry at the call memory, for a room (both modes). -/
theorem child_entry' (he : entry m a) {m' : Bytes} {sl j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (hs : ChildSetup m m' a sl t sc st') (h : TopCall m a j t sc st') :
    ∃ room, entry m' (childArgs m a j sl room) ∧
      (writes m a = true → ∀ p, writable m' (childArgs m a j sl room) p → writable m a p) := by
  cases hw : writes m a with
  | false => exact ⟨0, (Ssz.Proofs.Reference.CallSite.DecodeChild.measure_call he hw hs h 0).1,
      fun h' => by cases h'⟩
  | true =>
    obtain ⟨_, _, _, ent, _, _, hwr⟩ := Ssz.Proofs.Reference.CallSite.DecodeChild.write_call he hw hs h
    exact ⟨_, ent, fun _ => hwr⟩

/-- The child reads the caller's readable bytes or the child slot. -/
theorem child_rd (he : entry m a) {m' : Bytes} {sl j room : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (hs : ChildSetup m m' a sl t sc st') (h : TopCall m a j t sc st') (p : Address)
    (hp : readable m' (childArgs m a j sl room) p) : readable m a p ∨ Within sl 32 p := by
  obtain ⟨hco, _⟩ := Ssz.Proofs.Reference.CallSite.DecodeChild.top_callOk he h
  exact Ssz.Proofs.Reference.CallSite.DecodeChild.child_readable he hs hco.1.2.1 hco.1.1.2.2.2.1 p hp

/-- The child's read footprint of the induction (its readable bytes, and in write mode its value
region) lies in the caller's, or is the child slot. `hwc`: the child's writable bytes are the
caller's. -/
theorem child_rdW (he : entry m a) {m' : Bytes} {sl j room : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (hs : ChildSetup m m' a sl t sc st') (h : TopCall m a j t sc st')
    (hwc : writes m a = true → ∀ p, writable m' (childArgs m a j sl room) p → writable m a p) (p : Address)
    (hp : readableW m' (childArgs m a j sl room) p) : readableW m a p ∨ Within sl 32 p := by
  rcases hp with r | ⟨hw, hr⟩
  · rcases child_rd (room := room) he hs h p r with r | w
    · exact Or.inl (Or.inl r)
    · exact Or.inr w
  · obtain ⟨_, _, _, _, _, _, _, hwr⟩ :=
      Ssz.Proofs.Reference.CallSite.DecodeChild.child_nums (j := j) (room := room) he.1 hs
    have hw1 : writes m a = true := by rw [← hw]; exact hwr.symm
    have := hwc hw1 p ((writable_iff m' _ p).mpr (Or.inr ⟨hw, hr⟩))
    rcases (writable_iff m a p).mp this with c | ⟨_, hr2⟩
    · exact Or.inl (Or.inl (Or.inr (Or.inr (Or.inl c))))
    · exact Or.inl (Or.inr ⟨hw1, hr2⟩)

/-- A byte of a store list is a byte of a list whose last stores agree at every address. -/
theorem inStores_of_last {ws vs : List (Nat × ByteArray)} (hl : ∀ x, lastStore vs x = lastStore ws x)
    {p : Address} (hp : InStores ws p) : InStores vs p := by
  obtain ⟨w, hwm, h1, h2⟩ := hp
  have hc := lastStore_cover ws p.toNat ⟨w, hwm, h1, h2⟩
  rw [← hl] at hc
  cases hx : lastStore vs p.toNat with
  | none => exact absurd hx hc
  | some y =>
    obtain ⟨w', hw', c1, c2⟩ := lastStore_some vs p.toNat y hx
    exact ⟨w', hw', c1, c2⟩

/-- The child walk at the call memory and the caller's walk of the call. -/
theorem child_walk (he : entry m a) {m' : Bytes} {sl j room : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (hs : ChildSetup m m' a sl t sc st') (h : TopCall m a j t sc st') :
    (∀ c, walk m' (childArgs m a j sl room) = .error c ↔ kid m a j t sc st' = .error c) ∧
    (∀ r, walk m' (childArgs m a j sl room) = .ok r →
      ∃ ws, kid m a j t sc st' = .ok ⟨r.pos, r.next, st'.writes ++ ws⟩ ∧ ∀ x, lastStore ws x = lastStore r.writes x) := by
  rw [walk_eq]
  exact Ssz.Proofs.Reference.DecodeRequests.child_walk_stores he hs h

/-- The child's `writableW` lies in the caller's, when the child's stores are among the
caller's (`ChildIn`). -/
theorem child_wr (he : entry m a) {m' : Bytes} {sl j room : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (hs : ChildSetup m m' a sl t sc st') (h : TopCall m a j t sc st') (ci : ChildIn m a j t sc st')
    (p : Address) (hp : writableW m' (childArgs m a j sl room) p) : writableW m a p := by
  rcases hp with hc | ⟨hw, r, hr, hin⟩
  · exact Or.inl hc
  · obtain ⟨_, _, _, _, _, _, _, hwr⟩ :=
      Ssz.Proofs.Reference.CallSite.DecodeChild.child_nums (j := j) (room := room) he.1 hs
    have hw1 : writes m a = true := by rw [← hw]; exact hwr.symm
    obtain ⟨ws, hk, hls⟩ := (child_walk (room := room) he hs h).2 r hr
    apply ci hw1 _ hk p
    obtain ⟨w, hwm, h1, h2⟩ := inStores_of_last hls hin
    exact ⟨w, List.mem_append_right _ hwm, h1, h2⟩

/-- In write mode a child call of the top step accepts (the walk accepts, `walk_of_write`). -/
theorem kid_ok_of_write (he : entry m a) (hw : writes m a = true) {j : Nat} {t : SlotRef} {sc : Nat}
    {st' : DState} (h : TopCall m a j t sc st') : ∃ r, kid m a j t sc st' = .ok r := by
  cases hk : kid m a j t sc st' with
  | ok r => exact ⟨r, rfl⟩
  | error c =>
    exfalso
    have hs := Ssz.Proofs.Reference.CallSite.DecodeRel.step_hit h c
    have hf : Ssz.Proofs.Reference.CallSite.DecodeRel.hit (D m a) m (endAddr m a) (childFuel (D m a)) j t sc st' c =
        kid m a := by
      funext j' t' sc' st''
      unfold Ssz.Proofs.Reference.CallSite.DecodeRel.hit
      split
      · rename_i heq
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
        exact hk.symm
      · rfl
    rw [hf] at hs
    have hwk : walk m a = .error c := by rw [walk_step]; exact hs
    obtain ⟨r, hr, _⟩ := Ssz.Proofs.Reference.DecodeEntry3.walk_of_write m a he hw
    rw [← walk_eq, hwk] at hr
    cases hr

/-- In write mode, every byte stored before a child call is a byte of the caller's walk. -/
theorem pre_writable (he : entry m a) (hw : writes m a = true) {j : Nat} {t : SlotRef} {sc : Nat}
    {st' : DState} (h : TopCall m a j t sc st') (ci : ChildIn m a j t sc st') (p : Address)
    (hp : InStores st'.writes p) : writableW m a p := by
  obtain ⟨r, hk⟩ := kid_ok_of_write he hw h
  apply ci hw r hk p
  have hk' : decWalk (D m a) m (endAddr m a) (childFuel (D m a)) j t sc st' = .ok r := hk
  obtain ⟨ws, hws⟩ := Ssz.Proofs.Reference.DecodeRequests.walk_grows _ _ _ _ _ _ _ _ _ hk'
  obtain ⟨w, hwm, h1, h2⟩ := hp
  exact ⟨w, by rw [hws]; exact List.mem_append_left _ hwm, h1, h2⟩

end

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- A byte of the encoding is the entry memory's at every label. -/
theorem enc_byte {u : Cpu} {st : DState} (c : CurAt e m a u st) (q : Address)
    (hq : Within (pos m a) (endAddr m a - pos m a) q) : u.mem.read q = m q := by
  have hr : readable m a q := Or.inr (Or.inr (Or.inr hq))
  apply c.keep q (h.readable_not_stack hr)
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hap, _⟩ := h.entry
    intro hc; unfold Apart at hap; unfold Within at hc hq; omega
  · intro hw
    apply c.not_stores hw q
    intro x hx eq
    obtain ⟨_, _, ne, _⟩ := region_apart' h.entry hw (addr x) hx
    rw [eq] at ne
    exact ne hq

/-- A word of the frame window `[SP, SP + 32)` of the call memory. -/
theorem slot_word {u : Cpu} (J : Nat) (b2 : 184 ≤ e.bound) (d : Nat) (hd : d + 8 ≤ 32) {v : Nat}
    (hv : v < 2 ^ 64) (hw : u.mem.readSize .q (nv (rE e - 168 + d)) = nv v) :
    u64At (mcall e u J).read (rE e - 168 + d) = v := by
  obtain ⟨r1, r2, r3, _⟩ := h.rE_facts
  have e1 : u64At (mcall e u J).read (rE e - 168 + d) = u64At u.mem.read (rE e - 168 + d) :=
    ssz_child_level.u64_congr _ _ _ (fun i hi => h.mcall_high b2 u J _ (by rw [toNat_ofNat_lt (by omega)]; omega))
  rw [e1]
  rw [u64_read u.mem.read u.mem (fun _ => rfl)] at hw
  have := congrArg BitVec.toNat hw
  rwa [toNat_ofNat_lt (Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _), toNat_ofNat_lt hv] at this

theorem sp_add (d : Nat) : SP e + BitVec.ofNat 64 d = nv (rE e - 168 + d) := by
  unfold SP; rw [← BitVec.ofNat_add]

/-- The cursor words of the call memory. -/
theorem cur_word {u : Cpu} (J : Nat) (b2 : 184 ≤ e.bound) (d : Nat) (hd : d = 0 ∨ d = 8) :
    u64At (mcall e u J).read (a.cursor + d) = u64At u.mem.read (a.cursor + d) := by
  have cf := h.cursor_fits
  apply ssz_child_level.u64_congr
  intro i hi
  apply h.mcall_other b2 u J
  apply h.cursor_not_stack
  unfold Within; rw [toNat_ofNat_lt (by omega)]; omega

-- `ChildSetup.slVal` states the value region.
set_option maxHeartbeats 1000000 in
/-- The call memory contains the child slot and cursor words at their machine widths. -/
theorem child_setup_mod {u : Cpu} {J j : Nat} {t : SlotRef} {sc : Nat} {st' : DState} (b2 : 184 ≤ e.bound)
    (c : CallAt e m a u J j t sc st') (rs : RegionOffStack e m a) :
    ChildSetup m (mcall e u J).read a (rE e - 168) (wrapSlot t) sc (wrapState st') := by
  obtain ⟨r1, r2, r3, al⟩ := h.rE_facts
  have hR : rE e = (e.cpu.regs.get .rsp).toNat := rfl
  obtain ⟨tb, tf, ts⟩ := c.fit
  have cf := h.cursor_fits
  have win : ∀ k < 32, stack e (nv (rE e - 168 + k)) := fun k hk => h.stack_nat _ (by omega) (by omega)
  have w0 := h.slot_word (u := u) J b2 0 (by omega) (Nat.mod_lt t.p (by decide : 0 < 2 ^ 64))
    (by rw [← h.sp_add, BitVec.add_zero]; exact c.slotP.trans (ofNat_mod64 t.p).symm)
  have w8 := h.slot_word J b2 8 (by omega) tb (by rw [← h.sp_add]; exact c.slotB)
  have w16 := h.slot_word J b2 16 (by omega) tf (by rw [← h.sp_add]; exact c.slotF)
  have w24 := h.slot_word J b2 24 (by omega) ts (by rw [← h.sp_add]; exact c.slotS)
  rw [Nat.add_zero] at w0
  have cp := c.cur.pos
  have cn := c.cur.next
  refine ⟨fun p hp => ?_, fun p hp => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ⟨by rw [← cp]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _, ?_⟩,
    ⟨Nat.mod_lt _ (by decide), ?_⟩⟩
  · rw [h.mcall_other b2 u J p (h.readable_not_stack (Or.inl hp))]; exact h.shared_byte c.cur p hp
  · rw [h.mcall_other b2 u J p (h.readable_not_stack (Or.inr (Or.inr (Or.inr hp))))]
    exact h.enc_byte c.cur p hp
  · show (⟨u64At _ (rE e - 168), u64At _ (rE e - 168 + 8), u64At _ (rE e - 168 + 16)⟩ : SlotRef) = wrapSlot t
    rw [w0, w8, w16]
  · exact w24
  · show (rE e - 168) % 8 = 0; omega
  · show rE e - 168 + 32 ≤ 2 ^ 64; omega
  · exact apart_sep (fun p => stack e p) a.cursor 16 (rE e - 168) 32 cf (by omega)
      (fun k hk => h.cursor_not_stack _ (by unfold Within; rw [toNat_ofNat_lt (by omega)]; omega)) win
      (by omega) (by omega)
  · intro hw p hp hin
    apply rs hw p ((inRegion_iff m a p).mpr hp)
    have : p = nv (rE e - 168 + (p.toNat - (rE e - 168))) := by
      apply BitVec.eq_of_toNat_eq; unfold Within at hin; rw [toNat_ofNat_lt (by omega)]; omega
    rw [this]; unfold Within at hin; exact win _ (by omega)
  · have := h.cur_word (u := u) J b2 0 (Or.inl rfl)
    simp only [Nat.add_zero] at this
    rw [this]; exact cp
  · rw [h.cur_word (u := u) J b2 8 (Or.inr rfl)]; exact cn

theorem child_setup {u : Cpu} {J j : Nat} {t : SlotRef} {sc : Nat} {st' : DState} (b2 : 184 ≤ e.bound)
    (c : CallAt e m a u J j t sc st') (rs : RegionOffStack e m a)
    (hf : t.p < 2 ^ 64 ∧ st'.next < 2 ^ 64) :
    ChildSetup m (mcall e u J).read a (rE e - 168) t sc st' := by
  have hs := h.child_setup_mod b2 c rs
  have slotEq : wrapSlot t = t := by cases t; simp_all [wrapSlot, Nat.mod_eq_of_lt]
  have stateEq : wrapState st' = st' := by cases st'; simp_all [wrapState, Nat.mod_eq_of_lt]
  rwa [slotEq, stateEq] at hs

end Setup

end Ssz.X86_64.ssz_decode_value
