import SszProofs.ARM64.ssz_decode_value.PathE6

/-!
Group (e), label 55 (2976 to 3000): an empty part stores its `PartRef` with count 0 and is
accepted.

- `PartBase`: Reference request (see the handoff note): in write mode a place slot of a
  variable size node has `slot.b ≤ cursor.next`. Without it the assembly stores
  `(next − b) mod 2^64` where the walk stores the truncated `next − b` (0).
- `pe_base`: `b ≤ next` for the part (`PartBase` in place, `slot.p ≤ slot.p + value_fixed`
  for a nested or top value).
- `pe_fin`: an accepted walk state before `decFinish` gives the final state, which keeps its
  stores; `pe_stores`: in write mode every stored address is below 2^64 and a store's bytes
  lie in the value region.
- `pe_next_val`, `pe_curN`: the load of `cursor.next`.
- `pe_cur_store`: `CurAt` after one more 16-byte store.
- `pe55 : PE55`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (subFlags RegOut FlagOut JumpOut)
open Ssz.Layout (u64At partRefBytes)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Reference (DState DecChild decStep decFinish decPart decElems nodeRec partRefWrite)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt varTable)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Reference request: in write mode a place slot of a variable size node has `b ≤ next`. -/
def PartBase : Prop :=
  ∀ (m : Bytes) (a : Args), entry m a → writes m a = true → (slotRef m a).form = Ssz.Layout.formPlace →
    (nd m a).sszSize = 0 → (slotRef m a).b ≤ next m a

theorem pe_fin {s : Ssz.Layout.SlotRef} (st : DState) :
    ∃ stf, decFinish s (.ok st) = .ok stf ∧ ∀ w ∈ st.writes, w ∈ stf.writes := by
  unfold decFinish
  dsimp only
  by_cases hn : s.form = Ssz.Layout.formNested
  · rw [if_pos hn]; exact ⟨_, rfl, fun w hw => List.mem_append_left _ hw⟩
  · rw [if_neg hn]; exact ⟨_, rfl, fun w hw => hw⟩

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

theorem pe_base (pb : PartBase) (he : entry m a) (hw : writes m a = true) {r b : Nat} {stp : DState}
    (h : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp) : b ≤ stp.next := by
  rcases h with ⟨_, _, _, rfl, rfl⟩ | ⟨hpl, hs, _, rfl, rfl⟩
  · exact Nat.le_add_right _ _
  · exact pb m a he hw hpl hs

/-- In write mode, the stores of an accepted walk: addresses below 2^64, bytes in the value region. -/
theorem pe_stores (he : entry m a) (hw : writes m a = true) {stf : DState} (hwv : wv m a = .ok stf)
    {w : Nat × ByteArray} (hm : w ∈ stf.writes) :
    (∀ x, w.1 ≤ x → x < w.1 + w.2.size → x < 2 ^ 64) ∧
      ∀ j, j < w.2.size → valueRegion m a (BitVec.ofNat 64 (w.1 + j)) := by
  unfold wv at hwv
  have h1 := Ssz.Proofs.Reference.DecodeRequests.stores_nat m a he hw stf hwv w hm
  have h2 := Ssz.Proofs.Reference.DecodeRequests.stores_in_region m a he hw stf hwv w hm
  refine ⟨fun x hx1 hx2 => (h1 x hx1 hx2).1, fun j hj => h2 _ ?_⟩
  have hl := (h1 (w.1 + j) (by omega) (by omega)).1
  unfold Ssz.Layout.Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hl]
  omega

theorem pe_next_val {u : State} {st : DState} (cur : CurAt m a u st) :
    u.mem.read64 (BitVec.ofNat 64 a.cursor + 8#64) = BitVec.ofNat 64 st.next := by
  have h := u64At_read64 _ u.mem (fun _ => rfl) (a.cursor + 8)
  rw [cur.next] at h
  rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ofNat_add]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, h, Nat.mod_eq_of_lt (BitVec.isLt _)]

/-- The load of `cursor.next`. -/
theorem pe_curN (he : entry m a) (A : Adm e m a) {u : State} {evs : List Event} {o : Nat} {rd : BitVec 5}
    {st : DState} (core : Core e m a u evs) (cur : CurAt m a u st)
    (pc : u.pc = e.base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.ldr .W64 .X64 false (.gpr rd) (.Offset (.gpr 21#5) 8#64)))
    (hF : F18 rd.toNat = false) (h31 : rd ≠ 31#5) :
    ∃ v, Seg e.base e.sha (ret e) u v [aev e.base o (T0 e).sp false (BitVec.ofNat 64 a.cursor + 8#64)] ∧
      Ctx e.base e.sha (T0 e) F18 (WS e m a) v ∧ RegOut e.base o u v rd (BitVec.ofNat 64 st.next) ∧
      Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
        [aev e.base o (T0 e).sp false (BitVec.ofNat 64 a.cursor + 8#64)] := by
  have hrd : u.mem.canRead (BitVec.ofNat 64 a.cursor + 8#64) 8 = true := by
    have h : ∀ k, k < 16 → u.mem.canRead (BitVec.ofNat 64 a.cursor + 0#64 + BitVec.ofNat 64 k) 1 = true :=
      fun k hk => (core.ctx.keep _).1 (cur_rd_T0 he A hk)
    have := canRead_range _ _ 16 8 8 (by omega) h
    simpa using this
  obtain ⟨v, s, c, r⟩ := step_ldr (ret := ret e) core.ctx pc ho code hF h31 (by rw [core.x21]; exact hrd)
  rw [core.x21] at s r
  refine ⟨v, s, c, ⟨r.pc, r.mem, ?_, r.other, r.pstate⟩, good_cur he A (c := 8) (by omega) o false⟩
  rw [r.val, pe_next_val cur]

/-- `CurAt` after one more store of 16 bytes at `r` (write mode), the other bytes kept. -/
theorem pe_cur_store (he : entry m a) (A : Adm e m a) {u v : State} {st : DState} {r : Nat} {B : ByteArray}
    (hB : B.size = 16) (cur : CurAt m a u st)
    (hr : writes m a = true → r + 16 ≤ 2 ^ 64 ∧ ∀ j, j < 16 → valueRegion m a (BitVec.ofNat 64 (r + j)))
    (hlt : writes m a = true → ∀ q y, lastStore st.writes q = some y → q < 2 ^ 64)
    (hbytes : writes m a = true → ∀ j, j < 16 → Ssz.Layout.byteAt (fun p => v.mem.read8 p) (r + j) = B[j]!)
    (hkeep : ∀ p, (writes m a = true → ∀ j, j < 16 → p ≠ BitVec.ofNat 64 (r + j)) → v.mem.read8 p = u.mem.read8 p) :
    CurAt m a v (st.store (r, B)) := by
  have hc : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  have cb : ∀ i, i < 16 → v.mem.read8 (Ssz.Layout.addr (a.cursor + i)) = u.mem.read8 (Ssz.Layout.addr (a.cursor + i)) := by
    intro i hi
    apply hkeep
    intro hw j hj heq
    obtain ⟨hfit, hreg⟩ := hr hw
    have hn := (vr_facts he A hw (hreg j hj)).2.2.2.2.1
    apply hn
    rw [← heq]
    unfold Ssz.Layout.Within Ssz.Layout.addr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  refine ⟨?_, ?_, fun hw => ?_⟩
  · show u64At _ a.cursor = st.pos
    rw [← cur.pos]; exact Ssz.ARM64.Contract.u64At_congr fun i hi => cb i (by omega)
  · show u64At _ (a.cursor + 8) = st.next
    rw [← cur.next]; exact Ssz.ARM64.Contract.u64At_congr fun i hi => by rw [Nat.add_assoc]; exact cb (8 + i) (by omega)
  · apply pe_holds_snoc
    · intro j hj; exact hbytes hw j (by omega)
    · intro q y hl hnot
      rw [← cur.stores hw q y hl]
      simp only [Ssz.Layout.byteAt, Ssz.Layout.addr]
      have hq := hlt hw q y hl
      obtain ⟨hfit, _⟩ := hr hw
      rw [hkeep _ (fun _ j hj heq => hnot ?_)]
      have := congrArg BitVec.toNat heq
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt (by omega)] at this
      omega

/-- Label 55: the `PartRef` with count 0, then 3344. -/
theorem pe55 (pb : PartBase) (hB : ∀ m a, 2 ^ 72 ≤ stB m a) (he : entry m a) (A : Adm e m a)
    (j288 : J288 stB e m a) : PE55 stB e m a := by
  intro u evs r b stp core hl pc pe hdec
  have hB := hB m a
  have hstep : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok (stp.store (partRefWrite r stp.next b 0))) := by rw [pe.walk, hdec]
  obtain ⟨stf, hf, hsub⟩ := pe_fin (s := slotRef m a) (stp.store (partRefWrite r stp.next b 0))
  have hwv : wv m a = .ok stf := by rw [wv_eq, hstep, hf]
  have hmem : partRefWrite r stp.next b 0 ∈ stf.writes :=
    hsub _ (List.mem_append_right _ (List.mem_singleton_self _))
  have hsz : (partRefWrite r stp.next b 0).2.size = 16 := pe_pr_size _ _
  have hr : writes m a = true → r + 16 ≤ 2 ^ 64 ∧ ∀ j, j < 16 → valueRegion m a (BitVec.ofNat 64 (r + j)) := by
    intro hw
    obtain ⟨h1, h2⟩ := pe_stores he hw hwv hmem
    rw [hsz] at h1 h2
    exact ⟨by have := h1 (r + 15) (by show r ≤ r + 15; omega) (by show r + 15 < r + 16; omega); omega,
      fun j hj => h2 j hj⟩
  have hlt : writes m a = true → ∀ q y, lastStore stp.writes q = some y → q < 2 ^ 64 := by
    intro hw q y hl
    obtain ⟨w, hw', h1, h2⟩ := Ssz.Proofs.Reference.DecodeRequests.lastStore_mem stp.writes q y hl
    exact (pe_stores he hw hwv (hsub w (List.mem_append_left _ hw'))).1 q h1 h2
  have nlt : stp.next < 2 ^ 64 := by rw [← pe.cur.next]; exact u64_lt _ _
  -- 2976: X28 = next
  obtain ⟨u1, s1, c1, r1, g1⟩ := pe_curN he A core pe.cur pc (by decide) i2976 rfl (by decide)
  have core1 := core.reg s1 c1 g1 r1
  have pe1 := pe.keep (fun j hj => r1.other _ (pe_free hj (by decide))) r1.mem
  -- 2980..2996: the `PartRef`
  obtain ⟨v, evs', core', hl', pcv, regs, bytes, keep⟩ := pe_partref he A peCode2980 (by decide) core1 r1.pc
    pe1.regs.x22 pe1.regs.x23 r1.val (fun t _ => rfl) (fun hw => pe_base pb he hw pe.part) nlt (by decide) hr
  -- 3000: to 3344
  obtain ⟨u2, s2, c2, j2⟩ := step_b (ret := ret e) (d := 3344) core'.ctx pcv (by decide) i3000 (by decide)
  have core2 := core'.jump s2 c2 (good_pev1 A 3000) j2
  refine j288 u2 _ _ core2 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j2.pc
    hstep ?_
  refine (pe_cur_store he A hsz pe1.cur hr hlt bytes keep).mem_eq j2.mem

end

end Ssz.ARM64.ssz_decode_value
