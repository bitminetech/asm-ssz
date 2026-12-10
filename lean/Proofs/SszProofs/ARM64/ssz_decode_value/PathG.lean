import SszProofs.ARM64.ssz_decode_value.SelfCall
import SszProofs.ARM64.ssz_decode_value.KeepFrame

/-!
Group (g), label 288 (8300 to 8332) to label 289 (8336): `decFinish`. A nested value in
write mode gets its size `next − p` stored at `p`; then `DoneOk` at 7088.

- `SizeFacts`: the reference facts of the size store, carried as a hypothesis (handoff
  note, "Reference requests"): for a nested value in write mode whose step accepts with
  `st`: `p + 8 ≤ st.next < 2^64`, the 8 bytes at `p` in the value region, and no store of
  `st` at or above 2^64.
- Tools: `g_ctxw` (the `ctx.write` word), `g_fr` (guarantees of a frame access), `g_vr`
  (a byte of the value region), `g_u64Bytes_get`, `g_extract_ofN`, `g_sub_ofN`.
- `g_size_stores`: the stores of `st` and the size store hold after `write64`.
- `path_g_of`: `PathG stB` from `SizeFacts`, for every `stB`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.ARM64.ssz_verify_merkle_proof (subFlags)
open Ssz.Layout (u64At ctxWrite u64Bytes byteAt)
open Ssz.Reference (DState decStep decFinish)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Reference request (label 288): the size store of a nested value in write mode. -/
def SizeFacts : Prop :=
  ∀ (m : Bytes) (a : Args) (st : DState), entry m a → writes m a = true →
    (slotRef m a).form = Ssz.Layout.formNested →
    decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok st) →
    (slotRef m a).p + 8 ≤ st.next ∧ st.next < 2 ^ 64 ∧
      (∀ k, k < 8 → valueRegion m a (BitVec.ofNat 64 ((slotRef m a).p + k))) ∧
      (∀ x, 2 ^ 64 ≤ x → lastStore st.writes x = none)

theorem g_u64Bytes_get (v k : Nat) (hk : k < 8) : ((u64Bytes v)[k]!).toBitVec = BitVec.ofNat 8 (v / 256 ^ k) := by
  interval_cases k <;> rfl

theorem g_extract_ofN (n k : Nat) (hn : n < 2 ^ 64) :
    (BitVec.ofNat 64 n).extractLsb' (8 * k) 8 = BitVec.ofNat 8 (n / 256 ^ k) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rw [Nat.mod_eq_of_lt hn, show (256 : Nat) ^ k = 2 ^ (8 * k) by rw [Nat.pow_mul]]

theorem g_sub_ofN {a b : Nat} (hab : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  omega

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The `ctx.write` word at a label. -/
theorem g_ctxw (he : entry m a) (A : Adm e m a) {u : State} {F : Nat → Bool}
    (c : Ctx e.base e.sha (T0 e) F (WS e m a) u) :
    RdOk (T0 e) (WS e m a) (BitVec.ofNat 64 a.ctx + 16#64) ∧
      (T0 e).mem.read64 (BitVec.ofNat 64 a.ctx + 16#64) = BitVec.ofNat 64 (ctxWrite m a.ctx) ∧
      (ctxWrite m a.ctx = 0 ∨ ctxWrite m a.ctx = 1) ∧
      Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
        [aev e.base 8312 (T0 e).sp false (BitVec.ofNat 64 a.ctx + 16#64)] := by
  have cf : a.ctx + 64 ≤ 2 ^ 64 := he.1.2.2.1
  have hx : a.ctx + 16 + 8 ≤ 2 ^ 64 := by omega
  have hX : ∀ q, Ssz.Layout.Within (a.ctx + 16) 8 q → RdV m a q :=
    fun q hq => Or.inl (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hq ⊢; omega)))
  have ok := rdok he A hx hX
  have v := rd_val0 A hx hX
  have g := good_rd A hx hX 8312
  rw [← ofNat_add] at ok v g
  obtain ⟨_, _, _, _, _, _, h01⟩ := he.1.2
  exact ⟨ok, by rw [v]; rfl, h01, g⟩

theorem g_wr_iff (he : entry m a) : writes m a = true ↔ ctxWrite m a.ctx = 1 := by
  unfold writes; simp

/-- One access of 8 bytes of the frame. -/
theorem g_fr (A : Adm e m a) {c : Nat} (hc : c + 8 ≤ 192) (o : Nat) (w : Bool) :
    Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
      [aev e.base o (T0 e).sp w (S0 e.state + BitVec.ofNat 64 c)] := by
  apply good_of_own
  rw [sp_T0]
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ownOk_aev (low0 A) fun p hp => Or.inl (within_frame A hc hp)

/-- A byte of the value region in write mode. -/
theorem g_vr (he : entry m a) (A : Adm e m a) (hw : writes m a = true) {q : Address}
    (hv : valueRegion m a q) :
    writable m a q ∧ WS e m a q ∧ (T0 e).mem.canWrite q 1 = true ∧ ¬Contract.stack e q ∧
      ¬Ssz.Layout.Within a.cursor 16 q := by
  have wq : writable m a q := Or.inr ⟨hw, hv⟩
  have wr := Ssz.Proofs.Reference.DecodeEntry3.writeRegion_of_entry m a he
  obtain ⟨_, hap, _⟩ := (writeRegion_iff m a).mp wr hw
  obtain ⟨n1, _, _, _⟩ := hap q hv
  refine ⟨wq, Or.inl wq, ?_, fun hs => (A.stackApart q hs).2.2 wq, n1⟩
  rw [(enter_regs e.state 192).2.2.2.2.2, enter_canWrite]
  exact (A.writePerm _ wq).2

theorem g_within8 {p : Nat} (hp : p + 8 ≤ 2 ^ 64) {q : BitVec 64} (h : Within (BitVec.ofNat 64 p + 0#64) 8 q) :
    ∃ k, k < 8 ∧ q = BitVec.ofNat 64 (p + k) := by
  refine ⟨(q - BitVec.ofNat 64 p).toNat, ?_, ?_⟩
  · unfold Within at h; rw [BitVec.add_zero] at h; exact h
  · unfold Within at h; rw [BitVec.add_zero] at h
    rw [← ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega

/-- The stores after the size store. -/
theorem g_size_stores {mem : Arm64.Memory} {st : DState} {p : Nat} (hp8 : p + 8 ≤ st.next) (hn : st.next < 2 ^ 64)
    (fit : ∀ x, 2 ^ 64 ≤ x → lastStore st.writes x = none)
    (old : HoldsStores (fun q => mem.read8 q) st.writes) :
    HoldsStores (fun q => (mem.write64 (BitVec.ofNat 64 p + 0#64) (BitVec.ofNat 64 (st.next - p))).read8 q)
      (st.store (p, u64Bytes (st.next - p))).writes := by
  intro x b h
  simp only [DState.store] at h
  rw [Ssz.Proofs.Reference.DecodeStores.lastStore_append, Ssz.Proofs.Reference.DecodeStores.lastStore_single,
    Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size] at h
  rw [BitVec.add_zero]
  by_cases hin : p ≤ x ∧ x < p + 8
  · rw [if_pos hin] at h
    simp only [Option.some_or, Option.some.injEq] at h
    subst h
    apply UInt8.toBitVec_inj.mp
    show (mem.write64 (BitVec.ofNat 64 p) (BitVec.ofNat 64 (st.next - p))).read8 (BitVec.ofNat 64 x) = _
    have ex : BitVec.ofNat 64 x = BitVec.ofNat 64 p + BitVec.ofNat 64 (x - p) := by
      rw [← BitVec.ofNat_add, Nat.add_sub_cancel' hin.1]
    rw [ex, read8_write64_at _ _ _ _ (by omega), g_extract_ofN _ _ (by omega), g_u64Bytes_get _ _ (by omega)]
  · rw [if_neg hin] at h
    simp only [Option.none_or] at h
    have hx64 : x < 2 ^ 64 := by
      by_contra hc
      rw [fit x (by omega)] at h; exact absurd h (by simp)
    have o := old x b h
    rw [← o]
    have e : (mem.write64 (BitVec.ofNat 64 p) (BitVec.ofNat 64 (st.next - p))).read8 (Ssz.Layout.addr x) =
        mem.read8 (Ssz.Layout.addr x) := by
      apply read8_write64_out
      unfold Within Ssz.Layout.addr
      rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx64,
        Nat.mod_eq_of_lt (by omega : p < 2 ^ 64)]
      omega
    unfold byteAt
    simp only [e]

theorem g_cur {u v : State} {st : DState} (h : CurAt m a u st) (hm : v.mem = u.mem) : CurAt m a v st := by
  obtain ⟨h1, h2, h3⟩ := h
  exact ⟨by rw [hm]; exact h1, by rw [hm]; exact h2, fun w => by rw [hm]; exact h3 w⟩

/-- A store of 8 bytes of the value region. -/
theorem g_wrp (A : Adm e m a) (hw : writes m a = true) {p : Nat} (hp : p + 8 ≤ 2 ^ 64)
    (hv : ∀ k, k < 8 → valueRegion m a (BitVec.ofNat 64 (p + k))) (o : Nat) :
    Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
      [aev e.base o (T0 e).sp true (BitVec.ofNat 64 p + 0#64)] := by
  apply good_of_own
  rw [sp_T0]
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ownOk_aev (low0 A) fun q hq => ?_
  obtain ⟨k, hk, rfl⟩ := g_within8 hp hq
  have wq : writable m a (BitVec.ofNat 64 (p + k)) := Or.inr ⟨hw, hv k hk⟩
  exact Or.inr (Or.inr ⟨fun _ => wq, fun _ => Or.inr wq⟩)

/-- `Done` from `Core` at 7088. -/
private theorem g_doneKeeping {stB : Bytes → Args → Nat} {v : State} {evs : List Event} {st : DState}
    (core : Core e m a v evs) (pc : v.pc = e.base + BitVec.ofNat 64 8336) (hl : evs.length + 16 ≤ stB m a)
    (hw : wv m a = .ok st) (cur : CurAt m a v st)
    {track : Prop} (kept : track → KeepsUnstored m a v st) :
    ∃ u evs st, DoneOk e m a stB u evs st ∧ (track → KeepsUnstored m a u st) :=
  ⟨v, evs, st, ⟨core.seg, core.ctx, pc, core.good, hw, cur.pos, cur.next, cur.stores, hl⟩, kept⟩

/-- The walk's verdict from `J288`'s step. -/
theorem g_walk {st : DState}
    (hstep : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok st)) :
    wv m a = .ok (if (slotRef m a).form = Ssz.Layout.formNested then
      st.store ((slotRef m a).p, u64Bytes (st.next - (slotRef m a).p)) else st) := by
  rw [wv_eq, hstep, Ssz.Proofs.Reference.DecodeWalk.finish_ok]

/-- Write mode, a nested value: 8320 to 8332, the size store, then `Done` at 7088. -/
private theorem g_writeKeeping {stB : Bytes → Args → Nat} (sf : SizeFacts) (he : entry m a) (A : Adm e m a)
    (hw : writes m a = true) (hn : (slotRef m a).form = Ssz.Layout.formNested)
    {u v : State} {evs evs' : List Event} {st : DState} (hl : evs.length + 32 ≤ stB m a)
    (hstep : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok st))
    (hwk : wv m a = .ok (if (slotRef m a).form = Ssz.Layout.formNested then
      st.store ((slotRef m a).p, u64Bytes (st.next - (slotRef m a).p)) else st))
    (cur : CurAt m a u st) (core : Core e m a v evs') (hl' : evs'.length + 21 ≤ stB m a)
    (pc : v.pc = e.base + BitVec.ofNat 64 8320) (hm : v.mem = u.mem)
    {track : Prop} (kept : track → KeepsUnstored m a u st) :
    ∃ u evs st, DoneOk e m a stB u evs st ∧ (track → KeepsUnstored m a u st) := by
  obtain ⟨hp8, hn64, hreg, hfit⟩ := sf m a st he hw hn hstep
  rw [if_pos hn] at hwk
  generalize hP : (slotRef m a).p = p at hp8 hreg hwk core
  have usp : v.sp = S0 e.state := core.ctx.sp.trans (sp_T0 (e := e))
  obtain ⟨s1N, s2N, s3N⟩ := s0_nat A
  have al : v.sp.toNat % 16 = 0 := by rw [usp]; exact s3N
  have hp64 : p + 8 ≤ 2 ^ 64 := by omega
  -- 8320: p
  obtain ⟨u6, q6, c6, r6⟩ := step_ldr_sp (ret := ret e) core.ctx pc (by decide) i8320 (by decide) (by decide) al
    (by rw [usp]; exact canRead_range _ _ 192 144 8 (by omega) (fun k hk => frame_rd_u A core.ctx hk))
  have x11 : u6.readReg64 (.gpr 11#5) = BitVec.ofNat 64 p := by
    rw [r6.val, usp, ← hP]; exact core.slotP
  have g6 : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
      [aev e.base 8320 (T0 e).sp false (v.sp + 0x90#64)] := by
    rw [usp]; exact g_fr A (c := 144) (by omega) 8320 false
  have core6 := core.ext q6 c6 g6 (fun j hj => r6.other j (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [r6.mem])
  -- 8324: next
  have x21 : u6.readReg64 (.gpr 21#5) = BitVec.ofNat 64 a.cursor := core6.x21
  have hcf : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  have crd : ∀ k, k < 16 → u6.mem.canRead (BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 k) 1 = true := fun k hk => by
    have := (c6.keep _).1 (cur_rd_T0 he A hk); rwa [BitVec.add_zero] at this
  obtain ⟨u7, q7, c7, r7⟩ := step_ldr (ret := ret e) c6 r6.pc (by decide) i8324 (by decide) (by decide)
    (by rw [x21]; exact canRead_range _ _ 16 8 8 (by omega) crd)
  have nx : u6.mem.read64 (BitVec.ofNat 64 a.cursor + 0x8#64) = BitVec.ofNat 64 st.next := by
    rw [r6.mem, hm]
    have h := cur.next
    rw [u64At_read64 _ u.mem (fun _ => rfl)] at h
    rw [show BitVec.ofNat 64 a.cursor + 0x8#64 = BitVec.ofNat 64 (a.cursor + 8) from (ofNat_add _ _)]
    apply BitVec.eq_of_toNat_eq
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have x12 : u7.readReg64 (.gpr 12#5) = BitVec.ofNat 64 st.next := by rw [r7.val, x21, nx]
  rw [x21] at q7
  have core7 := core6.ext q7 c7 (good_cur he A (c := 8) (by omega) 8324 false)
    (fun j hj => r7.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r7.mem])
  -- 8328: next - p
  obtain ⟨u8, q8, c8, r8⟩ := step_subr (ret := ret e) c7 r7.pc (by decide) i8328 (by decide) (by decide)
  have x12' : u8.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (st.next - p) := by
    rw [r8.val, x12, r7.other _ (by decide), x11, g_sub_ofN (by omega) hn64]
  have x11' : u8.readReg64 (.gpr 11#5) = BitVec.ofNat 64 p := by
    rw [r8.other _ (by decide), r7.other _ (by decide), x11]
  have core8 := core7.ext q8 c8 (good_pev1 A 8328)
    (fun j hj => r8.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r8.mem])
  -- 8332: the size store
  have vr := fun k (hk : k < 8) => g_vr he A hw (hreg k hk)
  have cw : ∀ k, k < 8 → u8.mem.canWrite (BitVec.ofNat 64 p + BitVec.ofNat 64 k) 1 = true := fun k hk => by
    rw [(c8.keep _).2, ofNat_add]; exact (vr k hk).2.2.1
  have inW : ∀ q, Within (BitVec.ofNat 64 p + 0#64) 8 q → ∃ k, k < 8 ∧ q = BitVec.ofNat 64 (p + k) :=
    fun q hq => g_within8 hp64 hq
  obtain ⟨u9, q9, c9, pc9, m9, k9, _⟩ := step_str (ret := ret e) c8 r8.pc (by decide) i8332
    (by rw [x11']; exact canWrite_range _ _ 8 0 8 (by omega) cw)
    (fun q hq => by
      rw [x11'] at hq
      obtain ⟨k, hk, rfl⟩ := inW q hq
      exact (vr k hk).2.1)
  rw [x11', x12'] at m9
  rw [x11'] at q9
  have out : ∀ q, (¬Contract.stack e q → False) → ¬Within (BitVec.ofNat 64 p + 0#64) 8 q := by
    intro q hs hq
    obtain ⟨k, hk, rfl⟩ := inW q hq
    exact hs (vr k hk).2.2.2.1
  have core9 := core8.ext q9 c9 (g_wrp A hw hp64 hreg 8332) (fun j _ => k9 j)
    (fun q hq => by
      rw [m9]
      apply read8_write64_out
      apply out q
      intro hs
      apply hs
      apply in_frame A
      unfold Within at hq
      bv_omega)
  have curb : ∀ i, i < 16 → ¬Within (BitVec.ofNat 64 p + 0#64) 8 (Ssz.Layout.addr (a.cursor + i)) := by
    intro i hi hq
    obtain ⟨k, hk, he'⟩ := inW _ hq
    apply (vr k hk).2.2.2.2
    rw [← he']
    unfold Ssz.Layout.Within Ssz.Layout.addr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have after : track → KeepsUnstored m a u9 (st.store (p, u64Bytes (st.next - p))) := by
    intro ht
    have before : KeepsUnstored m a u8 st := (kept ht).mem_eq (by rw [r8.mem, r7.mem, r6.mem, hm])
    apply before.snoc
    · intro _
      simpa only [Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size] using hp64
    · intro q outside
      rw [m9]
      apply read8_write64_out
      intro hit
      obtain ⟨k, hk, eq⟩ := inW q hit
      exact outside hw k (by simpa only [Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size] using hk) eq
  refine g_doneKeeping core9 pc9 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) hwk
    ⟨?_, ?_, fun _ => ?_⟩ after
  · show u64At (fun q => u9.mem.read8 q) a.cursor = st.pos
    rw [← cur.pos]
    apply Ssz.ARM64.Contract.u64At_congr
    intro i hi
    rw [m9, read8_write64_out _ _ _ _ (curb i (by omega)), r8.mem, r7.mem, r6.mem, hm]
  · show u64At (fun q => u9.mem.read8 q) (a.cursor + 8) = st.next % 2 ^ 64
    rw [← cur.next]
    apply Ssz.ARM64.Contract.u64At_congr
    intro i hi
    have := curb (8 + i) (by omega)
    rw [show a.cursor + 8 + i = a.cursor + (8 + i) by omega]
    rw [m9, read8_write64_out _ _ _ _ this, r8.mem, r7.mem, r6.mem, hm]
  · rw [m9, r8.mem, r7.mem, r6.mem, hm]
    exact g_size_stores hp8 hn64 hfit (cur.stores hw)

end

private theorem path_g_success {stB : Bytes → Args → Nat} (sf : SizeFacts)
    {e : Env} {m : Bytes} {a : Args} (he : entry m a) (adm : bmachine.admissible e m a)
    {u : State} {evs : List Event} {st : DState}
    (core : Core e m a u evs) (hl : evs.length + 32 ≤ stB m a)
    (pc : u.pc = e.base + BitVec.ofNat 64 8300)
    (hstep : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok st))
    (cur : CurAt m a u st) {track : Prop} (kept : track → KeepsUnstored m a u st) :
    ∃ v evs' st', DoneOk e m a stB v evs' st' ∧ (track → KeepsUnstored m a v st') := by
  have A : Adm e m a := adm
  have usp : u.sp = S0 e.state := core.ctx.sp.trans (sp_T0 (e := e))
  obtain ⟨s1N, s2N, s3N⟩ := s0_nat A
  have al : u.sp.toNat % 16 = 0 := by rw [usp]; exact s3N
  have hwk := g_walk hstep
  have flt : (slotRef m a).form < 2 ^ 64 := u64_lt m _
  -- 8300: the slot form
  obtain ⟨u1, q1, c1, r1⟩ := step_ldr_sp (ret := ret e) core.ctx pc (by decide) i8300 (by decide) (by decide) al
    (by rw [usp]; exact canRead_range _ _ 192 152 8 (by omega) (fun k hk => frame_rd_u A core.ctx hk))
  have f9 : u1.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (slotRef m a).form := by
    rw [r1.val, usp]; exact core.slotForm
  have g1 : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
      [aev e.base 8300 (T0 e).sp false (u.sp + 0x98#64)] := by
    rw [usp]; exact g_fr A (c := 152) (by omega) 8300 false
  -- 8304: cmp form, 1
  obtain ⟨u2, q2, c2, f2⟩ := step_cmpi (ret := ret e) c1 r1.pc (by decide) i8304
  have k2 : ∀ j, j ≠ 9#5 → u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
    rw [f2.regs, r1.other _ hj]
  have m2 : u2.mem = u.mem := by rw [f2.mem, r1.mem]
  have core2 := core.ext (q1.trans q2) c2 (g1.append (good_pev1 A 8304))
    (fun j hj => k2 j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [m2])
  by_cases hn : (slotRef m a).form = Ssz.Layout.formNested
  · obtain ⟨u3, q3, c3, j3⟩ := step_bcond_next (ret := ret e) c2 f2.pc (by decide) i8308
      (by rw [f2.pstate, ne_iff', f9, hn]; decide)
    have core3 := core2.ext q3 c3 (good_pev1 A 8308) (fun j _ => j3.regs j) (fun p _ => by rw [j3.mem])
    -- 8312: ctx.write
    obtain ⟨ok, v, h01, gw⟩ := g_ctxw he A c3
    have x19 : u3.readReg64 (.gpr 19#5) = BitVec.ofNat 64 a.ctx := core3.x19
    obtain ⟨u4, q4, c4, r4⟩ := step_ld (ret := ret e) c3 j3.pc (by decide) i8312 (by decide) (by decide) x19 ok
    have core4 := core3.ext q4 c4 gw (fun j hj => r4.other j (by rcases hj with rfl | rfl | rfl <;> decide))
      (fun p _ => by rw [r4.mem])
    have x10 : u4.readReg64 (.gpr 10#5) = BitVec.ofNat 64 (ctxWrite m a.ctx) := by rw [r4.val, v]
    by_cases hw : writes m a = true
    · have hw1 : ctxWrite m a.ctx = 1 := (g_wr_iff he).mp hw
      obtain ⟨u5, q5, c5, j5⟩ := step_cbz_next (ret := ret e) c4 r4.pc (by decide) i8316
        (by rw [x10, hw1]; decide)
      have core5 := core4.ext q5 c5 (good_pev1 A 8316) (fun j _ => j5.regs j) (fun p _ => by rw [j5.mem])
      exact g_writeKeeping sf he A hw hn hl hstep hwk cur core5
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j5.pc
        (by rw [j5.mem, r4.mem, j3.mem, m2]) kept
    · have hw0 : ctxWrite m a.ctx = 0 := by
        rcases h01 with h | h
        · exact h
        · exact absurd ((g_wr_iff he).mpr h) hw
      obtain ⟨u5, q5, c5, j5⟩ := step_cbz_taken (ret := ret e) (d := 8336) c4 r4.pc (by decide) i8316 (by decide)
        (by rw [x10, hw0])
      have core5 := core4.ext q5 c5 (good_pev1 A 8316) (fun j _ => j5.regs j) (fun p _ => by rw [j5.mem])
      rw [if_pos hn] at hwk
      refine g_doneKeeping core5 j5.pc (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) hwk
        ⟨?_, ?_, fun h => absurd h hw⟩ (fun _ h => absurd h hw)
      · rw [j5.mem, r4.mem, j3.mem, m2]; exact cur.pos
      · rw [j5.mem, r4.mem, j3.mem, m2]; exact cur.next
  · obtain ⟨u3, q3, c3, j3⟩ := step_bcond_taken (ret := ret e) (d := 8336) c2 f2.pc (by decide) i8308 (by decide)
      (by rw [f2.pstate, ne_iff', f9]
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]
          intro h
          exact hn ((ofNat_eq_iff flt (by decide)).mp h))
    have core3 := core2.ext q3 c3 (good_pev1 A 8308) (fun j _ => j3.regs j) (fun p _ => by rw [j3.mem])
    rw [if_neg hn] at hwk
    exact g_doneKeeping core3 j3.pc (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) hwk
      (g_cur cur (by rw [j3.mem, m2])) (fun ht => (kept ht).mem_eq (by rw [j3.mem, m2]))

theorem path_g_of {stB : Bytes → Args → Nat} (sf : SizeFacts) : PathG stB := by
  intro e m a he adm u evs st core hl pc hstep cur
  obtain ⟨v, evs', st', done, _⟩ := path_g_success sf he adm core hl pc hstep cur (track := False) False.elim
  exact Or.inl ⟨v, evs', st', done⟩

theorem path_g_keeping {stB : Bytes → Args → Nat} (sf : SizeFacts)
    {e : Env} {m : Bytes} {a : Args} (he : entry m a) (adm : bmachine.admissible e m a)
    {u : State} {evs : List Event} {st : DState}
    (core : Core e m a u evs) (hl : evs.length + 32 ≤ stB m a)
    (pc : u.pc = e.base + BitVec.ofNat 64 8300)
    (hstep : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok st))
    (cur : CurAt m a u st) (kept : KeepsUnstored m a u st) : DoneKeeping e m a stB := by
  obtain ⟨v, evs', st', done, keep⟩ := path_g_success sf he adm core hl pc hstep cur (track := True) (fun _ => kept)
  exact Or.inl ⟨v, evs', st', done, keep trivial⟩

end Ssz.ARM64.ssz_decode_value
