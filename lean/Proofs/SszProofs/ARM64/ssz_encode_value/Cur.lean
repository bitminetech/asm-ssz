import SszProofs.ARM64.ssz_encode_value.Pro

/-!
The cursor and `ctx.write` of the call, at the state after ENTER:

- `Kc a`, `Xc a`: the cursor and `Ctx` addresses; `Oc m a`: `cursor.out` at entry;
  `wrc m a`: `ctx.write`.
- `curS`: the facts of `COPY_OUT` and `bits_tail` about them (`CurS`).
- `srcOk`: in write mode, bytes `[x, x + k)` of `RdV` copied to `[out, out + k)` inside
  the encoding (`SrcOk`).
- `out_bytes`: the encoding's bytes are writable, apart from the cursor and from `RdV`.
-/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At)
open Ssz.Reference (nodeRec)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev Kc (a : Args) : BitVec 64 := BitVec.ofNat 64 a.cursor
abbrev Xc (a : Args) : BitVec 64 := BitVec.ofNat 64 a.ctx
abbrev Oc (m : Bytes) (a : Args) : BitVec 64 := BitVec.ofNat 64 (out m a)
abbrev wrc (m : Bytes) (a : Args) : BitVec 64 := BitVec.ofNat 64 (Ssz.Layout.ctxWrite m a.ctx)


/-- The memory after the prologue: `cursor.out` at entry saved at SP + 136. -/
def M1 (e : Env) (m : Bytes) (a : Args) : Memory := (T0 e).mem.write64 ((T0 e).sp + 0x88#64) (Oc m a)

section
variable {e : Env} {m : Bytes} {a : Args}

theorem cur_fits (he : entry m a) : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.2.1
theorem ctx_fits (he : entry m a) : a.ctx + 64 ≤ 2 ^ 64 := he.1.2.2.1

theorem cur_writable {p : Address} (h : Ssz.Layout.Within a.cursor 8 p) : writable m a p := Or.inl h

theorem cur_not_stack (A : Adm e m a) {p : Address} (h : Ssz.Layout.Within a.cursor 8 p) : ¬Contract.stack e p :=
  fun hs => (A.stackApart p hs).2.2 (cur_writable h)

theorem ctxw_rdv : ∀ q, Ssz.Layout.Within (a.ctx + 16) 8 q → RdV m a q := fun q hq =>
  Or.inl (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hq ⊢; omega)))

theorem k0 : Kc a + 0#64 = Kc a := BitVec.add_zero _
theorem x16 : Xc a + 16#64 = BitVec.ofNat 64 (a.ctx + 16) := ofNat_add _ _

/-- `cursor.out` at entry. -/
theorem out_T0 (he : entry m a) (A : Adm e m a) : (T0 e).mem.read64 (Kc a + 0#64) = Oc m a := by
  have hf := cur_fits he
  rw [k0, rd64_T0 he A (by omega) fun q hq => cur_not_stack A hq]; rfl

/-- `ctx.write` at entry. -/
theorem wr_T0 (he : entry m a) (A : Adm e m a) : (T0 e).mem.read64 (Xc a + 16#64) = wrc m a := by
  have hf := ctx_fits he
  rw [x16, rd_val0 he A (by omega) ctxw_rdv]; rfl

theorem ctxWrite01 (he : entry m a) : Ssz.Layout.ctxWrite m a.ctx = 0 ∨ Ssz.Layout.ctxWrite m a.ctx = 1 :=
  he.1.2.2.2.2.2.2.2

theorem wr_ne (he : entry m a) : wrc m a ≠ 0#64 ↔ writes m a = true := by
  unfold writes wrc
  rcases ctxWrite01 he with h | h <;> rw [h] <;> simp

theorem curS (he : entry m a) (A : Adm e m a) : CurS (T0 e) (WS e m a) (Kc a) (Xc a) := by
  have hf := cur_fits he
  have hx := ctx_fits he
  have mT := (enter_regs e.state 144).2.2.2.2.2
  have inC : ∀ i, i < 8 → Ssz.Layout.Within a.cursor 8 (Kc a + 0#64 + BitVec.ofNat 64 i) := fun i hi => by
    rw [k0]; exact within_offset_nat (by omega) hi
  refine ⟨fun i hi => ?_, fun i hi => ?_, fun p hp => ?_, ?_, fun k hk hin => ?_⟩
  · rw [mT]; exact enter_canRead _ _ _ _ 1 (A.writePerm _ (cur_writable (inC i hi))).1
  · rw [mT, enter_canWrite]; exact (A.writePerm _ (cur_writable (inC i hi))).2
  · rw [k0, within_nat_iff (by omega)] at hp; exact Or.inl (cur_writable hp)
  · rw [x16]; exact rdok he A (by omega) ctxw_rdv
  · rw [k0, within_nat_iff (by omega)] at hin
    rw [x16] at hin
    have q := ctxw_rdv (m := m) _ (within_offset_nat (show a.ctx + 16 + 8 ≤ 2 ^ 64 by omega) hk)
    exact rdv_cursor he q (by unfold Ssz.Layout.Within at hin ⊢; omega)

/-- The encoding's bytes in write mode. -/
theorem out_fits (he : entry m a) : out m a + encodedLength m a < 2 ^ 64 := he.2.2.2.2.2.2.2.2.2.2.2.1

theorem out_bytes (he : entry m a) (A : Adm e m a) (hw : writes m a = true) {p : Address}
    (hp : Ssz.Layout.Within (out m a) (encodedLength m a) p) :
    writable m a p ∧ ¬Ssz.Layout.Within a.cursor 16 p ∧ ¬RdV m a p ∧
      (T0 e).mem.canWrite p 1 = true ∧ (T0 e).mem.canRead p 1 = true := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hwa, _⟩ := he
  obtain ⟨w1, w2, w3, w4⟩ := hwa hw
  have hW : writable m a p := Or.inr ⟨hw, hp⟩
  have mT := (enter_regs e.state 144).2.2.2.2.2
  refine ⟨hW, fun hc => ?_, fun hr => rdv_apart w1 w2 w4 hr hp, ?_, ?_⟩
  · unfold Ssz.Layout.Apart at w3; unfold Ssz.Layout.Within at hp hc; omega
  · rw [mT, enter_canWrite]; exact (A.writePerm _ hW).2
  · rw [mT]; exact enter_canRead _ _ _ _ 1 (A.writePerm _ hW).1

/-- A copy of `k` `RdV` bytes from `x` to the start of the encoding, `k` within the encoding. -/
theorem srcOk (he : entry m a) (A : Adm e m a) {x k : Nat} (hx : x + k ≤ 2 ^ 64)
    (hr : ∀ q, Ssz.Layout.Within x k q → RdV m a q) (hk : k ≤ encodedLength m a) :
    SrcOk (T0 e) (WS e m a) (Kc a) (Oc m a) (wrc m a) (BitVec.ofNat 64 x) k := by
  intro hwr
  rw [wr_ne he] at hwr
  have hf := cur_fits he
  have ho := out_fits he
  have mT := (enter_regs e.state 144).2.2.2.2.2
  have src : ∀ j, j < k → RdV m a (BitVec.ofNat 64 x + BitVec.ofNat 64 j) := fun j hj =>
    hr _ (within_offset_nat hx hj)
  have dst : ∀ j, j < k → Ssz.Layout.Within (out m a) (encodedLength m a) (Oc m a + BitVec.ofNat 64 j) :=
    fun j hj => by
      have := within_offset_nat (a := out m a) (n := k) (k := j) (by omega) hj
      dsimp only [Oc]; unfold Ssz.Layout.Within at this ⊢; omega
  have notK : ∀ p, ¬Ssz.Layout.Within a.cursor 16 p → ¬Within (Kc a + 0#64) 8 p := fun p hp hin => by
    rw [k0, within_nat_iff (by omega)] at hin; exact hp (by unfold Ssz.Layout.Within at hin ⊢; omega)
  refine ⟨fun j hj => ⟨?_, (out_bytes he A hwr (dst j hj)).2.2.2.1, Or.inl (out_bytes he A hwr (dst j hj)).1,
    notK _ (rdv_cursor he (src j hj)), notK _ (out_bytes he A hwr (dst j hj)).2.1⟩, fun j j' hj hj' heq => ?_⟩
  · rw [mT]; exact enter_canRead _ _ _ _ 1 (A.readPerm _ (rdv_readable (src j hj)))
  · exact (out_bytes he A hwr (dst j' hj')).2.2.1 (heq ▸ src j hj)

theorem in136 (he : entry m a) (A : Adm e m a) : ∀ p, Within ((T0 e).sp + 0x88#64) 8 p → Contract.stack e p :=
  fun p hp => by
    rw [sp_T0] at hp
    exact within_frame A he (c := 136) (by omega) hp

/-- Reading outside the saved word, the memory after the prologue is the memory after ENTER. -/
theorem m1_read64 (he : entry m a) (A : Adm e m a) {x : Nat} (hx : x + 8 ≤ 2 ^ 64)
    (h : ∀ q, Ssz.Layout.Within x 8 q → ¬Contract.stack e q) :
    (M1 e m a).read64 (BitVec.ofNat 64 x) = (T0 e).mem.read64 (BitVec.ofNat 64 x) := by
  unfold M1
  apply read64_congr
  intro k hk
  apply read8_write64_out
  intro hw
  exact h _ (within_offset_nat hx hk) (in136 he A _ hw)

theorem out_M1 (he : entry m a) (A : Adm e m a) : (M1 e m a).read64 (Kc a + 0#64) = Oc m a := by
  have hf := cur_fits he
  rw [k0, m1_read64 he A (by omega) fun q hq => cur_not_stack A hq]
  have := out_T0 he A
  rwa [k0] at this

theorem wr_M1 (he : entry m a) (A : Adm e m a) : (M1 e m a).read64 (Xc a + 16#64) = wrc m a := by
  have hf := ctx_fits he
  rw [x16, m1_read64 he A (by omega) fun q hq hs => (A.stackApart q hs).2.1 (rdv_readable (ctxw_rdv q hq))]
  have := wr_T0 he A
  rwa [x16] at this

/-- ENTER and the prologue. -/
theorem pro_at (he : entry m a) (A : Adm e m a) :
    ∃ u, At e m a u (proTr e.base (T0 e).sp (BitVec.ofNat 64 a.node) (BitVec.ofNat 64 a.slot)
        (BitVec.ofNat 64 a.cursor)) ∧
      u.pc = e.base + BitVec.ofNat 64 4944 ∧ u.mem = M1 e m a ∧
      u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (slotRef m a).p ∧
      u.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (slotRef m a).b ∧
      u.readReg64 (.gpr 9#5) = BitVec.ofNat 64 (slotRef m a).form ∧
      u.readReg64 (.gpr 24#5) = BitVec.ofNat 64 (nodeRec (D m a) (nodeIndex m a)).kind := by
  obtain ⟨_, c0, pc0⟩ := enter (ret := ret e) (W := WS e m a) (ready A he)
  have sf := slot_fits he
  have r0 : BitVec.ofNat 64 a.slot + 0#64 = BitVec.ofNat 64 (a.slot + 0) := ofNat_add _ _
  have r8 : BitVec.ofNat 64 a.slot + 8#64 = BitVec.ofNat 64 (a.slot + 8) := ofNat_add _ _
  have r16 : BitVec.ofNat 64 a.slot + 16#64 = BitVec.ofNat 64 (a.slot + 16) := ofNat_add _ _
  have n0 : BitVec.ofNat 64 a.node + 0#64 = BitVec.ofNat 64 a.node := BitVec.add_zero _
  obtain ⟨nf, nr⟩ := node_rdv he 0 (by omega)
  simp only [Nat.add_zero] at nf nr
  have okP := rdok he A (x := a.slot + 0) (by omega) (slot_rdv (by omega))
  have okB := rdok he A (x := a.slot + 8) (by omega) (slot_rdv (by omega))
  have okF := rdok he A (x := a.slot + 16) (by omega) (slot_rdv (by omega))
  have okK := rdok he A nf nr
  rw [← r0] at okP; rw [← r8] at okB; rw [← r16] at okF; rw [← n0] at okK
  rw [← x2_T0 A] at okP okB okF; rw [← x1_T0 A] at okK
  have al : (T0 e).sp.toNat % 16 = 0 := by
    have h1 := A.spAligned; have h2 := Nat.le_trans (stack144 he) A.stackRoom
    rw [sp_T0]; unfold S0; bv_omega
  have rdC : (T0 e).mem.canRead ((T0 e).readReg64 (.gpr 3#5) + 0#64) 8 = true := by
    rw [x3_T0 A]
    exact caller_read_of_bytes _ _ _ fun i hi => (curS he A).rd i hi
  have in136 : ∀ p, Within ((T0 e).sp + 0x88#64) 8 p → Contract.stack e p := fun p hp => by
    rw [sp_T0] at hp
    exact within_frame A he (c := 136) (by omega) hp
  have wrS : (T0 e).mem.canWrite ((T0 e).sp + 0x88#64) 8 = true := by
    refine caller_write_of_bytes _ _ _ fun i hi => ?_
    have hs : Contract.stack e ((T0 e).sp + 0x88#64 + BitVec.ofNat 64 i) :=
      in136 _ (within_offset _ i 8 hi (by omega))
    rw [(enter_regs e.state 144).2.2.2.2.2, enter_canWrite]; exact (A.stackPerm _ hs).2
  have inW : ∀ p, Within ((T0 e).sp + 0x88#64) 8 p → WS e m a p := fun p hp =>
    Or.inr ⟨in136 p hp, fun hw => by
      rw [sp_T0] at hp
      unfold Within at hp hw; unfold S0 at hp hw
      bv_omega⟩
  obtain ⟨u, sg, cu, po⟩ := pro (ret := ret e) c0 pc0 rfl rfl rfl rfl rfl rfl rfl al rdC wrS inW okP okB okF okK
  have g : GoodE e m a (proTr e.base (T0 e).sp (BitVec.ofNat 64 a.node) (BitVec.ofNat 64 a.slot)
      (BitVec.ofNat 64 a.cursor)) := by
    apply good_of_own
    have l := low0' he A
    have rd : ∀ (x : Nat), x + 8 ≤ 2 ^ 64 → (∀ q, Ssz.Layout.Within x 8 q → RdV m a q) →
        ∀ p, Within (BitVec.ofNat 64 x) 8 p → readable m a p ∨ writable m a p := fun x hx h p hp => by
      rw [within_nat_iff hx] at hp; exact Or.inl (rdv_readable (h p hp))
    simp only [proTr, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨ok_pev l, ok_pev l, ok_pev l, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [k0]; exact ok_rd l (fun p hp => by
        rw [within_nat_iff (by have := cur_fits he; omega)] at hp; exact Or.inr (cur_writable hp))
    · exact ownOk_aev l fun p hp => Or.inl (in136 p hp)
    · rw [r0]; exact ok_rd l (rd _ (by omega) (slot_rdv (by omega)))
    · rw [r8]; exact ok_rd l (rd _ (by omega) (slot_rdv (by omega)))
    · rw [r16]; exact ok_rd l (rd _ (by omega) (slot_rdv (by omega)))
    · rw [n0]; exact ok_rd l (rd _ nf nr)
  rw [x1_T0 A, x2_T0 A, x3_T0 A] at sg
  have val : ∀ x, x + 8 ≤ 2 ^ 64 → (∀ q, Ssz.Layout.Within x 8 q → RdV m a q) →
      (T0 e).mem.read64 (BitVec.ofNat 64 x) = BitVec.ofNat 64 (u64At m x) := fun x hx h => rd_val0 he A hx h
  refine ⟨u, ⟨sg, cu, g, by rw [po.x19, x0_T0 A], by rw [po.x20, x1_T0 A], by rw [po.x21, x3_T0 A]⟩, po.pc,
    ?_, ?_, ?_, ?_, ?_⟩
  · unfold M1; rw [po.mem, x3_T0 A, out_T0 he A]
  · rw [po.x22, x2_T0 A, r0, val _ (by omega) (slot_rdv (by omega))]; rfl
  · rw [po.x23, x2_T0 A, r8, val _ (by omega) (slot_rdv (by omega))]; rfl
  · rw [po.x9, x2_T0 A, r16, val _ (by omega) (slot_rdv (by omega))]; rfl
  · rw [po.x24, x1_T0 A, n0, val _ nf nr, (node_of he).2.2]; rfl

end

end Ssz.ARM64.ssz_encode_value
