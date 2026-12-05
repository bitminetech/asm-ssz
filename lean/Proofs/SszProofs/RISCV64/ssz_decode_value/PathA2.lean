import SszProofs.RISCV64.ssz_decode_value.PathA1
import SszProofs.Reference.DecodeRequests

/-! Tools of the path proofs: outcomes, the refusal blocks (`li a0, c; j 280`), the stores
to the cursor words, the stores of an accepted walk (in the value region), and the view at
0x11c2 with the entry words as numbers (`V0'`). -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.Proofs.Reference.DecodeWalk (lastStore HoldsStores)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-! ## Outcomes -/

section
variable {C : Call} {N : Nat} {R : Regs} {M : Memory → Prop} {v : Except Nat DState} {k : Nat}

theorem Outcome.err {c : Nat} (hv : v = .error c) (hc : c < 2 ^ 64)
    (h : RunC C N R M 0x18fe (viewErr C c) (Frm C) k) : Outcome C N R M v k :=
  ⟨fun st e => (by rw [hv] at e; cases e), fun c' e => (by rw [hv] at e; cases e; exact ⟨hc, h⟩)⟩

theorem Outcome.ok {st : DState} (hv : v = .ok st)
    (h : RunC C N R M 0x18a2 (viewOk C) (fun mem => Frm C mem ∧ Cur C st mem) k) : Outcome C N R M v k :=
  ⟨fun st' e => (by rw [hv] at e; cases e; exact h), fun c e => (by rw [hv] at e; cases e)⟩

theorem Outcome.pre {N1 k1 : Nat} {R1 : Regs} {M1 : Memory → Prop} (h1 : RunC C N R M N1 R1 M1 k1)
    (h2 : Outcome C N1 R1 M1 v k) : Outcome C N R M v (k1 + k) :=
  ⟨fun st e => h1.trans (h2.1 st e), fun c e => ⟨(h2.2 c e).1, h1.trans (h2.2 c e).2⟩⟩

theorem Outcome.le {k' : Nat} (h : Outcome C N R M v k) (hk : k ≤ k') : Outcome C N R M v k' :=
  ⟨fun st e => (h.1 st e).le hk, fun c e => ⟨(h.2 c e).1, (h.2 c e).2.le hk⟩⟩

theorem Outcome.mono {R1 : Regs} {M1 : Memory → Prop} (h : Outcome C N R1 M1 v k)
    (hR : ∀ x w, R1 x = some w → R x = some w) (hM : ∀ mem, M mem → M1 mem) : Outcome C N R M v k :=
  ⟨fun st e => (h.1 st e).mono hR hM (fun _ _ h => h) (fun _ h => h),
    fun c e => ⟨(h.2 c e).1, (h.2 c e).2.mono hR hM (fun _ _ h => h) (fun _ h => h)⟩⟩

end

/-! ## Refusals -/

/-- `li a0, c; j 280` at `N`. -/
theorem refuse {C : Call} {N c : Nat} {imm : Addr} {R : Regs} {M : Memory → Prop}
    (l0 : localAt N = some (.base (.scalar ⟨.addi 10 0 (ofN c), 2⟩)))
    (l1 : localAt (N + 2) = some (.base (.scalar ⟨.jump imm, 2⟩)))
    (ht : ofN (N + 2) + imm = ofN 0x18fe) (hN : N + 4 ≤ imageSpan) (ev : N % 2 = 0)
    (hK : ∀ x v, viewOk C x = some v → R x = some v) (hM : ∀ mem, M mem → Frm C mem) :
    RunC C N R M 0x18fe (viewErr C c) (Frm C) 2 := by
  have S1 := RunC.f1 (C := C) (ssz_encode_value.E.li (R := R) (M := M) l0 (by omega) ev (by decide))
  have S2 := RunC.snoc S1 (RunC.f1 (ssz_encode_value.E.jump (T := 0x18fe) l1 (by omega) (by omega) ht))
  refine S2.mono (fun _ _ h => h) (fun _ h => h) ?_ hM
  unfold viewErr; apply MerkleRec.regsOf_weaken
  simp only [keep, List.cons_append, List.nil_append, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  refine ⟨⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩, ⟨by decide, ?_⟩⟩
  all_goals first
    | (rw [Function.update_of_ne (by decide)]; exact hK _ _ rfl)
    | simp

/-! ## Words and stores -/

theorem far8 {a b : Nat} (ha : a + 8 ≤ 2 ^ 64) (hb : b < 2 ^ 64) (h : a + 8 ≤ b ∨ b < a) :
    8 ≤ (ofN b - ofN a).toNat := by
  rw [BitVec.toNat_sub, toNat_ofN_small (by omega), toNat_ofN_small hb]
  omega

section
variable {C : Call} (g : Good C)
include g

theorem Good.curEq (k : Nat) : cur C + ofN k = ofN (C.a.cursor + k) := by unfold cur; rw [addN]

omit g in
theorem mem_finOf {st : DState} (h : inner C = .ok st) {w : Nat × ByteArray} (hwm : w ∈ st.writes) :
    w ∈ (finOf C st).writes := by
  by_cases hn : (slotRef C.m C.a).form = formNested
  · have e : finOf C st = st.store ((slotRef C.m C.a).p, u64Bytes (st.next - (slotRef C.m C.a).p)) := by
      unfold finOf; rw [if_pos hn]
    rw [e]; simp only [DState.store, List.mem_append]; exact Or.inl hwm
  · have e : finOf C st = st := by unfold finOf; rw [if_neg hn]
    rw [e]; exact hwm

theorem fit_fin {st : DState} (h : inner C = .ok st) (hw : writes C.m C.a = true)
    {w : Nat × ByteArray} (hm : w ∈ (finOf C st).writes) (h0 : 0 < w.2.size) : w.1 + w.2.size ≤ 2 ^ 64 := by
  have hwk : walkOf C = .ok (finOf C st) := walkOf_ok h
  exact Ssz.Proofs.Reference.DecodeRequests.stores_fit C.m C.a g.ent hw (finOf C st) hwk w hm h0

theorem region_fin {st : DState} (h : inner C = .ok st) (hw : writes C.m C.a = true)
    {w : Nat × ByteArray} (hm : w ∈ (finOf C st).writes) (x : Nat) (hx : x < 2 ^ 64) (h1 : w.1 ≤ x)
    (h2 : x < w.1 + w.2.size) : VR C (ofN x) := by
  have hwk : walkOf C = .ok (finOf C st) := walkOf_ok h
  unfold VR
  exact Ssz.Proofs.Reference.DecodeRequests.stores_in_region C.m C.a g.ent hw (finOf C st) hwk w hm (ofN x)
    (by unfold Within; rw [toNat_ofN_small hx]; exact ⟨h1, h2⟩)

/-- The stores of an accepted inner walk lie in the value region, below 2^64. -/
theorem Good.okStores {st : DState} (h : inner C = .ok st) (hw : writes C.m C.a = true) :
    ∀ w ∈ st.writes, ∀ x, w.1 ≤ x → x < w.1 + w.2.size → x < 2 ^ 64 ∧ VR C (ofN x) := by
  intro w hwm x h1 h2
  have h0 : 0 < w.2.size := by
    have := Nat.lt_of_le_of_lt h1 h2
    exact Nat.pos_of_ne_zero fun e => by rw [e, Nat.add_zero] at this; exact Nat.lt_irrefl _ this
  have hm := mem_finOf h hwm
  have hfit := fit_fin g h hw hm h0
  have hx : x < 2 ^ 64 := Nat.lt_of_lt_of_le h2 hfit
  exact ⟨hx, region_fin g h hw hm x hx h1 h2⟩

/-- A store of the walk lies apart from the cursor. -/
theorem Good.storeCur {st : DState} (h : inner C = .ok st) (hw : writes C.m C.a = true) {ws : List (Nat × ByteArray)}
    (hws : ∀ w ∈ ws, w ∈ st.writes) : ∀ x b, lastStore ws x = some b → x < 2 ^ 64 ∧ ¬Within C.a.cursor 16 (ofN x) := by
  intro x b hx
  obtain ⟨w, hwm, h1, h2⟩ := Ssz.Proofs.Reference.DecodeRequests.lastStore_mem ws x b hx
  obtain ⟨h64, hv⟩ := g.okStores h hw w (hws w hwm) x h1 h2
  exact ⟨h64, g.regionCursor hw hv⟩

theorem Good.posW {mem : Memory} (v : Addr) :
    (mem.write64 (cur C + 0x8) v).read64 (cur C) = mem.read64 (cur C) := by
  have hf := g.curFit
  apply Ssz.RISCV64.Bytes.read64_eq
  intro i hi
  apply Ssz.RISCV64.Bytes.read8_write64_outside
  rw [show (cur C + 0x8 : Addr) = ofN (C.a.cursor + 8) from g.curEq 8, show cur C + ofN i = ofN (C.a.cursor + i) from g.curEq i]
  exact far8 (by omega) (by omega) (Or.inr (by omega))

theorem Good.nextW {mem : Memory} (v : Addr) :
    (mem.write64 (cur C + 0x0) v).read64 (cur C + ofN 8) = mem.read64 (cur C + ofN 8) := by
  have hf := g.curFit
  apply Ssz.RISCV64.Bytes.read64_eq
  intro i hi
  apply Ssz.RISCV64.Bytes.read8_write64_outside
  rw [show (cur C + 0x0 : Addr) = ofN (C.a.cursor + 0) from g.curEq 0, g.curEq 8, addN]
  exact far8 (by omega) (by omega) (Or.inl (by omega))

/-- A word store at the cursor keeps the stores of the walk apart from it. -/
theorem holds_away {mem : Memory} {ws : List (Nat × ByteArray)} {q v : Addr}
    (hq : ∀ i < 8, Within C.a.cursor 16 (q + ofN i))
    (hws : ∀ x b, lastStore ws x = some b → x < 2 ^ 64 ∧ ¬Within C.a.cursor 16 (ofN x))
    (h : HoldsStores (fun p => mem.read8 p) ws) : HoldsStores (fun p => (mem.write64 q v).read8 p) ws := by
  intro x b hx
  have e := h x b hx
  obtain ⟨_, hc⟩ := hws x b hx
  apply UInt8.toBitVec_inj.mp
  have e' := congrArg UInt8.toBitVec e
  show (mem.write64 q v).read8 (ofN x) = b.toBitVec
  rw [read8_away mem hq hc]; exact e'

/-- `sd t3, 0(s3)`: `cursor.pos` moves. -/
theorem Good.posStore {mem : Memory} {st : DState} (F : Frm C mem) (cu : Cur C st mem)
    (hws : writes C.m C.a = true → ∀ x b, lastStore st.writes x = some b → x < 2 ^ 64 ∧ ¬Within C.a.cursor 16 (ofN x)) (p' : Nat) :
    Frm C (mem.write64 (cur C + 0x0) (ofN p')) ∧ Cur C { st with pos := p' } (mem.write64 (cur C + 0x0) (ofN p')) := by
  have hq : ∀ i < 8, Within C.a.cursor 16 (cur C + 0x0 + ofN i) := fun i hi => by
    have := g.curByte (k := 0) (by decide) hi; rwa [← o0] at this
  refine ⟨F.curStore g (k := 0) (by decide) _, ⟨?_, ?_, fun hw => holds_away g hq (hws hw) (cu.holds hw), cu.fit, ?_⟩⟩
  · rw [add0, Ssz.RISCV64.Bytes.read64_write64]
  · rw [g.nextW]; exact cu.next
  · intro hw p hs hc hn
    rw [read8_away (X := Within C.a.cursor 16) mem hq hc]
    exact cu.keep hw p hs hc hn

/-- `sd t?, 8(s3)`: `cursor.next` moves. -/

theorem Good.nextStore {mem : Memory} {st : DState} (F : Frm C mem) (cu : Cur C st mem)
    (hws : writes C.m C.a = true → ∀ x b, lastStore st.writes x = some b → x < 2 ^ 64 ∧ ¬Within C.a.cursor 16 (ofN x)) (n' : Nat) :
    Frm C (mem.write64 (cur C + 0x8) (ofN n')) ∧ Cur C { st with next := n' } (mem.write64 (cur C + 0x8) (ofN n')) := by
  have hq : ∀ i < 8, Within C.a.cursor 16 (cur C + 0x8 + ofN i) := fun i hi => g.curByte (k := 8) (by decide) hi
  refine ⟨F.curStore g (k := 8) (by decide) _, ⟨?_, ?_, fun hw => holds_away g hq (hws hw) (cu.holds hw), cu.fit, ?_⟩⟩
  · rw [g.posW]; exact cu.pos
  · exact Ssz.RISCV64.Bytes.read64_write64 _ _ _
  · intro hw p hs hc hn
    rw [read8_away (X := Within C.a.cursor 16) mem hq hc]
    exact cu.keep hw p hs hc hn

omit g in
theorem nows (st : DState) (h : st.writes = []) :
    writes C.m C.a = true → ∀ x b, lastStore st.writes x = some b → x < 2 ^ 64 ∧ ¬Within C.a.cursor 16 (ofN x) := by
  intro _ x b hx; rw [h] at hx; simp [lastStore] at hx

/-! ## The view at 0x11c2 in numbers -/

theorem Good.vN' : C.e.cpu.mem.read64 (cur C + ofN 8) = ofN (next C.m C.a) := by
  unfold cur; rw [← BitVec.ofNat_add, g.word]; rfl


end

/-- The view at 0x11c2 with the entry words as numbers. -/
def V0' (C : Call) : Regs := MerkleRec.regsOf (keep C ++
  [(18, ofN C.a.node), (20, ofN (sl C).p), (21, ofN (sl C).b), (5, ofN (sl C).form), (6, ofN (next C.m C.a)),
    (23, ofN (scope C.m C.a)), (22, ofN (nd C).kind)])

/-- The memory at 0x11c2. -/
def M0 (C : Call) (mem : Memory) : Prop := Frm C mem ∧ Cur C (st0 C) mem

theorem Good.view0_eq {C : Call} (g : Good C) : view0 C = V0' C := by
  unfold view0 V0'
  rw [g.vP', g.vB', g.vF', g.vN', g.vS', g.vK']

theorem body_of_outcome {C : Call} (g : Good C) {k : Nat} (h : Outcome C 0x11c2 (V0' C) (M0 C) (inner C) k) :
    Body C k := by
  rw [body_iff, g.view0_eq]; exact h

/-- The body budget is at least 2^72 − 50. -/
theorem bodyBudget_ge (C : Call) : 2 ^ 72 - 50 ≤ bodyBudget C := by
  unfold bodyBudget stepBound stepsFor
  have : 2 ^ 72 ≤ 2 ^ (72 * (rank C.m C.a + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
  omega

end Ssz.RISCV64.ssz_decode_value
