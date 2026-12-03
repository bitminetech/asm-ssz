import SszProofs.ARM64.ssz_decode_value.SelfCall3
import SszProofs.ARM64.ssz_decode_value.PathG

/-!
Group (d), label 30 (1872 to 1952): a part. Not a container: to label 31 (`J31`). A
container (a variable-size container in place): the self call as a nested value at
`cursor.next` (`DE_CHILD` 1884 to 1920), a refusal to 280, else `WRITE_PARTREF` (the
`PartRef` `(next − b, 1)` at `r` in write mode) and label 288 (`J288`).

- `BaseLe`: finding D1 (contract), carried as a hypothesis: for a variable-size value in
  place in write mode the entry does not bound `slot.b ≤ cursor.next`; the assembly stores
  `next − b` modulo 2^64, the reference `next − b` cut at 0.
- `ctx_word`, `pr_region`, `wr_good`, `pr_stores`, `part_cont`: tools.
- `path_d_of`: `PathD stB` from `ErrNZ`, `CallStores` and `BaseLe`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk rd_val rd_perm)
open Ssz.ARM64.ssz_verify_merkle_proof (subFlags)
open Ssz.Layout (u64At ctxWrite u64Bytes byteAt SlotRef)
open Ssz.Reference (DState decStep decFinish decPart partRefWrite DecChild)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Finding D1, carried as a hypothesis: `slot.b ≤ cursor.next` for a variable-size value in
place in write mode. -/
def BaseLe : Prop :=
  ∀ (m : Bytes) (a : Args), entry m a → writes m a = true → (slotRef m a).form = Ssz.Layout.formPlace →
    (nd m a).sszSize = 0 → (slotRef m a).b ≤ next m a

theorem part_cont (D : Ssz.Layout.Descriptor) (m : Bytes) (c : DecChild) (i : Nat) (n : Ssz.Layout.TypeNode)
    (r b sc en : Nat) (st : DState) (hk : n.kind = Ssz.Layout.kindContainer) :
    decPart D m c i n r b sc en st =
      match c i ⟨st.next, st.next, Ssz.Layout.formNested⟩ sc st with
      | .error code => .error code
      | .ok st1 => .ok (st1.store (partRefWrite r st.next b 1)) := by
  unfold decPart; rw [if_pos hk]

/-- The `PartRef` stores after two `write64`. -/
theorem pr_stores {mem : Arm64.Memory} {st : DState} {r c b cnt : Nat} (hr : r + 16 ≤ 2 ^ 64) (hcb : b ≤ c)
    (hc : c < 2 ^ 64) (hcnt : cnt < 2 ^ 64) (fit : ∀ x y, lastStore st.writes x = some y → x < 2 ^ 64)
    (old : HoldsStores (fun q => mem.read8 q) st.writes) :
    HoldsStores (fun q => ((mem.write64 (BitVec.ofNat 64 r + 0#64) (BitVec.ofNat 64 (c - b))).write64
      (BitVec.ofNat 64 r + 8#64) (BitVec.ofNat 64 cnt)).read8 q) (st.store (partRefWrite r c b cnt)).writes := by
  intro x y h
  simp only [DState.store, partRefWrite] at h
  rw [Ssz.Proofs.Reference.DecodeStores.lastStore_append, Ssz.Proofs.Reference.DecodeStores.lastStore_single,
    ByteArray.size_append, Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size] at h
  rw [BitVec.add_zero]
  by_cases hin : r ≤ x ∧ x < r + (8 + 8)
  · rw [if_pos hin] at h
    simp only [Option.some_or, Option.some.injEq] at h
    subst h
    rw [Ssz.Proofs.Reference.DecodeStores.ba_append, Ssz.Proofs.Reference.DecodeComposes.u64Bytes_size]
    apply UInt8.toBitVec_inj.mp
    show ((mem.write64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 (c - b))).write64 (BitVec.ofNat 64 r + 8#64)
      (BitVec.ofNat 64 cnt)).read8 (BitVec.ofNat 64 x) = _
    by_cases h8 : x - r < 8
    · rw [if_pos h8]
      have ex : BitVec.ofNat 64 x = BitVec.ofNat 64 r + BitVec.ofNat 64 (x - r) := by
        rw [← BitVec.ofNat_add, Nat.add_sub_cancel' hin.1]
      rw [read8_write64_out _ _ _ _ (by
          unfold Within; rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
          simp only [BitVec.toNat_ofNat]
          rw [Nat.mod_eq_of_lt (by omega : x < 2 ^ 64), Nat.mod_eq_of_lt (by omega : r < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : r + 8 < 2 ^ 64)]
          omega),
        ex, read8_write64_at _ _ _ _ h8, g_extract_ofN _ _ (by omega), g_u64Bytes_get _ _ h8]
    · rw [if_neg h8]
      have ex : BitVec.ofNat 64 x = BitVec.ofNat 64 r + 8#64 + BitVec.ofNat 64 (x - r - 8) := by
        rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
        congr 1; omega
      rw [ex, read8_write64_at _ _ _ _ (by omega), g_extract_ofN _ _ hcnt, g_u64Bytes_get _ _ (by omega)]
  · rw [if_neg hin] at h
    simp only [Option.none_or] at h
    have hx64 := fit x y h
    have o := old x y h
    rw [← o]
    show ((mem.write64 (BitVec.ofNat 64 r) (BitVec.ofNat 64 (c - b))).write64 (BitVec.ofNat 64 r + 8#64)
      (BitVec.ofNat 64 cnt)).read8 (BitVec.ofNat 64 x) = mem.read8 (BitVec.ofNat 64 x)
    have hr64 : r < 2 ^ 64 := by omega
    rw [read8_write64_out _ _ _ _ (by
        unfold Within; rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
        simp only [BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt hx64, Nat.mod_eq_of_lt hr64, Nat.mod_eq_of_lt (by omega : r + 8 < 2 ^ 64)]
        omega),
      read8_write64_out _ _ _ _ (by
        unfold Within; rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx64,
          Nat.mod_eq_of_lt hr64]
        omega)]

section
variable {e : Env} {m : Bytes} {a : Args}

/-- The `ctx.write` word at a load at `o`. -/
theorem ctx_word (he : entry m a) (A : Adm e m a) (o : Nat) :
    RdOk (T0 e) (WS e m a) (BitVec.ofNat 64 a.ctx + 16#64) ∧
      (T0 e).mem.read64 (BitVec.ofNat 64 a.ctx + 16#64) = BitVec.ofNat 64 (ctxWrite m a.ctx) ∧
      (ctxWrite m a.ctx = 0 ∨ ctxWrite m a.ctx = 1) ∧
      Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
        [aev e.base o (T0 e).sp false (BitVec.ofNat 64 a.ctx + 16#64)] := by
  have cf : a.ctx + 64 ≤ 2 ^ 64 := he.1.2.2.1
  have hx : a.ctx + 16 + 8 ≤ 2 ^ 64 := by omega
  have hX : ∀ q, Ssz.Layout.Within (a.ctx + 16) 8 q → RdV m a q :=
    fun q hq => Or.inl (Or.inr (Or.inl (by unfold Ssz.Layout.Within at hq ⊢; omega)))
  have ok := rdok he A hx hX
  have v := rd_val0 A hx hX
  have g := good_rd A hx hX o
  rw [← ofNat_add] at ok v g
  obtain ⟨_, _, _, _, _, _, h01⟩ := he.1.2
  exact ⟨ok, by rw [v]; rfl, h01, g⟩

/-- The 16 bytes of the `PartRef` of a variable-size value in place, in write mode. -/
theorem pr_region (he : entry m a) (hw : writes m a = true) (hpl : (slotRef m a).form = Ssz.Layout.formPlace)
    (hz : (nd m a).sszSize = 0) :
    (slotRef m a).p + 16 ≤ 2 ^ 64 ∧ ∀ k, k < 16 → valueRegion m a (BitVec.ofNat 64 ((slotRef m a).p + k)) := by
  have hip : inPlace m a = 16 := by
    unfold inPlace
    rw [Ssz.Proofs.Reference.DecodeEntry3.node_getD_eq m a (node_of he).1]
    exact if_neg (fun h => h hz)
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, wr, _⟩ := he
  obtain ⟨hf, _, _⟩ := (writeRegion_iff m a).mp wr hw
  rw [if_pos hpl] at hf
  obtain ⟨hf1, _⟩ := hf
  unfold Ssz.Layout.Fits at hf1
  rw [hip] at hf1
  refine ⟨hf1, fun k hk => ?_⟩
  unfold valueRegion
  rw [if_pos hpl, hip]
  left
  unfold Ssz.Layout.Within
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  omega

/-- A store of 8 bytes of the value region. -/
theorem wr_good (A : Adm e m a) (hw : writes m a = true) {q : BitVec 64}
    (hv : ∀ p, Within q 8 p → valueRegion m a p) (o : Nat) :
    Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
      [aev e.base o (T0 e).sp true q] := by
  apply good_of_own
  rw [sp_T0]
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ownOk_aev (low0 A) fun p hp => ?_
  have wq : writable m a p := Or.inr ⟨hw, hv p hp⟩
  exact Or.inr (Or.inr ⟨fun _ => wq, fun _ => Or.inr wq⟩)

theorem d_rr (t : State) (r : Reg) : t.readReg .W64 r = t.readReg64 r := rfl

/-- The walk of a variable-size container in place: the self call, then the `PartRef`. -/
theorem d_step (he : entry m a) (hpl : (slotRef m a).form = Ssz.Layout.formPlace) (hs0 : (nd m a).sszSize = 0)
    (hk : (nd m a).kind = Ssz.Layout.kindContainer) :
    decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a)
        (match kid m a (nodeIndex m a) ⟨next m a, next m a, Ssz.Layout.formNested⟩ (scope m a) (st0 m a) with
          | .error code => .error code
          | .ok st1 => .ok (st1.store (partRefWrite (slotRef m a).p (next m a) (slotRef m a).b 1))) := by
  rw [Ssz.Proofs.Reference.CallSite.DecodeRel.step_part (Or.inr ⟨hpl, hs0, rfl, rfl, rfl⟩) (kid m a),
    part_cont _ _ _ _ _ _ _ _ _ _ hk]
  rfl

/-- Write mode, 1940 to 1952: the `PartRef`, then `J288`. -/
theorem d_write (bl : BaseLe) (he : entry m a) (A : Adm e m a) (hw : writes m a = true)
    (hpl : (slotRef m a).form = Ssz.Layout.formPlace) (hs0 : (nd m a).sszSize = 0)
    (j288 : J288 stB e m a) {g : State} {evs : List Event} {st1 : DState} (core : Core e m a g evs)
    (hl : evs.length + 40 ≤ stB m a) (pc : g.pc = e.base + BitVec.ofNat 64 1940)
    (x22 : g.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (slotRef m a).p)
    (x23 : g.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (slotRef m a).b)
    (x26 : g.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (next m a))
    (x27 : g.readReg64 (.gpr 27#5) = BitVec.ofNat 64 1)
    (hstep : decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok (st1.store (partRefWrite (slotRef m a).p (next m a) (slotRef m a).b 1))))
    (cur : CurAt m a g st1) (si : StoresIn m a st1) : Done e m a stB := by
  have hbn := bl m a he hw hpl hs0
  have hn64 := Ssz.Proofs.Reference.DecodeEntry3.next_lt m a
  obtain ⟨hr16, vr⟩ := pr_region he hw hpl hs0
  generalize hP : (slotRef m a).p = r at hr16 vr x22 hstep
  have vf := fun k (hk : k < 16) => g_vr he A hw (vr k hk)
  -- 1940: next - b
  obtain ⟨u1, q1, c1, r1⟩ := step_subr (ret := ret e) core.ctx pc (by decide) i1940 (by decide) (by decide)
  have x16 : u1.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (next m a - (slotRef m a).b) := by
    rw [r1.val, x26, x23, g_sub_ofN hbn hn64]
  have core1 := core.ext q1 c1 (good_pev1 A 1940)
    (fun j hj => r1.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r1.mem])
  have y22 : u1.readReg64 (.gpr 22#5) = BitVec.ofNat 64 r := by rw [r1.other _ (by decide), x22]
  have y27 : u1.readReg64 (.gpr 27#5) = BitVec.ofNat 64 1 := by rw [r1.other _ (by decide), x27]
  have inW : ∀ (c : Nat), c + 8 ≤ 16 → ∀ q, Within (BitVec.ofNat 64 r + BitVec.ofNat 64 c) 8 q →
      ∃ k, k < 16 ∧ q = BitVec.ofNat 64 (r + k) := by
    intro c hc q hq
    refine ⟨(q - BitVec.ofNat 64 r).toNat, ?_, ?_⟩
    · unfold Within at hq; bv_omega
    · rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
  have cw : ∀ (u : State), Ctx e.base e.sha (T0 e) F18 (WS e m a) u → ∀ k, k < 16 →
      u.mem.canWrite (BitVec.ofNat 64 r + BitVec.ofNat 64 k) 1 = true := fun u cu k hk => by
    rw [(cu.keep _).2, ofNat_add]; exact (vf k hk).2.2.1
  -- 1944: str x16, [x22]
  obtain ⟨u2, q2, c2, pc2, m2, k2, _⟩ := step_str (ret := ret e) core1.ctx r1.pc (by decide) i1944
    (by rw [y22]; exact canWrite_range _ _ 16 0 8 (by omega) (cw _ core1.ctx))
    (fun q hq => by
      rw [y22] at hq
      obtain ⟨k, hk, rfl⟩ := inW 0 (by omega) q hq
      exact (vf k hk).2.1)
  rw [y22, x16] at m2
  rw [y22] at q2
  have nst : ∀ (c : Nat), c + 8 ≤ 16 → ∀ q, Contract.stack e q →
      ¬Within (BitVec.ofNat 64 r + BitVec.ofNat 64 c) 8 q := by
    intro c hc q hs hq
    obtain ⟨k, hk, rfl⟩ := inW c hc q hq
    exact (vf k hk).2.2.2.1 hs
  have frs : ∀ q, Within (S0 e.state + 128#64) 32 q → Contract.stack e q := fun q hq =>
    in_frame A (by unfold Within at hq ⊢; unfold S0 at hq ⊢; bv_omega)
  have core2 := core1.ext q2 c2 (wr_good A hw (fun p hp => by
      obtain ⟨k, hk, rfl⟩ := inW 0 (by omega) p hp; exact vr k hk) 1944) (fun j _ => k2 j)
    (fun q hq => by rw [m2]; exact read8_write64_out _ _ _ _ (nst 0 (by omega) q (frs q hq)))
  -- 1948: str x27, [x22, #8]
  have z22 : u2.readReg64 (.gpr 22#5) = BitVec.ofNat 64 r := by rw [k2, y22]
  have z27 : u2.readReg64 (.gpr 27#5) = BitVec.ofNat 64 1 := by rw [k2, y27]
  obtain ⟨u3, q3, c3, pc3, m3, k3, _⟩ := step_str (ret := ret e) c2 pc2 (by decide) i1948
    (by rw [z22]; exact canWrite_range _ _ 16 8 8 (by omega) (cw _ c2))
    (fun q hq => by
      rw [z22] at hq
      obtain ⟨k, hk, rfl⟩ := inW 8 (by omega) q hq
      exact (vf k hk).2.1)
  rw [z22, z27] at m3
  rw [z22] at q3
  have core3 := core2.ext q3 c3 (wr_good A hw (fun p hp => by
      obtain ⟨k, hk, rfl⟩ := inW 8 (by omega) p hp; exact vr k hk) 1948) (fun j _ => k3 j)
    (fun q hq => by rw [m3]; exact read8_write64_out _ _ _ _ (nst 8 (by omega) q (frs q hq)))
  -- 1952: b 3344
  obtain ⟨u4, q4, c4, j4⟩ := step_b (ret := ret e) (d := 3344) c3 pc3 (by decide) i1952 (by decide)
  have core4 := core3.ext q4 c4 (good_pev1 A 1952) (fun j _ => j4.regs j) (fun p _ => by rw [j4.mem])
  have mem4 : u4.mem = (((g.mem.write64 (BitVec.ofNat 64 r + 0#64)
      (BitVec.ofNat 64 (next m a - (slotRef m a).b))).write64 (BitVec.ofNat 64 r + 8#64) (BitVec.ofNat 64 1))) := by
    rw [j4.mem, m3, m2, r1.mem]
  have curb : ∀ i, i < 16 → ∀ c, c + 8 ≤ 16 → ¬Within (BitVec.ofNat 64 r + BitVec.ofNat 64 c) 8
      (Ssz.Layout.addr (a.cursor + i)) := by
    intro i hi c hc hq
    obtain ⟨k, hk, he'⟩ := inW c hc _ hq
    apply (vf k hk).2.2.2.2
    rw [← he']
    have hcf : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
    unfold Ssz.Layout.Within Ssz.Layout.addr
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  have cb : ∀ i, i < 16 → u4.mem.read8 (Ssz.Layout.addr (a.cursor + i)) = g.mem.read8 (Ssz.Layout.addr (a.cursor + i)) := by
    intro i hi
    rw [mem4, read8_write64_out _ _ _ _ (curb i hi 8 (by omega)),
      read8_write64_out _ _ _ _ (by have := curb i hi 0 (by omega); rwa [show (0#64 : BitVec 64) = BitVec.ofNat 64 0 from rfl])]
  refine j288 u4 _ _ core4 ?_ j4.pc hstep ⟨?_, ?_, fun _ => ?_⟩
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · show u64At (fun q => u4.mem.read8 q) a.cursor = st1.pos
    rw [← cur.pos]
    exact Ssz.ARM64.Contract.u64At_congr fun i hi => cb i (by omega)
  · show u64At (fun q => u4.mem.read8 q) (a.cursor + 8) = st1.next
    rw [← cur.next]
    apply Ssz.ARM64.Contract.u64At_congr
    intro i hi
    rw [show a.cursor + 8 + i = a.cursor + (8 + i) by omega]
    exact cb (8 + i) (by omega)
  · rw [mem4]
    exact pr_stores hr16 hbn hn64 (by decide) (fun x y h => (si hw x y h).1) (cur.stores hw)

/-- After the self call (1924 to 1952): a refusal to 280, else the `PartRef` and `J288`. -/
theorem d_after (bl : BaseLe) (he : entry m a) (A : Adm e m a) (j288 : J288 stB e m a)
    (hpl : (slotRef m a).form = Ssz.Layout.formPlace) (hs0 : (nd m a).sszSize = 0)
    (hk : (nd m a).kind = Ssz.Layout.kindContainer)
    {g : State} {evs : List Event} (core : Core e m a g evs) (hl : evs.length + 48 ≤ stB m a)
    (pc : g.pc = e.base + BitVec.ofNat 64 1924)
    (x22 : g.readReg64 (.gpr 22#5) = BitVec.ofNat 64 (slotRef m a).p)
    (x23 : g.readReg64 (.gpr 23#5) = BitVec.ofNat 64 (slotRef m a).b)
    (x26 : g.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (next m a))
    (res : match kid m a (nodeIndex m a) ⟨next m a, next m a, Ssz.Layout.formNested⟩ (scope m a) (st0 m a) with
      | .error c => (g.readReg64 (x 0)).toNat = c ∧ c ≠ 0
      | .ok st'' => g.readReg64 (x 0) = 0#64 ∧ CurAt m a g st'' ∧ StoresIn m a st'') : Done e m a stB := by
  have hstep := d_step he hpl hs0 hk
  revert res hstep
  cases hk' : kid m a (nodeIndex m a) ⟨next m a, next m a, Ssz.Layout.formNested⟩ (scope m a) (st0 m a) with
  | error c =>
    intro res hstep
    obtain ⟨h0, hc⟩ := res
    obtain ⟨u1, q1, c1, j1⟩ := step_cbnz_taken (ret := ret e) (d := 3504) core.ctx pc (by decide) i1924 (by decide)
      (by rw [d_rr]; intro hz; apply hc; rw [← h0]; show (g.readReg64 (.gpr 0#5)).toNat = 0; rw [hz]; rfl)
    have core1 := core.ext q1 c1 (good_pev1 A 1924) (fun j _ => j1.regs j) (fun p _ => by rw [j1.mem])
    exact done_here core1 j1.pc (by rw [x, j1.regs]; exact h0) (by rw [wv_eq, hstep]; rfl)
      (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
  | ok st1 =>
    intro res hstep
    obtain ⟨h0, cur, si⟩ := res
    obtain ⟨u1, q1, c1, j1⟩ := step_cbnz_next (ret := ret e) core.ctx pc (by decide) i1924 (by rw [d_rr]; exact h0)
    have core1 := core.ext q1 c1 (good_pev1 A 1924) (fun j _ => j1.regs j) (fun p _ => by rw [j1.mem])
    obtain ⟨u2, q2, c2, r2⟩ := step_movz (ret := ret e) c1 j1.pc (by decide) i1928 (by decide) (by decide)
    have core2 := core1.ext q2 c2 (good_pev1 A 1928)
      (fun j hj => r2.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r2.mem])
    obtain ⟨ok, v, h01, gw⟩ := ctx_word he A 1932
    obtain ⟨u3, q3, c3, r3⟩ := step_ld (ret := ret e) c2 r2.pc (by decide) i1932 (by decide) (by decide)
      core2.x19 ok
    have core3 := core2.ext q3 c3 gw (fun j hj => r3.other j (by rcases hj with rfl | rfl | rfl <;> decide))
      (fun p _ => by rw [r3.mem])
    have x16 : u3.readReg64 (.gpr 16#5) = BitVec.ofNat 64 (ctxWrite m a.ctx) := by rw [r3.val, v]
    have kk : ∀ j : BitVec 5, j ≠ 16#5 → j ≠ 27#5 → u3.readReg64 (.gpr j) = g.readReg64 (.gpr j) := by
      intro j h16 h27
      rw [r3.other _ h16, r2.other _ h27, j1.regs]
    have m3 : u3.mem = g.mem := by rw [r3.mem, r2.mem, j1.mem]
    have y27 : u3.readReg64 (.gpr 27#5) = BitVec.ofNat 64 1 := by rw [r3.other _ (by decide), r2.val]; rfl
    by_cases hw : writes m a = true
    · have hw1 : ctxWrite m a.ctx = 1 := (g_wr_iff he).mp hw
      obtain ⟨u4, q4, c4, j4⟩ := step_cbz_next (ret := ret e) c3 r3.pc (by decide) i1936 (by rw [x16, hw1]; decide)
      have core4 := core3.ext q4 c4 (good_pev1 A 1936) (fun j _ => j4.regs j) (fun p _ => by rw [j4.mem])
      exact d_write bl he A hw hpl hs0 j288 core4
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j4.pc
        (by rw [j4.regs, kk _ (by decide) (by decide), x22]) (by rw [j4.regs, kk _ (by decide) (by decide), x23])
        (by rw [j4.regs, kk _ (by decide) (by decide), x26]) (by rw [j4.regs, y27]) hstep
        (cur.mem_eq (by rw [j4.mem, m3])) si
    · have hw0 : ctxWrite m a.ctx = 0 := by
        rcases h01 with h | h
        · exact h
        · exact absurd ((g_wr_iff he).mpr h) hw
      obtain ⟨u4, q4, c4, j4⟩ := step_cbz_taken (ret := ret e) (d := 1952) c3 r3.pc (by decide) i1936 (by decide)
        (by rw [x16, hw0]; rfl)
      have core4 := core3.ext q4 c4 (good_pev1 A 1936) (fun j _ => j4.regs j) (fun p _ => by rw [j4.mem])
      obtain ⟨u5, q5, c5, j5⟩ := step_b (ret := ret e) (d := 3344) c4 j4.pc (by decide) i1952 (by decide)
      have core5 := core4.ext q5 c5 (good_pev1 A 1952) (fun j _ => j5.regs j) (fun p _ => by rw [j5.mem])
      have m5 : u5.mem = g.mem := by rw [j5.mem, j4.mem, m3]
      refine j288 u5 _ _ core5 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
        j5.pc hstep ⟨?_, ?_, fun h => absurd h hw⟩
      · rw [m5]; exact cur.pos
      · rw [m5]; exact cur.next

/-- The DE_CHILD words of label 30. -/
theorem dc1884 : DeCode 1884 26#5 26#5 1#16 25#5 20#5 :=
  ⟨i1884, i1888, i1892, i1896, i1900, i1904, i1908, i1912, i1916⟩

/-- A variable-size container in place (1880 to 1952). -/
theorem d_cont (en : ErrNZ) (cs : CallStores) (bl : BaseLe) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a)
    (j288 : J288 stB e m a) (hpl : (slotRef m a).form = Ssz.Layout.formPlace) (hs0 : (nd m a).sszSize = 0)
    (hk : (nd m a).kind = Ssz.Layout.kindContainer)
    {u : State} {evs : List Event} (core : Core e m a u evs) (hl : evs.length ≤ 70)
    (pc : u.pc = e.base + BitVec.ofNat 64 1880) (pr : PartRegs m a u (slotRef m a).p (slotRef m a).b)
    (cur : CurAt m a u (st0 m a)) : Done e m a stB := by
  have hn64 := Ssz.Proofs.Reference.DecodeEntry3.next_lt m a
  have hcf : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  -- 1880: x26 = cursor.next
  have crd : ∀ k, k < 16 → u.mem.canRead (BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 k) 1 = true := fun k hk => by
    have := (core.ctx.keep _).1 (cur_rd_T0 he A hk); rwa [BitVec.add_zero] at this
  obtain ⟨u1, q1, c1, r1⟩ := step_ldr (ret := ret e) core.ctx pc (by decide) i1880 (by decide) (by decide)
    (by rw [core.x21]; exact canRead_range _ _ 16 8 8 (by omega) crd)
  have nx : u.mem.read64 (BitVec.ofNat 64 a.cursor + 0x8#64) = BitVec.ofNat 64 (next m a) := by
    have h := cur.next
    rw [u64At_read64 _ u.mem (fun _ => rfl)] at h
    rw [show BitVec.ofNat 64 a.cursor + 0x8#64 = BitVec.ofNat 64 (a.cursor + 8) from (ofNat_add _ _)]
    apply BitVec.eq_of_toNat_eq
    rw [h, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]; rfl
  have x26 : u1.readReg64 (.gpr 26#5) = BitVec.ofNat 64 (next m a) := by rw [r1.val, core.x21, nx]
  rw [core.x21] at q1
  have core1 := core.ext q1 c1 (good_cur he A (c := 8) (by omega) 1880 false)
    (fun j hj => r1.other j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun p _ => by rw [r1.mem])
  have k1 : ∀ j : BitVec 5, j ≠ 26#5 → u1.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => r1.other j hj
  -- 1884 to 1924: DE_CHILD and the call
  have hsc : scope m a < 2 ^ 64 := u64_lt m _
  have hpos : pos m a < 2 ^ 64 := u64_lt m _
  obtain ⟨g, evs', core2, pc2, len2, kept2, _, res2⟩ :=
    de_call (j := nodeIndex m a) (t := ⟨next m a, next m a, Ssz.Layout.formNested⟩) (sc := scope m a)
      (st' := st0 m a) en cs he A ih core1 dc1884 r1.pc (by decide) (by decide) i1920 (by decide)
      (by decide) (by decide) (by decide) x26 x26 (by decide)
      (by rw [k1 _ (by decide)]; exact pr.x25)
      (by rw [k1 _ (by decide), core.x20, (node_of he).2.1])
      hn64 hn64 (by decide) hsc (cur.mem_eq r1.mem) (storesIn_nil m a _ _) hpos hn64
      (DecCall.contPart hpl hs0 hk)
  have hX : 1 ≤ 2 ^ (72 * rank m a) := Nat.one_le_two_pow
  have hst := stB_ge m a
  exact d_after bl he A j288 hpl hs0 hk core2
    (by simp only [List.length_append] at hl ⊢; omega) pc2
    (by rw [kept2 _ (by decide) (by decide), k1 _ (by decide)]; exact pr.x22)
    (by rw [kept2 _ (by decide) (by decide), k1 _ (by decide)]; exact pr.x23)
    (by rw [kept2 _ (by decide) (by decide), x26]) res2

end

/-- Group (d): `PathD stB` from the reference facts `ErrNZ`, `CallStores` and finding D1 (`BaseLe`). -/
theorem path_d_of (en : ErrNZ) (cs : CallStores) (bl : BaseLe) : PathD stB := by
  intro e m a he adm ih j31 j288 u evs r b stp core hl pc hP pr cur
  have A : Adm e m a := adm
  have klt := kind_lt he
  obtain ⟨u1, q1, c1, f1⟩ := step_cmpi (ret := ret e) core.ctx pc (by decide) i1872
  have core1 := core.ext q1 c1 (good_pev1 A 1872) (fun j _ => f1.regs j) (fun p _ => by rw [f1.mem])
  by_cases hk : (nd m a).kind = Ssz.Layout.kindContainer
  · obtain ⟨u2, q2, c2, j2⟩ := step_bcond_next (ret := ret e) c1 f1.pc (by decide) i1876
      (by rw [f1.pstate, ne_iff', pr.x24, hk]; decide)
    have core2 := core1.ext q2 c2 (good_pev1 A 1876) (fun j _ => j2.regs j) (fun p _ => by rw [j2.mem])
    have kk : ∀ j, u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j => by rw [j2.regs, f1.regs]
    rcases hP with ⟨_, hk', _⟩ | ⟨hpl, hs0, rfl, rfl, rfl⟩
    · exact absurd hk hk'
    · exact d_cont en cs bl he A ih j288 hpl hs0 hk core2
        (by simp only [List.length_append, List.length_cons, List.length_nil]; omega) j2.pc
        ⟨by rw [kk]; exact pr.x22, by rw [kk]; exact pr.x23, by rw [kk]; exact pr.x24, by rw [kk]; exact pr.x25⟩
        (cur.mem_eq (by rw [j2.mem, f1.mem]))
  · obtain ⟨u2, q2, c2, j2⟩ := step_bcond_taken (ret := ret e) (d := 1956) c1 f1.pc (by decide) i1876 (by decide)
      (by rw [f1.pstate, ne_iff', pr.x24]
          simp only [Bool.not_eq_true', decide_eq_false_iff_not]
          intro h
          exact hk ((ofNat_eq_iff klt (by decide)).mp h))
    have core2 := core1.ext q2 c2 (good_pev1 A 1876) (fun j _ => j2.regs j) (fun p _ => by rw [j2.mem])
    have kk : ∀ j, u2.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j => by rw [j2.regs, f1.regs]
    exact j31 u2 _ r b stp core2 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
      j2.pc hP hk ⟨by rw [kk]; exact pr.x22, by rw [kk]; exact pr.x23, by rw [kk]; exact pr.x24,
        by rw [kk]; exact pr.x25⟩ (cur.mem_eq (by rw [j2.mem, f1.mem]))

end Ssz.ARM64.ssz_decode_value
