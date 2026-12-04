import SszProofs.ARM64.ssz_active_fields_word.Mem
import SszProofs.ARM64.Bridge
import SszProofs.ARM64.Contract
import SszReference.Contract.ssz_active_fields_word

/-!
The ARM64 `Machine` of `ssz_active_fields_word` and the translation of the contract entry
(natural-number addresses) with `Admissible` into the machine facts of `run` (`Call.lean`):
the argument registers, the values the call loads (`ctx.fields`, the node's `length` and
`element`, the `flags` of each field record), the loads as bytes the contract lets it read
(`AfRd8`, `FlagsFoot`) and apart from `out` (`RdOk`, `FlagsOk`), and the link of the loaded
`flags` words to `positions` of the contract.

Nothing here imports the Merkle chain: the facts about the descriptor are proved from
`DescriptorValid` and `NodeValid` directly.
-/

namespace Ssz.ARM64.ssz_active_fields_word

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.ActiveFieldsWord
open Ssz.Layout (u64At Descriptor DescriptorValid descriptorAt CtxFor TypeNode nodeAt fieldAt TypeField)
open Ssz.ARM64.ssz_value_level (RdOk Ctx)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- Argument registers in ABI order. -/
def argList (a : Args) : List Nat := [a.ctx, a.node, a.out]

/-- The ARM64 machine of `ssz_active_fields_word`: text offset 2160. -/
def machine : Ssz.Contract.Machine Args := Ssz.ARM64.Contract.machine spec 2160 argList

/-- The ARM64 instruction bound: 9 instructions and 13 per field record. -/
def stepBound (m : Crypto.Baseline.Memory) (a : Args) : Nat := 13 * u64At m (a.node + 8) + 9

abbrev Adm (e : Env) (m : Crypto.Baseline.Memory) (a : Args) : Prop :=
  Admissible 2160 (argList a) 0 (readable m a) (writable m a) e m

theorem adm_of {e : Env} {m : Crypto.Baseline.Memory} {a : Args} (h : machine.admissible e m a) : Adm e m a := h

/-- The 8 bytes at `A` have the property `P`. -/
def AfRd8 (P : BitVec 64 → Prop) (A : BitVec 64) : Prop := ∀ p, Within A 8 p → P p

/-- The loads of the loop: the `flags` of each of `n` records from `A` have bytes with the property `P`
and positions below 256. -/
def FlagsFoot (P : BitVec 64 → Prop) (M : Memory) : Nat → BitVec 64 → Prop
  | 0, _ => True
  | n + 1, A => AfRd8 P (A + 24#64) ∧ (M.read64 (A + 24#64) >>> 8).toNat < 256 ∧ FlagsFoot P M n (A + 32#64)

/-! ## Small facts -/

theorem mapM_some {α β : Type} (f : α → Option β) (g : α → β) :
    ∀ l : List α, (∀ x ∈ l, f x = some (g x)) → l.mapM f = some (l.map g)
  | [], _ => rfl
  | x :: xs, h => by
    have h1 := h x (by simp)
    have h2 := mapM_some f g xs (fun y hy => h y (by simp [hy]))
    simp only [List.mapM_cons, h1, h2]
    try rfl

theorem readLE_lt (m : Crypto.Baseline.Memory) (a : Nat) : ∀ w, Ssz.Layout.readLE m a w < 256 ^ w
  | 0 => by simp [Ssz.Layout.readLE]
  | w + 1 => by
    have h1 := readLE_lt m (a + 1) w
    have h2 : (Ssz.Layout.byteAt m a).toNat < 256 := by
      show (m (Ssz.Layout.addr a)).toNat < 256
      exact (m (Ssz.Layout.addr a)).isLt
    simp only [Ssz.Layout.readLE, Nat.pow_succ]
    omega

theorem u64_lt (m : Crypto.Baseline.Memory) (A : Nat) : u64At m A < 2 ^ 64 := by
  have h := readLE_lt m A 8
  have e : (256 : Nat) ^ 8 = 2 ^ 64 := by norm_num
  rw [e] at h
  exact h

theorem off_ofNat (A c : Nat) : BitVec.ofNat 64 A + BitVec.ofNat 64 c = BitVec.ofNat 64 (A + c) :=
  (BitVec.ofNat_add A c).symm

theorem ofNat_add_shl (X e : Nat) (he : e < 2 ^ 59) :
    BitVec.ofNat 64 X + (BitVec.ofNat 64 e <<< 5) = BitVec.ofNat 64 (X + 32 * e) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  have h1 : e % 2 ^ 64 = e := Nat.mod_eq_of_lt (by omega)
  have h2 : e * 2 ^ 5 % 2 ^ 64 = e * 32 := Nat.mod_eq_of_lt (by omega)
  first | omega | (rw [h1, h2]; omega)

theorem ofNat_shr8 (v : Nat) (hv : v < 2 ^ 64) : (BitVec.ofNat 64 v >>> 8).toNat = v / 256 := by
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv, Nat.shiftRight_eq_div_pow]
  try norm_num

/-! ## The map from field records to positions -/

theorem map_range_succ {β : Type} (g : Nat → β) (j c : Nat) :
    (List.range (c + 1)).map (fun k => g (j + k)) = g j :: (List.range c).map (fun k => g (j + 1 + k)) := by
  rw [List.range_succ_eq_map, List.map_cons, List.map_map]
  simp only [Function.comp, Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro k _
  exact congrArg g (by omega)

/-- The `flags` word at field number `t` (from `F`), as a register value. -/
def gF (m : Crypto.Baseline.Memory) (F t : Nat) : BitVec 64 := BitVec.ofNat 64 (u64At m (F + 32 * t + 24))

theorem flagsList_eq (M : Memory) (m : Crypto.Baseline.Memory) (hM : ∀ p, M.read8 p = m p) (F : Nat) :
    ∀ c j, flagsList M c (BitVec.ofNat 64 (F + 32 * j)) = (List.range c).map (fun k => gF m F (j + k))
  | 0, j => rfl
  | c + 1, j => by
    rw [map_range_succ (gF m F) j c, flagsList]
    have e24 : BitVec.ofNat 64 (F + 32 * j) + 24#64 = BitVec.ofNat 64 (F + 32 * j + 24) := by
      rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, off_ofNat]
    have e32 : BitVec.ofNat 64 (F + 32 * j) + 32#64 = BitVec.ofNat 64 (F + 32 * (j + 1)) := by
      rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, off_ofNat,
        show F + 32 * j + 32 = F + 32 * (j + 1) by omega]
    rw [e24, e32, flagsList_eq M m hM F c (j + 1), read64_u64At m M hM]
    try rfl

/-! ## The entry -/

/-- The first field record of the node. -/
def F0 (m : Crypto.Baseline.Memory) (a : Args) : Nat :=
  a.desc + (D m a).fieldsOffset + 32 * (nodeAt m a.node).element

/-- The number of field records of the node. -/
def len (m : Crypto.Baseline.Memory) (a : Args) : Nat := (nodeAt m a.node).length

theorem fieldsOf_some (m : Crypto.Baseline.Memory) (a : Args)
    (hfc : (nodeAt m a.node).element + (nodeAt m a.node).length ≤ (D m a).fieldsCount) :
    (D m a).fieldsOf (nodeAt m a.node) = some ((List.range (len m a)).map fun k => fieldAt m (F0 m a + 32 * k)) := by
  unfold Descriptor.fieldsOf
  apply mapM_some
  intro k hk
  have hk' : k < (nodeAt m a.node).length := List.mem_range.mp hk
  show (D m a).field? ((nodeAt m a.node).element + k) = some (fieldAt m (F0 m a + 32 * k))
  unfold Descriptor.field?
  rw [if_pos (by omega)]
  have hb : (D m a).base = a.desc := rfl
  have e : (D m a).fieldAddr ((nodeAt m a.node).element + k) = F0 m a + 32 * k := by
    simp only [Descriptor.fieldAddr, Ssz.Layout.fieldStride, F0, hb]
    omega
  rw [e]
  try rfl

/-- What the entry gives about the descriptor, the node and its field records. -/
structure Core (m : Crypto.Baseline.Memory) (a : Args) : Prop where
  fit : a.desc + (D m a).size ≤ 2 ^ 64
  node_lo : a.desc ≤ a.node
  node_hi : a.node + 72 ≤ a.desc + (D m a).size
  ctx_fit : a.ctx + 64 ≤ 2 ^ 64
  ctx_f : u64At m (a.ctx + 8) = a.desc + (D m a).fieldsOffset
  out_fit : a.out + 32 ≤ 2 ^ 64
  f_lo : a.desc ≤ F0 m a
  f_hi : ∀ k, k < len m a → F0 m a + 32 * k + 32 ≤ a.desc + (D m a).size
  elem_small : (nodeAt m a.node).element < 2 ^ 59
  pos : ∀ k, k < len m a → u64At m (F0 m a + 32 * k + 24) / 256 < 256

theorem core {m : Crypto.Baseline.Memory} {a : Args} (he : entry m a) : Core m a := by
  obtain ⟨hctx, ⟨i, hi, hnode⟩, hkind, hchunks, hroot, -⟩ := he
  obtain ⟨hv, hcf⟩ := hctx
  have hv' := hv
  obtain ⟨hd8, hfit, hno1, hno2, hno3, hfo1, hfo2, hroot', hnodes, -⟩ := hv'
  obtain ⟨c8, cfit, cnodes, cfields, -⟩ := hcf
  have e1 : Ssz.Layout.nodeStride = 72 := rfl
  have e2 : Ssz.Layout.fieldStride = 32 := rfl
  simp only [e1, e2] at hno3 hfo2
  have hfit' : a.desc + (D m a).size ≤ 2 ^ 64 := hfit
  have hno3' : (D m a).nodesOffset + 72 * (D m a).nodesCount ≤ (D m a).fieldsOffset := hno3
  have hfo2' : (D m a).fieldsOffset + 32 * (D m a).fieldsCount ≤ (D m a).size := hfo2
  have hnv := hnodes i hi
  have hn : (D m a).node? i = some (nodeAt m a.node) := by
    unfold Descriptor.node?
    rw [if_pos hi, hnode]
    try rfl
  obtain ⟨hlen0, hfc0⟩ := Descriptor.NodeValid.container_fields hnv hn hkind
  have hlen : 0 < (nodeAt m a.node).length := hlen0
  have hfc : (nodeAt m a.node).element + (nodeAt m a.node).length ≤ (D m a).fieldsCount := hfc0
  have hb : (D m a).base = a.desc := rfl
  have hna : (D m a).nodeAddr i = a.desc + (D m a).nodesOffset + 72 * i := by
    simp only [Descriptor.nodeAddr, Ssz.Layout.nodeStride, hb]
  have hnode' : a.node = a.desc + (D m a).nodesOffset + 72 * i := by rw [hnode, hna]
  have hsz : (nodeAt m a.node).element < 2 ^ 59 := by omega
  have hfs := fieldsOf_some m a hfc
  have hpv := Descriptor.NodeValid.positions hnv hn hkind hchunks hfs
  refine ⟨hfit', by omega, by omega, cfit, ?_, hroot.2, ?_, ?_, hsz, ?_⟩
  · exact (show u64At m (a.ctx + 8) = Ssz.Layout.ctxFields m a.ctx from rfl).trans cfields
  · unfold F0; omega
  · intro k hk
    have hk' : k < (nodeAt m a.node).length := hk
    unfold F0
    omega
  · intro k hk
    have hmem : (fieldAt m (F0 m a + 32 * k)).position ∈
        ((List.range (len m a)).map fun k => fieldAt m (F0 m a + 32 * k)).map TypeField.position :=
      List.mem_map.mpr ⟨fieldAt m (F0 m a + 32 * k), List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩, rfl⟩
    exact hpv.2 _ hmem

theorem positions_eq {m : Crypto.Baseline.Memory} {a : Args} (he : entry m a) :
    positions m a = (List.range (len m a)).map fun k => u64At m (F0 m a + 32 * k + 24) / 256 := by
  have c := core he
  have hfo : (nodeAt m a.node).element + (nodeAt m a.node).length ≤ (D m a).fieldsCount := by
    have := he
    obtain ⟨hctx, ⟨i, hi, hnode⟩, hkind, hchunks, -⟩ := he
    obtain ⟨hv, hcf⟩ := hctx
    have hv' := hv
    obtain ⟨hd8, hfit, hno1, hno2, hno3, hfo1, hfo2, hroot', hnodes, -⟩ := hv'
    have hn : (D m a).node? i = some (nodeAt m a.node) := by
      unfold Descriptor.node?
      rw [if_pos hi, hnode]
      try rfl
    exact (Descriptor.NodeValid.container_fields (hnodes i hi) hn hkind).2
  unfold positions Descriptor.positionsOf
  rw [fieldsOf_some m a hfo, Option.getD_some, List.map_map]
  apply List.map_congr_left
  intro k _
  rfl

/-! ## From the machine entry -/

section

variable {e : Env} {m : Crypto.Baseline.Memory} {a : Args}

theorem reg0 (adm : Adm e m a) : e.state.readReg64 (.gpr 0#5) = BitVec.ofNat 64 a.ctx :=
  adm.argRegs 0 (by simp [argList])
theorem reg1 (adm : Adm e m a) : e.state.readReg64 (.gpr 1#5) = BitVec.ofNat 64 a.node :=
  adm.argRegs 1 (by simp [argList])
theorem reg2 (adm : Adm e m a) : e.state.readReg64 (.gpr 2#5) = BitVec.ofNat 64 a.out :=
  adm.argRegs 2 (by simp [argList])

theorem rd64 (adm : Adm e m a) (A : Nat) : e.state.mem.read64 (BitVec.ofNat 64 A) = BitVec.ofNat 64 (u64At m A) :=
  read64_u64At m _ adm.memory A

theorem rd64_add (adm : Adm e m a) (A c : Nat) :
    e.state.mem.read64 (BitVec.ofNat 64 A + BitVec.ofNat 64 c) = BitVec.ofNat 64 (u64At m (A + c)) := by
  rw [off_ofNat]; exact rd64 adm _

theorem apart_within {a n b k : Nat} {p : Crypto.Baseline.Address} (h : Ssz.Layout.Apart a n b k)
    (hp : Ssz.Layout.Within b k p) : ¬Ssz.Layout.Within a n p := by
  unfold Ssz.Layout.Apart at h; unfold Ssz.Layout.Within at hp ⊢; omega

/-- A readable byte is not a byte of `out`. -/
theorem not_out (he : entry m a) {p : Crypto.Baseline.Address} (h : readable m a p) :
    ¬Ssz.Layout.Within a.out 32 p := by
  obtain ⟨_, _, _, _, _, s1, s2⟩ := he
  rcases h with h | h
  · apply apart_within s1
    unfold Ssz.Layout.Within at h ⊢; omega
  · exact apart_within s2 h

/-- A u64 at `A` whose bytes are readable: the loads are permitted and apart from `out`. -/
theorem rdok (he : entry m a) (adm : Adm e m a) (A : Nat) (hA : A + 8 ≤ 2 ^ 64)
    (hr : ∀ p, Ssz.Layout.Within A 8 p → readable m a p) :
    RdOk e.state (Within (BitVec.ofNat 64 a.out) 32) (BitVec.ofNat 64 A) := by
  refine ⟨fun i hi => adm.readPerm _ (hr _ (within_offset_nat hA hi)), fun p hp hw => ?_⟩
  rw [within_nat_iff hA] at hp
  rw [within_nat_iff (core he).out_fit] at hw
  exact not_out he (hr p hp) hw

theorem rd8 {A : Nat} (hA : A + 8 ≤ 2 ^ 64) (hr : ∀ p, Ssz.Layout.Within A 8 p → readable m a p) :
    AfRd8 (readable m a) (BitVec.ofNat 64 A) := fun p hp => hr p ((within_nat_iff hA p).mp hp)

/-- The bytes of a descriptor record are readable. -/
theorem desc_readable (c : Core m a) {A : Nat} (h1 : a.desc ≤ A) (h2 : A + 8 ≤ a.desc + (D m a).size) :
    ∀ p, Ssz.Layout.Within A 8 p → readable m a p := by
  intro p hp
  right
  show Ssz.Layout.Within a.desc (D m a).size p
  unfold Ssz.Layout.Within at hp ⊢
  omega

theorem ctx_readable (c : Core m a) : ∀ p, Ssz.Layout.Within (a.ctx + 8) 8 p → readable m a p := by
  intro p hp
  left
  exact hp

theorem node_readable (c : Core m a) (k : Nat) (hk : k + 8 ≤ 72) :
    ∀ p, Ssz.Layout.Within (a.node + k) 8 p → readable m a p :=
  desc_readable c (by have := c.node_lo; omega) (by have := c.node_hi; omega)

theorem rec_readable (c : Core m a) (k : Nat) (hk : k < len m a) :
    ∀ p, Ssz.Layout.Within (F0 m a + 32 * k + 24) 8 p → readable m a p :=
  desc_readable c (by have := c.f_lo; omega) (by have := c.f_hi k hk; omega)

/-- The loop's loads: the `flags` of the records from number `j` on are readable, apart from `out`,
and their positions are below 256. -/
theorem flags_ok (he : entry m a) (adm : Adm e m a) :
    ∀ c j, j + c ≤ len m a →
      FlagsOk e.state (Within (BitVec.ofNat 64 a.out) 32) c (BitVec.ofNat 64 (F0 m a + 32 * j)) ∧
        FlagsFoot (readable m a) e.state.mem c (BitVec.ofNat 64 (F0 m a + 32 * j)) := by
  have cr := core he
  intro c
  induction c with
  | zero => intro j _; exact ⟨trivial, trivial⟩
  | succ c ih =>
    intro j hj
    have hjl : j < len m a := by omega
    have hhi := cr.f_hi j hjl
    have hlo := cr.f_lo
    have hA : F0 m a + 32 * j + 24 + 8 ≤ 2 ^ 64 := by have := cr.fit; omega
    have e24 : BitVec.ofNat 64 (F0 m a + 32 * j) + 24#64 = BitVec.ofNat 64 (F0 m a + 32 * j + 24) := by
      rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, off_ofNat]
    have e32 : BitVec.ofNat 64 (F0 m a + 32 * j) + 32#64 = BitVec.ofNat 64 (F0 m a + 32 * (j + 1)) := by
      rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, off_ofNat,
        show F0 m a + 32 * j + 32 = F0 m a + 32 * (j + 1) by omega]
    have hr := rec_readable cr j hjl
    have hbd : (e.state.mem.read64 (BitVec.ofNat 64 (F0 m a + 32 * j + 24)) >>> 8).toNat < 256 := by
      rw [rd64 adm, ofNat_shr8 _ (u64_lt m _)]
      exact cr.pos j hjl
    obtain ⟨ih1, ih2⟩ := ih (j + 1) (by omega)
    unfold FlagsOk FlagsFoot
    refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
    · rw [e24]; exact rdok he adm _ hA hr
    · rw [e24]; exact hbd
    · rw [e32]; exact ih1
    · rw [e24]; exact rd8 hA hr
    · rw [e24]; exact hbd
    · rw [e32]; exact ih2

theorem hlen (adm : Adm e m a) :
    (e.state.mem.read64 (BitVec.ofNat 64 a.node + 8#64)).toNat = len m a := by
  rw [rd64_add adm a.node 8, toNat_ofNat_lt (u64_lt m _)]
  try rfl

theorem hfirst (adm : Adm e m a) (cr : Core m a) :
    firstRec e.state.mem (BitVec.ofNat 64 a.ctx) (BitVec.ofNat 64 a.node) = BitVec.ofNat 64 (F0 m a) := by
  unfold firstRec
  rw [rd64_add adm a.ctx 8, rd64_add adm a.node 16, cr.ctx_f]
  have h : u64At m (a.node + 16) = (nodeAt m a.node).element := rfl
  rw [h, ofNat_add_shl _ _ cr.elem_small]
  unfold F0
  try rfl

/-- The loads of the call as readable bytes (`AfRd8`), and the loop's loads (`FlagsFoot`). -/
theorem reads_of (he : entry m a) (adm : Adm e m a) :
    AfRd8 (readable m a) (BitVec.ofNat 64 a.ctx + 8#64) ∧ AfRd8 (readable m a) (BitVec.ofNat 64 a.node + 16#64) ∧
      AfRd8 (readable m a) (BitVec.ofNat 64 a.node + 8#64) ∧
      FlagsFoot (readable m a) e.state.mem (e.state.mem.read64 (BitVec.ofNat 64 a.node + 8#64)).toNat
        (firstRec e.state.mem (BitVec.ofNat 64 a.ctx) (BitVec.ofNat 64 a.node)) := by
  have cr := core he
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, off_ofNat]
    exact rd8 (by have := cr.ctx_fit; omega) (ctx_readable cr)
  · rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, off_ofNat]
    exact rd8 (by have := cr.fit; have := cr.node_hi; omega) (node_readable cr 16 (by omega))
  · rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, off_ofNat]
    exact rd8 (by have := cr.fit; have := cr.node_hi; omega) (node_readable cr 8 (by omega))
  · rw [hlen adm, hfirst adm cr]
    have := (flags_ok he adm (len m a) 0 (by omega)).2
    simpa only [Nat.mul_zero, Nat.add_zero] using this

/-- The call, on the machine, from an admissible entry that meets the contract entry. -/
theorem run_of (he : entry m a) (adm : Adm e m a) :
    ∃ f, Walk e.base e.sha (ret e) e.state f
        (trAF e.base e.state.sp (BitVec.ofNat 64 a.ctx) (BitVec.ofNat 64 a.node) (BitVec.ofNat 64 a.out)
          e.state.mem) ∧
      f.readReg64 (.gpr 0#5) = 0#64 ∧
      f.mem = orAll (BitVec.ofNat 64 a.out) (clearOut e.state.mem (BitVec.ofNat 64 a.out))
        (flagsList e.state.mem (len m a) (BitVec.ofNat 64 (F0 m a))) ∧
      Ctx e.base e.sha e.state fAF (Within (BitVec.ofNat 64 a.out) 32) f ∧ f.pc = ret e := by
  have cr := core he
  have hO : (BitVec.ofNat 64 a.out).toNat + 32 ≤ 2 ^ 64 := by
    rw [toNat_ofNat_lt (by have := cr.out_fit; omega)]; exact cr.out_fit
  have perm : ∀ p, Within (BitVec.ofNat 64 a.out) 32 p →
      e.state.mem.canRead p 1 = true ∧ e.state.mem.canWrite p 1 = true := by
    intro p hp
    rw [within_nat_iff cr.out_fit] at hp
    exact adm.writePerm p hp
  have okF : RdOk e.state (Within (BitVec.ofNat 64 a.out) 32) (BitVec.ofNat 64 a.ctx + 8#64) := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, off_ofNat]
    exact rdok he adm _ (by have := cr.ctx_fit; omega) (ctx_readable cr)
  have okE : RdOk e.state (Within (BitVec.ofNat 64 a.out) 32) (BitVec.ofNat 64 a.node + 16#64) := by
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, off_ofNat]
    exact rdok he adm _ (by have := cr.fit; have := cr.node_hi; omega) (node_readable cr 16 (by omega))
  have okL : RdOk e.state (Within (BitVec.ofNat 64 a.out) 32) (BitVec.ofNat 64 a.node + 8#64) := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, off_ofNat]
    exact rdok he adm _ (by have := cr.fit; have := cr.node_hi; omega) (node_readable cr 8 (by omega))
  have okFl : FlagsOk e.state (Within (BitVec.ofNat 64 a.out) 32)
      (e.state.mem.read64 (BitVec.ofNat 64 a.node + 8#64)).toNat
      (firstRec e.state.mem (BitVec.ofNat 64 a.ctx) (BitVec.ofNat 64 a.node)) := by
    rw [hlen adm, hfirst adm cr]
    have := (flags_ok he adm (len m a) 0 (by omega)).1
    simpa only [Nat.mul_zero, Nat.add_zero] using this
  obtain ⟨f, walk, x0, hmem, ctx, pc⟩ := run (C := BitVec.ofNat 64 a.ctx) (N := BitVec.ofNat 64 a.node)
    (O := BitVec.ofNat 64 a.out) adm.linked adm.running adm.pc (reg0 adm) (reg1 adm) (reg2 adm) hO perm
    okF okE okL okFl
  refine ⟨f, walk, x0, ?_, ctx, pc⟩
  rw [hmem, hlen adm, hfirst adm cr]

end

end Ssz.ARM64.ssz_active_fields_word
