import SszProofs.RISCV64.ssz_decode_value.Paths

/-! Helpers of path groups A and B: numbers and branch tests, the entry words the paths
read (node record, slot, `Ctx`), the encoding bytes (read only), and byte stores (`Frm`
and the walk stores survive them). -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.Proofs.Reference.DecodeWalk (lastStore HoldsStores)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-! ## Numbers and branch tests -/

theorem ofN_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (h : ofN a = ofN b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [toNat_ofN_small ha, toNat_ofN_small hb] at this

theorem addN (a k : Nat) : ofN a + ofN k = ofN (a + k) := (BitVec.ofNat_add a k).symm

theorem add0 (x : Addr) : x + 0x0 = x := BitVec.add_zero x

theorem tk_eq {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Branch.taken .eq (ofN a) (ofN b) = decide (a = b) := by
  by_cases h : a = b
  · subst h; simp [Branch.taken]
  · simp only [Branch.taken, h, decide_false, beq_eq_false_iff_ne, ne_eq]
    exact fun e => h (ofN_inj ha hb e)

theorem tk_ne {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Branch.taken .ne (ofN a) (ofN b) = !decide (a = b) := by
  by_cases h : a = b
  · subst h; simp [Branch.taken]
  · simp only [Branch.taken, h, decide_false, Bool.not_false, bne_iff_ne, ne_eq]
    exact fun e => h (ofN_inj ha hb e)

theorem tk_ltu {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Branch.taken .ltu (ofN a) (ofN b) = decide (a < b) := by
  simp only [Branch.taken, BitVec.ult, toNat_ofN_small ha, toNat_ofN_small hb]

theorem tk_geu {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    Branch.taken .geu (ofN a) (ofN b) = !decide (a < b) := by
  simp only [Branch.taken, BitVec.ult, toNat_ofN_small ha, toNat_ofN_small hb]

theorem o0 : (0 : Addr) = ofN 0 := rfl

/-! ## Stores of the walk -/

theorem bget (m : Bytes) (a n j : Nat) (hj : j < n) : (bytesAt m a n)[j]! = byteAt m (a + j) := by
  rw [getElem!_pos _ j (by rw [bytesAt_size]; exact hj), Ssz.Proofs.Reference.MerkleBase.bytesAt_getElem]

/-- The last store at `x` after a copy of `n` bytes from `src` to `c`. -/
theorem lastStore_copy (ws : List (Nat × ByteArray)) (m : Bytes) (c src n x : Nat) :
    lastStore (ws ++ [(c, bytesAt m src n)]) x =
      if c ≤ x ∧ x < c + n then some (byteAt m (src + (x - c))) else lastStore ws x := by
  rw [Ssz.Proofs.Reference.DecodeStores.lastStore_append, Ssz.Proofs.Reference.DecodeStores.lastStore_single,
    bytesAt_size]
  by_cases h : c ≤ x ∧ x < c + n
  · rw [if_pos h, if_pos h, bget _ _ _ _ (by omega)]; rfl
  · rw [if_neg h, if_neg h]; rfl

/-- `Cur` depends on the stores only through `lastStore`. -/
theorem Cur.ext {C : Call} {st st' : DState} {mem : Memory} (cu : Cur C st mem) (hp : st'.pos = st.pos)
    (hn : st'.next = st.next) (hl : ∀ x, lastStore st'.writes x = lastStore st.writes x) : Cur C st' mem :=
  ⟨by rw [hp]; exact cu.pos, by rw [hn]; exact cu.next, fun hw x b h => cu.holds hw x b (by rw [← hl]; exact h),
    fun hw x hx => by rw [hl]; exact cu.fit hw x hx,
    fun hw p hs hc hn => cu.keep hw p hs hc (by rw [← hl]; exact hn)⟩

/-- In measure mode `Cur` asks nothing of the stores. -/
theorem Cur.measure {C : Call} {st st' : DState} {mem : Memory} (cu : Cur C st mem) (hw : writes C.m C.a = false)
    (hp : st'.pos = st.pos) (hn : st'.next = st.next) : Cur C st' mem :=
  ⟨by rw [hp]; exact cu.pos, by rw [hn]; exact cu.next, fun h => absurd h (by rw [hw]; decide),
    fun h => absurd h (by rw [hw]; decide), fun h => absurd h (by rw [hw]; decide)⟩

/-! ## Entry facts -/

section
variable {C : Call} (g : Good C)
include g

theorem Good.ndEq : nd C = nodeAt C.m C.a.node := by
  obtain ⟨hn, -⟩ := g.node_eq
  rw [hn]; rfl

theorem Good.nodeSome : (D C.m C.a).node? (nodeIndex C.m C.a) = some (nd C) :=
  Ssz.Proofs.Reference.DecodeEntry2.node_of_lt g.node_eq.2

theorem Good.kindEq : (nd C).kind = u64At C.m C.a.node := by rw [g.ndEq]; rfl
theorem Good.lengthEq : (nd C).length = u64At C.m (C.a.node + 8) := by rw [g.ndEq]; rfl
theorem Good.sszEq : (nd C).sszSize = u64At C.m (C.a.node + 24) := by rw [g.ndEq]; rfl
theorem Good.vfEq : (nd C).valueFixed = u64At C.m (C.a.node + 48) := by rw [g.ndEq]; rfl

theorem Good.bounds : (nd C).sszSize < 2 ^ 64 ∧ (nd C).valueFixed < 2 ^ 64 := by
  have h1 : (nd C).sszSize < 2 ^ 64 := by rw [g.sszEq]; exact MerkleRec.u64_lt _ _
  have h2 : (nd C).valueFixed < 2 ^ 64 := by rw [g.vfEq]; exact MerkleRec.u64_lt _ _
  exact ⟨h1, h2⟩


theorem Good.kindLt : (nd C).kind < 2 ^ 64 := by rw [g.kindEq]; exact MerkleRec.u64_lt _ _
theorem Good.lengthLt : (nd C).length < 2 ^ 64 := by rw [g.lengthEq]; exact MerkleRec.u64_lt _ _
theorem Good.scopeLt : scope C.m C.a < 2 ^ 64 := MerkleRec.u64_lt _ _
theorem Good.slotPLt : (sl C).p < 2 ^ 64 := MerkleRec.u64_lt _ _
theorem Good.slotBLt : (sl C).b < 2 ^ 64 := MerkleRec.u64_lt _ _
theorem Good.nextLt : next C.m C.a < 2 ^ 64 := Ssz.Proofs.Reference.DecodeEntry3.next_lt _ _

theorem Good.encFacts : pos C.m C.a ≤ endAddr C.m C.a ∧ endAddr C.m C.a - pos C.m C.a < 2 ^ 64 ∧
    endAddr C.m C.a ≤ 2 ^ 56 := by
  obtain ⟨_, _, _, _, _, _, h1, _, _, _, _, _, _, _, _, h3, _⟩ := g.ent
  exact ⟨h1, by omega, h3⟩

/-- A word of the node record, in the body's memory. -/
theorem Good.ndRd {mem : Memory} (F : Frm C mem) {k : Nat} (hk : k + 8 ≤ 72) :
    mem.read64 (ofN C.a.node + ofN k) = ofN (u64At C.m (C.a.node + k)) :=
  (g.roKeep64 F (g.argRO hk)).trans (by rw [← BitVec.ofNat_add, g.word])

/-- A word of the `Ctx`, in the body's memory. -/
theorem Good.ctxRd {mem : Memory} (F : Frm C mem) {k : Nat} (hk : k + 8 ≤ 64) :
    mem.read64 (ofN C.a.ctx + ofN k) = ofN (u64At C.m (C.a.ctx + k)) :=
  (g.roKeep64 F (g.ctxRO hk)).trans (by rw [← BitVec.ofNat_add, g.word])

theorem Good.endRd {mem : Memory} (F : Frm C mem) :
    mem.read64 (ofN C.a.ctx + ofN 24) = ofN (endAddr C.m C.a) := g.ctxRd F (k := 24) (by decide)

theorem Good.wrRd {mem : Memory} (F : Frm C mem) :
    mem.read64 (ofN C.a.ctx + ofN 16) = ofN (ctxWrite C.m C.a.ctx) := g.ctxRd F (k := 16) (by decide)

/-! The view words at 0x11c2. -/

theorem Good.vP' : C.e.cpu.mem.read64 (ofN C.a.slot) = ofN (sl C).p := g.vPEq
theorem Good.vB' : C.e.cpu.mem.read64 (ofN C.a.slot + ofN 8) = ofN (sl C).b := by
  rw [← BitVec.ofNat_add, g.word]; rfl
theorem Good.vF' : C.e.cpu.mem.read64 (ofN C.a.slot + ofN 16) = ofN (sl C).form := g.vFormEq
theorem Good.vS' : C.e.cpu.mem.read64 (ofN C.a.slot + ofN 24) = ofN (scope C.m C.a) := by
  rw [← BitVec.ofNat_add, g.word]; rfl
theorem Good.vK' : C.e.cpu.mem.read64 (ofN C.a.node) = ofN (nd C).kind := by rw [g.word, g.kindEq]

/-! ## Encoding bytes -/

/-- A byte of the encoding is read only. -/
theorem Good.encROA {x : Nat} (h1 : pos C.m C.a ≤ x) (h2 : x < endAddr C.m C.a) : RO C (ofN x) := by
  obtain ⟨_, _, hend⟩ := g.encFacts
  have hx : (ofN x).toNat = x := toNat_ofN_small (by omega)
  have hW : Within (pos C.m C.a) (endAddr C.m C.a - pos C.m C.a) (ofN x) := by
    unfold Within; rw [hx]; omega
  refine ⟨Or.inr (Or.inr (Or.inr hW)), notW_of (C := C) (p := ofN x) ?_ fun hw hv => ?_⟩
  · intro hc
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hce, _⟩ := g.ent
    rcases hce with hz | hce
    · omega
    · unfold Within at hc; unfold Apart at hce; rw [hx] at hc; omega
  · have hwr := Ssz.Proofs.Reference.DecodeEntry3.writeRegion_of_entry C.m C.a g.ent
    obtain ⟨_, hap, _⟩ := (writeRegion_iff C.m C.a).mp hwr hw
    obtain ⟨_, _, h3, _⟩ := hap _ hv
    exact h3 hW

theorem Good.encRd {mem : Memory} (F : Frm C mem) {x : Nat} (h1 : pos C.m C.a ≤ x) (h2 : x < endAddr C.m C.a) :
    mem.read8 (ofN x) = C.m (ofN x) :=
  (g.roKeep F (g.encROA h1 h2)).trans (g.adm.memory _)

theorem Good.encR1 {x : Nat} (h1 : pos C.m C.a ≤ x) (h2 : x < endAddr C.m C.a) :
    C.e.cpu.mem.canRead (ofN x) 1 = true :=
  g.adm.readPerm _ (g.encROA h1 h2).1

theorem Good.encQ {x : Nat} (h1 : pos C.m C.a ≤ x) (h2 : x < endAddr C.m C.a) : Q C (.read (ofN x) .byte) :=
  Footprint.ok_read _ _ fun i hi _ _ => by
    have : i = 0 := by simp [Width.bytes] at hi; omega
    subst this
    rw [BitVec.add_zero]
    exact Or.inl (g.encROA h1 h2).1

/-! ## Byte stores -/

omit g in
theorem read64_w8 (mem : Memory) {q a : Addr} {v : BitVec 8} (h : ∀ i < 8, a + ofN i ≠ q) :
    (mem.write8 q v).read64 a = mem.read64 a :=
  Ssz.RISCV64.Bytes.read64_eq _ _ _ fun i hi => by
    rw [Crypto.ARM64.Imported.read8_write8, if_neg (h i hi)]

/-- `Frm` survives a store of one writable byte. -/
theorem Frm.bStore {mem : Memory} (F : Frm C mem) {q : Addr} (hX : writable C.m C.a q) (v : BitVec 8) :
    Frm C (mem.write8 q v) := by
  have slotKeep : ∀ {j : Nat}, j + 8 ≤ 192 → (mem.write8 q v).read64 (sp1 C + ofN j) =
      mem.read64 (sp1 C + ofN j) := fun hj =>
    read64_w8 mem fun i hi e => g.notW_stack (g.slotStack hj hi) (by rw [e]; exact hX)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    by_cases e : p = q
    · subst e; exact Or.inr hX
    · rw [Crypto.ARM64.Imported.read8_write8, if_neg e] at hp; exact F.chg p hp
  · intro j hj
    rw [read64_w8 mem fun i hi e => g.notW_stack (g.slotTopStack hj hi) (by rw [e]; exact hX)]
    exact F.saved j hj
  · rw [slotKeep (by decide)]; exact F.pos0
  · rw [slotKeep (by decide)]; exact F.next0
  · rw [slotKeep (by decide)]; exact F.p0
  · rw [slotKeep (by decide)]; exact F.form0

/-- The cursor words survive a store of one byte outside the cursor. -/
theorem curKeep8 {mem : Memory} {q : Addr} (hq : ¬Within C.a.cursor 16 q) (v : BitVec 8) {k : Nat}
    (hk : k + 8 ≤ 16) : (mem.write8 q v).read64 (cur C + ofN k) = mem.read64 (cur C + ofN k) :=
  read64_w8 mem fun i hi e => hq (by rw [← e]; exact g.curByte hk hi)

theorem curKeep8' {mem : Memory} {q : Addr} (hq : ¬Within C.a.cursor 16 q) (v : BitVec 8) :
    (mem.write8 q v).read64 (cur C) = mem.read64 (cur C) := by
  have := curKeep8 g hq v (mem := mem) (k := 0) (by decide)
  rwa [BitVec.add_zero] at this

end

end Ssz.RISCV64.ssz_decode_value
