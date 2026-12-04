import SszProofs.ARM64.ssz_decode_value.PathEDefs

/-!
Group (e), label 50 (6516 to 6536) and the head of the fixed size elements (6540 to 6564).

- `Core.reg`, `Core.flag`, `Core.jump`, `PEAt.keep`: `Core` and `PEAt` over one step.
- `pe_udiv`, `pe_msub`: the `udiv` and `msub` of 6544 and 6548 on naturals.
- `PEVar`: the continuation at 6712 (label 60, variable size elements).
- `pe_head : J50` from `PE55`, `PE6568` and `PEVar`: the element node (6516 to 6532), the
  split on its `ssz_size` (6536), the empty part (6540 to label 55), `SCOPE_UNDIVIDED`
  (6552) and `LIMIT` (6564).
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (subFlags RegOut FlagOut JumpOut)
open Ssz.Layout (u64At)
open Ssz.Reference (DState DecChild decStep decFinish decPart decElems nodeRec partRefWrite)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt varTable)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- 6712 (label 60): variable size elements. -/
def PEVar (stB : Bytes → Args → Nat) (e : Env) (m : Bytes) (a : Args) : Prop :=
  ∀ u evs r b stp, Core e m a u evs → evs.length ≤ 96 → u.pc = e.base + BitVec.ofNat 64 6712 →
    PEAt m a u r b stp → (en m a).sszSize = 0 → Done e m a stB

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

theorem Core.reg {u v : State} {evs evs' : List Event} {o : Nat} {rd : BitVec 5} {val : BitVec 64}
    (h : Core e m a u evs) (sg : Seg e.base e.sha (ret e) u v evs') (c : Ctx e.base e.sha (T0 e) F18 (WS e m a) v)
    (g : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a) evs')
    (r : RegOut e.base o u v rd val) (hrd : rd ≠ 19#5 ∧ rd ≠ 20#5 ∧ rd ≠ 21#5 := by decide) :
    Core e m a v (evs ++ evs') :=
  h.ext sg c g (fun j hj => r.other _ (by
    rcases hj with rfl | rfl | rfl
    · exact fun h => hrd.1 h.symm
    · exact fun h => hrd.2.1 h.symm
    · exact fun h => hrd.2.2 h.symm)) (fun p _ => by rw [r.mem])

theorem Core.flag {u v : State} {evs evs' : List Event} {o : Nat} {ps : PState}
    (h : Core e m a u evs) (sg : Seg e.base e.sha (ret e) u v evs') (c : Ctx e.base e.sha (T0 e) F18 (WS e m a) v)
    (g : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a) evs')
    (r : FlagOut e.base o u v ps) : Core e m a v (evs ++ evs') :=
  h.ext sg c g (fun j _ => r.regs j) (fun p _ => by rw [r.mem])

theorem Core.jump {u v : State} {evs evs' : List Event} {d : Nat}
    (h : Core e m a u evs) (sg : Seg e.base e.sha (ret e) u v evs') (c : Ctx e.base e.sha (T0 e) F18 (WS e m a) v)
    (g : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a) evs')
    (r : JumpOut e.base d u v) : Core e m a v (evs ++ evs') :=
  h.ext sg c g (fun j _ => r.regs j) (fun p _ => by rw [r.mem])

/-- `PEAt` over a stretch that keeps memory and X22 to X26. -/
theorem PEAt.keep {u v : State} {r b : Nat} {stp : DState} (h : PEAt m a u r b stp)
    (k : ∀ j : BitVec 5, j = 22#5 ∨ j = 23#5 ∨ j = 24#5 ∨ j = 25#5 ∨ j = 26#5 →
      v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) (hm : v.mem = u.mem) : PEAt m a v r b stp :=
  ⟨h.part, h.walk, h.seq,
    ⟨by rw [k _ (by decide)]; exact h.regs.x22, by rw [k _ (by decide)]; exact h.regs.x23,
      by rw [k _ (by decide)]; exact h.regs.x24, by rw [k _ (by decide)]; exact h.regs.x25⟩,
    by rw [k _ (by decide)]; exact h.x26, h.cur.mem_eq hm⟩

/-- A register other than X22 to X26. -/
theorem pe_free {j rd : BitVec 5} (hj : j = 22#5 ∨ j = 23#5 ∨ j = 24#5 ∨ j = 25#5 ∨ j = 26#5)
    (hrd : rd.toNat < 22 ∨ 26 < rd.toNat) : j ≠ rd := by
  rintro rfl
  rcases hj with rfl | rfl | rfl | rfl | rfl <;> simp at hrd

theorem pe_udiv {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) (hy0 : y ≠ 0) :
    (if BitVec.ofNat 64 y = 0#64 then 0#64 else BitVec.ofNat 64 x / BitVec.ofNat 64 y) = BitVec.ofNat 64 (x / y) := by
  rw [if_neg (fun h => hy0 ((ofNat_eq_iff hy (by decide)).mp h))]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_udiv, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self x y) hx)]

theorem pe_msub {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    BitVec.ofNat 64 x - BitVec.ofNat 64 (x / y) * BitVec.ofNat 64 y = BitVec.ofNat 64 (x % y) := by
  have h1 := Nat.div_add_mod x y
  have hq : x / y < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self x y) hx
  have hm : x / y * y ≤ x := Nat.div_mul_le_self x y
  have hm' : x / y * y < 2 ^ 64 := lt_of_le_of_lt hm hx
  have hr : x % y < 2 ^ 64 := lt_of_le_of_lt (Nat.mod_le x y) hx
  rw [Nat.mul_comm] at h1
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, Nat.mod_eq_of_lt hq, Nat.mod_eq_of_lt hm',
    Nat.mod_eq_of_lt hr]
  generalize x / y * y = X at *
  generalize x % y = R at *
  omega

theorem pe_ess_lt (he : entry m a) (hs : (nd m a).kind = Ssz.Layout.kindVector ∨ (nd m a).kind = Ssz.Layout.kindList) :
    (en m a).sszSize < 2 ^ 64 :=
  Ssz.Proofs.Reference.DecodeEntry2.ssz_lt _ _

theorem pe_scope_lt (he : entry m a) {r b : Nat} {stp : DState}
    (h : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp) : scope m a < 2 ^ 64 := u64_lt m _

/-- The address of a node record. -/
theorem pe_naddr (j : Nat) :
    BitVec.ofNat 64 ((D m a).base + (D m a).nodesOffset) + BitVec.ofNat 64 j * (72#16).zeroExtend 64 =
      BitVec.ofNat 64 ((D m a).nodeAddr j) := by
  unfold Ssz.Layout.Descriptor.nodeAddr
  rw [show ((72#16).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 72 from rfl, ← BitVec.ofNat_mul,
    ← BitVec.ofNat_add]
  congr 1
  unfold Ssz.Layout.nodeStride; omega

end

end Ssz.ARM64.ssz_decode_value
