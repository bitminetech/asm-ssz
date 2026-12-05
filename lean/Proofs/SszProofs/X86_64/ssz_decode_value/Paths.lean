import SszProofs.X86_64.ssz_decode_value.Refuse
import SszProofs.Reference.DecodeRequests
import SszProofs.Reference.DecodeMeasureWrap

/-!
The step bound `stepBound` of `ssz_decode_value` on x86-64, the reference fact `StoresIn`,
and the split of `BodyOK stepBound` into one statement per path group, so that the groups can
be proved apart.

- `stepBound m a = 2 ^ (72 × (rank m a + 1))`, a function of the rank only (as on ARM64 and
  RISC-V). Every loop of the routine runs fewer than 2^64 turns, a turn makes at most one
  child call and at most one inner scan of fewer than 2^64 turns, and a child has a smaller
  rank, so its own bound is at most `2 ^ (72 × rank m a)` (`stepBound_child`).
- `storesIn : StoresIn` (from `DecodeRequests.stores_in_region`), so `equal_of_body` needs
  only `BodyOK`.
- The walk of the call: `kid m a` (the walk of the children, fuel `childFuel`), `st0 m a`
  (the cursor at entry, no stores), `walk_step` (the verdict is one `decStep`).
- `Fin SB e m a`: the goal of the body (`BodyOK`): a piece from the entry to label 299 with
  `Exit`, `Out` and 8 steps left. `Reach e m a u n`: a piece of `n` steps from the entry to `u`.
- `Core e m a u`: the facts of every label of the body: `Fr` (frame, saved registers, the
  cursor words at entry in the locals 0x20 and 0x28), RBX = ctx, R12 = node, and the locals
  0x30 = slot.p, 0x38 = slot.form, 0x40 = the node's kind.
- `CurAt e m a u st`: the cursor words are `st.pos` and `st.next` modulo 2^64; in write mode the stores of
  `st` hold; off the stack, off `cursor` and (write mode) off the stores of `st`, memory is the
  entry memory; in write mode every byte the stores of `st` leave is in the value region
  (`WalkStoresIn`, so apart from the cursor, the slot, the encoding and the shared reads by
  `DecodeRequests.walkStoresIn_apart`).
- The labels, each a continuation (`Fin` from every state at the label that meets its
  condition): `J74` (after the head), `J244` (label 20, fixed vector), `J381` (label 30, a
  part), `J486` (label 31, a part that is not a container), `J1342` (label 50, a vector or
  list part), `J824` (label 40, a container), `J1967` (label 288, accepted, before the nested
  size store).
- The groups: `PathPro` (ENTER and the head 14..73), `PathA` (the dispatch at 74 and the fixed
  size leaf with its copy and refusals), `PathB` (ByteList and BitList), `PathC` (the fixed
  vector loop), `PathD` (the container part with its self call), `PathE` (lists of fixed
  elements, the offset table checks, the nested element loop), `PathF` (container pass 1,
  the span checks, the variable field bodies), `PathG` (label 288).
- `body_of_paths`, `equal_of_paths`: the groups give `BodyOK stepBound` and the contract's
  `Equal`.
- `refuse_fin`: a refusal at 2104 in measure mode gives `Fin` (use it in every group).
-/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt PartAt)
open Ssz.Proofs.Reference.CallSite.DecodeChild (childFuel valueFuel_eq)

/-! ## The reference fact R1 -/

/-- R1: in write mode the walk's stores lie in the value region. -/
theorem walk_ok_eq {m : Bytes} {a : Args} {st : DState} (hs : walk m a = .ok st) :
    decWalk (D m a) m (endAddr m a) (valueFuel (D m a)) (nodeIndex m a) (slotRef m a) (scope m a)
      ⟨pos m a, next m a, []⟩ = .ok st := by
  rw [← walk_eq]; exact hs

theorem inRegion_iff (m : Bytes) (a : Args) (p : Address) : InRegion m a p ↔ valueRegion m a p := by
  unfold InRegion; exact Iff.rfl

-- The elaborator reduces the slot form test of `valueRegion` here: more heartbeats.
set_option maxHeartbeats 1000000 in
theorem stores_region {m : Bytes} {a : Args} (he : Ssz.Contract.DecodeValue.entry m a)
    (hw : writes m a = true) {st : DState} (hs : walk m a = .ok st) (p : Address)
    (hp : InStores st.writes p) : InRegion m a p := by
  obtain ⟨w, hwm, hpw⟩ := hp
  exact (inRegion_iff m a p).mpr
    (Ssz.Proofs.Reference.DecodeRequests.stores_in_region m a he hw st (walk_ok_eq hs) w hwm p hpw)

theorem storesIn : StoresIn :=
  fun _ _ he hw _ hs p hp => stores_region he hw hs p hp

/-! ## The step bound -/

/-- The step bound of a call: a function of its rank. -/
def stepBound (m : Bytes) (a : Args) : Nat := 2 ^ (72 * (rank m a + 1))

theorem stepBound_ge (m : Bytes) (a : Args) : 2 ^ 72 * 2 ^ (72 * rank m a) ≤ stepBound m a := by
  unfold stepBound
  rw [← Nat.pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem stepBound_big (m : Bytes) (a : Args) : 2 ^ 72 ≤ stepBound m a := by
  have h := stepBound_ge m a
  have : 1 ≤ 2 ^ (72 * rank m a) := Nat.one_le_two_pow
  calc 2 ^ 72 = 2 ^ 72 * 1 := by omega
    _ ≤ 2 ^ 72 * 2 ^ (72 * rank m a) := Nat.mul_le_mul_left _ this
    _ ≤ stepBound m a := h

/-- A child's bound is at most `2 ^ (72 × rank)` of its caller. -/
theorem stepBound_child {m m' : Bytes} {a a' : Args} (h : rank m' a' < rank m a) :
    stepBound m' a' ≤ 2 ^ (72 * rank m a) := by
  unfold stepBound
  exact Nat.pow_le_pow_right (by decide) (by omega)

/-! ## The walk of the call -/

/-- The walk of the children of the call. -/
def kid (m : Bytes) (a : Args) : DecChild := decWalk (D m a) m (endAddr m a) (childFuel (D m a))

/-- The cursor at entry, no stores. -/
def st0 (m : Bytes) (a : Args) : DState := ⟨pos m a, next m a, []⟩

theorem walk_step (m : Bytes) (a : Args) :
    walk m a = decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) := by
  rw [walk_eq, valueFuel_eq]
  rfl

/-- The node record of the call. -/
abbrev nd (m : Bytes) (a : Args) : TypeNode := nodeRec (D m a) (nodeIndex m a)

/-! ## The goal of the body and the facts of every label -/

/-- The goal of the body (`BodyOK`): a piece from the entry to label 299. -/
def Fin (SB : Bytes → Args → Nat) (e : Env) (m : Bytes) (a : Args) : Prop :=
  ∃ tr t n, DPiece e m a e.cpu t tr n ∧ Exit e t ∧ Out e m a t ∧ n + 8 ≤ SB m a

/-- A piece of `n` steps from the entry to `u`. -/
def Reach (e : Env) (m : Bytes) (a : Args) (u : Cpu) (n : Nat) : Prop :=
  ∃ tr, DPiece e m a e.cpu u tr n

theorem Reach.append {e : Env} {m : Bytes} {a : Args} {u v : Cpu} {n k : Nat} {tr : List (Val × Instr)}
    (h : Reach e m a u n) (p : DPiece e m a u v tr k) : Reach e m a v (n + k) := by
  obtain ⟨tr0, p0⟩ := h
  exact ⟨_, p0.append p⟩

/-- The facts of every label of the body. -/
structure Core (e : Env) (m : Bytes) (a : Args) (u : Cpu) : Prop where
  fr : Fr e a u
  rbx : u.regs.get .rbx = nv a.ctx
  r12 : u.regs.get .r12 = nv a.node
  slotP : u.mem.readSize .q (SP e + 0x30) = nv (slotRef m a).p
  slotForm : u.mem.readSize .q (SP e + 0x38) = nv (slotRef m a).form
  kind : u.mem.readSize .q (SP e + 0x40) = nv (nd m a).kind

/-- The cursor holds `st.pos` and the low 64 bits of `st.next`; in write mode the stores of `st` hold; off the stack,
off `cursor` and (write mode) off the stores of `st`, the entry memory; the stores lie in the
value region. -/
structure CurAt (e : Env) (m : Bytes) (a : Args) (u : Cpu) (st : DState) : Prop where
  pos : u64At u.mem.read a.cursor = st.pos
  next : u64At u.mem.read (a.cursor + 8) = st.next % 2 ^ 64
  stores : writes m a = true → HoldsStores u.mem.read st.writes
  keep : ∀ p, ¬stack e p → ¬Within a.cursor 16 p → (writes m a = true → ¬InStores st.writes p) →
    u.mem.read p = m p
  inR : Ssz.Proofs.Reference.DecodeRequests.WalkStoresIn m a st

theorem CurAt.next_eq {e : Env} {m : Bytes} {a : Args} {u : Cpu} {st : DState}
    (h : CurAt e m a u st) (hn : st.next < 2 ^ 64) : u64At u.mem.read (a.cursor + 8) = st.next :=
  h.next.trans (Nat.mod_eq_of_lt hn)

theorem CurAt.nextWord {e : Env} {m : Bytes} {a : Args} {u : Cpu} {st : DState}
    (h : CurAt e m a u st) : u.mem.readSize .q (nv (a.cursor + 8)) = nv st.next := by
  rw [u64_read u.mem.read u.mem (fun _ => rfl), h.next]
  exact Ssz.Proofs.Reference.DecodeMeasureWrap.ofNat_mod64 st.next

theorem CurAt.keepM {e : Env} {m : Bytes} {a : Args} {u : Cpu} {st : DState} (h : CurAt e m a u st)
    (hw : writes m a = false) : KeepM e m a u.mem :=
  fun p ns nc => h.keep p ns nc (fun t => by rw [hw] at t; exact absurd t (by decide))

/-! ## The labels as continuations -/

section
variable (SB : Bytes → Args → Nat) (e : Env) (m : Bytes) (a : Args)

/-- 74, after the head: R14 = `slot.p`, R15 = `slot.b`, RBP = the scope, RAX = `slot.form`,
RCX = the node's kind; the cursor as at entry. -/
def J74 : Prop :=
  ∀ u n, Reach e m a u n → n ≤ 32 → Core e m a u → u.rip = pcOf dv e.link 74 →
    u.regs.get .r14 = nv (slotRef m a).p → u.regs.get .r15 = nv (slotRef m a).b →
    u.regs.get .rbp = nv (scope m a) → u.regs.get .rax = nv (slotRef m a).form →
    u.regs.get .rcx = nv (nd m a).kind → CurAt e m a u (st0 m a) → Fin SB e m a

/-- 244 (label 20), a fixed size vector in place; RDX = the node's `ssz_size`. -/
def J244 : Prop :=
  ∀ u n, Reach e m a u n → n ≤ 64 → Core e m a u → u.rip = pcOf dv e.link 250 →
    (slotRef m a).form = formPlace → (nd m a).sszSize ≠ 0 → (nd m a).kind = kindVector →
    u.regs.get .r14 = nv (slotRef m a).p → u.regs.get .r15 = nv (slotRef m a).b →
    u.regs.get .rbp = nv (scope m a) → u.regs.get .rdx = nv (nd m a).sszSize →
    CurAt e m a u (st0 m a) → Fin SB e m a

/-- 381 (label 30), a part: `PartRef` at `r` (R14), offsets from `b` (R15), state `stp`. -/
def J381 : Prop :=
  ∀ u n r b stp, Reach e m a u n → n ≤ 64 → Core e m a u → u.rip = pcOf dv e.link 387 →
    PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp →
    u.regs.get .r14 = nv r → u.regs.get .r15 = nv b → u.regs.get .rbp = nv (scope m a) →
    CurAt e m a u stp → Fin SB e m a

/-- 486 (label 31), a part that is not a container; RCX = the kind. -/
def J486 : Prop :=
  ∀ u n r b stp, Reach e m a u n → n ≤ 96 → Core e m a u → u.rip = pcOf dv e.link 492 →
    PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp →
    (nd m a).kind ≠ kindContainer →
    u.regs.get .r14 = nv r → u.regs.get .r15 = nv b → u.regs.get .rbp = nv (scope m a) →
    u.regs.get .rcx = nv (nd m a).kind → CurAt e m a u stp → Fin SB e m a

/-- 1342 (label 50), a vector or list part. -/
def J1342 : Prop :=
  ∀ u n r b stp, Reach e m a u n → n ≤ 128 → Core e m a u → u.rip = pcOf dv e.link 1360 →
    PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp →
    (nd m a).kind ≠ kindContainer → (nd m a).kind ≠ kindByteList → (nd m a).kind ≠ kindBitList →
    u.regs.get .r14 = nv r → u.regs.get .r15 = nv b → u.regs.get .rbp = nv (scope m a) →
    CurAt e m a u stp → Fin SB e m a

/-- 824 (label 40), a container at `v` (R14) with state `stf`. -/
def J824 : Prop :=
  ∀ u n v stf, Reach e m a u n → n ≤ 64 → Core e m a u → u.rip = pcOf dv e.link 842 →
    FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf →
    u.regs.get .r14 = nv v → u.regs.get .rbp = nv (scope m a) →
    CurAt e m a u stf → Fin SB e m a

/-- 1967 (label 288), accepted with state `st` before `decFinish`. -/
def J1967 : Prop :=
  ∀ u n st, Reach e m a u n → n + 32 ≤ SB m a → Core e m a u → u.rip = pcOf dv e.link 1994 →
    decStep (D m a) m (kid m a) (endAddr m a) (nodeIndex m a) (slotRef m a) (scope m a) (st0 m a) =
      decFinish (slotRef m a) (.ok st) →
    CurAt e m a u st → Fin SB e m a

end

/-! ## The path groups -/

/-- ENTER and the head (offsets 0 to 73) to the state at 74. -/
def PathPro (SB : Bytes → Args → Nat) : Prop :=
  ∀ e m a, Setup e m a → J74 SB e m a → Fin SB e m a

/-- (a) The dispatch at 74 and the fixed size leaf (labels 10, 15) with its copy and refusals. -/
def PathA (SB : Bytes → Args → Nat) : Prop :=
  ∀ e m a, Setup e m a →
    J244 SB e m a → J381 SB e m a → J824 SB e m a → J1967 SB e m a → J74 SB e m a

/-- (b) ByteList (label 31) and BitList (labels 33 to 36: zero scan, delimiter clear). -/
def PathB (SB : Bytes → Args → Nat) : Prop :=
  ∀ e m a, Setup e m a → J1342 SB e m a → J1967 SB e m a → J486 SB e m a

/-- (c) The vector of fixed elements (labels 20, 21). -/
def PathC (SB : Bytes → Args → Nat) : Prop :=
  ∀ e m a, Setup e m a → IH SB m a → J1967 SB e m a → J244 SB e m a

/-- (d) The container part with its self call (label 30). -/
def PathD (SB : Bytes → Args → Nat) : Prop :=
  ∀ e m a, Setup e m a → IH SB m a → J486 SB e m a → J1967 SB e m a → J381 SB e m a

/-- (e) Lists of fixed elements, the offset table checks and the nested element loop
(labels 50 to 69). -/
def PathE (SB : Bytes → Args → Nat) : Prop :=
  ∀ e m a, Setup e m a → IH SB m a → J1967 SB e m a → J1342 SB e m a

/-- (f) Container pass 1, the span checks and the variable field bodies (labels 40 to 49). -/
def PathF (SB : Bytes → Args → Nat) : Prop :=
  ∀ e m a, Setup e m a → IH SB m a → J1967 SB e m a → J824 SB e m a

/-- (g) Label 288: the nested size store, then label 289. -/
def PathG (SB : Bytes → Args → Nat) : Prop :=
  ∀ e m a, Setup e m a → J1967 SB e m a

/-- All path groups. -/
structure Paths (SB : Bytes → Args → Nat) : Prop where
  pro : PathPro SB
  a : PathA SB
  b : PathB SB
  c : PathC SB
  d : PathD SB
  e : PathE SB
  f : PathF SB
  g : PathG SB

/-! ## Assembly -/

theorem body_of_paths {SB : Bytes → Args → Nat} (P : Paths SB) : BodyOK SB := by
  intro e m a h ih
  have j1967 := P.g e m a h
  have j1342 := P.e e m a h ih j1967
  have j486 := P.b e m a h j1342 j1967
  have j381 := P.d e m a h ih j486 j1967
  have j244 := P.c e m a h ih j1967
  have j824 := P.f e m a h ih j1967
  obtain ⟨tr, t, n, p, x, o, hn⟩ := P.pro e m a h (P.a e m a h j244 j381 j824 j1967)
  exact ⟨tr, t, n, p, x, o, hn⟩

/-- **The contract's `Equal` on x86-64** with the step bound `stepBound`, from the path groups. -/
theorem equal_of_paths (P : Paths stepBound) : spec.Equal .x86_64 stepBound machine :=
  equal_of_body storesIn (body_of_paths P)

/-! ## A refusal -/

/-- A refusal at 2104 (RAX = the walk's code, measure mode memory) gives `Fin`. -/
theorem refuse_fin {SB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {n : Nat} (hr : Reach e m a u n) (hn : n + 12 ≤ SB m a) (hf : Fr e a u)
    (pc : u.rip = pcOf dv e.link 2131) (hk : KeepM e m a u.mem) {c : Nat} (hc : c < 2 ^ 64)
    (hrax : u.regs.get .rax = nv c) (hwk : walk m a = .error c) : Fin SB e m a := by
  obtain ⟨tr, p⟩ := hr
  obtain ⟨tr2, t, p2, x, o⟩ := h.refuse hf pc hk hc hrax hwk
  exact ⟨_, t, n + 4, p.append p2, x, o, by omega⟩

end Ssz.X86_64.ssz_decode_value
