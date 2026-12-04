import SszProofs.RISCV64.ssz_child_level.Facts
import SszProofs.RISCV64.ssz_value_level.Facts

/-! The public values that fix the path of `ssz_child_level` (`Pub`), the load side
conditions the machine proof takes from the entry (`Safe`), and blocks whose accesses
and step count depend only on the public values (`RunG`).

`Pub` holds the entry `sp`, the `Level` fields the code reads, the index, the walk
(variable mode: the start, and the addresses whose size headers the scan reads), the
field record (fields mode), the callee's arguments and the callee's own public values
(`ssz_value_level.Pub`), computed from the entry memory. -/

namespace Ssz.RISCV64.ssz_child_level

open Crypto.RISCV64
open Ssz.Contract.ChildLevel
open Ssz.Layout
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.VL (Regs Run St)
open Ssz.RISCV64.Mem (writes)

local notation "ofN" => BitVec.ofNat 64

/-- The addresses of the next `k` size headers of a walk from `v`. -/
def walkList (m : Bytes) : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, v => v :: walkList m k (v + u64At m v)

/-- The walk end after `k` size headers from `v`, as the code adds them (no wrap). -/
def walkEnd (m : Bytes) : Nat → Nat → Nat
  | 0, v => v
  | k + 1, v => walkEnd m k (v + u64At m v)

/-- Positions mode: the index of the first of the records from `i` whose layout position
(`flags` shifted right by 8) is `idx`; `len` when no record from `i` has it. The records start at
`base`, 32 bytes each, and the code reads the `flags` word at offset 24 of each. -/
def posScan (m : Bytes) (base len idx : Nat) (i : Nat) : Nat :=
  if i < len then (if u64At m (base + 32 * i + 24) / 256 = idx then i else posScan m base len idx (i + 1)) else len
termination_by len - i

/-- The records that the scan from record `i` reads the `flags` word of (at offset 24). -/
def posAddrs (m : Bytes) (base len idx : Nat) (i : Nat) : List Nat :=
  if i < len then
    (base + 32 * i) :: (if u64At m (base + 32 * i + 24) / 256 = idx then [] else posAddrs m base len idx (i + 1))
  else []
termination_by len - i

/-- The public values of one call. -/
structure Pub where
  sp : Addr
  idx : Nat
  mode : Nat
  la : Nat
  lb : Nat
  lc : Nat
  wi : Nat
  wv : Nat
  /-- Variable mode: the walk start `(i0, v0)` and the header addresses it reads. -/
  i0 : Nat
  v0 : Nat
  vs : List Nat
  /-- Positions mode: the field count of `level.a`, the record the scan stops at (`len` when no
  record has the position `idx`), and the records whose `flags` word it reads. -/
  len : Nat
  hit : Nat
  ps : List Nat
  /-- Fields and positions mode: the record is `elem + ridx` of the field table (`ridx` is `idx` in
  fields mode and `hit` in positions mode); the element of `level.a`, `ctx.fields`, `ctx.nodes`, the
  field record. -/
  ridx : Nat
  elem : Nat
  flds : Nat
  nodes : Nat
  mo : Nat
  fnode : Nat
  /-- The callee's node and slot words. -/
  node : Nat
  sp0 : Nat
  sb : Nat
  sform : Nat
  /-- The callee's public values. -/
  vp : ssz_value_level.Pub

/-- The callee's public values as `ssz_value_level.pubOf` reads them at the call: the slot
words are those the code stores, every other word is read from the entry memory. -/
def vpOf (m : Bytes) (ctx node p form : Nat) : ssz_value_level.Pub :=
  let kind := u64At m node
  let ssz := u64At m (node + 24)
  let elem := u64At m (node + 16)
  let nodes := ctxNodes m ctx
  let ea := ssz_value_level.eAddr nodes elem
  ⟨p, form, kind, ssz, u64At m (node + 56), elem, nodes,
    if ssz_value_level.usesElem form kind ssz then u64At m (ea + 24) else 0,
    if ssz_value_level.usesElem form kind ssz then u64At m ea else 0, u64At m (node + 8), u64At m (ctx + 8)⟩

/-- The callee's public values when there is no callee (the gap exit). -/
def vpZero : ssz_value_level.Pub := ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩

section
variable (m : Bytes) (a : Args)

@[irreducible] def lvOf : Level := levelAt m a.level
@[irreducible] def idxOf : Nat := u64At m a.index
@[irreducible] def i0Of : Nat :=
  if (lvOf m a).mode = modeVariable then (if idxOf m a < (lvOf m a).walkI then 0 else (lvOf m a).walkI) else 0
@[irreducible] def v0Of : Nat :=
  if (lvOf m a).mode = modeVariable then (if idxOf m a < (lvOf m a).walkI then (lvOf m a).b else (lvOf m a).walkV)
  else 0
@[irreducible] def vsOf : List Nat := if (lvOf m a).mode = modeVariable then walkList m (idxOf m a - i0Of m a) (v0Of m a) else []
@[irreducible] def endOf : Nat := walkEnd m (idxOf m a - i0Of m a) (v0Of m a)
/-- Fields mode. -/
def IsF : Prop := (lvOf m a).mode ≠ modeFixed ∧ (lvOf m a).mode ≠ modeVariable
instance : Decidable (IsF m a) := by unfold IsF; infer_instance
@[irreducible] def elemOf : Nat := if IsF m a then u64At m ((lvOf m a).a + 16) else 0
@[irreducible] def fldsOf : Nat := if IsF m a then ctxFields m a.ctx else 0
/-- Positions mode: the leaves are layout positions. -/
@[irreducible] def lenOf : Nat := if (lvOf m a).mode = modePositions then u64At m ((lvOf m a).a + 8) else 0
@[irreducible] def hitOf : Nat :=
  if (lvOf m a).mode = modePositions then posScan m (fldsOf m a + 32 * elemOf m a) (lenOf m a) (idxOf m a) 0 else 0
@[irreducible] def psOf : List Nat :=
  if (lvOf m a).mode = modePositions then posAddrs m (fldsOf m a + 32 * elemOf m a) (lenOf m a) (idxOf m a) 0 else []
@[irreducible] def ridxOf : Nat := if (lvOf m a).mode = modePositions then hitOf m a else idxOf m a
/-- Positions mode and no record has the position: the code takes the gap exit. -/
def IsGap : Prop := (lvOf m a).mode = modePositions ∧ hitOf m a = lenOf m a
instance : Decidable (IsGap m a) := by unfold IsGap; infer_instance
/-- A record is found (fields mode, or positions mode and the scan stops at a record). -/
def HasRec : Prop := IsF m a ∧ ¬IsGap m a
instance : Decidable (HasRec m a) := by unfold HasRec; infer_instance
@[irreducible] def nodesOf : Nat := if HasRec m a then ctxNodes m a.ctx else 0
@[irreducible] def frOf : Nat := fldsOf m a + 32 * (elemOf m a + ridxOf m a)
@[irreducible] def moOf : Nat := if HasRec m a then u64At m (frOf m a + 8) else 0
@[irreducible] def fnodeOf : Nat := if HasRec m a then u64At m (frOf m a) else 0
@[irreducible] def nodeOf : Nat := if IsF m a then nodesOf m a + 72 * fnodeOf m a else (lvOf m a).a
@[irreducible] def sp0Of : Nat :=
  if (lvOf m a).mode = modeFixed then (lvOf m a).b + idxOf m a * (lvOf m a).c
  else if (lvOf m a).mode = modeVariable then endOf m a else (lvOf m a).b + moOf m a
@[irreducible] def sbOf : Nat :=
  if (lvOf m a).mode = modeFixed then (lvOf m a).b + idxOf m a * (lvOf m a).c
  else if (lvOf m a).mode = modeVariable then endOf m a else (lvOf m a).b
@[irreducible] def sformOf : Nat := if (lvOf m a).mode = modeVariable then formNested else formPlace

theorem lvOf_eq : lvOf m a = levelAt m a.level := by unfold lvOf; rfl
theorem idxOf_eq : idxOf m a = u64At m a.index := by unfold idxOf; rfl

end

def pubOf (e : Env) (m : Bytes) (a : Args) : Pub :=
  ⟨e.cpu.reg 2, idxOf m a, (lvOf m a).mode, (lvOf m a).a, (lvOf m a).b, (lvOf m a).c, (lvOf m a).walkI,
    (lvOf m a).walkV, i0Of m a, v0Of m a, vsOf m a, lenOf m a, hitOf m a, psOf m a, ridxOf m a, elemOf m a,
    fldsOf m a, nodesOf m a, moOf m a, fnodeOf m a,
    nodeOf m a, sp0Of m a, sbOf m a, sformOf m a,
    if IsGap m a then vpZero else vpOf m a.ctx (nodeOf m a) (sp0Of m a % 2 ^ 64) (sformOf m a)⟩

/-! ## Load side conditions -/

/-- A u64 that the code may load: aligned, below 2^64, and readable. -/
structure ReadOk (m : Bytes) (a : Args) (x : Nat) : Prop where
  al : x % 8 = 0
  fit : x + 8 ≤ 2 ^ 64
  rd : ∀ i < 8, readable m a (ofN (x + i))

/-- The side conditions of the loads on the path of `P`. -/
structure Safe (m : Bytes) (a : Args) (P : Pub) : Prop where
  /-- Variable mode: every header the walk reads. -/
  walk : P.mode = modeVariable → ∀ x ∈ P.vs, ReadOk m a x
  /-- Fields mode: `level.a`'s element word, the `Ctx` words, the field record. -/
  elem : P.mode ≠ modeFixed → P.mode ≠ modeVariable → ReadOk m a (P.la + 16)
  ctx8 : P.mode ≠ modeFixed → P.mode ≠ modeVariable → ReadOk m a (a.ctx + 8)
  /-- Positions mode: the field count word of `level.a`, the table end, and every `flags` word read. -/
  len : P.mode = modePositions → ReadOk m a (P.la + 8)
  posEnd : P.mode = modePositions → P.flds + 32 * (P.elem + P.len) < 2 ^ 64
  scan : P.mode = modePositions → ∀ r ∈ P.ps, ReadOk m a (r + 24)
  /-- The record's words and `ctx.nodes`: not read in the gap case. -/
  ctx0 : P.mode ≠ modeFixed → P.mode ≠ modeVariable → ¬(P.mode = modePositions ∧ P.hit = P.len) →
    ReadOk m a a.ctx
  fld0 : P.mode ≠ modeFixed → P.mode ≠ modeVariable → ¬(P.mode = modePositions ∧ P.hit = P.len) →
    ReadOk m a (P.flds + 32 * (P.elem + P.ridx))
  fld8 : P.mode ≠ modeFixed → P.mode ≠ modeVariable → ¬(P.mode = modePositions ∧ P.hit = P.len) →
    ReadOk m a (P.flds + 32 * (P.elem + P.ridx) + 8)

/-- The entry assumptions of one run with public values `P`. -/
structure Good (base : Addr) (e : Env) (m : Bytes) (a : Args) (P : Pub) : Prop where
  base : e.base = base
  ent : entry m a
  adm : Adm e m a
  pub : pubOf e m a = P
  safe : Safe m a P

/-! ## Blocks with public accesses -/

/-- A block of at most `c` instructions whose accesses and count depend only on `base`,
`a` and `P`; views and stores may depend on the entry. -/
def RunG (base : Addr) (a : Args) (P : Pub) (N : Nat) (W : Env → Bytes → List (Addr × Addr))
    (R : Env → Bytes → Regs) (N' : Nat) (W' : Env → Bytes → List (Addr × Addr)) (R' : Env → Bytes → Regs)
    (c : Nat) : Prop :=
  ∃ A n, n ≤ c ∧ ∀ e m, Good base e m a P →
    Run Tr base e.cpu N (W e m) (R e m) N' (W' e m) (R' e m) A n ∧ ∀ x ∈ A, Q e m a x

section
variable {base : Addr} {a : Args} {P : Pub}

theorem RunG.of {N N' : Nat} {W W' : Env → Bytes → List (Addr × Addr)} {R R' : Env → Bytes → Regs}
    {A : List Access} {n c : Nat} (h : ∀ e m, Good base e m a P →
      Run Tr base e.cpu N (W e m) (R e m) N' (W' e m) (R' e m) A n ∧ ∀ x ∈ A, Q e m a x) (hn : n ≤ c) :
    RunG base a P N W R N' W' R' c := ⟨A, n, hn, h⟩

theorem RunG.trans {N N1 N2 : Nat} {W W1 W2 : Env → Bytes → List (Addr × Addr)} {R R1 R2 : Env → Bytes → Regs}
    {c1 c2 : Nat} (h1 : RunG base a P N W R N1 W1 R1 c1) (h2 : RunG base a P N1 W1 R1 N2 W2 R2 c2) :
    RunG base a P N W R N2 W2 R2 (c1 + c2) := by
  obtain ⟨A1, n1, l1, r1⟩ := h1
  obtain ⟨A2, n2, l2, r2⟩ := h2
  refine ⟨A1 ++ A2, n1 + n2, by omega, fun e m g => ⟨(r1 e m g).1.trans (r2 e m g).1, ?_⟩⟩
  intro x hx
  rcases List.mem_append.mp hx with h | h
  · exact (r1 e m g).2 x h
  · exact (r2 e m g).2 x h

theorem RunG.mono {N N' : Nat} {W W' : Env → Bytes → List (Addr × Addr)} {R R' : Env → Bytes → Regs} {c c' : Nat}
    (h : RunG base a P N W R N' W' R' c) (hc : c ≤ c') : RunG base a P N W R N' W' R' c' := by
  obtain ⟨A, n, l, r⟩ := h
  exact ⟨A, n, by omega, r⟩

theorem RunG.weaken {N N' : Nat} {W W' : Env → Bytes → List (Addr × Addr)} {R R1 R2 : Env → Bytes → Regs} {c : Nat}
    (h : RunG base a P N W R N' W' R1 c) (hw : ∀ e m x v, R2 e m x = some v → R1 e m x = some v) :
    RunG base a P N W R N' W' R2 c := by
  obtain ⟨A, n, l, r⟩ := h
  exact ⟨A, n, l, fun e m g => ⟨(r e m g).1.weaken (hw e m), (r e m g).2⟩⟩

theorem RunG.strengthen {N N' : Nat} {W W' : Env → Bytes → List (Addr × Addr)} {R R1 R' : Env → Bytes → Regs}
    {c : Nat} (h : RunG base a P N W R1 N' W' R' c) (hw : ∀ e m x v, R1 e m x = some v → R e m x = some v) :
    RunG base a P N W R N' W' R' c := by
  obtain ⟨A, n, l, r⟩ := h
  exact ⟨A, n, l, fun e m g => ⟨(r e m g).1.strengthen (hw e m), (r e m g).2⟩⟩

theorem RunG.congrW {N N' : Nat} {W W1 W2 : Env → Bytes → List (Addr × Addr)} {R R' : Env → Bytes → Regs} {c : Nat}
    (h : RunG base a P N W R N' W1 R' c) (hw : W1 = W2) : RunG base a P N W R N' W2 R' c := by
  subst hw; exact h

/-- One instruction whose accesses are fixed and checked. -/
theorem RunG.one {N N' : Nat} {W W' : Env → Bytes → List (Addr × Addr)} {R R' : Env → Bytes → Regs}
    {A : List Access} (h : ∀ e m, Good base e m a P →
      Run Tr base e.cpu N (W e m) (R e m) N' (W' e m) (R' e m) A 1 ∧ ∀ x ∈ A, Q e m a x) :
    RunG base a P N W R N' W' R' 1 := ⟨A, 1, le_refl _, h⟩

end

/-! ## Loads and stores -/

theorem fetchQ {e : Env} {m : Bytes} {a : Args} (ad : Addr) (k : Nat) : Q e m a (.fetch ad k) :=
  Footprint.ok_fetch ad k

/-- The side conditions of a load of a readable u64 after stores away from it. -/
theorem ldOk {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P) {x : Nat}
    (h : ReadOk m a x) {W : List (Addr × Addr)} (hW : Away W (ofN x)) {ad : Addr} (hd : ad = ofN x) :
    ad.toNat % 8 = 0 ∧ e.cpu.mem.canRead ad 8 = true ∧
      (writes e.cpu.mem W).read64 ad = ofN (u64At m x) ∧ Q e m a (.read ad .double) := by
  subst hd
  have fit := h.fit
  refine ⟨by rw [toNat_of (by omega)]; exact h.al, ?_, ?_, ?_⟩
  · apply Ssz.RISCV64.Mem.canRead_from
    intro i hi
    rw [← BitVec.ofNat_add]
    exact g.adm.readPerm _ (h.rd i hi)
  · rw [Ssz.RISCV64.Mem.writes_read64_outside _ _ _ hW]
    exact read64_u64 g.adm.memory x
  · apply Footprint.ok_read
    intro i hi _ _
    left; rw [← BitVec.ofNat_add]; exact h.rd i hi

/-- A readable byte is not a stack byte. -/
theorem notStack {e : Env} {m : Bytes} {a : Args} (adm : Adm e m a) {p : Addr} (h : readable m a p) :
    ¬Machine.stack bound e p := fun hs => (adm.stackApart p hs).2.1 h

/-- The stores of the frame (ENTER and the slot) lie in the stack region. -/
def InFrame (sp : Addr) (W : List (Addr × Addr)) : Prop :=
  ∀ w ∈ W, ∃ j, 8 ≤ j ∧ j ≤ 128 ∧ w.1 = sp - ofN j

theorem InFrame.append {sp : Addr} {W1 W2 : List (Addr × Addr)} (h1 : InFrame sp W1) (h2 : InFrame sp W2) :
    InFrame sp (W1 ++ W2) := by
  intro w hw
  rcases List.mem_append.mp hw with h | h
  · exact h1 w h
  · exact h2 w h

/-- A readable u64 is away from every frame store. -/
theorem away_frame {e : Env} {m : Bytes} {a : Args} (adm : Adm e m a) {x : Nat} (h : ReadOk m a x)
    {W : List (Addr × Addr)} (hW : InFrame (e.cpu.reg 2) W) : Away W (ofN x) := by
  intro w hw i hi
  obtain ⟨j, hj8, hj, hwj⟩ := hW w hw
  have ns := notStack adm (h.rd i hi)
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; unfold bound at this; omega
  rw [hwj, ← BitVec.ofNat_add]
  unfold Machine.stack bound at ns
  generalize e.cpu.reg 2 = sp at ns big
  by_contra hc
  apply ns
  bv_omega

end Ssz.RISCV64.ssz_child_level
