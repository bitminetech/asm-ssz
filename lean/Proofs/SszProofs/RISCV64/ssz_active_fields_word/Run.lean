import SszProofs.RISCV64.MachineL
import SszProofs.RISCV64.FrameMacros
import SszProofs.RISCV64.Footprint
import SszProofs.RISCV64.ContractBridge

/-! A copy of `ssz_encode_value/Run.lean` (generic runs with a register view and a memory predicate),
without its import of the encode contract. Runs of `ssz_active_fields_word` code with a register view and a memory predicate.

`St base m0 N R M s`: `s` is at image offset `N`, keeps the authority of the entry memory
`m0`, every register with `R x = some v` holds `v`, and its memory satisfies `M`. The
memory is a predicate, not a list of stores, because a recursive call changes it.

`Run base m0 N R M N' R' M' A n cs`: from every such state the code runs `n` instructions
at call depth 0 with the accesses `A` and the calls `cs` to a state at `N'` with view `R'`
and memory predicate `M'`. -/

namespace Ssz.RISCV64.ssz_active_fields_word.E

open Crypto.RISCV64
open Ssz.RISCV64 (Op localAt)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Seg (Seg Done)

abbrev Regs := Reg → Option Addr

local notation "ofN" => BitVec.ofNat 64

structure St (base : Addr) (m0 : Memory) (N : Nat) (R : Regs) (M : Memory → Prop) (s : CPU) : Prop where
  pc : s.pc = base + ofN N
  auth : Auth m0 s.mem
  known : ∀ x v, R x = some v → s.reg x = v
  mem : M s.mem

def Run (base : Addr) (m0 : Memory) (N : Nat) (R : Regs) (M : Memory → Prop) (N' : Nat) (R' : Regs)
    (M' : Memory → Prop) (A : List Access) (n : Nat) (cs : List String) : Prop :=
  Placed base m0 → ∀ s, St base m0 N R M s → ∃ t, Seg base m0 s 0 t 0 A n cs ∧ St base m0 N' R' M' t

section
variable {base : Addr} {m0 : Memory}

theorem Run.trans {N N1 N2 : Nat} {R R1 R2 : Regs} {M M1 M2 : Memory → Prop} {A1 A2 : List Access}
    {n1 n2 : Nat} {c1 c2 : List String} (h1 : Run base m0 N R M N1 R1 M1 A1 n1 c1)
    (h2 : Run base m0 N1 R1 M1 N2 R2 M2 A2 n2 c2) : Run base m0 N R M N2 R2 M2 (A1 ++ A2) (n1 + n2) (c1 ++ c2) := by
  intro pl s st
  obtain ⟨t, g, st1⟩ := h1 pl s st
  obtain ⟨u, g2, st2⟩ := h2 pl t st1
  exact ⟨u, g.trans g2, st2⟩

theorem Run.refl (N : Nat) (R : Regs) (M : Memory → Prop) : Run base m0 N R M N R M [] 0 [] :=
  fun _ s st => ⟨s, Seg.refl 0 st.auth, st⟩

theorem Run.mono {N N' : Nat} {R R1 R2 R0 : Regs} {M M1 M2 M0 : Memory → Prop} {A : List Access} {n : Nat}
    {cs : List String} (h : Run base m0 N R1 M1 N' R2 M2 A n cs)
    (hR : ∀ x v, R1 x = some v → R x = some v) (hM : ∀ mem, M mem → M1 mem)
    (hR' : ∀ x v, R0 x = some v → R2 x = some v) (hM' : ∀ mem, M2 mem → M0 mem) :
    Run base m0 N R M N' R0 M0 A n cs := by
  intro pl s st
  obtain ⟨t, g, st1⟩ := h pl s ⟨st.pc, st.auth, fun x v hx => st.known x v (hR x v hx), hM _ st.mem⟩
  exact ⟨t, g, ⟨st1.pc, st1.auth, fun x v hx => st1.known x v (hR' x v hx), hM' _ st1.mem⟩⟩

theorem Run.cast {N N' : Nat} {R R' : Regs} {M M' : Memory → Prop} {A A' : List Access} {n n' : Nat}
    {cs cs' : List String} (h : Run base m0 N R M N' R' M' A n cs) (hA : A = A') (hn : n = n') (hc : cs = cs') :
    Run base m0 N R M N' R' M' A' n' cs' := by
  subst hA hn hc; exact h

/-- Case split on a fact of the state: two runs with the same trace. -/
theorem Run.cases {N N' : Nat} {R R' : Regs} {M M' : Memory → Prop} {A : List Access} {n : Nat}
    {cs : List String} (P : Prop) (h1 : P → Run base m0 N R M N' R' M' A n cs)
    (h2 : ¬P → Run base m0 N R M N' R' M' A n cs) : Run base m0 N R M N' R' M' A n cs := by
  by_cases hp : P
  · exact h1 hp
  · exact h2 hp

theorem St.listed {N : Nat} {R : Regs} {M : Memory → Prop} {s : CPU} {op : Op}
    (st : St base m0 N R M s) (hN : N < 2 ^ 64) (listed : localAt N = some op) :
    localAt (s.pc - base).toNat = some op := by
  rw [st.pc, Ssz.RISCV64.Ops.off_toNat base hN]; exact listed

theorem span_lt (pl : Placed base m0) : imageSpan < 2 ^ 64 := by
  have := Ssz.RISCV64.Ops.span_small pl; omega

/-! ## One plain instruction -/

/-- Every plain instruction: its data accesses `D` (fixed by the view and the memory), their
permissions in `m0`, and its effect. -/
theorem plain {op : Op} {N k T : Nat} {R R' : Regs} {M M' : Memory → Prop} {D : List Access}
    (listed : localAt N = some op) (hN : N + k ≤ imageSpan) (even : N % 2 = 0) (hw : op.width = k)
    (pk : op.kind = .plain)
    (hacc : ∀ s : CPU, (∀ x v, R x = some v → s.reg x = v) → M s.mem → op.dataAccesses s = D)
    (hperm : D.all (Access.permitted m0) = true)
    (hstep : ∀ s : CPU, s.pc = base + ofN N → (∀ x v, R x = some v → s.reg x = v) → M s.mem →
      (op.step s).pc = base + ofN T ∧ (∀ x v, R' x = some v → (op.step s).reg x = v) ∧ M' (op.step s).mem) :
    Run base m0 N R M T R' M' (.fetch (base + ofN N) k :: D) 1 [] := by
  intro pl s st
  have e : op.accesses s = .fetch (base + ofN N) k :: D := by
    rw [Op.accesses, hw, st.pc, hacc s st.known st.mem]
  have g := Seg.plain (base := base) 0 st.auth (st.listed (by have := span_lt pl; omega) listed)
    (by rw [e]; simp only [List.all_cons, Ssz.RISCV64.Ops.fetch_ok pl hN even, hperm, Bool.and_self]) pk
  rw [e] at g
  obtain ⟨hpc, hk, hm⟩ := hstep s st.pc st.known st.mem
  exact ⟨_, g, ⟨hpc, g.auth, hk, hm⟩⟩

/-- The view after a register write. -/
theorem known_put {R : Regs} {s : CPU} {k : Nat} {dst : Reg} {val : Addr} (hd0 : dst ≠ 0)
    (hs : ∀ x v, R x = some v → s.reg x = v) :
    ∀ x v, Function.update R dst (some val) x = some v → ((s.advance k).put dst val).reg x = v := by
  intro x v hx
  rw [reg_put, reg_advance]
  by_cases e1 : x = dst
  · subst e1; simp at hx; subst hx; rw [if_neg hd0, if_pos rfl]
  · rw [Function.update_of_ne e1] at hx
    have := hs x v hx
    by_cases e0 : x = 0
    · subst e0; simp [CPU.reg] at this; rw [if_pos rfl]; exact this
    · rw [if_neg e0, if_neg e1, this]

/-- A register instruction: one register gets a known value. -/
theorem pure {op : Op} {N k : Nat} {R : Regs} {M : Memory → Prop} {dst : Reg} {val : Addr}
    (listed : localAt N = some op) (hN : N + k ≤ imageSpan) (even : N % 2 = 0) (hw : op.width = k)
    (hdata : ∀ s, op.dataAccesses s = []) (pk : op.kind = .plain) (hd0 : dst ≠ 0)
    (hstep : ∀ s : CPU, s.pc = base + ofN N → (∀ x v, R x = some v → s.reg x = v) →
      op.step s = (s.advance k).put dst val) :
    Run base m0 N R M (N + k) (Function.update R dst (some val)) M [.fetch (base + ofN N) k] 1 [] :=
  plain listed hN even hw pk (fun s _ _ => hdata s) rfl fun s pc hs hm => by
    rw [hstep s pc hs]
    exact ⟨by simp [pc, Ssz.RISCV64.Ops.pc_add], known_put hd0 hs, hm⟩

/-- A control instruction: only the pc changes. -/
theorem control {op : Op} {N k T : Nat} {R : Regs} {M : Memory → Prop}
    (listed : localAt N = some op) (hN : N + k ≤ imageSpan) (even : N % 2 = 0) (hw : op.width = k)
    (hdata : ∀ s, op.dataAccesses s = []) (pk : op.kind = .plain)
    (hstep : ∀ s : CPU, s.pc = base + ofN N → (∀ x v, R x = some v → s.reg x = v) →
      (op.step s).pc = base + ofN T ∧ (op.step s).regs = s.regs ∧ (op.step s).mem = s.mem) :
    Run base m0 N R M T R M [.fetch (base + ofN N) k] 1 [] :=
  plain listed hN even hw pk (fun s _ _ => hdata s) rfl fun s pc hs hm => by
    obtain ⟨hpc, hregs, hmem⟩ := hstep s pc hs
    have hr : ∀ x, (op.step s).reg x = s.reg x := fun x => by simp only [CPU.reg, hregs]
    exact ⟨hpc, fun x v hx => by rw [hr, hs x v hx], by rw [hmem]; exact hm⟩

/-! ## Register instructions -/

variable {N k : Nat} {R : Regs} {M : Memory → Prop}

theorem addi {dst src : Reg} {imm v val : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.addi dst src imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hv : R src = some v) (he : v + imm = val) :
    Run base m0 N R M (N + k) (Function.update R dst (some val)) M [.fetch (base + ofN N) k] 1 [] :=
  pure listed hN even rfl (fun _ => rfl) rfl hd0 fun s _ hs => by
    show (s.advance k).put dst (s.reg src + imm) = _; rw [hs src v hv, he]

theorem li {dst : Reg} {imm : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.addi dst 0 imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) :
    Run base m0 N R M (N + k) (Function.update R dst (some imm)) M [.fetch (base + ofN N) k] 1 [] :=
  pure listed hN even rfl (fun _ => rfl) rfl hd0 fun s _ _ => by
    show (s.advance k).put dst (s.reg 0 + imm) = _; simp [CPU.reg]

theorem add {dst x y : Reg} {vx vy val : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.add dst x y, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hx : R x = some vx) (hy : R y = some vy) (he : vx + vy = val) :
    Run base m0 N R M (N + k) (Function.update R dst (some val)) M [.fetch (base + ofN N) k] 1 [] :=
  pure listed hN even rfl (fun _ => rfl) rfl hd0 fun s _ hs => by
    show (s.advance k).put dst (s.reg x + s.reg y) = _; rw [hs x vx hx, hs y vy hy, he]

theorem mv {dst y : Reg} {vy : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.add dst 0 y, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hy : R y = some vy) :
    Run base m0 N R M (N + k) (Function.update R dst (some vy)) M [.fetch (base + ofN N) k] 1 [] :=
  pure listed hN even rfl (fun _ => rfl) rfl hd0 fun s _ hs => by
    show (s.advance k).put dst (s.reg 0 + s.reg y) = _
    rw [hs y vy hy]; simp [CPU.reg]

theorem sub {dst x y : Reg} {vx vy val : Addr}
    (listed : localAt N = some (.base (.sub dst x y))) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hx : R x = some vx) (hy : R y = some vy) (he : vx - vy = val) :
    Run base m0 N R M (N + 4) (Function.update R dst (some val)) M [.fetch (base + ofN N) 4] 1 [] :=
  pure listed hN even rfl (fun _ => rfl) rfl hd0 fun s _ hs => by
    show (s.advance 4).put dst (s.reg x - s.reg y) = _; rw [hs x vx hx, hs y vy hy, he]

theorem orR {dst x y : Reg} {vx vy val : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.or dst x y, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hx : R x = some vx) (hy : R y = some vy) (he : (vx ||| vy) = val) :
    Run base m0 N R M (N + k) (Function.update R dst (some val)) M [.fetch (base + ofN N) k] 1 [] :=
  pure listed hN even rfl (fun _ => rfl) rfl hd0 fun s _ hs => by
    show (s.advance k).put dst (s.reg x ||| s.reg y) = _; rw [hs x vx hx, hs y vy hy, he]

theorem andi {dst x : Reg} {imm vx val : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.andi dst x imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hx : R x = some vx) (he : (vx &&& imm) = val) :
    Run base m0 N R M (N + k) (Function.update R dst (some val)) M [.fetch (base + ofN N) k] 1 [] :=
  pure listed hN even rfl (fun _ => rfl) rfl hd0 fun s _ hs => by
    show (s.advance k).put dst (s.reg x &&& imm) = _; rw [hs x vx hx, he]

theorem slli {dst x : Reg} {c : BitVec 6} {vx val : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.slli dst x c, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hx : R x = some vx) (he : vx <<< c.toNat = val) :
    Run base m0 N R M (N + k) (Function.update R dst (some val)) M [.fetch (base + ofN N) k] 1 [] :=
  pure listed hN even rfl (fun _ => rfl) rfl hd0 fun s _ hs => by
    show (s.advance k).put dst (s.reg x <<< c.toNat) = _; rw [hs x vx hx, he]

theorem srli {dst x : Reg} {c : BitVec 6} {vx val : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.srli dst x c, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hx : R x = some vx) (he : vx >>> c.toNat = val) :
    Run base m0 N R M (N + k) (Function.update R dst (some val)) M [.fetch (base + ofN N) k] 1 [] :=
  pure listed hN even rfl (fun _ => rfl) rfl hd0 fun s _ hs => by
    show (s.advance k).put dst (s.reg x >>> c.toNat) = _; rw [hs x vx hx, he]

theorem sll {dst x y : Reg} {vx vy val : Addr}
    (listed : localAt N = some (.alu .sll dst x y)) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hx : R x = some vx) (hy : R y = some vy)
    (he : vx <<< (vy.setWidth 6).toNat = val) :
    Run base m0 N R M (N + 4) (Function.update R dst (some val)) M [.fetch (base + ofN N) 4] 1 [] :=
  pure listed hN even rfl (fun _ => rfl) rfl hd0 fun s _ hs => by
    show (s.advance 4).put dst (s.reg x <<< ((s.reg y).setWidth 6).toNat) = _; rw [hs x vx hx, hs y vy hy, he]

theorem mul {dst x y : Reg} {vx vy val : Addr}
    (listed : localAt N = some (.mul false dst x y)) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hx : R x = some vx) (hy : R y = some vy)
    (he : ofN (vx.toNat * vy.toNat) = val) :
    Run base m0 N R M (N + 4) (Function.update R dst (some val)) M [.fetch (base + ofN N) 4] 1 [] :=
  pure listed hN even rfl (fun _ => rfl) rfl hd0 fun s _ hs => by
    show (s.advance 4).put dst (ofN (if false = true then (s.reg x).toNat * (s.reg y).toNat / 2 ^ 64
      else (s.reg x).toNat * (s.reg y).toNat)) = _
    rw [hs x vx hx, hs y vy hy, ← he]; rfl

/-! ## Control -/

theorem pc_imm (base : Addr) {N T : Nat} {imm : Addr} (h : ofN N + imm = ofN T) :
    base + ofN N + imm = base + ofN T := by
  rw [BitVec.add_assoc, h]

theorem brT {c : Branch} {x y : Reg} {imm vx vy : Addr} {T : Nat}
    (listed : localAt N = some (.base (.scalar ⟨.branch c x y imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hx : R x = some vx) (hy : R y = some vy) (taken : c.taken vx vy = true)
    (ht : ofN N + imm = ofN T) :
    Run base m0 N R M T R M [.fetch (base + ofN N) k] 1 [] :=
  control listed hN even rfl (fun _ => rfl) rfl fun s pc hs => by
    have e : (Op.base (.scalar ⟨.branch c x y imm, k⟩)).step s = { s with pc := s.pc + imm } := by
      show (if c.taken (s.reg x) (s.reg y) then _ else _) = _
      rw [hs x vx hx, hs y vy hy, if_pos taken]
    rw [e, pc]; exact ⟨pc_imm base ht, rfl, rfl⟩

theorem brF {c : Branch} {x y : Reg} {imm vx vy : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.branch c x y imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hx : R x = some vx) (hy : R y = some vy) (nt : c.taken vx vy = false) :
    Run base m0 N R M (N + k) R M [.fetch (base + ofN N) k] 1 [] :=
  control listed hN even rfl (fun _ => rfl) rfl fun s pc hs => by
    have e : (Op.base (.scalar ⟨.branch c x y imm, k⟩)).step s = s.advance k := by
      show (if c.taken (s.reg x) (s.reg y) then _ else _) = _
      rw [hs x vx hx, hs y vy hy, if_neg (by rw [nt]; decide)]
    rw [e]; exact ⟨by rw [pc_advance, pc, Ssz.RISCV64.Ops.pc_add], rfl, rfl⟩

theorem jump {imm : Addr} {T : Nat}
    (listed : localAt N = some (.base (.scalar ⟨.jump imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (ht : ofN N + imm = ofN T) :
    Run base m0 N R M T R M [.fetch (base + ofN N) k] 1 [] :=
  control listed hN even rfl (fun _ => rfl) rfl fun s pc _ => by
    show s.pc + imm = _ ∧ _
    rw [pc]; exact ⟨pc_imm base ht, rfl, rfl⟩

/-! ## Memory -/

theorem permR {a : Addr} {w : Width} (al : a.toNat % w.bytes = 0) (cr : m0.canRead a w.bytes = true) :
    [Access.read a w].all (Access.permitted m0) = true := by
  simp [Access.permitted, al, cr]

theorem permW {a : Addr} {w : Width} (al : a.toNat % w.bytes = 0) (cw : m0.canWrite a w.bytes = true) :
    [Access.write a w].all (Access.permitted m0) = true := by
  simp [Access.permitted, al, cw]

/-- `ld dst, imm(b)`: the value comes from the memory predicate. -/
theorem ld {dst b : Reg} {imm vb val : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.load .double dst b imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hb : R b = some vb)
    (al : (vb + imm).toNat % 8 = 0) (cr : m0.canRead (vb + imm) 8 = true)
    (rv : ∀ mem, M mem → mem.read64 (vb + imm) = val) :
    Run base m0 N R M (N + k) (Function.update R dst (some val)) M
      [.fetch (base + ofN N) k, .read (vb + imm) .double] 1 [] :=
  plain listed hN even rfl rfl (fun s hs _ => by show [Access.read (s.reg b + imm) _] = _; rw [hs b vb hb])
    (permR al cr) fun s pc hs hm => by
      have e : (Op.base (.scalar ⟨.load .double dst b imm, k⟩)).step s = (s.advance k).put dst val := by
        show (s.advance k).put dst (Width.load .double s.mem (s.reg b + imm)) = _
        rw [hs b vb hb]; exact congrArg _ (rv _ hm)
      rw [e]
      exact ⟨by simp [pc, Ssz.RISCV64.Ops.pc_add], known_put hd0 hs, hm⟩

/-- `lbu dst, imm(b)`. -/
theorem lbu {dst b : Reg} {imm vb val : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.load .byte dst b imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hb : R b = some vb) (cr : m0.canRead (vb + imm) 1 = true)
    (rv : ∀ mem, M mem → (mem.read8 (vb + imm)).zeroExtend 64 = val) :
    Run base m0 N R M (N + k) (Function.update R dst (some val)) M
      [.fetch (base + ofN N) k, .read (vb + imm) .byte] 1 [] :=
  plain listed hN even rfl rfl (fun s hs _ => by show [Access.read (s.reg b + imm) _] = _; rw [hs b vb hb])
    (permR (Nat.mod_one _) cr) fun s pc hs hm => by
      have e : (Op.base (.scalar ⟨.load .byte dst b imm, k⟩)).step s = (s.advance k).put dst val := by
        show (s.advance k).put dst (Width.load .byte s.mem (s.reg b + imm)) = _
        rw [hs b vb hb]; exact congrArg _ (rv _ hm)
      rw [e]
      exact ⟨by simp [pc, Ssz.RISCV64.Ops.pc_add], known_put hd0 hs, hm⟩

/-- `sd r, imm(b)`: the memory predicate after the store. -/
theorem sd {r b : Reg} {imm vb vr : Addr} {M' : Memory → Prop}
    (listed : localAt N = some (.base (.scalar ⟨.store .double r b imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hb : R b = some vb) (hr : R r = some vr)
    (al : (vb + imm).toNat % 8 = 0) (cw : m0.canWrite (vb + imm) 8 = true)
    (hm : ∀ mem, M mem → M' (mem.write64 (vb + imm) vr)) :
    Run base m0 N R M (N + k) R M' [.fetch (base + ofN N) k, .write (vb + imm) .double] 1 [] :=
  plain listed hN even rfl rfl (fun s hs _ => by show [Access.write (s.reg b + imm) _] = _; rw [hs b vb hb])
    (permW al cw) fun s pc hs hmem => by
      have e : (Op.base (.scalar ⟨.store .double r b imm, k⟩)).step s = (s.advance k).write (s.mem.write64 (vb + imm) vr) := by
        show (s.advance k).write (Width.store .double s.mem (s.reg b + imm) (s.reg r)) = _
        rw [hs b vb hb, hs r vr hr]; rfl
      rw [e]
      exact ⟨by simp [pc, Ssz.RISCV64.Ops.pc_add], fun x v hx => by simp [hs x v hx], hm _ hmem⟩

/-- `sd zero, imm(b)`. -/
theorem sdZ {b : Reg} {imm vb : Addr} {M' : Memory → Prop}
    (listed : localAt N = some (.base (.scalar ⟨.store .double 0 b imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hb : R b = some vb)
    (al : (vb + imm).toNat % 8 = 0) (cw : m0.canWrite (vb + imm) 8 = true)
    (hm : ∀ mem, M mem → M' (mem.write64 (vb + imm) 0)) :
    Run base m0 N R M (N + k) R M' [.fetch (base + ofN N) k, .write (vb + imm) .double] 1 [] :=
  plain listed hN even rfl rfl (fun s hs _ => by show [Access.write (s.reg b + imm) _] = _; rw [hs b vb hb])
    (permW al cw) fun s pc hs hmem => by
      have e : (Op.base (.scalar ⟨.store .double 0 b imm, k⟩)).step s = (s.advance k).write (s.mem.write64 (vb + imm) 0) := by
        show (s.advance k).write (Width.store .double s.mem (s.reg b + imm) (s.reg 0)) = _
        rw [hs b vb hb, reg_zero]; rfl
      rw [e]
      exact ⟨by simp [pc, Ssz.RISCV64.Ops.pc_add], fun x v hx => by simp [hs x v hx], hm _ hmem⟩

/-- `sb r, imm(b)`. -/
theorem sb {r b : Reg} {imm vb vr : Addr} {M' : Memory → Prop}
    (listed : localAt N = some (.base (.scalar ⟨.store .byte r b imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hb : R b = some vb) (hr : R r = some vr) (cw : m0.canWrite (vb + imm) 1 = true)
    (hm : ∀ mem, M mem → M' (mem.write8 (vb + imm) (vr.setWidth 8))) :
    Run base m0 N R M (N + k) R M' [.fetch (base + ofN N) k, .write (vb + imm) .byte] 1 [] :=
  plain listed hN even rfl rfl (fun s hs _ => by show [Access.write (s.reg b + imm) _] = _; rw [hs b vb hb])
    (permW (Nat.mod_one _) cw) fun s pc hs hmem => by
      have e : (Op.base (.scalar ⟨.store .byte r b imm, k⟩)).step s = (s.advance k).write (s.mem.write8 (vb + imm) (vr.setWidth 8)) := by
        show (s.advance k).write (Width.store .byte s.mem (s.reg b + imm) (s.reg r)) = _
        rw [hs b vb hb, hs r vr hr]; rfl
      rw [e]
      exact ⟨by simp [pc, Ssz.RISCV64.Ops.pc_add], fun x v hx => by simp [hs x v hx], hm _ hmem⟩

end

end Ssz.RISCV64.ssz_active_fields_word.E
