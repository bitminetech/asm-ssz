import SszProofs.RISCV64.Mem

/-! Runs of straight code with a known register view and a known list of stores,
for `ssz_value_level` and `ssz_child_level`.

`St Tr base c0 N W R s`: `s` is at image offset `N`; its memory is the entry memory
`c0.mem` after the 64-bit stores `W`; its authority is that of `c0.mem`; every
register `x` with `Tr x = false` holds its entry value; and every register with
`R x = some v` holds `v`.

`Run Tr base c0 N W R N' W' R' A n`: from every such state the code runs `n`
instructions at call depth 0 with the accesses `A` and no call to a state at `N'`
with stores `W'` and view `R'`. -/

namespace Ssz.RISCV64.VL

open Crypto.RISCV64
open Ssz.RISCV64 (Op localAt)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.Mem (writes)

abbrev Regs := Reg → Option Addr

structure St (Tr : Reg → Bool) (base : Addr) (c0 : CPU) (N : Nat) (W : List (Addr × Addr)) (R : Regs)
    (s : CPU) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 N
  mem : s.mem = writes c0.mem W
  auth : Auth c0.mem s.mem
  frame : ∀ x, Tr x = false → s.reg x = c0.reg x
  known : ∀ x v, R x = some v → s.reg x = v

def Run (Tr : Reg → Bool) (base : Addr) (c0 : CPU) (N : Nat) (W : List (Addr × Addr)) (R : Regs)
    (N' : Nat) (W' : List (Addr × Addr)) (R' : Regs) (A : List Access) (n : Nat) : Prop :=
  Placed base c0.mem → ∀ s, St Tr base c0 N W R s → ∃ t, Seg base c0.mem s 0 t 0 A n [] ∧ St Tr base c0 N' W' R' t

section
variable {Tr : Reg → Bool} {base : Addr} {c0 : CPU}

theorem Run.trans {N N1 N2 : Nat} {W W1 W2 : List (Addr × Addr)} {R R1 R2 : Regs} {A1 A2 : List Access}
    {n1 n2 : Nat} (h1 : Run Tr base c0 N W R N1 W1 R1 A1 n1) (h2 : Run Tr base c0 N1 W1 R1 N2 W2 R2 A2 n2) :
    Run Tr base c0 N W R N2 W2 R2 (A1 ++ A2) (n1 + n2) := by
  intro pl s st
  obtain ⟨t, g, st1⟩ := h1 pl s st
  obtain ⟨u, g2, st2⟩ := h2 pl t st1
  exact ⟨u, (g.trans g2).cast rfl rfl rfl, st2⟩

theorem Run.refl (N : Nat) (W : List (Addr × Addr)) (R : Regs) : Run Tr base c0 N W R N W R [] 0 :=
  fun _ s st => ⟨s, Seg.Seg.refl 0 st.auth, st⟩

/-- Forget part of the view. -/
theorem Run.weaken {N N' : Nat} {W W' : List (Addr × Addr)} {R R1 R2 : Regs} {A : List Access} {n : Nat}
    (h : Run Tr base c0 N W R N' W' R1 A n) (hw : ∀ x v, R2 x = some v → R1 x = some v) :
    Run Tr base c0 N W R N' W' R2 A n := by
  intro pl s st
  obtain ⟨t, g, st1⟩ := h pl s st
  exact ⟨t, g, ⟨st1.pc, st1.mem, st1.auth, st1.frame, fun x v hx => st1.known x v (hw x v hx)⟩⟩

/-- Start from a view that knows more. -/
theorem Run.strengthen {N N' : Nat} {W W' : List (Addr × Addr)} {R R1 R' : Regs} {A : List Access} {n : Nat}
    (h : Run Tr base c0 N W R1 N' W' R' A n) (hw : ∀ x v, R1 x = some v → R x = some v) :
    Run Tr base c0 N W R N' W' R' A n := by
  intro pl s st
  exact h pl s ⟨st.pc, st.mem, st.auth, st.frame, fun x v hx => st.known x v (hw x v hx)⟩

theorem Run.cast {N N' : Nat} {W W' : List (Addr × Addr)} {R R' : Regs} {A A' : List Access} {n n' : Nat}
    (h : Run Tr base c0 N W R N' W' R' A n) (hA : A = A') (hn : n = n') : Run Tr base c0 N W R N' W' R' A' n' := by
  subst hA hn; exact h

theorem Run.congrR {N N' : Nat} {W W' : List (Addr × Addr)} {R R' R'' : Regs} {A : List Access} {n : Nat}
    (h : Run Tr base c0 N W R N' W' R' A n) (hR : R' = R'') : Run Tr base c0 N W R N' W' R'' A n := by
  subst hR; exact h

theorem St.listed {N : Nat} {W : List (Addr × Addr)} {R : Regs} {s : CPU} {op : Op}
    (st : St Tr base c0 N W R s) (hN : N < 2 ^ 64) (listed : localAt N = some op) :
    localAt (s.pc - base).toNat = some op := by
  rw [st.pc, Ssz.RISCV64.Ops.off_toNat base hN]; exact listed

/-! ## One instruction -/

theorem span_lt {base : Addr} {m : Memory} (pl : Placed base m) : imageSpan < 2 ^ 64 := by
  have := Ssz.RISCV64.Ops.span_small pl; omega

/-- A register instruction: one register gets a known value. -/
theorem pure {op : Op} {N k : Nat} {W : List (Addr × Addr)} {R : Regs} {dst : Reg} {val : Addr}
    (listed : localAt N = some op) (hN : N + k ≤ imageSpan) (even : N % 2 = 0) (hw : op.width = k)
    (hdata : ∀ s, op.dataAccesses s = []) (plain : op.kind = .plain) (hd : Tr dst = true) (hd0 : dst ≠ 0)
    (hstep : ∀ s : CPU, (∀ x v, R x = some v → s.reg x = v) → op.step s = (s.advance k).put dst val) :
    Run Tr base c0 N W R (N + k) W (Function.update R dst (some val)) [.fetch (base + BitVec.ofNat 64 N) k] 1 := by
  intro pl s st
  have e : op.accesses s = [.fetch s.pc k] := by simp [Op.accesses, hw, hdata]
  have g := Seg.Seg.plain (base := base) 0 st.auth (st.listed (by have := span_lt pl; omega) listed)
    (by rw [e, st.pc]; simp [Ssz.RISCV64.Ops.fetch_ok pl hN even]) plain
  have au := g.auth
  rw [e, st.pc, hstep s st.known] at g
  rw [hstep s st.known] at au
  refine ⟨_, g, ⟨?_, ?_, au, ?_, ?_⟩⟩
  · simp [st.pc, Ssz.RISCV64.Ops.pc_add]
  · simp [st.mem]
  · intro x hx
    have h1 : x ≠ dst := by intro h; rw [h, hd] at hx; cases hx
    by_cases h0 : x = 0
    · subst h0; simp [CPU.reg]
    · rw [reg_put, if_neg h0, if_neg h1, reg_advance, st.frame x hx]
  · intro x v hx
    rw [reg_put, reg_advance]
    by_cases e1 : x = dst
    · subst e1; simp at hx; subst hx; rw [if_neg hd0, if_pos rfl]
    · rw [Function.update_of_ne e1] at hx
      have := st.known x v hx
      by_cases e0 : x = 0
      · subst e0; simp [CPU.reg] at this; rw [if_pos rfl]; exact this
      · rw [if_neg e0, if_neg e1, this]

/-- A control instruction: only the pc changes. -/
theorem control {op : Op} {N k T : Nat} {W : List (Addr × Addr)} {R : Regs}
    (listed : localAt N = some op) (hN : N + k ≤ imageSpan) (even : N % 2 = 0) (hw : op.width = k)
    (hdata : ∀ s, op.dataAccesses s = []) (plain : op.kind = .plain)
    (hstep : ∀ s : CPU, s.pc = base + BitVec.ofNat 64 N → (∀ x v, R x = some v → s.reg x = v) →
      (op.step s).pc = base + BitVec.ofNat 64 T ∧ (op.step s).regs = s.regs ∧ (op.step s).mem = s.mem) :
    Run Tr base c0 N W R T W R [.fetch (base + BitVec.ofNat 64 N) k] 1 := by
  intro pl s st
  have e : op.accesses s = [.fetch s.pc k] := by simp [Op.accesses, hw, hdata]
  have g := Seg.Seg.plain (base := base) 0 st.auth (st.listed (by have := span_lt pl; omega) listed)
    (by rw [e, st.pc]; simp [Ssz.RISCV64.Ops.fetch_ok pl hN even]) plain
  rw [e, st.pc] at g
  obtain ⟨hpc, hregs, hmem⟩ := hstep s st.pc st.known
  have hr : ∀ x, (op.step s).reg x = s.reg x := fun x => by simp only [CPU.reg, hregs]
  exact ⟨_, g, ⟨hpc, by rw [hmem, st.mem], by have := g.auth; exact this, fun x hx => by rw [hr, st.frame x hx],
    fun x v hx => by rw [hr, st.known x v hx]⟩⟩

/-- `ld dst, imm(b)` of a known address. -/
theorem load {N k : Nat} {W : List (Addr × Addr)} {R : Regs} {dst b : Reg} {imm vb val : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.load .double dst b imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hb : R b = some vb)
    (al : (vb + imm).toNat % 8 = 0) (cr : c0.mem.canRead (vb + imm) 8 = true)
    (rv : (writes c0.mem W).read64 (vb + imm) = val) :
    Run Tr base c0 N W R (N + k) W (Function.update R dst (some val))
      [.fetch (base + BitVec.ofNat 64 N) k, .read (vb + imm) .double] 1 := by
  intro pl s st
  have hbv := st.known b vb hb
  obtain ⟨t, g, tpc, treg, tmem⟩ := Ssz.RISCV64.Ops.ld 0 pl st.auth st.pc hN even listed (by rw [hbv]; exact al)
    (by rw [hbv]; exact cr)
  rw [hbv] at g treg
  refine ⟨t, g, ⟨tpc, by rw [tmem, st.mem], by rw [tmem]; exact st.auth, ?_, ?_⟩⟩
  · intro x hx
    have h1 : x ≠ dst := by intro h; rw [h, hd] at hx; cases hx
    by_cases h0 : x = 0
    · subst h0; rw [treg]; simp [CPU.reg]
    · rw [treg, if_neg h0, if_neg h1, st.frame x hx]
  · intro x v hx
    rw [treg]
    by_cases e1 : x = dst
    · subst e1; simp at hx; subst hx; rw [if_neg hd0, if_pos rfl, st.mem, rv]
    · rw [Function.update_of_ne e1] at hx
      have := st.known x v hx
      by_cases e0 : x = 0
      · subst e0; simp [CPU.reg] at this; simp [this]
      · rw [if_neg e0, if_neg e1, this]

/-- `sd r, imm(b)` of a known address and value. -/
theorem store {N k : Nat} {W : List (Addr × Addr)} {R : Regs} {r b : Reg} {imm vb vr : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.store .double r b imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hb : R b = some vb) (hr : R r = some vr)
    (al : (vb + imm).toNat % 8 = 0) (cw : c0.mem.canWrite (vb + imm) 8 = true) :
    Run Tr base c0 N W R (N + k) (W ++ [(vb + imm, vr)]) R
      [.fetch (base + BitVec.ofNat 64 N) k, .write (vb + imm) .double] 1 := by
  intro pl s st
  have hbv := st.known b vb hb
  have hrv := st.known r vr hr
  have cw' : c0.mem.canWrite (s.reg b + imm) 8 = true := by rw [hbv]; exact cw
  obtain ⟨t, g, tpc, treg, tmem⟩ := Ssz.RISCV64.Ops.sd 0 pl st.auth st.pc hN even listed (by rw [hbv]; exact al) cw'
  rw [hbv] at g tmem
  refine ⟨t, g, ⟨tpc, by rw [tmem, st.mem, hrv, Ssz.RISCV64.Mem.writes_snoc], g.auth, ?_, ?_⟩⟩
  · intro x hx; rw [treg, st.frame x hx]
  · intro x v hx; rw [treg, st.known x v hx]

/-- `sd zero, imm(b)`. -/
theorem storeZ {N k : Nat} {W : List (Addr × Addr)} {R : Regs} {b : Reg} {imm vb : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.store .double 0 b imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hb : R b = some vb)
    (al : (vb + imm).toNat % 8 = 0) (cw : c0.mem.canWrite (vb + imm) 8 = true) :
    Run Tr base c0 N W R (N + k) (W ++ [(vb + imm, 0)]) R
      [.fetch (base + BitVec.ofNat 64 N) k, .write (vb + imm) .double] 1 := by
  intro pl s st
  have hbv := st.known b vb hb
  have cw' : c0.mem.canWrite (s.reg b + imm) 8 = true := by rw [hbv]; exact cw
  obtain ⟨t, g, tpc, treg, tmem⟩ := Ssz.RISCV64.Ops.sd 0 pl st.auth st.pc hN even listed (by rw [hbv]; exact al) cw'
  rw [hbv] at g tmem
  refine ⟨t, g, ⟨tpc, by rw [tmem, st.mem, Ssz.RISCV64.Mem.writes_snoc]; simp [CPU.reg], g.auth, ?_, ?_⟩⟩
  · intro x hx; rw [treg, st.frame x hx]
  · intro x v hx; rw [treg, st.known x v hx]

/-! ## Register instructions -/

variable {N k : Nat} {W : List (Addr × Addr)} {R : Regs}

theorem addiR {dst src : Reg} {imm v : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.addi dst src imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hv : R src = some v) :
    Run Tr base c0 N W R (N + k) W (Function.update R dst (some (v + imm))) [.fetch (base + BitVec.ofNat 64 N) k] 1 :=
  pure listed hN even rfl (fun _ => rfl) rfl hd hd0 fun s hs => by
    show (s.advance k).put dst (s.reg src + imm) = _; rw [hs src v hv]

/-- `li dst, imm` (`addi dst, zero, imm`). -/
theorem liR {dst : Reg} {imm : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.addi dst 0 imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) :
    Run Tr base c0 N W R (N + k) W (Function.update R dst (some imm)) [.fetch (base + BitVec.ofNat 64 N) k] 1 :=
  pure listed hN even rfl (fun _ => rfl) rfl hd hd0 fun s _ => by
    show (s.advance k).put dst (s.reg 0 + imm) = _; simp [CPU.reg]

theorem addR {dst x y : Reg} {vx vy : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.add dst x y, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hx : R x = some vx) (hy : R y = some vy) :
    Run Tr base c0 N W R (N + k) W (Function.update R dst (some (vx + vy))) [.fetch (base + BitVec.ofNat 64 N) k] 1 :=
  pure listed hN even rfl (fun _ => rfl) rfl hd hd0 fun s hs => by
    show (s.advance k).put dst (s.reg x + s.reg y) = _; rw [hs x vx hx, hs y vy hy]

/-- `mv dst, y` (`add dst, zero, y`). -/
theorem mvR {dst y : Reg} {vy : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.add dst 0 y, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hy : R y = some vy) :
    Run Tr base c0 N W R (N + k) W (Function.update R dst (some vy)) [.fetch (base + BitVec.ofNat 64 N) k] 1 :=
  pure listed hN even rfl (fun _ => rfl) rfl hd hd0 fun s hs => by
    show (s.advance k).put dst (s.reg 0 + s.reg y) = _
    rw [hs y vy hy]; simp [CPU.reg]

theorem srliR {dst x : Reg} {c : BitVec 6} {vx : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.srli dst x c, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hx : R x = some vx) :
    Run Tr base c0 N W R (N + k) W (Function.update R dst (some (vx >>> c.toNat))) [.fetch (base + BitVec.ofNat 64 N) k] 1 :=
  pure listed hN even rfl (fun _ => rfl) rfl hd hd0 fun s hs => by
    show (s.advance k).put dst (s.reg x >>> c.toNat) = _; rw [hs x vx hx]

theorem slliR {dst x : Reg} {c : BitVec 6} {vx : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.slli dst x c, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hx : R x = some vx) :
    Run Tr base c0 N W R (N + k) W (Function.update R dst (some (vx <<< c.toNat))) [.fetch (base + BitVec.ofNat 64 N) k] 1 :=
  pure listed hN even rfl (fun _ => rfl) rfl hd hd0 fun s hs => by
    show (s.advance k).put dst (s.reg x <<< c.toNat) = _; rw [hs x vx hx]

theorem mulR {dst x y : Reg} {vx vy : Addr}
    (listed : localAt N = some (.mul false dst x y)) (hN : N + 4 ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hx : R x = some vx) (hy : R y = some vy) :
    Run Tr base c0 N W R (N + 4) W (Function.update R dst (some (BitVec.ofNat 64 (vx.toNat * vy.toNat))))
      [.fetch (base + BitVec.ofNat 64 N) 4] 1 :=
  pure listed hN even rfl (fun _ => rfl) rfl hd hd0 fun s hs => by
    show (s.advance 4).put dst (BitVec.ofNat 64 (if false = true then (s.reg x).toNat * (s.reg y).toNat / 2 ^ 64
      else (s.reg x).toNat * (s.reg y).toNat)) = _
    rw [hs x vx hx, hs y vy hy]; rfl

theorem pc_imm (base : Addr) {N T : Nat} {imm : Addr} (h : BitVec.ofNat 64 N + imm = BitVec.ofNat 64 T) :
    base + BitVec.ofNat 64 N + imm = base + BitVec.ofNat 64 T := by
  rw [BitVec.add_assoc, h]

/-- A branch that is taken. -/
theorem brT {c : Branch} {x y : Reg} {imm vx vy : Addr} {T : Nat}
    (listed : localAt N = some (.base (.scalar ⟨.branch c x y imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hx : R x = some vx) (hy : R y = some vy) (taken : c.taken vx vy = true)
    (ht : BitVec.ofNat 64 N + imm = BitVec.ofNat 64 T) :
    Run Tr base c0 N W R T W R [.fetch (base + BitVec.ofNat 64 N) k] 1 :=
  control listed hN even rfl (fun _ => rfl) rfl fun s pc hs => by
    have e : (Op.base (.scalar ⟨.branch c x y imm, k⟩)).step s = { s with pc := s.pc + imm } := by
      show (if c.taken (s.reg x) (s.reg y) then _ else _) = _
      rw [hs x vx hx, hs y vy hy, if_pos taken]
    rw [e, pc]; exact ⟨pc_imm base ht, rfl, rfl⟩

/-- A branch that falls through. -/
theorem brF {c : Branch} {x y : Reg} {imm vx vy : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.branch c x y imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hx : R x = some vx) (hy : R y = some vy) (nt : c.taken vx vy = false) :
    Run Tr base c0 N W R (N + k) W R [.fetch (base + BitVec.ofNat 64 N) k] 1 :=
  control listed hN even rfl (fun _ => rfl) rfl fun s pc hs => by
    have e : (Op.base (.scalar ⟨.branch c x y imm, k⟩)).step s = s.advance k := by
      show (if c.taken (s.reg x) (s.reg y) then _ else _) = _
      rw [hs x vx hx, hs y vy hy, if_neg (by rw [nt]; decide)]
    rw [e]; exact ⟨by rw [pc_advance, pc, Ssz.RISCV64.Ops.pc_add], rfl, rfl⟩

theorem jumpR {imm : Addr} {T : Nat}
    (listed : localAt N = some (.base (.scalar ⟨.jump imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (ht : BitVec.ofNat 64 N + imm = BitVec.ofNat 64 T) :
    Run Tr base c0 N W R T W R [.fetch (base + BitVec.ofNat 64 N) k] 1 :=
  control listed hN even rfl (fun _ => rfl) rfl fun s pc _ => by
    show s.pc + imm = _ ∧ _
    rw [pc]; exact ⟨pc_imm base ht, rfl, rfl⟩

/-- The return at depth 0 ends the run. -/
theorem retDone {s : CPU} (pl : Placed base c0.mem) (st : St Tr base c0 N W R s) (hN : N + 2 ≤ imageSpan)
    (even : N % 2 = 0) (listed : localAt N = some (.base (.scalar ⟨.ret, 2⟩))) :
    ∃ t, Done base s t [.fetch (base + BitVec.ofNat 64 N) 2] 1 [] ∧
      t.pc = s.reg 1 &&& ~~~(1 : Addr) ∧ (∀ x, t.reg x = s.reg x) ∧ t.mem = s.mem :=
  Ssz.RISCV64.Ops.ret pl st.auth st.pc hN even listed

end

end Ssz.RISCV64.VL
