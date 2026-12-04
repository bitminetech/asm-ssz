import SszProofs.RISCV64.Ops

/-! Runs of straight code with a known register view, for the loop of
`ssz_get_generalized_index`.

`St base m0 M G N R s`: `s` is at image offset `N`, its memory is `M` (the body of the
loop never stores), its authority comes from `m0`, every register the function never
writes holds `G`, and every register with `R x = some v` holds `v`.

`Run base Ctx Rd N R N' R' A n`: from every such state (for every `m0`, `M`, `G` with
`Ctx m0 M`) the code runs `n` instructions with the accesses `A` to a state at `N'`
with the view `R'`. The access list `A` is fixed before the state is chosen, so it
depends only on the view: two runs whose views agree have the same accesses. -/

namespace Ssz.RISCV64.GG

open Crypto.RISCV64
open Ssz.RISCV64 (Op localAt Alu)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Seg (Seg Done)

abbrev Regs := Reg → Option Addr

/-- x0 and the registers that the function writes between ENTER and LEAVE. -/
def written : List Nat := [0, 5, 6, 7, 9, 10, 11, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 28, 29, 30, 31]

def Tr (x : Reg) : Bool := written.contains x.toNat

structure St (base : Addr) (m0 M : Memory) (G : Reg → Addr) (N : Nat) (R : Regs) (s : CPU) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 N
  mem : s.mem = M
  auth : Auth m0 s.mem
  frame : ∀ x, Tr x = false → s.reg x = G x
  known : ∀ x v, R x = some v → s.reg x = v

/-- One access of a run: a fetch, or a read at an address `Rd` allows; never a write. -/
def AccOk (Rd : Addr → Prop) : Access → Prop
  | .fetch .. => True
  | .read a w => w = .double ∧ Rd a
  | .write .. => False

/-- The footprint of a run: every access is `AccOk`. -/
def ReadsIn (Rd : Addr → Prop) (A : List Access) : Prop := ∀ x ∈ A, AccOk Rd x

def Run (base : Addr) (Ctx : Memory → Memory → Prop) (Rd : Addr → Prop) (N : Nat) (R : Regs) (N' : Nat)
    (R' : Regs) (A : List Access) (n : Nat) : Prop :=
  ReadsIn Rd A ∧ ∀ m0 M G s, Placed base m0 → Ctx m0 M → St base m0 M G N R s →
    ∃ t, Seg base m0 s 0 t 0 A n [] ∧ St base m0 M G N' R' t

theorem ReadsIn.fetch (Rd : Addr → Prop) (a : Addr) (k : Nat) : ReadsIn Rd [.fetch a k] := by
  intro x h; simp at h; subst h; trivial

section
variable {base : Addr} {Ctx : Memory → Memory → Prop} {Rd : Addr → Prop}

theorem Run.trans {N N1 N2 : Nat} {R R1 R2 : Regs} {A1 A2 : List Access} {n1 n2 : Nat}
    (h1 : Run base Ctx Rd N R N1 R1 A1 n1) (h2 : Run base Ctx Rd N1 R1 N2 R2 A2 n2) :
    Run base Ctx Rd N R N2 R2 (A1 ++ A2) (n1 + n2) := by
  refine ⟨fun x h => (List.mem_append.mp h).elim (h1.1 x) (h2.1 x), ?_⟩
  intro m0 M G s pl cx st
  obtain ⟨t, g, st1⟩ := h1.2 m0 M G s pl cx st
  obtain ⟨u, g2, st2⟩ := h2.2 m0 M G t pl cx st1
  exact ⟨u, g.trans g2, st2⟩

theorem Run.refl (N : Nat) (R : Regs) : Run base Ctx Rd N R N R [] 0 :=
  ⟨fun _ h => by simp at h, fun m0 _ _ s _ _ st => ⟨s, Seg.Seg.refl 0 st.auth, st⟩⟩

/-- Forget part of the view at the end. -/
theorem Run.weaken {N N' : Nat} {R R1 R2 : Regs} {A : List Access} {n : Nat}
    (h : Run base Ctx Rd N R N' R1 A n) (hw : ∀ x v, R2 x = some v → R1 x = some v) :
    Run base Ctx Rd N R N' R2 A n := by
  refine ⟨h.1, ?_⟩
  intro m0 M G s pl cx st
  obtain ⟨t, g, st1⟩ := h.2 m0 M G s pl cx st
  exact ⟨t, g, ⟨st1.pc, st1.mem, st1.auth, st1.frame, fun x v hx => st1.known x v (hw x v hx)⟩⟩

/-- Start from a view that knows more. -/
theorem Run.strengthen {N N' : Nat} {R R1 R' : Regs} {A : List Access} {n : Nat}
    (h : Run base Ctx Rd N R1 N' R' A n) (hw : ∀ x v, R1 x = some v → R x = some v) :
    Run base Ctx Rd N R N' R' A n := by
  refine ⟨h.1, ?_⟩
  intro m0 M G s pl cx st
  exact h.2 m0 M G s pl cx ⟨st.pc, st.mem, st.auth, st.frame, fun x v hx => st.known x v (hw x v hx)⟩

theorem Run.cast {N N' : Nat} {R R' : Regs} {A A' : List Access} {n n' : Nat}
    (h : Run base Ctx Rd N R N' R' A n) (hA : A = A') (hn : n = n') : Run base Ctx Rd N R N' R' A' n' := by
  subst hA hn; exact h

theorem Run.congrR {N N' : Nat} {R R' R'' : Regs} {A : List Access} {n : Nat}
    (h : Run base Ctx Rd N R N' R' A n) (hR : R' = R'') : Run base Ctx Rd N R N' R'' A n := by
  subst hR; exact h

theorem Run.congrN {N N' N'' : Nat} {R R' : Regs} {A : List Access} {n : Nat}
    (h : Run base Ctx Rd N R N' R' A n) (hN : N' = N'') : Run base Ctx Rd N R N'' R' A n := by
  subst hN; exact h

/-! ## One instruction -/

theorem St.listed {m0 M : Memory} {G : Reg → Addr} {N : Nat} {R : Regs} {s : CPU} {op : Op}
    (st : St base m0 M G N R s) (pl : Placed base m0) (hN : N < 2 ^ 64)
    (listed : localAt N = some op) : localAt (s.pc - base).toNat = some op := by
  rw [st.pc, Ssz.RISCV64.Ops.off_toNat base hN]; exact listed

/-- A register instruction: one register gets a known value. -/
theorem pure {op : Op} {N k : Nat} {R : Regs} {dst : Reg} {val : Addr}
    (listed : localAt N = some op) (hN : N + k ≤ imageSpan) (even : N % 2 = 0) (hw : op.width = k)
    (hdata : ∀ s, op.dataAccesses s = []) (plain : op.kind = .plain) (hd : Tr dst = true) (hd0 : dst ≠ 0)
    (hstep : ∀ s : CPU, (∀ x v, R x = some v → s.reg x = v) → op.step s = (s.advance k).put dst val) :
    Run base Ctx Rd N R (N + k) (Function.update R dst (some val)) [.fetch (base + BitVec.ofNat 64 N) k] 1 := by
  refine ⟨ReadsIn.fetch Rd _ k, ?_⟩
  intro m0 M G s pl _ st
  have e : op.accesses s = [.fetch s.pc k] := by simp [Op.accesses, hw, hdata]
  have g := Seg.Seg.plain (base := base) 0 st.auth (st.listed pl (by have := Ssz.RISCV64.Ops.span_small pl; omega) listed)
    (by rw [e, st.pc]; simp [Ssz.RISCV64.Ops.fetch_ok pl hN even]) plain
  have au := g.auth
  rw [e, st.pc, hstep s st.known] at g
  rw [hstep s st.known] at au
  refine ⟨_, g, ⟨?_, ?_, au, ?_, ?_⟩⟩
  · simp [st.pc, Ssz.RISCV64.Ops.pc_add]
  · simp [st.mem]
  · intro x hx
    have h1 : x ≠ dst := by intro h; rw [h, hd] at hx; cases hx
    have h0 : x ≠ 0 := by intro h; rw [h] at hx; simp [Tr, written] at hx
    rw [reg_put, if_neg h0, if_neg h1, reg_advance, st.frame x hx]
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
theorem control {op : Op} {N k T : Nat} {R : Regs}
    (listed : localAt N = some op) (hN : N + k ≤ imageSpan) (even : N % 2 = 0) (hw : op.width = k)
    (hdata : ∀ s, op.dataAccesses s = []) (plain : op.kind = .plain)
    (hstep : ∀ s : CPU, s.pc = base + BitVec.ofNat 64 N → (∀ x v, R x = some v → s.reg x = v) →
      (op.step s).pc = base + BitVec.ofNat 64 T ∧ (op.step s).regs = s.regs ∧ (op.step s).mem = s.mem) :
    Run base Ctx Rd N R T R [.fetch (base + BitVec.ofNat 64 N) k] 1 := by
  refine ⟨ReadsIn.fetch Rd _ k, ?_⟩
  intro m0 M G s pl _ st
  have e : op.accesses s = [.fetch s.pc k] := by simp [Op.accesses, hw, hdata]
  have g := Seg.Seg.plain (base := base) 0 st.auth (st.listed pl (by have := Ssz.RISCV64.Ops.span_small pl; omega) listed)
    (by rw [e, st.pc]; simp [Ssz.RISCV64.Ops.fetch_ok pl hN even]) plain
  rw [e, st.pc] at g
  obtain ⟨hpc, hregs, hmem⟩ := hstep s st.pc st.known
  have hr : ∀ x, (op.step s).reg x = s.reg x := fun x => by simp only [CPU.reg, hregs]
  exact ⟨_, g, ⟨hpc, by rw [hmem, st.mem], by have := g.auth; exact this, fun x hx => by rw [hr, st.frame x hx],
    fun x v hx => by rw [hr, st.known x v hx]⟩⟩

/-- `ld dst, imm(b)` of a known address. -/
theorem load {N k : Nat} {R : Regs} {dst b : Reg} {imm vb val : Addr}
    (listed : localAt N = some (.base (.scalar ⟨.load .double dst b imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd : Tr dst = true) (hd0 : dst ≠ 0) (hb : R b = some vb)
    (hctx : Rd (vb + imm) ∧ ∀ m0 M, Ctx m0 M → (vb + imm).toNat % 8 = 0 ∧ m0.canRead (vb + imm) 8 = true ∧
      M.read64 (vb + imm) = val) :
    Run base Ctx Rd N R (N + k) (Function.update R dst (some val))
      [.fetch (base + BitVec.ofNat 64 N) k, .read (vb + imm) .double] 1 := by
  refine ⟨fun x h => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · trivial
    · exact ⟨rfl, hctx.1⟩, ?_⟩
  intro m0 M G s pl cx st
  have hbv := st.known b vb hb
  obtain ⟨al, cr, rv⟩ := hctx.2 m0 M cx
  obtain ⟨t, g, tpc, treg, tmem⟩ := Ssz.RISCV64.Ops.ld 0 pl st.auth st.pc hN even listed (by rw [hbv]; exact al)
    (by rw [hbv]; exact cr)
  rw [hbv] at g treg
  refine ⟨t, g, ⟨tpc, by rw [tmem, st.mem], by rw [tmem]; exact st.auth, ?_, ?_⟩⟩
  · intro x hx
    have h1 : x ≠ dst := by intro h; rw [h, hd] at hx; cases hx
    have h0 : x ≠ 0 := by intro h; rw [h] at hx; simp [Tr, written] at hx
    rw [treg, if_neg h0, if_neg h1, st.frame x hx]
  · intro x v hx
    rw [treg]
    by_cases e1 : x = dst
    · subst e1; simp at hx; subst hx; rw [if_neg hd0, if_pos rfl, st.mem, rv]
    · rw [Function.update_of_ne e1] at hx
      have := st.known x v hx
      by_cases e0 : x = 0
      · subst e0; simp [CPU.reg] at this; simp [this]
      · rw [if_neg e0, if_neg e1, this]

end

end Ssz.RISCV64.GG
