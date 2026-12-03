import SszProofs.X86_64.Machine
import SszProofs.X86_64.Block
import SszProofs.X86_64.Df

/-! General facts about `Exec`: a run is determined by its entry state, a
finished run is unique, and the projection splits over the parts of a run. -/
namespace Ssz.X86_64.Machine

open X86 Ssz.X86_64
open Crypto.ARM64.Imported (DataAccess)

theorem Run.final {link : Link} {s out : Cpu} {trace : List (Val × Instr)}
    (run : Ssz.X86_64.Run link s trace out) : runBlock (trace.map Prod.snd) s = out := by
  induction run with
  | nil => rfl
  | step _ _ _ ih => exact ih

/-- A finished call from an entry with the direction flag clear ends with it clear. -/
theorem Exec.df {e : Env} {f : Cpu} {run : Ssz.Contract.Run} (ex : Exec e f run)
    (dir : e.cpu.flags.df = false) : f.flags.df = false := by
  obtain ⟨_, r, _, _⟩ := ex
  rw [r.df, dir]

/-- Two runs from one state: one is a prefix of the other. -/
theorem Run.prefix {link : Link} {s a b : Cpu} {x y : List (Val × Instr)}
    (left : Ssz.X86_64.Run link s x a) (right : Ssz.X86_64.Run link s y b) :
    (∃ z, y = x ++ z ∧ Ssz.X86_64.Run link a z b) ∨ (∃ z, x = y ++ z ∧ Ssz.X86_64.Run link b z a) := by
  induction left generalizing y with
  | nil => exact Or.inl ⟨y, rfl, right⟩
  | step live fetched rest ih =>
    cases right with
    | nil => exact Or.inr ⟨_, rfl, .step live fetched rest⟩
    | step _ fetched' rest' =>
      obtain rfl := Option.some.inj (fetched.symm.trans fetched')
      rcases ih rest' with ⟨z, rfl, r⟩ | ⟨z, rfl, r⟩
      · exact Or.inl ⟨z, rfl, r⟩
      · exact Or.inr ⟨z, rfl, r⟩

theorem closes_extend : ∀ (d : Nat) (x z : List (Val × Instr)), closes d x = true →
    closes d (x ++ z) = true → z = []
  | _, [], _, h, _ => by simp [closes] at h
  | d, (pc, i) :: rest, z, h, h' => by
    simp only [closes, List.cons_append] at h h'
    by_cases r : Crypto.X86_64.isReturn i = true
    · simp only [r, if_true] at h h'
      cases d with
      | zero =>
        simp only [List.isEmpty_iff] at h h'
        subst h
        simpa using h'
      | succ d => exact closes_extend d rest z h h'
    · simp only [r, Bool.false_eq_true, if_false] at h h'
      by_cases c : isCall i = true
      · simp only [c, if_true] at h h'
        exact closes_extend (d + 1) rest z h h'
      · simp only [c, Bool.false_eq_true, if_false] at h h'
        exact closes_extend d rest z h h'

/-- A finished run from an entry is the only one. -/
theorem finished_unique {link : Link} {s a b : Cpu} {x y : List (Val × Instr)}
    (left : Ssz.X86_64.Run link s x a) (lc : closes 0 x = true)
    (right : Ssz.X86_64.Run link s y b) (rc : closes 0 y = true) : x = y ∧ a = b := by
  rcases Run.prefix left right with ⟨z, rfl, r⟩ | ⟨z, rfl, r⟩
  · obtain rfl := closes_extend 0 x z lc rc
    cases r with
    | nil => exact ⟨by simp, rfl⟩
  · obtain rfl := closes_extend 0 y z rc lc
    cases r with
    | nil => exact ⟨by simp, rfl⟩

/-! ## `closes` over the parts of a run -/

theorem closes_cons_plain (d : Nat) (pc : Val) (i : Instr) (rest : List (Val × Instr))
    (r : Crypto.X86_64.isReturn i = false) (c : isCall i = false) :
    closes d ((pc, i) :: rest) = closes d rest := by
  simp [closes, r, c]

/-- A part with no `call` and no `ret`. -/
theorem closes_plain (d : Nat) : ∀ (x rest : List (Val × Instr)),
    (∀ e ∈ x, Crypto.X86_64.isReturn e.2 = false ∧ isCall e.2 = false) →
    closes d (x ++ rest) = closes d rest
  | [], _, _ => rfl
  | (pc, i) :: x, rest, h => by
    have hi := h (pc, i) (by simp)
    rw [List.cons_append, closes_cons_plain d pc i _ hi.1 hi.2]
    exact closes_plain d x rest (fun e he => h e (by simp [he]))

theorem closes_call (d : Nat) (pc : Val) (i : Instr) (rest : List (Val × Instr))
    (r : Crypto.X86_64.isReturn i = false) (c : isCall i = true) :
    closes d ((pc, i) :: rest) = closes (d + 1) rest := by
  simp [closes, r, c]

theorem closes_ret (pc : Val) (len : Nat) : closes 0 [(pc, ⟨.ret, len⟩)] = true := rfl

/-- A callee run: no `call`, `ret` only at its end. -/
theorem closes_callee (d : Nat) : ∀ (x rest : List (Val × Instr)), x ≠ [] →
    (∀ e ∈ x, isCall e.2 = false) → (∀ e ∈ x.dropLast, Crypto.X86_64.isReturn e.2 = false) →
    x.getLast?.map (fun e => Crypto.X86_64.isReturn e.2) = some true →
    closes (d + 1) (x ++ rest) = closes d rest
  | [], _, h, _, _, _ => absurd rfl h
  | [(pc, i)], rest, _, _, _, last => by
    simp only [List.getLast?_singleton, Option.map_some, Option.some.injEq] at last
    simp [closes, last]
  | (pc, i) :: e₂ :: x, rest, _, calls, rets, last => by
    have ri : Crypto.X86_64.isReturn i = false := rets (pc, i) (by simp)
    have ci : isCall i = false := calls (pc, i) (by simp)
    rw [List.cons_append, closes_cons_plain _ pc i _ ri ci]
    refine closes_callee d (e₂ :: x) rest (by simp) (fun e he => calls e (by simp_all)) ?_ ?_
    · intro e he
      apply rets e
      rw [List.dropLast_cons_of_ne_nil (by simp)]
      exact List.mem_cons_of_mem _ he
    · simpa [List.getLast?_cons_cons] using last

/-! ## The projection over the parts of a run -/

theorem observe_append (s : Cpu) : ∀ x y : List Instr,
    observe s (x ++ y) = observe s x ++ observe (runBlock x s) y
  | [], _ => rfl
  | i :: x, y => by
    simp only [List.cons_append, observe]
    rw [observe_append (X86.step i s) x y]
    rfl

theorem accessList_append (x y : List (Cpu × Instr)) :
    accessList (x ++ y) = accessList x ++ accessList y := by
  simp [accessList]

theorem dataBytes_append (e : Env) (w : Bool) (x y : List (Cpu × Instr)) :
    dataBytes e w (x ++ y) = dataBytes e w x ++ dataBytes e w y := by
  simp [dataBytes, accessList_append]

theorem calls_append (link : Link) (x y : List (Cpu × Instr)) :
    calls link (x ++ y) = calls link x ++ calls link y := by
  simp [calls]

theorem foldl_max_le (f : Cpu × Instr → Nat) (k : Nat) :
    ∀ (obs : List (Cpu × Instr)) (acc : Nat), acc ≤ k → (∀ x ∈ obs, f x ≤ k) →
      obs.foldl (fun a x => max a (f x)) acc ≤ k
  | [], _, h, _ => h
  | x :: obs, acc, h, all => by
    simp only [List.foldl]
    exact foldl_max_le f k obs _ (Nat.max_le.mpr ⟨h, all x (by simp)⟩) (fun y hy => all y (by simp [hy]))

/-- The stack use is at most `k` when every sampled RSP is. -/
theorem stackUse_le (e : Env) (obs : List (Cpu × Instr)) (k : Nat)
    (h : ∀ x ∈ obs, (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ k) : stackUse e obs ≤ k :=
  foldl_max_le _ k obs 0 (Nat.zero_le _) h

/-- The projected data bytes depend on the entry only through the placement, the
entry RSP and the stack bound. -/
theorem dataBytes_congr {e₁ e₂ : Env} (hl : e₁.link = e₂.link)
    (hr : e₁.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp) (hb : e₁.bound = e₂.bound)
    {o₁ o₂ : List (Cpu × Instr)} (ha : accessList o₁ = accessList o₂) (w : Bool) :
    dataBytes e₁ w o₁ = dataBytes e₂ w o₂ := by
  unfold dataBytes
  rw [ha]
  have hs : ∀ p, decide (stack e₁ p) = decide (stack e₂ p) := by
    intro p; apply decide_eq_decide.mpr; simp only [stack, stackLow, hr, hb]
  simp only [hs, hl]

/-- A byte of a projected data list. -/
theorem mem_dataBytes {e : Env} {w : Bool} {obs : List (Cpu × Instr)} {p : Address}
    (h : p ∈ dataBytes e w obs) :
    (∃ a ∈ accessList obs, a.write = w ∧ ∃ j < a.bytes, p = a.address + BitVec.ofNat 64 j) ∧
      ¬stack e p ∧ ¬code e.link p := by
  simp only [dataBytes, List.mem_filter, List.mem_flatMap, accessBytes, List.mem_map, List.mem_range,
    Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at h
  obtain ⟨⟨a, ⟨ha, hw⟩, j, hj, rfl⟩, ns, nc⟩ := h
  exact ⟨⟨a, ha, hw, j, hj, rfl⟩, ns, nc⟩

end Ssz.X86_64.Machine
