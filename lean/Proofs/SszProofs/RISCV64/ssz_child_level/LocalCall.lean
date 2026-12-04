import SszProofs.RISCV64.Seg

/-! A call of a local asm-ssz function from a caller.

`runWith_shift`: a run that returns at depth 0 after `n` instructions, started at a
depth `j`, is a prefix of every run started `k + 1` deeper; the return then lands at
depth `k`. `Seg.callee` turns a callee's whole `Done` run (the run that its own
`equal` describes, through `Machine.exec_unique`) into a caller `Seg` from the callee
entry at depth `d + 1` to its return at depth `d`. -/

namespace Ssz.RISCV64.LocalCall

open Crypto.RISCV64
open Ssz.RISCV64 (Kind nextDepth Event runCall runWith)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg Done)

theorem nextDepth_shift {j j' k : Nat} {kind : Kind} (h : nextDepth j kind = some j') :
    nextDepth (j + k + 1) kind = some (j' + k + 1) := by
  cases kind with
  | plain => simp [nextDepth] at h ⊢; omega
  | call => simp [nextDepth] at h ⊢; omega
  | ret =>
    simp only [nextDepth] at h ⊢
    split at h
    · cases h
    · next hj =>
      simp only [Option.some.injEq] at h
      rw [if_neg (by omega)]
      simp only [Option.some.injEq]
      omega

theorem nextDepth_end {j k : Nat} {kind : Kind} (h : nextDepth j kind = none) :
    nextDepth (j + k + 1) kind = some k := by
  cases kind with
  | plain => simp [nextDepth] at h
  | call => simp [nextDepth] at h
  | ret =>
    simp only [nextDepth] at h ⊢
    split at h
    · next hj => subst hj; rw [if_neg (by omega)]; simp
    · cases h

/-- A run that ends at its depth-0 return, started `k + 1` deeper, returns to depth `k`
and goes on. -/
theorem runWith_shift {next : CPU → Option (CPU × List Access × Kind)} :
    ∀ (n : Nat) (s : CPU) (j : Nat) (out : CPU) (evs : List Event),
      runWith next s j n = some (out, evs) →
      ∀ (k fuel : Nat) (r : CPU × List Event), runWith next out k fuel = some r →
        runWith next s (j + k + 1) (n + fuel) = some (r.1, evs ++ r.2)
  | 0, _, _, _, _, h, _, _, _, _ => by simp [runWith] at h
  | n + 1, s, j, out, evs, h, k, fuel, r, hr => by
    rw [show n + 1 + fuel = (n + fuel) + 1 by omega]
    unfold runWith at h ⊢
    cases hs : next s with
    | none => rw [hs] at h; cases h
    | some v =>
      obtain ⟨after, trace, kind⟩ := v
      rw [hs] at h
      simp only at h ⊢
      cases hd : nextDepth j kind with
      | none =>
        rw [hd] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        rw [nextDepth_end hd]
        dsimp only
        rw [Ssz.RISCV64.runWith_fuel_le hr (Nat.le_add_left fuel n)]
        simp
      | some j' =>
        rw [hd] at h
        obtain ⟨v, hv, hve⟩ := Option.map_eq_some_iff.mp h
        simp only [Prod.mk.injEq] at hve
        obtain ⟨rfl, rfl⟩ := hve
        rw [nextDepth_shift hd]
        dsimp only
        rw [runWith_shift n after j' v.1 v.2 hv k fuel r hr]
        simp

/-- A callee's whole run is a caller segment from depth `d + 1` back to depth `d`. -/
theorem Seg.callee {base : Addr} {m0 : Memory} {s out : CPU} {A : List Access} {n : Nat} {cs : List String}
    (d : Nat) (done : Done base s out A n cs) (auth : Auth m0 out.mem) :
    Seg base m0 s (d + 1) out d A n cs where
  run fuel r hr := by
    obtain ⟨evs, run, acc, len, calls⟩ := done
    have := runWith_shift n s 0 out evs run d fuel r hr
    rw [show 0 + d + 1 = d + 1 by omega] at this
    exact ⟨evs, this, acc, len, calls⟩
  auth := auth

end Ssz.RISCV64.LocalCall
