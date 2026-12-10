import SszProofs.ARM64.ssz_get_generalized_index.Model
import SszProofs.ARM64.ssz_get_generalized_index.Code

/-!
`Lands C r s res`: from the machine state `s` with registers `r`, the call
runs the model steps `res.1` and reaches the place `res.2` names, with the
registers outside the scratch set unchanged.
-/

namespace Ssz.ARM64.ssz_get_generalized_index

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported

set_option maxRecDepth 100000

/-- Registers outside `S` are unchanged from `r` to `r'`. -/
def Keeps (S : List Nat) (r r' : BitVec 5 → BitVec 64) : Prop := ∀ j : BitVec 5, j.toNat ∉ S → r' j = r j

/-- The registers the loop may change. -/
def temps : List Nat := [0, 1, 3, 4, 5, 6, 7, 8, 11, 14, 15, 16, 17]

abbrev Keep := Keeps temps

theorem Keeps.refl (S : List Nat) (r : BitVec 5 → BitVec 64) : Keeps S r r := fun _ _ => rfl

theorem Keeps.trans {S : List Nat} {r r' r'' : BitVec 5 → BitVec 64} (a : Keeps S r r') (b : Keeps S r' r'') :
    Keeps S r r'' := fun j h => (b j h).trans (a j h)

theorem Keeps.upd {S : List Nat} {r r' : BitVec 5 → BitVec 64} (a : Keeps S r r') (d : BitVec 5)
    (hd : d.toNat ∈ S) (v : BitVec 64) : Keeps S r (upd r' d v) := by
  intro j hj
  have : j ≠ d := fun e => hj (e ▸ hd)
  rw [upd_other _ _ _ _ this]
  exact a j hj

theorem Keeps.mono {S T : List Nat} {r r' : BitVec 5 → BitVec 64} (a : Keeps S r r') (h : ∀ n ∈ S, n ∈ T) :
    Keeps T r r' := fun j hj => a j (fun m => hj (h _ m))

theorem Keeps.read {S : List Nat} {r r' : BitVec 5 → BitVec 64} (a : Keeps S r r') (j : BitVec 5)
    (hj : j.toNat ∉ S) : r' j = r j := a j hj

/-- The loop state is in the registers. -/
def Live (r : BitVec 5 → BitVec 64) (l : Lp) : Prop :=
  r 1#5 = l.x1 ∧ r 3#5 = l.x3 ∧ r 11#5 = l.x11 ∧ r 14#5 = l.x14 ∧ r 15#5 = l.x15

/-- The loop constants are in the registers. -/
def KOk (r : BitVec 5 → BitVec 64) (K : Kc) : Prop :=
  r 9#5 = K.x9 ∧ r 10#5 = K.x10 ∧ r 12#5 = K.x12 ∧ r 13#5 = K.x13

theorem KOk.keep {r r' : BitVec 5 → BitVec 64} {K : Kc} (h : KOk r K) (k : Keep r r') : KOk r' K := by
  obtain ⟨a, b, c, d⟩ := h
  exact ⟨(k _ (by decide)).trans a, (k _ (by decide)).trans b, (k _ (by decide)).trans c, (k _ (by decide)).trans d⟩

/-- Where a model piece lands on the machine. -/
def Lands (C : Ctx) (r : BitVec 5 → BitVec 64) (s : State) (res : List MEv × Out) : Prop :=
  ∃ t r' p', Seg C.base C.sha C.ret s t (evs C res.1) ∧ Keep r r' ∧
    match res.2 with
    | .next l => St C 2600 r' p' t ∧ Live r' l
    | .done l => St C 3304 r' p' t ∧ Live r' l
    | .fail o => St C o r' p' t

theorem evs_append (C : Ctx) (a b : List MEv) : evs C (a ++ b) = evs C a ++ evs C b := List.map_append

theorem Lands.pre {C : Ctx} {r ru : BitVec 5 → BitVec 64} {s u : State} {e : List MEv} {res : List MEv × Out}
    (g : Seg C.base C.sha C.ret s u (evs C e)) (k : Keep r ru) (h : Lands C ru u res) :
    Lands C r s (pre e res) := by
  obtain ⟨t, r', p', g', k', h'⟩ := h
  refine ⟨t, r', p', ?_, k.trans k', h'⟩
  rw [show (ssz_get_generalized_index.pre e res).1 = e ++ res.1 from rfl, evs_append]
  exact g.trans g'

/-- A finished piece that fails at `o`. -/
theorem Lands.fail {C : Ctx} {r r' : BitVec 5 → BitVec 64} {s t : State} {p' : PState} {e : List MEv} {o : Nat}
    (g : Seg C.base C.sha C.ret s t (evs C e)) (k : Keep r r') (h : St C o r' p' t) :
    Lands C r s (e, .fail o) := ⟨t, r', p', g, k, h⟩

theorem upd_apply (r : BitVec 5 → BitVec 64) (d j : BitVec 5) (v : BitVec 64) :
    upd r d v j = if j = d then v else r j := rfl

theorem St.of_eq {C : Ctx} {o o' : Nat} {r : BitVec 5 → BitVec 64} {p : PState} {s : State} (h : St C o r p s)
    (e : o = o') : St C o' r p s := e ▸ h

theorem St.gen {C : Ctx} {o : Nat} {r : BitVec 5 → BitVec 64} {p : PState} {s : State} (h : St C o r p s) :
    ∃ r', St C o r' p s ∧ r' = r := ⟨r, h, rfl⟩

macro "rva" " at " h:(ppSpace colGt term:max)* : tactic =>
  `(tactic| simp only [upd_apply, BitVec.reduceEq, ite_true, ite_false, Nat.reduceMod, Nat.zero_mod,
    BitVec.shiftLeft_zero] at $h*)

macro "rv" : tactic => `(tactic| simp only [upd, BitVec.reduceEq, ite_true, ite_false])

end Ssz.ARM64.ssz_get_generalized_index
