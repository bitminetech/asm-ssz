import SszProofs.X86_64.Enter

/-! Straight-line code: a static check that a list of instructions is the decoded
code of a routine from an offset, and the dynamic facts per state that make it a
run (`BlockOk`). -/
namespace Ssz.X86_64
open X86

/-- `instrs` decode one after another from offset `j` of routine `r`, inside it,
and none of them is a `crypto_sha256` call site. -/
def listed (r : Routine) : Nat → List Instr → Bool
  | _, [] => true
  | j, i :: rest =>
    decide (decodeAt r.bytes j = some i) && !(shaFields.contains (r.offset + j + 1)) &&
      decide (0 < i.len) && decide (j + i.len ≤ r.bytes.size) && listed r (j + i.len) rest

/-- `r` is the routine at each of its offsets. -/
theorem routineAt_eq (r : Routine) (as bs : List Routine) (split : routines = as ++ r :: bs)
    (before : ∀ a ∈ as, a.offset + a.bytes.size ≤ r.offset) (j : Nat) (hj : j < r.bytes.size) :
    routineAt (r.offset + j) = some r := by
  unfold routineAt
  rw [split, List.find?_append]
  have none : as.find? (fun x => x.offset ≤ r.offset + j && r.offset + j < x.offset + x.bytes.size) = none := by
    rw [List.find?_eq_none]
    intro a ha
    have := before a ha
    simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Nat.not_lt]
    omega
  rw [none, Option.none_or, List.find?_cons]
  simp [hj]

/-- Each state is live with the text loaded, and the step moves RIP past the instruction. -/
def Straight (link : Link) : List Instr → Cpu → Prop
  | [], _ => True
  | i :: rest, s => s.ms = none ∧ TextLoaded link s.mem ∧
      (X86.step i s).rip = s.rip + BitVec.ofNat 64 i.len ∧ Straight link rest (X86.step i s)

theorem straight_append (link : Link) : ∀ (x y : List Instr) (s : Cpu),
    Straight link x s → Straight link y (runBlock x s) → Straight link (x ++ y) s
  | [], _, _, _, h => h
  | _ :: x, y, _, ⟨live, text, rip, rest⟩, h => ⟨live, text, rip, straight_append link x y _ rest h⟩

theorem runBlock_append (x y : List Instr) (s : Cpu) : runBlock (x ++ y) s = runBlock y (runBlock x s) := by
  simp [runBlock, List.foldl_append]

theorem blockOk_of_straight (link : Link) (r : Routine)
    (located : ∀ j, j < r.bytes.size → routineAt (r.offset + j) = some r) (small : r.offset + r.bytes.size < 2 ^ 64) :
    ∀ (instrs : List Instr) (j : Nat) (s : Cpu), listed r j instrs = true →
      s.rip = link.base + BitVec.ofNat 64 (r.offset + j) → Straight link instrs s → BlockOk link r j instrs s
  | [], _, _, _, _, _ => trivial
  | i :: rest, j, s, check, pc, ⟨live, text, rip, straight⟩ => by
    simp only [listed, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      List.contains_eq_mem, decide_eq_false_iff_not] at check
    obtain ⟨⟨⟨⟨dec, plain⟩, hlen⟩, fits⟩, rest_ok⟩ := check
    refine ⟨live, text, pc, by omega, located j (by omega), ?_, fits, ?_⟩
    · rw [instrAt_plain link r j plain]; exact dec
    · exact blockOk_of_straight link r located small rest (j + i.len) _ rest_ok
        (rip.trans (pc_next pc i.len)) straight

theorem textLoaded_store {link : Link} {m : Mem} {a v : Val} (apart : TextApart link a) :
    TextLoaded link (m.writeSize .q a v) ↔ TextLoaded link m :=
  ⟨fun h r member j hj => by
    rw [← store_outside m a v _ (apart _ (text_delta member hj))]; exact h r member j hj,
   fun h => h.store apart⟩

end Ssz.X86_64
