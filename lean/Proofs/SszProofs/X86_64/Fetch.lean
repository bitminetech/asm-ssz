import SszModels.X86_64.Machine

/-! Fetching from the loaded asm-ssz text. An instruction of a routine is
fetched exactly as decoded from the image when the text is loaded. -/
namespace Ssz.X86_64
open X86

theorem fetch_at (link : Link) (s : Cpu) (r : Routine) (j : Nat) (i : Instr)
    (loaded : TextLoaded link s.mem) (member : r ∈ routines)
    (pc : s.rip = link.base + BitVec.ofNat 64 (r.offset + j)) (small : r.offset + j < 2 ^ 64)
    (found : routineAt (r.offset + j) = some r) (decoded : instrAt link r j = some i)
    (fits : j + i.len ≤ r.bytes.size) : fetch link s = some i := by
  have delta : (s.rip - link.base).toNat = r.offset + j := by
    rw [pc, BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small]
  have bytes : (List.range i.len).all (fun k =>
      s.mem.read (s.rip + BitVec.ofNat 64 k) ==
        loadedByte link (r.offset + j + k) (r.bytes[r.offset + j - r.offset + k]!)) = true := by
    apply List.all_eq_true.mpr
    intro k hk
    have := List.mem_range.mp hk
    rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel_left, Nat.add_assoc,
      loaded r member (j + k) (by omega)]
    simp
  unfold fetch
  rw [delta]
  simp only [found, Nat.add_sub_cancel_left, decoded, fits, bytes, guard, if_true, decide_true,
    pure, bind, Option.bind]
  simp only [Nat.add_sub_cancel_left] at bytes
  simp [bytes]

theorem fetchLinked_of_fetch {link : Link} {s : Cpu} {i : Instr} (h : fetch link s = some i) :
    fetchLinked link s = some i := by
  simp [fetchLinked, h]

/-- A plain instruction: not a `crypto_sha256` call site. -/
theorem instrAt_plain (link : Link) (r : Routine) (j : Nat) (plain : r.offset + j + 1 ∉ shaFields) :
    instrAt link r j = decodeAt r.bytes j := by
  unfold instrAt
  cases decodeAt r.bytes j <;> simp [plain]

/-- One fetched asm-ssz instruction, then the rest of the run. -/
theorem Run.local {link : Link} {s : Cpu} {i : Instr} {trace : List (Val × Instr)} {out : Cpu}
    (live : s.ms = none) (loaded : TextLoaded link s.mem) (r : Routine) (member : r ∈ routines) (j : Nat)
    (pc : s.rip = link.base + BitVec.ofNat 64 (r.offset + j)) (small : r.offset + j < 2 ^ 64)
    (found : routineAt (r.offset + j) = some r) (decoded : instrAt link r j = some i)
    (fits : j + i.len ≤ r.bytes.size) (rest : Run link (X86.step i s) trace out) :
    Run link s ((s.rip, i) :: trace) out :=
  .step live (fetchLinked_of_fetch (fetch_at link s r j i loaded member pc small found decoded fits)) rest

end Ssz.X86_64
