import SszProofs.X86_64.ShaCall

/-! Straight-line blocks of one routine, and frames of loaded code under
8-byte stores. -/
namespace Ssz.X86_64
open X86

/-- Running `instrs` from offset `j` of routine `r`: every state is live,
has the text loaded, has RIP at the next instruction, and that instruction
is the one decoded there. -/
def BlockOk (link : Link) (r : Routine) : Nat → List Instr → Cpu → Prop
  | _, [], _ => True
  | j, i :: rest, s =>
    s.ms = none ∧ TextLoaded link s.mem ∧ s.rip = link.base + BitVec.ofNat 64 (r.offset + j) ∧
    r.offset + j < 2 ^ 64 ∧ routineAt (r.offset + j) = some r ∧ instrAt link r j = some i ∧
    j + i.len ≤ r.bytes.size ∧ BlockOk link r (j + i.len) rest (X86.step i s)

def runBlock (instrs : List Instr) (s : Cpu) : Cpu := instrs.foldl (fun st i => X86.step i st) s

theorem run_block (link : Link) (r : Routine) (member : r ∈ routines) :
    ∀ (instrs : List Instr) (j : Nat) (s : Cpu), BlockOk link r j instrs s →
      ∃ trace, Run link s trace (runBlock instrs s) ∧ trace.length = instrs.length
  | [], _, s, _ => ⟨[], .nil s, rfl⟩
  | i :: rest, j, s, ⟨live, text, pc, small, found, decoded, fits, ok⟩ => by
    obtain ⟨trace, run, len⟩ := run_block link r member rest (j + i.len) (X86.step i s) ok
    exact ⟨_, Run.local live text r member j pc small found decoded fits run, by simp [len]⟩

/-- An 8-byte store at `a` whose bytes are away from every text byte. -/
def TextApart (link : Link) (a : Val) : Prop :=
  ∀ p : Val, (p - link.base).toNat < textSize → 8 ≤ (p - a).toNat

theorem text_delta {link : Link} {r : Routine} (member : r ∈ routines) {j : Nat} (hj : j < r.bytes.size) :
    (link.base + BitVec.ofNat 64 (r.offset + j) - link.base).toNat < textSize := by
  have := routines_end r member
  rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)

theorem TextLoaded.store {link : Link} {m : Mem} {a v : Val} (apart : TextApart link a)
    (h : TextLoaded link m) : TextLoaded link (m.writeSize .q a v) := by
  intro r member j hj
  rw [store_outside _ _ _ _ (apart _ (text_delta member hj))]
  exact h r member j hj

theorem TextLoaded.frame {link : Link} {m m' : Mem}
    (same : ∀ p : Val, (p - link.base).toNat < textSize → m'.read p = m.read p)
    (h : TextLoaded link m) : TextLoaded link m' := by
  intro r member j hj
  rw [same _ (text_delta member hj)]
  exact h r member j hj

/-- Region facts in delta form. -/
theorem in_region (R : Crypto.Baseline.Region) (valid : R.Valid) {p : Val} (h : (p - R.base).toNat < R.bytes) :
    R.Contains p := by
  have := Crypto.ARM64.Imported.caller_region_contains_offset R valid (p - R.base).toNat h
  rwa [Crypto.ARM64.Imported.address_reconstruct] at this

theorem apart_delta {A B : Crypto.Baseline.Region} (vA : A.Valid) (vB : B.Valid) (d : A.Disjoint B)
    {p : Val} (h : (p - A.base).toNat < A.bytes) : B.bytes ≤ (p - B.base).toNat :=
  Crypto.ARM64.Imported.caller_outside_delta B vB p (fun inB => d p ⟨in_region A vA h, inB⟩)

/-- A store of 8 bytes at offset `k` of `B` leaves the bytes of a region apart from `B`. -/
theorem store_apart {A B : Crypto.Baseline.Region} (vA : A.Valid) (vB : B.Valid) (d : A.Disjoint B)
    (k : Nat) (hk : k + 8 ≤ B.bytes) (m : Mem) (v : Val) {p : Val} (h : (p - A.base).toNat < A.bytes) :
    (m.writeSize .q (B.base + BitVec.ofNat 64 k) v).read p = m.read p :=
  store_outside _ _ _ _ (Crypto.ARM64.Imported.region_store_delta _ _ k B.bytes 8 hk (apart_delta vA vB d h))

end Ssz.X86_64
