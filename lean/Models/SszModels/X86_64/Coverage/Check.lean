import SszModels.X86_64.Decode

/-! Every byte that control flow can reach in the asm-ssz x86-64 image
decodes. For each routine, a linear scan from its entry decodes every
instruction up to its last byte, and the scan is closed: each fall-through,
branch and jump lands on a scanned instruction start of the same routine, and
each call goes to a routine entry or to `crypto_sha256` through `shaFields`.
`Reachable` is the smallest set of offsets that contains the entry and is
closed under those successors; `reachable_decodes` shows each one decodes. -/
namespace Ssz.X86_64
open X86

/-- How control leaves an instruction. Targets are offsets in `.text`
for calls and offsets in the routine for branches and jumps. -/
inductive Flow where
  | next
  | repeat
  | branch (target : Int)
  | jump (target : Int)
  | call (target : Int)
  | callSha
  | ret
  deriving DecidableEq

def flowOf (r : Routine) (off : Nat) (i : Instr) : Flow :=
  let next : Int := off + i.len
  match i.op with
  | .jmp (.rel d) => .jump (next + d.toInt)
  | .jcc _ d => .branch (next + d.toInt)
  | .call (.rel d) => if r.offset + off + 1 ∈ shaFields then .callSha else .call (r.offset + next + d.toInt)
  | .ret => .ret
  | .repstrop .. => .repeat
  | _ => .next

def decodeSite (r : Routine) (off : Nat) : Option (Nat × Flow) := do
  let i ← decodeAt r.bytes off
  return (i.len, flowOf r off i)

structure Site where
  offset : Nat
  width : Nat
  flow : Flow
  deriving DecidableEq

def scan (decode : Nat → Option (Nat × Flow)) (limit pc : Nat) : Nat → Option (List Site)
  | 0 => if pc = limit then some [] else none
  | fuel + 1 => do
    if pc = limit then return []
    let (width, flow) ← decode pc
    guard (0 < width ∧ pc + width ≤ limit)
    let rest ← scan decode limit (pc + width) fuel
    return ⟨pc, width, flow⟩ :: rest

def entries : List Int := routines.map fun r => (r.offset : Int)

/-- Local successors of one scanned instruction. -/
def Flow.falls : Flow → Bool
  | .jump _ | .ret => false
  | _ => true

def siteClosed (r : Routine) (starts : List Nat) (s : Site) : Bool :=
  let isStart (t : Int) : Bool := 0 ≤ t && starts.contains t.toNat
  (!s.flow.falls || starts.contains (s.offset + s.width)) &&
  match s.flow with
  | .branch t | .jump t => isStart t
  | .call t => entries.contains t
  | _ => true

def Routine.check (r : Routine) : Bool :=
  match scan (decodeSite r) r.bytes.size 0 r.bytes.size with
  | none => false
  | some sites =>
    let starts := sites.map Site.offset
    0 < r.bytes.size && sites.all (siteClosed r starts)

inductive Reachable (r : Routine) : Nat → Prop where
  | entry : Reachable r 0
  | next {off width flow} : Reachable r off → decodeSite r off = some (width, flow) →
      flow.falls = true → Reachable r (off + width)
  | target {off width flow} {t : Int} : Reachable r off → decodeSite r off = some (width, flow) →
      (flow = .branch t ∨ flow = .jump t) → Reachable r t.toNat

theorem scan_sound {decode : Nat → Option (Nat × Flow)} {limit : Nat} :
    ∀ fuel pc sites, scan decode limit pc fuel = some sites →
      (∀ s ∈ sites, decode s.offset = some (s.width, s.flow) ∧ 0 < s.width ∧ s.offset + s.width ≤ limit) ∧
      (pc = limit ∨ pc ∈ sites.map Site.offset) ∧
      (∀ s ∈ sites, s.offset + s.width = limit ∨ s.offset + s.width ∈ sites.map Site.offset)
  | 0, pc, sites, h => by
    simp only [scan] at h
    split at h
    · cases h; exact ⟨by simp, .inl ‹_›, by simp⟩
    · cases h
  | fuel + 1, pc, sites, h => by
    simp only [scan] at h
    by_cases stop : pc = limit
    · simp only [stop, if_true, pure] at h
      cases h; exact ⟨by simp, .inl stop, by simp⟩
    · simp only [stop, if_false] at h
      cases hd : decode pc with
      | none => simp [hd] at h
      | some wf =>
        obtain ⟨width, flow⟩ := wf
        by_cases ok : 0 < width ∧ pc + width ≤ limit
        · cases hr : scan decode limit (pc + width) fuel with
          | none => simp [hd, ok, hr, guard, failure] at h
          | some rest =>
            simp only [hd, ok, hr, guard, bind, Option.bind, pure] at h
            cases h
            obtain ⟨sound, first, closed⟩ := scan_sound fuel (pc + width) rest hr
            refine ⟨?_, .inr (by simp), ?_⟩
            · intro s hs
              rcases List.mem_cons.mp hs with rfl | hs
              · exact ⟨hd, ok.1, ok.2⟩
              · exact sound s hs
            · intro s hs
              rcases List.mem_cons.mp hs with rfl | hs
              · rcases first with e | e
                · exact .inl e
                · exact .inr (List.mem_cons_of_mem _ e)
              · rcases closed s hs with e | e
                · exact .inl e
                · exact .inr (List.mem_cons_of_mem _ e)
        · simp [hd, ok, guard, failure] at h

/-- A reachable offset starts a scanned instruction, which decodes and fits
in the routine. Its calls go to a routine entry or to `crypto_sha256`. -/
theorem reachable_decodes {r : Routine} (checked : r.check = true) {off : Nat}
    (reach : Reachable r off) :
    ∃ width flow, decodeSite r off = some (width, flow) ∧ 0 < width ∧ off + width ≤ r.bytes.size ∧
      ∀ t, flow = .call t → t ∈ entries := by
  unfold Routine.check at checked
  split at checked
  · cases checked
  rename_i sites hscan
  obtain ⟨sound, first, _⟩ := scan_sound _ _ _ hscan
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at checked
  obtain ⟨nonempty, closed⟩ := checked
  have site : ∀ {o}, o ∈ sites.map Site.offset →
      ∃ s ∈ sites, s.offset = o := by
    intro o h
    obtain ⟨s, hs, e⟩ := List.mem_map.mp h
    exact ⟨s, hs, e⟩
  have inSites : ∀ {o}, Reachable r o → o ∈ sites.map Site.offset := by
    intro o reach
    induction reach with
    | entry =>
      rcases first with e | e
      · omega
      · exact e
    | @next o w f _ hd falls ih =>
      obtain ⟨s, hs, rfl⟩ := site ih
      obtain ⟨sd, _, _⟩ := sound s hs
      rw [sd] at hd
      cases hd
      have c := closed s hs
      simp only [siteClosed, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at c
      rcases c.1 with bad | good
      · rw [falls] at bad; cases bad
      · exact List.elem_iff.mp good
    | @target o w f t _ hd which ih =>
      obtain ⟨s, hs, rfl⟩ := site ih
      obtain ⟨sd, _, _⟩ := sound s hs
      rw [sd] at hd
      cases hd
      have c := (closed s hs)
      simp only [siteClosed, Bool.and_eq_true] at c
      have c2 := c.2
      rcases which with e | e <;> rw [e] at c2 <;>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at c2 <;> exact List.elem_iff.mp c2.2
  obtain ⟨s, hs, rfl⟩ := site (inSites reach)
  obtain ⟨sd, pos, fits⟩ := sound s hs
  refine ⟨s.width, s.flow, sd, pos, fits, ?_⟩
  intro t e
  have c := closed s hs
  simp only [siteClosed, Bool.and_eq_true] at c
  have c2 := c.2
  rw [e] at c2
  exact List.elem_iff.mp c2

/-! ## Checking a list of instruction starts

`Routine.check` scans a whole routine in one kernel evaluation, which is too slow
for the largest routines. A certificate names the instruction starts instead;
each start is checked on its own, so the check splits into small parts. -/

/-- The start `o` decodes inside `r`, and its successors are starts or routine entries. -/
def siteOk (r : Routine) (starts : List Nat) (o : Nat) : Bool :=
  match decodeSite r o with
  | none => false
  | some (w, f) =>
    decide (0 < w) && decide (o + w ≤ r.bytes.size) && (!f.falls || starts.contains (o + w)) &&
      match f with
      | .branch t | .jump t => decide (0 ≤ t) && starts.contains t.toNat
      | .call t => entries.contains t
      | _ => true

/-- A certificate of decode coverage: the entry is a start, and every start is checked. -/
structure Cert (r : Routine) (starts : List Nat) : Prop where
  entry : 0 ∈ starts
  sites : ∀ o ∈ starts, siteOk r starts o = true

theorem siteOk_facts {r : Routine} {starts : List Nat} {o : Nat} (h : siteOk r starts o = true) :
    ∃ w f, decodeSite r o = some (w, f) ∧ 0 < w ∧ o + w ≤ r.bytes.size ∧
      (f.falls = true → o + w ∈ starts) ∧ (∀ t, (f = .branch t ∨ f = .jump t) → t.toNat ∈ starts) ∧
      (∀ t, f = .call t → t ∈ entries) := by
  unfold siteOk at h
  split at h
  · cases h
  rename_i w f hd
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨pos, fits⟩, falls⟩, rest⟩ := h
  refine ⟨w, f, hd, pos, fits, ?_, ?_, ?_⟩
  · intro hf
    rcases falls with bad | good
    · rw [hf] at bad; cases bad
    · exact List.elem_iff.mp good
  · intro t ht
    rcases ht with rfl | rfl <;>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at rest <;> exact List.elem_iff.mp rest.2
  · intro t ht
    subst ht
    exact List.elem_iff.mp rest

/-- With a certificate, every reachable offset is a start, decodes and fits in the
routine, and its calls go to a routine entry or to `crypto_sha256`. -/
theorem cert_decodes {r : Routine} {starts : List Nat} (c : Cert r starts) {off : Nat}
    (reach : Reachable r off) :
    ∃ width flow, decodeSite r off = some (width, flow) ∧ 0 < width ∧ off + width ≤ r.bytes.size ∧
      ∀ t, flow = .call t → t ∈ entries := by
  have inStarts : ∀ {o}, Reachable r o → o ∈ starts := by
    intro o reach
    induction reach with
    | entry => exact c.entry
    | @next o w f _ hd falls ih =>
      obtain ⟨w', f', hd', -, -, fs, -, -⟩ := siteOk_facts (c.sites o ih)
      rw [hd'] at hd
      cases hd
      exact fs falls
    | @target o w f t _ hd which ih =>
      obtain ⟨w', f', hd', -, -, -, ts, -⟩ := siteOk_facts (c.sites o ih)
      rw [hd'] at hd
      cases hd
      exact ts t which
  obtain ⟨w, f, hd, pos, fits, -, -, calls⟩ := siteOk_facts (c.sites off (inStarts reach))
  exact ⟨w, f, hd, pos, fits, calls⟩

end Ssz.X86_64
