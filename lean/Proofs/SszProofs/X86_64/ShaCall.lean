import SszProofs.X86_64.Fetch
import SszProofs.X86_64.Step
import SszProofs.X86_64.Memory
import Proofs.X86_64.SerialContract

/-! The call to `crypto_sha256`. asm-crypto proves its execution as a run of
its own fetch on its image at `link.sha`; in the linked machine the asm-ssz
fetch finds no routine there, so the same instructions form a `Run`. -/
namespace Ssz.X86_64
open X86

theorem routines_end : ∀ r ∈ routines, r.offset + r.bytes.size ≤ textSize := by decide +kernel

theorem routineAt_none {off : Nat} (h : textSize ≤ off) : routineAt off = none := by
  unfold routineAt
  rw [List.find?_eq_none]
  intro r hr
  have := routines_end r hr
  simp only [Bool.and_eq_true, decide_eq_true_eq, not_and, Nat.not_lt]
  omega

theorem fetch_outside {link : Link} {s : Cpu} (h : textSize ≤ (s.rip - link.base).toNat) :
    fetch link s = none := by
  unfold fetch
  simp only [routineAt_none h]
  rfl

theorem sha_away {link : Link} (valid : link.Valid) (off : Nat) (h : off < Crypto.X86_64.image.size) :
    textSize ≤ (link.sha + BitVec.ofNat 64 off - link.base).toNat := by
  have hs := valid.sha
  have ht := valid.text
  have hb := link.base.isLt
  have hsh := link.sha.isLt
  rw [delta_toNat, BitVec.toNat_add, BitVec.toNat_ofNat]
  have : off % 2 ^ 64 = off := Nat.mod_eq_of_lt (by omega)
  rw [this]
  rcases valid.apart with a | a <;> omega

/-- The asm-crypto execution of `crypto_sha256` is a run of the linked machine. -/
theorem lift_sha {link : Link} (valid : link.Valid) {s : Cpu} {trace : List (Val × Instr)} {out : Cpu}
    (run : Crypto.X86_64.Execution link.sha s trace out) : Run link s trace out := by
  induction run with
  | nil => exact .nil _
  | @cons s next out i trace fetched executed _ ih =>
    have live : s.ms = none := by
      cases h : s.ms with
      | none => rfl
      | some e => simp [Crypto.X86_64.stepLoaded, Cpu.stopped, h, guard, failure] at executed
    have eq : X86.step i s = next := by
      simpa [Crypto.X86_64.stepLoaded, Cpu.stopped, live, guard, fetched] using executed
    obtain ⟨off, pc, bound⟩ := Crypto.X86_64.fetched_extent fetched
    have away : textSize ≤ (s.rip - link.base).toNat := by
      rw [pc]
      have : Crypto.X86_64.codeEnd < Crypto.X86_64.image.size := by decide +kernel
      exact sha_away valid off (by omega)
    have linked : fetchLinked link s = some i := by
      simp [fetchLinked, fetch_outside away, fetched]
    exact .step live linked (eq ▸ ih)

end Ssz.X86_64
