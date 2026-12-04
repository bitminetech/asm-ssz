import SszModels.X86_64.Coverage.Check

/-! Decode coverage of `ssz_active_fields_word`, written by tests/runner/generate_x86_64_ssz_image.py.
The starts come from a linear sweep; the kernel checks each one. -/
namespace Ssz.X86_64.Coverage.ActiveFieldsWord

def part0 : List Nat := [0x0, 0x7, 0xf, 0x17, 0x1f, 0x23, 0x27, 0x2b, 0x2f, 0x32, 0x34, 0x38, 0x3c, 0x3f, 0x43, 0x46, 0x4c, 0x4f, 0x53, 0x57, 0x5a, 0x5c, 0x5e]

def starts : List Nat := part0

theorem part0_ok : ∀ o ∈ part0, siteOk active_fields_word starts o = true := by decide +kernel

theorem cert : Cert active_fields_word starts where
  entry := by decide
  sites o h := by
    unfold starts at h
    exact part0_ok o h

end Ssz.X86_64.Coverage.ActiveFieldsWord
