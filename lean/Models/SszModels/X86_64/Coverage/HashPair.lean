import SszModels.X86_64.Coverage.Check

/-! Decode coverage of `ssz_hash_pair`, written by tests/runner/generate_x86_64_ssz_image.py.
The starts come from a linear sweep; the kernel checks each one. -/
namespace Ssz.X86_64.Coverage.HashPair

def part0 : List Nat := [0x0, 0x1, 0x2, 0x4, 0x6, 0x8, 0xa, 0xe, 0x12, 0x16, 0x19, 0x1d, 0x21, 0x25, 0x28, 0x2c, 0x30, 0x34, 0x38, 0x3b, 0x3f, 0x43, 0x47, 0x4a, 0x4e, 0x52, 0x56, 0x59, 0x5c, 0x61, 0x63, 0x67, 0x69, 0x6b, 0x6d, 0x6f, 0x70, 0x71]

def starts : List Nat := part0

theorem part0_ok : ∀ o ∈ part0, siteOk hash_pair starts o = true := by decide +kernel

theorem cert : Cert hash_pair starts where
  entry := by decide
  sites o h := by
    unfold starts at h
    exact part0_ok o h

end Ssz.X86_64.Coverage.HashPair
