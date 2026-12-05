import SszProofs.X86_64.ssz_decode_value.PathE16

/-! Group (e) on x86-64, the continuation at label 67 (offset 1842): the offset checks of a
variable size vector or list part are done.

`J67 SB e m a`: from every state at 1842 that meets the conditions below, `Fin`. The state:
- the entry table is accepted: `varTable` gives `count` and `checkOffsets` accepts it (the
  walk of the call has not refused);
- registers: RSI = the table address (`stp.pos`, the cursor position), R8 = `count`,
  R14 = the `PartRef` address `r`, R15 = `b`, RBP = the scope; RBX, R12, R13 as in `Core`;
- locals: `0x48` = the element's node address, `0x50` = `count`;
- the cursor words are those of `stp` (`CurAt`), the part is `PartAt` (state `stp`);
- budget: `n` steps so far, at most `256 + 16 * count` (the head, the checks, and 16 steps of
  at most one turn of the loop at 65 for each entry).
The code at 1842: `mov %rsi, 0x58(%rsp)`, `mov 0x8(%r13), %rax`, `WRITE_PARTREF %rax, %r8`
(1851 .. 1867), `lea (%rsi,%r8,4), %rax`, `mov %rax, (%r13)` (cursor pos), `movq $0, 0x60(%rsp)`,
then the loop at 68 and label 288. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt PartAt varTable)

section
variable (SB : Bytes → Args → Nat) (e : Env) (m : Bytes) (a : Args)

/-- 1842 (label 67), the nested values of a variable size vector or list part. -/
def J67 : Prop :=
  ∀ u n r b stp count, Reach e m a u n → count < 2 ^ 62 → n ≤ 256 + 16 * count → Core e m a u →
    u.rip = pcOf dv e.link 1842 →
    PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b stp →
    (nd m a).kind ≠ kindContainer → (nd m a).kind ≠ kindByteList → (nd m a).kind ≠ kindBitList →
    (el m a).sszSize = 0 → ¬((nd m a).kind ≠ kindVector ∧ scope m a = 0) →
    Ssz.Proofs.Reference.CallSite.DecodeRel.varTable m (nd m a) (scope m a) (endAddr m a) stp.pos = .ok count →
    checkOffsets m stp.pos (scope m a) count = .ok () →
    u.regs.get .r14 = nv r → u.regs.get .r15 = nv b → u.regs.get .rbp = nv (scope m a) →
    u.regs.get .rsi = nv stp.pos → u.regs.get .r8 = nv count →
    lw e u 0x48 = nv ((D m a).nodeAddr (nd m a).element) → lw e u 0x50 = nv count →
    CurAt e m a u stp → Fin SB e m a

end

end Ssz.X86_64.ssz_decode_value
