import SszProofs.RISCV64.ssz_encode_value.Head

/-! A load of a public u64 (descriptor, `Ctx`, slot or value word) as one `RunG` block. -/

namespace Ssz.RISCV64.ssz_encode_value.G

open Crypto.RISCV64
open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.ssz_encode_value (Call Good Q RunG Inv PubNc toNat_of)

local notation "ofN" => BitVec.ofNat 64

variable {C : Call} {N k : Nat} {R : V} {M : Mp}

theorem ldp {N' : Nat} {dst b : Reg} {imm vb : Addr} {x : Nat}
    (listed : localAt N = some (.base (.scalar ⟨.load .double dst b imm, k⟩))) (hN : N + k ≤ imageSpan)
    (even : N % 2 = 0) (hd0 : dst ≠ 0) (hb : ∀ e m', Good C e m' → R e m' b = some vb)
    (ha : vb + imm = ofN x) (hx8 : x % 8 = 0) (hfit : x + 8 ≤ 2 ^ 64) (hpub : PubNc C.m C.a x 8)
    (hM : ∀ e m' mem, M e m' mem → ∃ W H, Inv C e m' W H mem) (hN' : N + k = N' := by omega) :
    RunG C N R M N' (upd R dst fun _ _ => ofN (u64At C.m x)) M 1 :=
  ld listed hN even hd0 hb (fun _ _ _ => by rw [ha, toNat_of (by omega)]; exact hx8)
    (fun e m' g => by rw [ha]; exact g.canR fun i hi => (hpub i hi).1)
    (fun e m' g mem hm => by
      obtain ⟨W, H, I⟩ := hM e m' mem hm
      rw [ha]; exact I.pub64 g hpub)
    (fun e m' g => by rw [ha]; exact g.qRead (w := .double) fun i hi => (hpub i hi).1) hN'

end Ssz.RISCV64.ssz_encode_value.G
