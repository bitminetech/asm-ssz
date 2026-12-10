import SszProofs.RISCV64.ssz_encode_value.Fields2a

/-! Pass 2 of label 40: one whole field (a fixed field is skipped; a variable field writes
its offset in write mode, then is encoded by a call). -/

namespace Ssz.RISCV64.ssz_encode_value

open Crypto.RISCV64
open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.ssz_child_level (regsOf regsOf_weaken)
open Ssz.Proofs.Reference.CallSite.EncodeChild
open Ssz.RISCV64.ssz_encode_value.G (V Mp upd)
open Ssz.RISCV64.ssz_encode_value.Listed

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

section
variable {C : Call} (IH : IHyp C) (hBl : frameBytes * levels C.m C.a ≤ C.B) (hBb : C.B ≤ bound)
  (href : entry C.m C.a) {v : Nat}
  (hb : encBody (D C.m C.a) C.m (nodeIndex C.m C.a) (slotRef C.m C.a) = .fields v)
include IH hBl hBb href hb

/-- A fixed field of pass 2: skipped. -/
theorem iterP2fix {n : Nat} (hn : (fsOf C).length = n) {k : Nat} (hk : k < (fsOf C).length) (hv : ¬fieldVariable (fld C k) = true) :
    RunG C 0x11ea (viewP1 C v n k) (fun e m' => Inv C e m' (P2 C v k) (holes2 C k))
      0x11ea (viewP1 C v n (k + 1)) (fun e m' => Inv C e m' (P2 C v (k + 1)) (holes2 C (k + 1)))
      (step2 C v k (writes C.m C.a)) := by
  subst hn
  have sp := span_ge
  obtain ⟨hlen, hcount, h59⟩ := fields_facts IH hBl hBb href hb
  have pre := p2pre IH hBl hBb href hb hk (M := fun e m' => Inv C e m' (P2 C v k) (holes2 C k)) Inv.any
  have hv0 : fieldVariable (fld C k) = false := by simpa using hv
  have hf0 : (fld C k).flags % 2 = 0 := by
    have := hv0; unfold fieldVariable at this; simp at this; omega
  have hP : P2 C v (k + 1) = P2 C v k := by
    show varBefore _ _ _ (k + 1) _ = _
    rw [varBefore_succ _ _ _ _ hk, ← fld_eq hk]; unfold varStep; rw [if_neg (by rw [hv0]; decide)]
  have S := ((pre.trans (G.brT at_1ee (by omega) (by decide) (T := 0x126a)
      (vx := fun _ _ => ofN ((fld C k).flags % 2)) (vy := fun _ _ => 0) (fun _ _ _ => by simp [viewP1a, upd])
      (fun _ _ _ => by simp (config := {decide := true}) [viewP1a, upd, Function.update_apply]; rfl)
      (fun _ _ _ => by simp [Branch.taken, hf0]) (by decide))).trans
    (G.addi at_25a (by omega) (by decide) (by decide) (v := fun _ _ => ofN k) (val := fun _ _ => ofN (k + 1))
      (fun _ _ _ => by simp (config := {decide := true}) [viewP1a, upd, Function.update_apply]; rfl)
      (fun _ _ _ => by addrEq))).trans
    (G.jump at_25c (by omega) (by decide) (T := 0x11ea) (by decide))
  refine (RunG.mono S (fun _ _ _ _ _ h => h) (fun _ _ _ _ h => h) ?_ ?_).le ?_
  · intro e m' _; unfold viewP1 coreL; wk
  · intro e m' g mem I
    rw [hP]
    exact I.holes fun i h => by
      obtain ⟨j, hj, hjn, h1, h2, h3⟩ := h
      refine ⟨j, ?_, hjn, h1, h2, h3⟩
      rcases Nat.lt_or_ge k j with h | h
      · omega
      · have : j = k := by omega
        subst this; exact absurd h1 hv
  · unfold step2; rw [if_neg hv]

end

end Ssz.RISCV64.ssz_encode_value
