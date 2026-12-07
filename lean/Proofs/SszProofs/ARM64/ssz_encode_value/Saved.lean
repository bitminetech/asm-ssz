import SszProofs.ARM64.ssz_encode_value.LoopH

/-! The saved cursor word survives the loop stores and child calls. -/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.EncodeValue

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

def SavedOut (e : Env) (m : Bytes) (a : Args) (mem : Memory) : Prop :=
  mem.read64 ((T0 e).sp + 136#64) = Oc m a

variable {e : Env} {m : Bytes} {a : Args}

theorem saved_at_start : SavedOut e m a (M1 e m a) := by
  unfold SavedOut M1
  exact read64_write64_same _ _ _

theorem saved_addr (A : Adm e m a) (he : entry m a) {i : Nat} (hi : i < 8) :
    let p := (T0 e).sp + 136#64 + BitVec.ofNat 64 i
    Contract.stack e p ∧ (T0 e).sp.toNat ≤ p.toNat := by
  obtain ⟨_, hsp, _⟩ := T0_sp he A
  have eq : (T0 e).sp + 136#64 + BitVec.ofNat 64 i =
      e.state.sp + (0 - BitVec.ofNat 64 144) + BitVec.ofNat 64 (136 + i) := by
    simp only [sp_T0, S0, BitVec.ofNat_add, BitVec.add_assoc]
  refine ⟨?_, ?_⟩
  · rw [eq]; exact frame_k A he (by omega)
  · have h : (T0 e).sp.toNat + 136 + i < 2 ^ 64 := by have := e.state.sp.isLt; omega
    rw [BitVec.toNat_add, BitVec.toNat_add, toNat_ofNat_lt (by omega : i < 2 ^ 64)]
    change (T0 e).sp.toNat ≤ (((T0 e).sp.toNat + 136) % 2 ^ 64 + i) % 2 ^ 64
    rw [Nat.mod_eq_of_lt (by omega : (T0 e).sp.toNat + 136 < 2 ^ 64), Nat.mod_eq_of_lt h]
    omega

theorem saved_after {mem mem' : Memory} (A : Adm e m a) (he : entry m a) (saved : SavedOut e m a mem)
    (h : ∀ p, ¬writable m a p → ¬(Contract.stack e p ∧ p.toNat < (T0 e).sp.toNat) →
      mem'.read8 p = mem.read8 p) : SavedOut e m a mem' := by
  unfold SavedOut at saved ⊢
  refine (read64_congr (m := mem) (m' := mem') (fun i hi => ?_)).trans saved
  obtain ⟨s, lower⟩ := saved_addr A he hi
  apply h _ ((A.stackApart _ s).2.2)
  exact fun hp => by omega

theorem saved_after_cursor {mem : Memory} (A : Adm e m a) (he : entry m a)
    (saved : SavedOut e m a mem) (word : BitVec 64) :
    SavedOut e m a (mem.write64 (Kc a + 0#64) word) := by
  apply saved_after A he saved
  intro p h _
  exact read8_write64_out _ _ _ _ (fun hp => h (cur_w he p hp))

theorem saved_after_child {mem mem' : Memory}
    (saved : SavedOut e m a mem) {P B F : BitVec 64}
    (hm : mem' = ((mem.write64 ((T0 e).sp + 0x60#64) P).write64 ((T0 e).sp + 0x68#64) B).write64
      ((T0 e).sp + 0x70#64) F) : SavedOut e m a mem' := by
  unfold SavedOut at saved ⊢
  rw [hm]
  have s1 := sep8_offsets ((T0 e).sp) 112 136 (by omega) (by decide) (by decide)
  have s2 := sep8_offsets ((T0 e).sp) 104 136 (by omega) (by decide) (by decide)
  have s3 := sep8_offsets ((T0 e).sp) 96 136 (by omega) (by decide) (by decide)
  rw [read64_write64_sep _ _ _ _ s1, read64_write64_sep _ _ _ _ s2, read64_write64_sep _ _ _ _ s3]
  exact saved

end Ssz.ARM64.ssz_encode_value
