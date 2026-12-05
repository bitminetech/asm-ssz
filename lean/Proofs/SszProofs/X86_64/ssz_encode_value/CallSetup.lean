import SszProofs.X86_64.ssz_encode_value.Call

/-! The memory of a recursive call (`mcall`: the caller's memory with the return address
pushed) meets `EncodeCall.ChildSetup`, so the reference call-site lemma gives the child's
entry, its result and its footprint. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- The memory right after the `call` at offset `J`. -/
def mcall (e : Env) (u : Cpu) (J : Nat) : Mem := u.mem.writeSize .q (nv (R e - 144)) (pcAt e.link (J + 5))

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem apart_of_stack (T n : Nat) (hT : T + n ≤ 2 ^ 64) (ns : ∀ k < n, ¬stack e (nv (T + k)))
    (B w : Nat) (st : ∀ x, B ≤ x → x < B + w → stack e (nv x)) (hw : 1 ≤ w) : n = 0 ∨ B + w ≤ T ∨ T + n ≤ B := by
  by_contra c0
  obtain ⟨M, hM1, hM2, hM3⟩ : ∃ M, B ≤ M ∧ T ≤ M ∧ (M = B ∨ M = T) := by
    by_cases hc : B ≤ T
    · exact ⟨T, hc, le_refl _, Or.inr rfl⟩
    · exact ⟨B, le_refl _, by omega, Or.inl rfl⟩
  have k : M - T < n := by omega
  have w' := ns _ k
  rw [show T + (M - T) = M by omega] at w'
  exact w' (st M hM1 (by omega))

theorem mcall_other (b2 : 288 ≤ e.bound) (u : Cpu) (J : Nat) (p : Address) (hp : ¬stack e p) :
    (mcall e u J).read p = u.mem.read p := by
  have r := h.rR
  have r2 := h.room
  have r3 : R e ≥ 280 := by unfold R; omega
  unfold mcall
  rw [store_nat_outside _ _ (by omega) _ _ ?_]
  by_contra c0
  apply hp
  have : p = nv p.toNat := by simp
  rw [this]
  exact h.low_stack b2 _ (by unfold R at *; omega) (by omega)

theorem readable_mcall (b2 : 288 ≤ e.bound) (u : Cpu) (J : Nat) (ok : MemOK e m a u.mem) (p : Address)
    (hp : readable m a p) (nw : ¬writable m a p) : (mcall e u J).read p = m p := by
  rw [h.mcall_other b2 u J p (h.readable_not_stack hp), ok.keep p (h.readable_not_stack hp) nw]

theorem frame_ns (x : Nat) (hx : R e + 8 - e.bound ≤ x) (hx' : x < R e + 8) : stack e (nv x) := by
  have r := h.rR
  rw [h.stack_iff, ← show R e = (e.cpu.regs.get .rsp).toNat from rfl, nv_toNat (by omega)]; omega

set_option maxHeartbeats 4000000 in
/-- The call memory meets `ChildSetup` with the child slot at `SP`. -/
theorem child_setup (b2 : 288 ≤ e.bound) (hpos : 0 < encodedLength m a) {u : Cpu} {J j : Nat} {t : SlotRef} {pre : ByteArray}
    {H : Nat → Prop} (c : AtCall e m a u J j t pre H) :
    Ssz.Proofs.Reference.CallSite.EncodeCall.ChildSetup m (mcall e u J).read a j t (R e - 136) pre.size := by
  have r := h.rR
  have r2 := h.room
  have r3 : R e ≥ 280 := by unfold R; omega
  have al := h.aligned
  have cf := h.cursorFits
  have ok := c.base.mem
  have loc : ∀ d, d + 8 ≤ 32 → u64At (mcall e u J).read (R e - 136 + d) = u64At u.mem.read (R e - 136 + d) := by
    intro d hd; unfold mcall; exact ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _
  have cns : ∀ k < 16, ¬stack e (nv (a.cursor + k)) := fun k hk =>
    h.readable_not_stack (Or.inr (Or.inr (Or.inl (by
      show a.cursor ≤ (nv _).toNat ∧ (nv _).toNat < a.cursor + 16
      rw [nv_toNat (by omega)]; omega))))
  refine ⟨fun p hp => h.readable_mcall b2 u J ok p (Or.inl hp) (h.shared_frozen hp),
    fun p hp => h.readable_mcall b2 u J ok p (Or.inr (Or.inr (Or.inr hp))) (h.span_frozen hp), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have l0 := loc 0 (by omega)
    rw [Nat.add_zero] at l0
    show (⟨u64At _ (R e - 136), u64At _ (R e - 136 + 8), u64At _ (R e - 136 + 16)⟩ : SlotRef) = t
    rw [l0, loc 8 (by omega), loc 16 (by omega), c.s0, c.s8, c.s16]
  · obtain ⟨q, hq⟩ : ∃ q, R e = 16 * q + 8 := ⟨R e / 16, by omega⟩
    show (R e - 136) % 8 = 0
    rw [hq]; omega
  · show R e - 136 + 32 ≤ 2 ^ 64; omega
  · rcases h.apart_of_stack a.cursor 16 (by omega) cns (R e - 136) 32
      (fun x lo hi => h.frame_ns x (by have := h.bound144; omega) (by omega)) (by omega) with c0 | c0 | c0
    · omega
    · exact Or.inr c0
    · exact Or.inl c0
  · intro hw
    have room := h.outRoom
    rcases h.apart_of_stack (out m a) (encodedLength m a) (by omega)
      (fun k hk => h.writable_not_stack (h.out_writable hw k hk)) (R e - 136) 32
      (fun x lo hi => h.frame_ns x (by have := h.bound144; omega) (by omega)) (by omega) with c0 | c0 | c0
    · omega
    · exact Or.inr c0
    · exact Or.inl c0
  · have ap := h.apart_of_stack a.cursor 8 (by omega) (fun k hk => cns k (by omega)) (R e - 144) 8
      (fun x lo hi => h.low_stack b2 x (by unfold R at *; omega) (by omega)) (by omega)
    have cu : u64At (mcall e u J).read a.cursor = u64At u.mem.read a.cursor := by
      unfold mcall; exact ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _
    exact ⟨by rw [← c.out.1]; exact u64_lt _ _, by rw [cu, c.out.1]⟩

end Setup

end Ssz.X86_64.ssz_encode_value
