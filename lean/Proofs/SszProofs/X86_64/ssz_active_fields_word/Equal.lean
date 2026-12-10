import SszProofs.X86_64.ssz_active_fields_word.Final

/-! `ssz_active_fields_word` on x86-64 against its contract `Ssz.Contract.ActiveFieldsWord.spec`. -/
namespace Ssz.X86_64.ssz_active_fields_word
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ActiveFieldsWord Ssz.Contract.L0 Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- One access in the footprint. -/
def Ok1 (e : Env) (m : Bytes) (a : Args) (x : DataAccess) : Prop :=
  ∀ j < x.bytes, stack e (x.address + BitVec.ofNat 64 j) ∨ code e.link (x.address + BitVec.ofNat 64 j) ∨
    (if x.write then writable m a (x.address + BitVec.ofNat 64 j)
      else readable m a (x.address + BitVec.ofNat 64 j) ∨ writable m a (x.address + BitVec.ofNat 64 j))

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem ok_wr (c : Val) (hc : c.toNat + 8 ≤ 32) : Ok1 e m a ⟨true, nv a.out + c, 8⟩ := by
  intro j hj
  have hj' : j < 8 := hj
  right; right
  have of := h.outFits
  show Within a.out 32 (nv a.out + c + BitVec.ofNat 64 j)
  rw [ofNat_add_val, ← BitVec.ofNat_add, Nat.add_assoc]
  exact within_nv (k := c.toNat + j) of (by omega)

theorem ok_byte (v : Val) (hv : v.toNat < 32) (w : Bool) : Ok1 e m a ⟨w, nv a.out + v, 1⟩ := by
  intro j hj
  have hj' : j < 1 := hj
  right; right
  have of := h.outFits
  have hw : Within a.out 32 (nv a.out + v + BitVec.ofNat 64 j) := by
    rw [ofNat_add_val, ← BitVec.ofNat_add, Nat.add_assoc]
    exact within_nv (k := v.toNat + j) of (by omega)
  cases w
  · exact Or.inr hw
  · exact hw

theorem ok_desc (x : Nat) (c : Val) (lo : a.desc ≤ x + c.toNat) (hi : x + c.toNat + 8 ≤ a.desc + (descriptorAt m a.desc).size) :
    Ok1 e m a ⟨false, nv x + c, 8⟩ := by
  intro j hj
  have hj' : j < 8 := hj
  right; right
  have l := h.layout.1
  show readable m a (nv x + c + BitVec.ofNat 64 j) ∨ writable m a (nv x + c + BitVec.ofNat 64 j)
  left
  rw [ofNat_add_val, ← BitVec.ofNat_add]
  right
  unfold descriptorBytes Within
  rw [toNat_ofNat_lt (by omega)]
  omega

theorem ok_ctx : Ok1 e m a ⟨false, nv a.ctx + 8, 8⟩ := by
  intro j hj
  have hj' : j < 8 := hj
  right; right
  have cf := h.ctxFits
  show readable m a (nv a.ctx + 8 + BitVec.ofNat 64 j) ∨ writable m a (nv a.ctx + 8 + BitVec.ofNat 64 j)
  left
  rw [ofNat_add_val, show (8 : Val).toNat = 8 from rfl, ← BitVec.ofNat_add]
  left
  exact within_nv (x := a.ctx + 8) (n := 8) (by omega) hj

theorem ok_sp : Ok1 e m a ⟨false, e.cpu.regs.get .rsp, 8⟩ := by
  intro j hj
  have hj' : j < 8 := hj
  left
  have r := h.room
  show stack e (e.cpu.regs.get .rsp + BitVec.ofNat 64 j)
  rw [h.stack_iff, BitVec.toNat_add, toNat_ofNat_lt (by omega)]
  have := (e.cpu.regs.get .rsp).isLt
  omega

theorem ok_accP : ∀ (n x : Nat), a.desc ≤ x → x + 32 * n ≤ a.desc + (descriptorAt m a.desc).size →
    (∀ k < n, u64At m (x + 32 * k + 24) / 256 < 256) → ∀ y ∈ accP m a.out x n, Ok1 e m a y := by
  intro n
  induction n with
  | zero => intro x _ _ _ y hy; simp [accP] at hy
  | succ n ih =>
    intro x lo hi hP y hy
    have hP0 := hP 0 (by omega)
    simp only [Nat.mul_zero, Nat.add_zero] at hP0
    have hu := u64At_lt m (x + 24)
    have p2 : (nv (u64At m (x + 24)) >>> 8 >>> 3).toNat = u64At m (x + 24) / 256 / 8 := by
      rw [BitVec.toNat_ushiftRight, BitVec.toNat_ushiftRight, toNat_ofNat_lt hu, Nat.shiftRight_eq_div_pow,
        Nat.shiftRight_eq_div_pow]
    simp only [accP, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with (rfl | rfl | rfl) | hy
    · have := h.ok_desc x 0x18 (by simp; omega) (by simp; omega)
      simpa using this
    · exact h.ok_byte _ (by rw [p2]; omega) false
    · exact h.ok_byte _ (by rw [p2]; omega) true
    · exact ih (x + 32) (by omega) (by omega)
        (fun k hk => by
          have := hP (k + 1) (by omega)
          rwa [show x + 32 * (k + 1) + 24 = x + 32 + 32 * k + 24 by omega] at this) y hy

theorem ok_accTop : ∀ y ∈ accTop m a (e.cpu.regs.get .rsp), Ok1 e m a y := by
  obtain ⟨hl0, hle, hP, hpos⟩ := h.facts
  have l := h.layout
  have nin := h.node_in
  have hfa : (descriptorAt m a.desc).fieldAddr (El m a) =
      a.desc + (descriptorAt m a.desc).fieldsOffset + 32 * El m a := by
    unfold Descriptor.fieldAddr fieldStride; rfl
  intro y hy
  simp only [accTop, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hy) | rfl
  · exact h.ok_wr 0 (by decide)
  · exact h.ok_wr 8 (by decide)
  · exact h.ok_wr 0x10 (by decide)
  · exact h.ok_wr 0x18 (by decide)
  · exact h.ok_desc a.node 8 (by rw [show (8 : Val).toNat = 8 from rfl]; omega) (by rw [show (8 : Val).toNat = 8 from rfl]; omega)
  · exact h.ok_desc a.node 0x10 (by rw [show (0x10 : Val).toNat = 16 from rfl]; omega) (by rw [show (0x10 : Val).toNat = 16 from rfl]; omega)
  · exact h.ok_ctx
  · exact h.ok_accP (Ln m a) ((descriptorAt m a.desc).fieldAddr (El m a)) (by omega) (by omega) hP y hy
  · exact h.ok_sp

end Setup

theorem setup_of {e : Env} {m : Bytes} {a : Args} (entry : spec.entry m a) (adm : machine.admissible e m a) :
    Setup e m a := ⟨entry, adm.1, adm.2⟩

/-- `ssz_active_fields_word` on x86-64 meets its contract. -/
theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a entry adm
  have h := setup_of entry adm
  obtain ⟨tr, f, run, cl, kf, fa, ret, acc, len, rs, nc, res⟩ := h.final
  refine ⟨⟨f, _, tr, run, cl, rfl⟩, fun f' r' ex => ?_⟩
  obtain ⟨tr', run', cl', rfl⟩ := ex
  obtain ⟨rfl, rfl⟩ := finished_unique run' cl' run cl
  have ok (w : Bool) (p : Address) (hp : p ∈ dataBytes e w (observe e.cpu (tr'.map Prod.snd))) :
      if w then writable m a p else readable m a p ∨ writable m a p := by
    obtain ⟨⟨x, hx, hw, j, hj, rfl⟩, ns, nc'⟩ := mem_dataBytes hp
    rw [acc] at hx
    rcases h.ok_accTop x hx j hj with s | c | o
    · exact absurd s ns
    · exact absurd c nc'
    · rw [hw] at o; exact o
  refine ⟨⟨⟨?_, ?_⟩, fun p hp => by have := ok true p hp; exact this, fun p hp => by have := ok false p hp; exact this, ?_,
    fun _ p hp => absurd hp id, ?_, ?_, ?_⟩, ret⟩
  · show (f'.regs.get .rax).toNat = Status.OK
    rw [fa]; rfl
  · exact res
  · intro p nw ns
    show f'.mem.read p = m p
    rw [kf p (fun w => nw w), h.adm.memory]
  · intro c hc; simp [project, nc] at hc
  · show stackUse e _ ≤ 8
    apply stackUse_le
    intro x hx
    rw [rs x hx, BitVec.add_comm, BitVec.add_sub_cancel]; decide
  · show tr'.length ≤ stepBound m a; rw [len]

end Ssz.X86_64.ssz_active_fields_word
