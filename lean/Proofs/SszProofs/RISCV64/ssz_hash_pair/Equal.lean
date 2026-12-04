import SszProofs.RISCV64.ssz_hash_pair.Run
import SszProofs.RISCV64.Footprint

/-! `Ssz.RISCV64.ssz_hash_pair.equal`: the RISC-V `ssz_hash_pair` meets its
contract (`Ssz.Contract.HashPair.spec`) under the RISC-V contract machine, and
`public_trace`: its trace depends only on public data. -/

namespace Ssz.RISCV64.ssz_hash_pair

open Crypto.RISCV64
open Ssz.Contract.HashPair
open Ssz.Layout (Within Apart Fits u64At rootAt)
open Ssz.RISCV64 (shaBase)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Seg (Done)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.FrameMacros (InTop slot)
open Ssz.RISCV64.Footprint (Ok ok_fetch ok_read ok_write)

/-- The instruction bound: 48 instructions of `ssz_hash_pair` and one `crypto_sha256` call of 64 bytes. -/
def stepBound : Bytes → Args → Nat := fun _ _ => steps

/-- The RISC-V contract machine of `ssz_hash_pair`: the general machine (`MachineL`),
which admits local callers (`ssz_level_root`, `ssz_subtree_root`). -/
def machine : Ssz.Contract.Machine Args :=
  MachineL.machine Image.ssz_hash_pair args bound readable writable

theorem within_of {x n : Nat} {p : Addr} (h1 : x ≤ p.toNat) (h2 : p.toNat < x + n) : Within x n p := ⟨h1, h2⟩

theorem in_buf {x n : Nat} (fit : x + n ≤ 2 ^ 64) (k : Addr) (hk : k.toNat + 8 ≤ n) :
    x ≤ (BitVec.ofNat 64 x + k).toNat ∧ (BitVec.ofNat 64 x + k).toNat + 8 ≤ x + n := by bv_omega

theorem in_ctx {x : Nat} (fit : x + 64 ≤ 2 ^ 64) :
    x + 32 ≤ (BitVec.ofNat 64 x + 32).toNat ∧ (BitVec.ofNat 64 x + 32).toNat + 8 ≤ x + 32 + 8 := by bv_omega

theorem in_sha1 {x : Nat} (fit : x + 88 ≤ 2 ^ 64) (k : Addr) (hk : k.toNat ≤ 24) :
    x + 24 ≤ (BitVec.ofNat 64 x + 24 + k).toNat ∧ (BitVec.ofNat 64 x + 24 + k).toNat + 8 ≤ x + 88 := by bv_omega

theorem in_sha2 {x : Nat} (fit : x + 88 ≤ 2 ^ 64) (k : Addr) (hk : k.toNat ≤ 24) :
    x + 24 ≤ (BitVec.ofNat 64 x + 24 + 32 + k).toNat ∧ (BitVec.ofNat 64 x + 24 + 32 + k).toNat + 8 ≤ x + 88 := by
  bv_omega

set_option maxHeartbeats 1000000 in
/-- Every access of the call stays in the contract's footprint, its stack region or the image. -/
theorem footprint {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) {c : CPU}
    (entryC : CallerEntry (shaBase e.base) c (shaMessage m a) 88)
    (r2 : c.reg 2 = e.cpu.reg 2 + -(BitVec.ofNat 64 96)) (r10 : c.reg 10 = BitVec.ofNat 64 (sha m a))
    (r11 : c.reg 11 = BitVec.ofNat 64 a.out) :
    ∀ x ∈ runAcc e m a c, Ok bound e (readable m a) (writable m a) x := by
  have F := facts ent adm
  have hS : 576 ≤ (e.cpu.reg 2).toNat := by have := F.spLo; omega
  have spLo := F.spLo
  have shaF := F.shaF
  have ctxF := F.ctxF
  have lF := F.lF
  have rF := F.rF
  have oF := F.oF
  have w2 : e.base.toNat + imageSpan ≤ 0x100000000 := adm.placed.window.2
  have shaN := sha_toNat w2
  have sp := span
  have imgSize : Crypto.RISCV64.image.size + 0x2480 = imageSpan := by unfold imageSpan Image.shaOffset; omega
  have topStack : ∀ k, k < 12 → ∀ i, i < 8 → Machine.stack bound e (slot (e.cpu.reg 2) k + BitVec.ofNat 64 i) :=
    fun k hk i hi => stack_of_top (Ssz.RISCV64.FrameMacros.slot_top _ hk hi (by omega))
  have rd : ∀ (x n : Nat) (q : Addr), x + n ≤ 2 ^ 64 → (x ≤ q.toNat ∧ q.toNat + 8 ≤ x + n) →
      (∀ p, Within x n p → readable m a p) → Ok bound e (readable m a) (writable m a) (.read q .double) := by
    intro x n q fit hq hR
    apply ok_read; intro i hi _ _; left; apply hR
    simp only [Width.bytes] at hi
    exact within_of (by rw [addN' (by omega)]; omega) (by rw [addN' (by omega)]; omega)
  have wr : ∀ (q : Addr), (sha m a + 24 ≤ q.toNat ∧ q.toNat + 8 ≤ sha m a + 88) →
      Ok bound e (readable m a) (writable m a) (.write q .double) := by
    intro q hq
    apply ok_write; intro i hi _ _; right
    simp only [Width.bytes] at hi
    exact within_of (by rw [addN' (by omega)]; omega) (by rw [addN' (by omega)]; omega)
  have slotW : ∀ k, k < 11 → Ok bound e (readable m a) (writable m a) (.write (slot (e.cpu.reg 2) k) .double) :=
    fun k hk => ok_write _ _ fun i hi hs _ => absurd (topStack k (by omega) i hi) hs
  have slotR : ∀ k, k < 11 → Ok bound e (readable m a) (writable m a) (.read (slot (e.cpu.reg 2) k) .double) :=
    fun k hk => ok_read _ _ fun i hi hs _ => absurd (topStack k (by omega) i hi) hs
  have ctxR : ∀ q : Addr, q = BitVec.ofNat 64 a.ctx + 32 → Ok bound e (readable m a) (writable m a) (.read q .double) := by
    intro q hq; subst hq
    exact rd (a.ctx + 32) 8 _ (by omega) (in_ctx ctxF) (fun p hp => .inl hp)
  have lR : ∀ k : Addr, k.toNat ≤ 24 → Ok bound e (readable m a) (writable m a) (.read (BitVec.ofNat 64 a.left + k) .double) :=
    fun k hk => rd a.left 32 _ lF (in_buf lF k (by omega)) (fun p hp => .inr (.inr (.inl hp)))
  have rR : ∀ k : Addr, k.toNat ≤ 24 → Ok bound e (readable m a) (writable m a) (.read (BitVec.ofNat 64 a.right + k) .double) :=
    fun k hk => rd a.right 32 _ rF (in_buf rF k (by omega)) (fun p hp => .inr (.inr (.inr hp)))
  have w1 : ∀ k : Addr, k.toNat ≤ 24 → Ok bound e (readable m a) (writable m a) (.write (BitVec.ofNat 64 (sha m a) + 24 + k) .double) :=
    fun k hk => wr _ (in_sha1 shaF k hk)
  have w2' : ∀ k : Addr, k.toNat ≤ 24 → Ok bound e (readable m a) (writable m a) (.write (BitVec.ofNat 64 (sha m a) + 24 + 32 + k) .double) :=
    fun k hk => wr _ (in_sha2 shaF k hk)
  -- the crypto_sha256 call
  have shaOk : ∀ x ∈ accessTrace (callCode 64) c, Ok bound e (readable m a) (writable m a) x := by
    have foot := call_data_footprint (shaBase e.base) c (shaMessage m a).bytes entryC.decoded_layout.1
    rw [show (shaMessage m a).bytes.size = 64 from msg_size m a] at foot
    apply Ssz.RISCV64.Footprint.ok_sha foot
    have payload : inputPayload c = BitVec.ofNat 64 (sha m a) + BitVec.ofNat 64 24 := by
      unfold inputPayload; rw [r10]
      have := entryC.offsetValue; rw [r10] at this; rw [this]; rfl
    have cN : (c.reg 2).toNat = (e.cpu.reg 2).toNat - 96 := by rw [r2]; bv_omega
    have estN : (entryStack c).toNat = (e.cpu.reg 2).toNat - 576 := by unfold entryStack; bv_omega
    intro x hx
    cases x with
    | fetch => exact absurd hx (by simp [CallData])
    | read q w =>
      apply ok_read; intro i hi hs himg
      rcases hx with h | h | h | h
      · have := Ssz.RISCV64.Footprint.inRegion_byte (by omega) h hi
        exact absurd (stack_of_nat e _ hS ⟨by omega, by omega⟩) hs
      · rw [r10] at h
        have := Ssz.RISCV64.Footprint.inRegion_byte (by rw [toNat_ofNat_of (by omega)]; omega) h hi
        rw [toNat_ofNat_of (by omega)] at this
        exact .inl (.inr (.inl ⟨by omega, by omega⟩))
      · rw [payload] at h
        have pN : (BitVec.ofNat 64 (sha m a) + BitVec.ofNat 64 24).toNat = sha m a + 24 := by bv_omega
        have := Ssz.RISCV64.Footprint.inRegion_byte (by rw [pN]; omega) h hi
        rw [pN] at this
        exact .inl (.inr (.inl ⟨by omega, by omega⟩))
      · have := Ssz.RISCV64.Footprint.inRegion_byte (by rw [shaN]; omega) h hi
        rw [shaN] at this
        exact absurd (image_of (by omega) (by omega)) himg
    | write q w =>
      apply ok_write; intro i hi hs himg
      rcases hx with h | h
      · have := Ssz.RISCV64.Footprint.inRegion_byte (by omega) h hi
        exact absurd (stack_of_nat e _ hS ⟨by omega, by omega⟩) hs
      · rw [r11] at h
        have := Ssz.RISCV64.Footprint.inRegion_byte (by rw [toNat_ofNat_of (by omega)]; omega) h hi
        rw [toNat_ofNat_of (by omega)] at this
        exact .inl ⟨by omega, by omega⟩
  have nil : ∀ x ∈ ([] : List Access), Ok bound e (readable m a) (writable m a) x := List.forall_mem_nil _
  have hEnter : ∀ x ∈ Ssz.RISCV64.FrameMacros.enterAcc e.base 0x1010 (e.cpu.reg 2),
      Ok bound e (readable m a) (writable m a) x := by
    simp only [Ssz.RISCV64.FrameMacros.enterAcc, List.forall_mem_cons, List.forall_mem_flatMap, List.mem_range'_1]
    exact ⟨ok_fetch _ _, fun k hk => ⟨ok_fetch _ _, slotW k (by omega), nil⟩⟩
  have hLeave : ∀ x ∈ Ssz.RISCV64.FrameMacros.leaveAcc e.base 0x107e (e.cpu.reg 2),
      Ok bound e (readable m a) (writable m a) x := by
    simp only [Ssz.RISCV64.FrameMacros.leaveAcc, List.forall_mem_append, List.forall_mem_cons,
      List.forall_mem_flatMap, List.mem_range'_1]
    exact ⟨fun k hk => ⟨ok_fetch _ _, slotR k (by omega), nil⟩, ok_fetch _ _, ok_fetch _ _, nil⟩
  have hCopy1 : ∀ x ∈ Ssz.RISCV64.Copy32.copyAcc e.base 0x1030 (BitVec.ofNat 64 a.left)
      (BitVec.ofNat 64 (sha m a) + 24), Ok bound e (readable m a) (writable m a) x := by
    simp only [Ssz.RISCV64.Copy32.copyAcc, List.forall_mem_cons]
    exact ⟨ok_fetch _ _, lR 0 (by decide), ok_fetch _ _, lR 8 (by decide), ok_fetch _ _, w1 0 (by decide),
      ok_fetch _ _, w1 8 (by decide), ok_fetch _ _, lR 16 (by decide), ok_fetch _ _, lR 24 (by decide),
      ok_fetch _ _, w1 16 (by decide), ok_fetch _ _, w1 24 (by decide), nil⟩
  have hCopy2 : ∀ x ∈ Ssz.RISCV64.Copy32.copyAcc e.base 0x1054 (BitVec.ofNat 64 a.right)
      (BitVec.ofNat 64 (sha m a) + 24 + 32), Ok bound e (readable m a) (writable m a) x := by
    simp only [Ssz.RISCV64.Copy32.copyAcc, List.forall_mem_cons]
    exact ⟨ok_fetch _ _, rR 0 (by decide), ok_fetch _ _, rR 8 (by decide), ok_fetch _ _, w2' 0 (by decide),
      ok_fetch _ _, w2' 8 (by decide), ok_fetch _ _, rR 16 (by decide), ok_fetch _ _, rR 24 (by decide),
      ok_fetch _ _, w2' 16 (by decide), ok_fetch _ _, w2' 24 (by decide), nil⟩
  unfold runAcc preAcc postAcc
  simp only [List.forall_mem_append]
  and_intros
  · exact hEnter
  · simp only [List.forall_mem_cons]; exact ⟨ok_fetch _ _, ctxR _ rfl, nil⟩
  · simp only [List.forall_mem_cons]; exact ⟨ok_fetch _ _, nil⟩
  · exact hCopy1
  · simp only [List.forall_mem_cons]; exact ⟨ok_fetch _ _, nil⟩
  · exact hCopy2
  · simp only [List.forall_mem_cons]; exact ⟨ok_fetch _ _, ok_fetch _ _, ok_fetch _ _, nil⟩
  · exact shaOk
  · simp only [List.forall_mem_cons]; exact ⟨ok_fetch _ _, nil⟩
  · exact hLeave

end Ssz.RISCV64.ssz_hash_pair
