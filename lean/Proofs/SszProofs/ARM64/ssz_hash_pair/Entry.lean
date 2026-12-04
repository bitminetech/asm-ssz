import SszProofs.ARM64.ssz_hash_pair.Trace
import SszProofs.ARM64.Bridge
import SszReference.Contract.ssz_hash_pair

/-!
The ARM64 `Machine` of `ssz_hash_pair` and the translation of the contract's
entry conditions (natural-number addresses) with `Admissible` into the
machine entry conditions `Entry` (64-bit addresses) of the run proof.
-/

namespace Ssz.ARM64.ssz_hash_pair

open Arm64 Ssz.ARM64 Ssz.ARM64.Contract Ssz.ARM64.Bridge Crypto.ARM64.Imported
open Ssz.Contract.HashPair

set_option maxRecDepth 100000

/-- Argument registers in ABI order. -/
def argList (a : Args) : List Nat := [a.ctx, a.left, a.right, a.out]

/-- The ARM64 machine of `ssz_hash_pair`: text offset 4704. -/
def machine : Ssz.Contract.Machine Args := Ssz.ARM64.Contract.machine spec 4704 argList

/-- The ARM64 instruction bound: 29 asm-ssz instructions and 6264 of `crypto_sha256`. -/
def stepBound (_ : Crypto.Baseline.Memory) (_ : Args) : Nat := 6293

/-- The `sha` ByteList address as a 64-bit value. -/
def bufOf (m : Crypto.Baseline.Memory) (a : Args) : BitVec 64 := BitVec.ofNat 64 (sha m a)

abbrev Adm (e : Env) (m : Crypto.Baseline.Memory) (a : Args) : Prop :=
  Admissible 4704 (argList a) 512 (readable m a) (writable m a) e m

theorem adm_of {e : Env} {m : Crypto.Baseline.Memory} {a : Args} (h : machine.admissible e m a) : Adm e m a := h

theorem fp_toNat (s : State) (room : 96 ≤ s.sp.toNat) : (fpOf s).toNat = s.sp.toNat - 96 := by
  rw [fpOf]
  have : s.sp + (0 - BitVec.ofNat 64 96) = s.sp - BitVec.ofNat 64 96 := by simp [BitVec.sub_eq_add_neg]
  rw [this, BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp; omega)]
  simp

theorem fp_eq (s : State) (room : 96 ≤ s.sp.toNat) : fpOf s = BitVec.ofNat 64 (s.sp.toNat - 96) := by
  apply BitVec.eq_of_toNat_eq
  rw [fp_toNat s room, toNat_ofNat_lt (by have := s.sp.isLt; omega)]

theorem low_eq (s : State) (room : 512 ≤ s.sp.toNat) : fpOf s - 416#64 = BitVec.ofNat 64 (s.sp.toNat - 512) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, fp_toNat s (by omega)]; simp; omega),
    fp_toNat s (by omega), toNat_ofNat_lt (by have := s.sp.isLt; omega)]
  simp; omega

section

variable {e : Env} {m : Crypto.Baseline.Memory} {a : Args}

theorem reg0 (adm : Adm e m a) : e.state.readReg64 (x 0) = BitVec.ofNat 64 a.ctx := adm.argRegs 0 (by simp [argList])
theorem reg1 (adm : Adm e m a) : e.state.readReg64 (x 1) = BitVec.ofNat 64 a.left := adm.argRegs 1 (by simp [argList])
theorem reg2 (adm : Adm e m a) : e.state.readReg64 (x 2) = BitVec.ofNat 64 a.right := adm.argRegs 2 (by simp [argList])
theorem reg3 (adm : Adm e m a) : e.state.readReg64 (x 3) = BitVec.ofNat 64 a.out := adm.argRegs 3 (by simp [argList])

theorem room (adm : Adm e m a) : 512 ≤ e.state.sp.toNat := adm.stackBytes ▸ adm.stackRoom

theorem stack_iff (adm : Adm e m a) (p : Address) :
    stack e p ↔ e.state.sp.toNat - 512 ≤ p.toNat ∧ p.toNat < e.state.sp.toNat := by
  unfold stack; rw [adm.stackBytes]

/-- A frame record byte is a stack byte. -/
theorem frame_stack (adm : Adm e m a) (p : Address) (h : Ssz.ARM64.Within (fpOf e.state) 96 p) : stack e p := by
  have r := room adm
  rw [fp_eq _ (by omega), within_nat_iff (by have := e.state.sp.isLt; omega)] at h
  rw [stack_iff adm]
  unfold Ssz.Layout.Within at h
  omega

/-- A byte of the callee stack region is a stack byte. -/
theorem callee_stack (adm : Adm e m a) (p : Address)
    (h : (⟨fpOf e.state - 416#64, 416⟩ : Crypto.Baseline.Region).Contains p) : stack e p := by
  have r := room adm
  unfold Crypto.Baseline.Region.Contains at h
  simp only at h
  rw [low_eq _ r, toNat_ofNat_lt (by have := e.state.sp.isLt; omega)] at h
  rw [stack_iff adm]
  omega

/-- Wrapping ranges apart because one is stack and the other contract data. -/
theorem apart_stack {A B : BitVec 64} {n k : Nat} (adm : Adm e m a)
    (hs : ∀ p, Ssz.ARM64.Within A n p → stack e p)
    (hd : ∀ p, Ssz.ARM64.Within B k p → readable m a p ∨ writable m a p) : Ssz.ARM64.Apart A n B k := by
  intro p ⟨h1, h2⟩
  have st := (adm.stackApart p (hs p h1))
  rcases hd p h2 with h | h
  · exact st.2.1 h
  · exact st.2.2 h

end

theorem entry_of {e : Env} {m : Crypto.Baseline.Memory} {a : Args} (he : entry m a) (adm : Adm e m a) :
    Entry e.base e.sha e.state (bufOf m a) := by
  obtain ⟨ctxA, ctxF, ⟨shaA, shaF, size, offset, count⟩, ⟨leftA, leftF⟩, ⟨rightA, rightF⟩, ⟨outA, outF⟩,
    outCtx, outSha, leftSha, rightSha, ctxSha⟩ := he
  unfold Ssz.Layout.Fits at ctxF shaF leftF rightF outF
  have r := room adm
  have spLt := e.state.sp.isLt
  have r0 := reg0 adm
  have r1 := reg1 adm
  have r2 := reg2 adm
  have r3 := reg3 adm
  have S := sha m a
  have hbuf : bufOf m a = BitVec.ofNat 64 (sha m a) := rfl
  have bufN : (bufOf m a).toNat = sha m a := toNat_ofNat_lt (by omega)
  have mem := adm.memory
  -- address shapes
  have off : ∀ A c, BitVec.ofNat 64 A + BitVec.ofNat 64 c = BitVec.ofNat 64 (A + c) := fun A c =>
    (BitVec.ofNat_add A c).symm
  have frameAt : ∀ k, k < 96 → stack e (fpOf e.state + BitVec.ofNat 64 k) := fun k hk =>
    frame_stack adm _ (within_offset _ k 96 hk (by omega))
  have rd : ∀ p, readable m a p → e.state.mem.canRead p 1 = true := adm.readPerm
  have wr : ∀ p, writable m a p → e.state.mem.canWrite p 1 = true := fun p h => (adm.writePerm p h).2
  have inR : ∀ A n k, A + n ≤ 2 ^ 64 → k < n →
      Ssz.Layout.Within A n (BitVec.ofNat 64 A + BitVec.ofNat 64 k) := fun A n k f hk => within_offset_nat f hk
  have toWrap : ∀ A n p, A + n ≤ 2 ^ 64 → Ssz.ARM64.Within (BitVec.ofNat 64 A) n p → Ssz.Layout.Within A n p :=
    fun A n p f h => (within_nat_iff f p).mp h
  have imageOf : ∀ p, (⟨e.sha, 896⟩ : Crypto.Baseline.Region).Contains p → image e p := fun p h => Or.inr h
  have notImage : ∀ p, writable m a p → ¬image e p := adm.dataApart
  refine
    { linked := adm.linked, running := adm.running, pc := adm.pc,
      spAligned := adm.spAligned, spRoom := r,
      frameWrite := fun k hk => (adm.stackPerm _ (frameAt k hk)).2,
      frameRead := fun k hk => (adm.stackPerm _ (frameAt k hk)).1,
      ctxRead := ?_, ctxSha := ?_, leftRead := ?_, rightRead := ?_, bufWrite := ?_,
      size := ?_, offset := ?_, count := ?_,
      ctxFrame := ?_, leftFrame := ?_, rightFrame := ?_, bufFrame := ?_, outFrame := ?_,
      leftData := ?_, rightData := ?_, bufAligned := by rw [bufN]; exact shaA,
      outAligned := by rw [r3, toNat_ofNat_lt (by omega)]; exact outA,
      inputValid := by unfold Crypto.Baseline.Region.Valid; simp only; rw [bufN]; exact shaF,
      outputValid := by unfold Crypto.Baseline.Region.Valid; simp only; rw [r3, toNat_ofNat_lt (by omega)]; exact outF,
      stackValid := ?_, imageValid := adm.placed.2.1,
      outputInput := ?_, outputStack := ?_, outputImage := ?_, stackInput := ?_, stackImage := ?_,
      inputRead := ?_, stackRead := fun p h => (adm.stackPerm p (callee_stack adm p h)).1,
      stackWrite := fun p h => (adm.stackPerm p (callee_stack adm p h)).2, outputWrite := ?_ }
  · rw [r0]
    apply caller_read_of_bytes
    intro i hi
    apply rd
    left
    rw [show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, off, off]
    have := inR (a.ctx + 32) 8 i (by omega) hi
    rwa [off] at this
  · rw [r0, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, off, read64_u64At m _ mem]
    rfl
  · intro k hk; rw [r1]; exact rd _ (Or.inr (Or.inr (Or.inl (inR _ _ _ (by omega) hk))))
  · intro k hk; rw [r2]; exact rd _ (Or.inr (Or.inr (Or.inr (inR _ _ _ (by omega) hk))))
  · intro k hk
    apply wr
    right
    rw [hbuf, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, off]
    exact inR _ _ _ (by omega) hk
  · rw [hbuf, read64_u64At m _ mem, size]
  · rw [hbuf, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, off, read64_u64At m _ mem, offset]
  · rw [hbuf, show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, off, read64_u64At m _ mem, count]
  · refine apart_stack adm (frame_stack adm) ?_
    intro p h
    rw [r0, show (32#64 : BitVec 64) = BitVec.ofNat 64 32 from rfl, off] at h
    exact Or.inl (Or.inl (toWrap _ _ _ (by omega) h))
  · refine apart_stack adm (frame_stack adm) ?_
    intro p h; rw [r1] at h; exact Or.inl (Or.inr (Or.inr (Or.inl (toWrap _ _ _ (by omega) h))))
  · refine apart_stack adm (frame_stack adm) ?_
    intro p h; rw [r2] at h; exact Or.inl (Or.inr (Or.inr (Or.inr (toWrap _ _ _ (by omega) h))))
  · refine apart_stack adm (frame_stack adm) ?_
    intro p h; rw [hbuf] at h; exact Or.inl (Or.inr (Or.inl (toWrap _ _ _ (by omega) h)))
  · refine apart_stack adm (frame_stack adm) ?_
    intro p h; rw [r3] at h; exact Or.inr (Or.inl (toWrap _ _ _ (by omega) h))
  · rw [hbuf, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, off, r1]
    apply apart_of (by omega) (by omega)
    unfold Ssz.Layout.Apart at leftSha ⊢; omega
  · rw [hbuf, show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, off, r2]
    apply apart_of (by omega) (by omega)
    unfold Ssz.Layout.Apart at rightSha ⊢; omega
  · unfold Crypto.Baseline.Region.Valid
    simp only
    rw [low_eq _ r, toNat_ofNat_lt (by omega)]
    omega
  · intro p ⟨h1, h2⟩
    unfold Crypto.Baseline.Region.Contains at h1 h2
    simp only at h1 h2
    rw [r3, toNat_ofNat_lt (by omega)] at h1
    rw [bufN] at h2
    unfold Ssz.Layout.Apart at outSha; omega
  · intro p ⟨h1, h2⟩
    have st := adm.stackApart p (callee_stack adm p h2)
    unfold Crypto.Baseline.Region.Contains at h1
    simp only at h1
    rw [r3, toNat_ofNat_lt (by omega)] at h1
    exact st.2.2 (Or.inl h1)
  · intro p ⟨h1, h2⟩
    unfold Crypto.Baseline.Region.Contains at h1
    simp only at h1
    rw [r3, toNat_ofNat_lt (by omega)] at h1
    exact notImage p (Or.inl h1) (imageOf p h2)
  · intro p ⟨h1, h2⟩
    have st := adm.stackApart p (callee_stack adm p h1)
    unfold Crypto.Baseline.Region.Contains at h2
    simp only at h2
    rw [bufN] at h2
    exact st.2.1 (Or.inr (Or.inl h2))
  · intro p ⟨h1, h2⟩
    exact (adm.stackApart p (callee_stack adm p h1)).1 (imageOf p h2)
  · intro p h
    unfold Crypto.Baseline.Region.Contains at h
    simp only at h
    rw [bufN] at h
    exact rd p (Or.inr (Or.inl h))
  · intro p h
    unfold Crypto.Baseline.Region.Contains at h
    simp only at h
    rw [r3, toNat_ofNat_lt (by omega)] at h
    exact wr p (Or.inl h)

end Ssz.ARM64.ssz_hash_pair
