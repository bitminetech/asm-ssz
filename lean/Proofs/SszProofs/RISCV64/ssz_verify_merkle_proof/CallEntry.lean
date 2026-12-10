import SszProofs.RISCV64.ssz_verify_merkle_proof.Head

/-! The state of `ssz_verify_merkle_proof` at its call of `crypto_sha256` in the
loop, turned into asm-crypto's `CallerEntry` for the 64 bytes at `sp + 24`. -/

namespace Ssz.RISCV64.ssz_verify_merkle_proof

open Crypto.RISCV64
open Ssz.Contract.VerifyMerkleProof
open Ssz.Layout (Within rootAt bytesAt byteAt)
open Ssz.RISCV64 (shaBase)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.SailRun (imageSpan)

/-- The two 32-byte halves of the SHA-256 input at `sp + 24` and `sp + 56`. -/
def msgOf (f : Bytes) (S : Nat) : ByteArray := rootAt f (S - 224 + 24) ++ rootAt f (S - 224 + 56)

/-- The ByteList that the loop passes to `crypto_sha256`. -/
def shaMsg (c : CPU) (S : Nat) : Crypto.Reference.ByteList := ⟨88, 24, msgOf (fun p => c.mem.read8 p) S⟩

theorem bytesAt_data (m : Bytes) (x n : Nat) :
    (bytesAt m x n).data = ((List.range n).map fun i => byteAt m (x + i)).toArray := rfl

theorem msg_size (f : Bytes) (S : Nat) : (msgOf f S).size = 64 := by
  simp [msgOf, rootAt, ByteArray.size_append, Ssz.Layout.bytesAt_size]

theorem msg_get (f : Bytes) (x y : Nat) {i : Nat} (hi : i < 64) :
    ((rootAt f x ++ rootAt f y).get! i).toBitVec =
      if i < 32 then f (BitVec.ofNat 64 (x + i)) else f (BitVec.ofNat 64 (y + (i - 32))) := by
  have hsz : i < (rootAt f x ++ rootAt f y).data.size := by
    simp [rootAt, ByteArray.size_append, bytesAt_data]; omega
  rw [show (rootAt f x ++ rootAt f y).get! i = (rootAt f x ++ rootAt f y).data[i]! from rfl,
    getElem!_pos (rootAt f x ++ rootAt f y).data i hsz]
  simp only [rootAt, ByteArray.data_append, bytesAt_data, Array.getElem_append,
    List.size_toArray, List.length_map, List.length_range, List.getElem_toArray, List.getElem_map,
    List.getElem_range, byteAt]
  split <;> rfl

set_option maxRecDepth 100000 in
theorem codeEnd_le : codeEnd ≤ Crypto.RISCV64.image.size := by decide

theorem image_of {e : Env} {p : Addr} (lo : e.base.toNat ≤ p.toNat) (hi : p.toNat < e.base.toNat + imageSpan) :
    Machine.image e p := by
  unfold Machine.image; bv_omega

theorem sha_toNat {e : Env} (w : e.base.toNat + imageSpan ≤ 0x100000000) :
    (shaBase e.base).toNat = e.base.toNat + 0x2880 := by
  have := span
  unfold shaBase Image.shaOffset; bv_omega

theorem addN' {D : Addr} {i : Nat} (fit : D.toNat + i < 2 ^ 64) : (D + BitVec.ofNat 64 i).toNat = D.toNat + i := by
  bv_omega

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem call_entry {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) {c : CPU}
    (auth : Auth e.cpu.mem c.mem) (pc : c.pc = shaBase e.base) (r1 : c.reg 1 = e.base + BitVec.ofNat 64 0xfa4)
    (r2 : c.reg 2 = fr (e.cpu.reg 2).toNat 0) (r10 : c.reg 10 = fr (e.cpu.reg 2).toNat 0)
    (r11 : c.reg 11 = fr (e.cpu.reg 2).toNat 88)
    (h0 : c.mem.read64 (fr (e.cpu.reg 2).toNat 0) = BitVec.ofNat 64 88)
    (h1 : c.mem.read64 (fr (e.cpu.reg 2).toNat 8) = BitVec.ofNat 64 24)
    (h2 : c.mem.read64 (fr (e.cpu.reg 2).toNat 16) = BitVec.ofNat 64 64)
    (out : Out e m c) :
    CallerEntry (shaBase e.base) c (shaMsg c (e.cpu.reg 2).toNat) 88 := by
  have F := facts ent adm
  have placed := adm.placed
  have w := placed.window
  have w1 : 0x80000000 ≤ e.base.toNat := w.1
  have w2 : e.base.toNat + imageSpan ≤ 0x100000000 := w.2
  have sp := span
  have spLo := F.spLo
  have spHi := F.spHi
  have spA := F.spA
  have big : 704 ≤ (e.cpu.reg 2).toNat := by omega
  have b224 : 224 ≤ (e.cpu.reg 2).toNat := by omega
  have spN := (e.cpu.reg 2).isLt
  have shaN := sha_toNat w.2
  have f0 : (fr (e.cpu.reg 2).toNat 0).toNat = (e.cpu.reg 2).toNat - 224 := fr_toNat spN (by omega) b224
  have f88 : (fr (e.cpu.reg 2).toNat 88).toNat = (e.cpu.reg 2).toNat - 224 + 88 := fr_toNat spN (by omega) b224
  have c2N : (c.reg 2).toNat = (e.cpu.reg 2).toNat - 224 := by rw [r2, f0]
  have estN : (entryStack c).toNat = (e.cpu.reg 2).toNat - 704 := by
    unfold entryStack; rw [r2]; unfold fr; bv_omega
  have imgSize : Crypto.RISCV64.image.size + 0x2880 = imageSpan := by unfold imageSpan Image.shaOffset; omega
  have inStack : ∀ p, (e.cpu.reg 2).toNat - 704 ≤ p.toNat → p.toNat < (e.cpu.reg 2).toNat →
      Machine.stack bound e p := fun p h1 h2 => stack_of_nat e p big ⟨h1, h2⟩
  have inImage : ∀ p, (callerImage (shaBase e.base)).Contains p → Machine.image e p := by
    intro p hp
    unfold Crypto.Baseline.Region.Contains callerImage at hp
    simp only at hp
    rw [shaN] at hp
    exact image_of (by omega) (by omega)
  have perm : ∀ p, (e.cpu.reg 2).toNat - 704 ≤ p.toNat → p.toNat < (e.cpu.reg 2).toNat →
      c.mem.canRead p 1 = true ∧ c.mem.canWrite p 1 = true := by
    intro p h1 h2
    have := adm.stackPerm p (inStack p h1 h2)
    exact ⟨auth.read _ _ this.1, by rw [Ssz.RISCV64.Bytes.canWrite_of_auth auth]; exact this.2⟩
  have msz : (msgOf (fun p => c.mem.read8 p) (e.cpu.reg 2).toNat).size = 64 := msg_size _ _
  refine {
    layout := by
      show 24 ≤ 24 ∧ 24 % 8 = 0 ∧ 24 ≤ 88 ∧ (msgOf (fun p => c.mem.read8 p) (e.cpu.reg 2).toNat).size ≤ 88 - 24
      rw [msz]; decide
    size64 := by simp [shaMsg]
    accessible := le_refl _
    length := by
      show (msgOf (fun p => c.mem.read8 p) (e.cpu.reg 2).toNat).size < 2 ^ 61
      rw [msz]; decide
    messageAligned := by rw [r10, f0]; omega
    digestAligned := by rw [r11, f88]; omega
    stackAligned := by rw [c2N]; omega
    stackAvailable := by rw [c2N]; omega
    returnAligned := by rw [r1, Ssz.RISCV64.Ops.addr_toNat placed (by omega)]; have := placed.aligned; omega
    inputValid := by unfold callerInput Crypto.Baseline.Region.Valid; simp only; rw [r10, f0]; omega
    outputValid := by unfold callerOutput Crypto.Baseline.Region.Valid; simp only; rw [r11, f88]; omega
    stackValid := by unfold callerStack Crypto.Baseline.Region.Valid; simp only; rw [estN]; omega
    imageValid := by unfold callerImage Crypto.Baseline.Region.Valid; simp only; rw [shaN]; omega
    outputInput := by
      intro p ⟨h1, h2⟩
      simp only [callerOutput, callerInput, Crypto.Baseline.Region.Contains] at h1 h2
      simp only [r10, r11, f0, f88] at h1 h2
      omega
    outputStack := by
      intro p ⟨h1, h2⟩
      simp only [callerOutput, callerStack, Crypto.Baseline.Region.Contains] at h1 h2
      simp only [r11, f88, estN] at h1 h2
      omega
    outputImage := by
      intro p ⟨h1, h2⟩
      unfold callerOutput Crypto.Baseline.Region.Contains at h1
      simp only [r11, f88] at h1
      exact (adm.stackApart p (inStack p (by omega) (by omega))).1 (inImage p h2)
    stackInput := by
      intro p ⟨h1, h2⟩
      simp only [callerStack, callerInput, Crypto.Baseline.Region.Contains] at h1 h2
      simp only [r10, f0, estN] at h1 h2
      omega
    stackImage := by
      intro p ⟨h1, h2⟩
      unfold callerStack Crypto.Baseline.Region.Contains at h1
      simp only [estN] at h1
      exact (adm.stackApart p (inStack p (by omega) (by omega))).1 (inImage p h2)
    inputRead := by
      intro p hp
      unfold callerInput Crypto.Baseline.Region.Contains at hp
      simp only [r10, f0] at hp
      exact (perm p (by omega) (by omega)).1
    stackRead := by
      intro p hp
      unfold callerStack Crypto.Baseline.Region.Contains at hp
      simp only [estN] at hp
      exact (perm p (by omega) (by omega)).1
    stackWrite := by
      intro p hp
      unfold callerStack Crypto.Baseline.Region.Contains at hp
      simp only [estN] at hp
      exact (perm p (by omega) (by omega)).2
    outputWrite := by
      intro p hp
      unfold callerOutput Crypto.Baseline.Region.Contains at hp
      simp only [r11, f88] at hp
      exact (perm p (by omega) (by omega)).2
    sizeValue := by rw [r10, h0]; rfl
    offsetValue := by rw [r10, fr_lit8 b224 spN, h1]; rfl
    countValue := by
      rw [r10, fr_lit16 b224 spN, h2]
      show _ = BitVec.ofNat 64 (msgOf (fun p => c.mem.read8 p) (e.cpu.reg 2).toNat).size
      rw [msz]
    bytes := by
      intro ⟨i, hi⟩
      have hi' : i < 64 := by
        have : (shaMsg c (e.cpu.reg 2).toNat).bytes.size = 64 := msz
        omega
      show c.mem.read8 (c.reg 10 + BitVec.ofNat 64 (24 + i)) =
        ((rootAt (fun p => c.mem.read8 p) ((e.cpu.reg 2).toNat - 224 + 24) ++
          rootAt (fun p => c.mem.read8 p) ((e.cpu.reg 2).toNat - 224 + 56)).get! i).toBitVec
      rw [msg_get _ _ _ hi', r10]
      split
      · next h =>
        congr 1; unfold fr; bv_omega
      · next h =>
        congr 1; unfold fr; bv_omega
    pc := pc
    loaded := by
      intro j hj
      have img : Machine.image e (shaBase e.base + BitVec.ofNat 64 j) := by
        apply image_of <;> rw [addN' (by omega), shaN] <;> omega
      rw [out _ (fun hs => (adm.stackApart _ hs).1 img), ← adm.memory]
      exact placed.loaded.2 j hj
    imageAligned := by rw [shaN]; have := placed.aligned; omega
    imageRead := by
      apply auth.read
      exact Ssz.RISCV64.Mem.canRead_sub _ _ _ _ _ adm.imageRead (by unfold Image.shaOffset; omega)
    textExecute := by
      rw [Ssz.RISCV64.Bytes.canExec_of_auth auth]
      unfold Arm64.Memory.canExec
      apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
      intro i hi
      have ce := codeEnd_le
      have := (Crypto.ARM64.Imported.allPerm_true_iff _ (·.x) _ _).mp placed.exec (0x2880 + i) (by omega)
      rw [Ssz.RISCV64.SailRun.sha_address]
      exact this
    imageReadOnly := by
      intro j hj
      have hx : (e.cpu.mem.perm (e.base + BitVec.ofNat 64 (Image.shaOffset + j))).x = true :=
        (Crypto.ARM64.Imported.allPerm_true_iff _ (·.x) _ _).mp placed.exec (Image.shaOffset + j)
          (by unfold Image.shaOffset; omega)
      simp only [auth.perm, Ssz.RISCV64.SailRun.sha_address]
      revert hx
      generalize e.cpu.mem.perm (e.base + BitVec.ofNat 64 (Image.shaOffset + j)) = q
      cases q <;> simp_all }

end Ssz.RISCV64.ssz_verify_merkle_proof
