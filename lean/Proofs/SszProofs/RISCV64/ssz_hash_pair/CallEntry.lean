import SszProofs.RISCV64.ssz_hash_pair.Pre
import SszProofs.RISCV64.ssz_hash_pair.Result

/-! The contract entry of `ssz_hash_pair`, at its call of `crypto_sha256`,
turned into asm-crypto's `CallerEntry` for the message `left || right`. -/

namespace Ssz.RISCV64.ssz_hash_pair

open Crypto.RISCV64
open Ssz.Contract.HashPair
open Ssz.Layout (Within Apart Fits u64At)
open Ssz.RISCV64 (shaBase)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.FrameMacros (InTop)

/-- The ByteList that `ssz_hash_pair` passes to `crypto_sha256`. -/
def shaMessage (m : Bytes) (a : Args) : Crypto.Reference.ByteList := ⟨88, 24, msgBytes m a⟩

set_option maxRecDepth 100000 in
theorem codeEnd_le : codeEnd ≤ Crypto.RISCV64.image.size := by decide

theorem image_of {e : Env} {p : Addr} (lo : e.base.toNat ≤ p.toNat) (hi : p.toNat < e.base.toNat + imageSpan) :
    Machine.image e p := by
  unfold Machine.image; bv_omega

theorem sha_toNat {e : Env} (w : e.base.toNat + imageSpan ≤ 0x100000000) :
    (shaBase e.base).toNat = e.base.toNat + 0x2480 := by
  have := span
  unfold shaBase Image.shaOffset; bv_omega

theorem stack_of_top {e : Env} {p : Addr} (h : InTop (e.cpu.reg 2) p) : Machine.stack bound e p := by
  unfold InTop at h; unfold Machine.stack bound; omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem call_entry {e : Env} {m : Bytes} {a : Args} (ent : entry m a) (adm : Adm e m a) {c : CPU}
    (auth : Auth e.cpu.mem c.mem) (pc : c.pc = shaBase e.base) (r1 : c.reg 1 = e.base + BitVec.ofNat 64 0x107c)
    (r2 : c.reg 2 = e.cpu.reg 2 + -(BitVec.ofNat 64 96))
    (r10 : c.reg 10 = BitVec.ofNat 64 (sha m a)) (r11 : c.reg 11 = BitVec.ofNat 64 a.out)
    (memOut : ∀ p, ¬InTop (e.cpu.reg 2) p → ¬Within (sha m a + 24) 64 p → c.mem.read8 p = m p)
    (msgL : ∀ i, i < 32 → c.mem.read8 (BitVec.ofNat 64 (sha m a) + 24 + BitVec.ofNat 64 i) =
        m (BitVec.ofNat 64 (a.left + i)))
    (msgR : ∀ i, i < 32 → c.mem.read8 (BitVec.ofNat 64 (sha m a) + 24 + 32 + BitVec.ofNat 64 i) =
        m (BitVec.ofNat 64 (a.right + i))) :
    CallerEntry (shaBase e.base) c (shaMessage m a) 88 := by
  have F := facts ent adm
  have placed := adm.placed
  have w := placed.window
  have w1 : 0x80000000 ≤ e.base.toNat := w.1
  have w2 : e.base.toNat + imageSpan ≤ 0x100000000 := w.2
  have bA := placed.aligned
  have sp := span
  have shaF := F.shaF
  have oF := F.oF
  have spLo := F.spLo
  have spHi := F.spHi
  have spA := F.spA
  have hS : 576 ≤ (e.cpu.reg 2).toNat := by omega
  have shaN := sha_toNat w.2
  have c2N : (c.reg 2).toNat = (e.cpu.reg 2).toNat - 96 := by rw [r2]; bv_omega
  have estN : (entryStack c).toNat = (e.cpu.reg 2).toNat - 576 := by unfold entryStack; bv_omega
  have shaAN : (BitVec.ofNat 64 (sha m a)).toNat = sha m a := toNat_ofNat_of (by omega)
  have outN : (BitVec.ofNat 64 a.out).toNat = a.out := toNat_ofNat_of (by omega)
  have stS := F.stSha
  have stO := F.stO
  have apOS := F.apOS
  unfold StackOut at stS stO
  unfold Apart at apOS
  have imgSize : Crypto.RISCV64.image.size + 0x2480 = imageSpan := by unfold imageSpan Image.shaOffset; omega
  have inStack : ∀ p, (callerStack c).Contains p → Machine.stack bound e p := by
    intro p hp
    unfold Crypto.Baseline.Region.Contains callerStack at hp
    simp only at hp
    rw [estN] at hp
    exact stack_of_nat e p hS ⟨by omega, by omega⟩
  have inImage : ∀ p, (callerImage (shaBase e.base)).Contains p → Machine.image e p := by
    intro p hp
    unfold Crypto.Baseline.Region.Contains callerImage at hp
    simp only at hp
    rw [shaN] at hp
    exact image_of (by omega) (by omega)
  have headerByte : ∀ i, i < 24 → c.mem.read8 (BitVec.ofNat 64 (sha m a) + BitVec.ofNat 64 i) =
      e.cpu.mem.read8 (BitVec.ofNat 64 (sha m a) + BitVec.ofNat 64 i) := by
    intro i hi
    rw [adm.memory, memOut]
    · exact not_top_buf hS F.stSha (by rw [addN (by omega)]; omega)
    · unfold Within; rw [addN (by omega)]; omega
  have header : ∀ k, k ≤ 16 → c.mem.read64 (BitVec.ofNat 64 (sha m a + k)) =
      BitVec.ofNat 64 (u64At m (sha m a + k)) := by
    intro k hk
    rw [← read64_u64 adm.memory]
    apply Ssz.RISCV64.Bytes.read64_eq
    intro i hi
    rw [BitVec.ofNat_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact headerByte _ (by omega)
  refine {
    layout := by simp [Crypto.Reference.ByteList.WellFormed, shaMessage, msg_size]
    size64 := by simp [shaMessage]
    accessible := le_refl _
    length := by simp [shaMessage, msg_size]
    messageAligned := by rw [r10, shaAN]; exact F.shaA
    digestAligned := by rw [r11, outN]; exact F.oA
    stackAligned := by rw [c2N]; omega
    stackAvailable := by rw [c2N]; omega
    returnAligned := by rw [r1, Ssz.RISCV64.Ops.addr_toNat placed (by omega)]; omega
    inputValid := by unfold callerInput Crypto.Baseline.Region.Valid; simp only; rw [r10, shaAN]; omega
    outputValid := by unfold callerOutput Crypto.Baseline.Region.Valid; simp only; rw [r11, outN]; omega
    stackValid := by unfold callerStack Crypto.Baseline.Region.Valid; simp only; rw [estN]; omega
    imageValid := by unfold callerImage Crypto.Baseline.Region.Valid; simp only; rw [shaN]; omega
    outputInput := by
      intro p ⟨h1, h2⟩
      simp only [callerOutput, callerInput, Crypto.Baseline.Region.Contains] at h1 h2
      simp only [r10, r11, shaAN, outN] at h1 h2
      omega
    outputStack := by
      intro p ⟨h1, h2⟩
      simp only [callerOutput, callerStack, Crypto.Baseline.Region.Contains] at h1 h2
      simp only [r11, outN, estN] at h1 h2
      omega
    outputImage := by
      intro p ⟨h1, h2⟩
      apply adm.dataApart p (.inl ?_) (inImage p h2)
      unfold callerOutput Crypto.Baseline.Region.Contains at h1
      simp only [r11, outN] at h1
      exact h1
    stackInput := by
      intro p ⟨h1, h2⟩
      simp only [callerStack, callerInput, Crypto.Baseline.Region.Contains] at h1 h2
      simp only [r10, shaAN, estN] at h1 h2
      omega
    stackImage := fun p ⟨h1, h2⟩ => (adm.stackApart p (inStack p h1)).1 (inImage p h2)
    inputRead := by
      intro p hp
      unfold callerInput Crypto.Baseline.Region.Contains at hp
      simp only [r10, shaAN] at hp
      exact auth.read _ _ (adm.readPerm p (.inr (.inl ⟨by omega, by omega⟩)))
    stackRead := fun p hp => auth.read _ _ (adm.stackPerm p (inStack p hp)).1
    stackWrite := fun p hp => by
      rw [Ssz.RISCV64.Bytes.canWrite_of_auth auth]; exact (adm.stackPerm p (inStack p hp)).2
    outputWrite := fun p hp => by
      rw [Ssz.RISCV64.Bytes.canWrite_of_auth auth]
      unfold callerOutput Crypto.Baseline.Region.Contains at hp
      simp only [r11, outN] at hp
      exact (adm.writePerm p (.inl ⟨by omega, by omega⟩)).2
    sizeValue := by rw [r10, ← Nat.add_zero (sha m a), header 0 (by omega), Nat.add_zero, F.hdr0]; rfl
    offsetValue := by
      rw [r10, show BitVec.ofNat 64 (sha m a) + 8 = BitVec.ofNat 64 (sha m a + 8) by rw [BitVec.ofNat_add]; rfl,
        header 8 (by omega), F.hdr1]; rfl
    countValue := by
      rw [r10, show BitVec.ofNat 64 (sha m a) + 16 = BitVec.ofNat 64 (sha m a + 16) by rw [BitVec.ofNat_add]; rfl,
        header 16 (by omega), F.hdr2]
      simp [shaMessage, msg_size]
    bytes := by
      intro ⟨i, hi⟩
      simp only [shaMessage, msg_size] at hi ⊢
      rw [msg_get m a (by simpa [shaMessage, msg_size] using hi), r10]
      split
      · next h =>
        rw [show BitVec.ofNat 64 (sha m a) + BitVec.ofNat 64 (24 + i) =
          BitVec.ofNat 64 (sha m a) + 24 + BitVec.ofNat 64 i by bv_omega]
        exact msgL i h
      · next h =>
        rw [show BitVec.ofNat 64 (sha m a) + BitVec.ofNat 64 (24 + i) =
          BitVec.ofNat 64 (sha m a) + 24 + 32 + BitVec.ofNat 64 (i - 32) by bv_omega]
        exact msgR (i - 32) (by omega)
    pc := pc
    loaded := by
      intro j hj
      have img : Machine.image e (shaBase e.base + BitVec.ofNat 64 j) := by
        apply image_of <;> rw [addN' (by omega), shaN] <;> omega
      rw [memOut, ← adm.memory]
      · exact placed.loaded.2 j hj
      · exact fun ht => (adm.stackApart _ (stack_of_top ht)).1 img
      · exact fun hw => adm.dataApart _ (.inr hw) img
    imageAligned := by rw [shaN]; omega
    imageRead := by
      apply auth.read
      exact Ssz.RISCV64.Mem.canRead_sub _ _ _ _ _ adm.imageRead (by unfold Image.shaOffset; omega)
    textExecute := by
      rw [Ssz.RISCV64.Bytes.canExec_of_auth auth]
      unfold Arm64.Memory.canExec
      apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
      intro i hi
      have ce := codeEnd_le
      have := (Crypto.ARM64.Imported.allPerm_true_iff _ (·.x) _ _).mp placed.exec (0x2480 + i) (by omega)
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

end Ssz.RISCV64.ssz_hash_pair
