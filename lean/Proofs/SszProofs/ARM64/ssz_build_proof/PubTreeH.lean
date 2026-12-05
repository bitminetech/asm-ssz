import SszProofs.ARM64.ssz_build_proof.PubMixR
import SszProofs.ARM64.ssz_build_proof.Tree2
import SszProofs.ARM64.ssz_build_proof.PubPass70

/-!
`ssz_build_proof` public trace: helpers of the tree part. `LvSame`: the `Level` bytes of a state
are those of an earlier one (`LvAll.step` carries `LvAll` over a step). `fstore_x`: the local store from `Cr` with its exact event and `LvSame`
(`fstoreC_x`, `fload_x` are in `PubPass70`).
-/

namespace Ssz.ARM64.ssz_build_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Contract.BuildProof Ssz.Layout Ssz.Contract.L2 Ssz.Proofs.Reference.CallSite
  Ssz.Proofs.Reference.Frame
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut FlagOut JumpOut subFlags)
open Ssz.ARM64.ssz_hash_tree_root (ofNat_add64)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.constructorNameAsVariable false

/-- The 80 bytes of the `Level` at `lv` of `g` are those of `u`. -/
def LvSame (lv : Nat) (u g : State) : Prop :=
  ∀ k, k < 80 → g.mem.read8 (addr (lv + k)) = u.mem.read8 (addr (lv + k))

theorem LvSame.refl (lv : Nat) (u : State) : LvSame lv u u := fun _ _ => rfl

theorem LvSame.trans {lv : Nat} {u g h : State} (a : LvSame lv u g) (b : LvSame lv g h) : LvSame lv u h :=
  fun k hk => (b k hk).trans (a k hk)

theorem LvSame.of_mem {lv : Nat} {u g : State} (h : g.mem = u.mem) : LvSame lv u g := fun k _ => by rw [h]

theorem LvAll.step {lv : Nat} {u₁ u₂ g₁ g₂ : State} (h : LvAll lv u₁ u₂) (s₁ : LvSame lv u₁ g₁)
    (s₂ : LvSame lv u₂ g₂) : LvAll lv g₁ g₂ := fun k hk => by rw [s₁ k hk, s₂ k hk]; exact h k hk

section
variable {e : Env} {m : Bytes} {a : Args}

/-- A local store keeps the `Level` bytes. -/
theorem lvSame_wr (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {t u : State}
    (c : Cr e m a P lv w i s used acc t) {k : Nat} (hk : k + 8 ≤ 192) (hk2 : k + 8 ≤ 152 ∨ 160 ≤ k)
    {v : BitVec 64} (hm : u.mem = t.mem.write64 (S0 e.state + BitVec.ofNat 64 k) v) : LvSame lv t u := by
  have hf := (scr_fit he).1
  obtain ⟨l1, l2, l3⟩ := st_fit c.st
  have wg := work_ge he c.st
  intro j hj
  rw [hm]
  exact read8_write64_out _ _ _ _ (prot_fs he A big c hk hk2 (Or.inr (Or.inl (within_addr lv 80 j hj (by omega)))))

/-- `fstore` with its exact event. -/
theorem fstore_x (he : entry m a) (A : Adm e m a) (big : ¬scratchSize m a.scratch < (rootNode m a.type).scratch)
    {P lv w i : Nat} {s : SlotRef} {used : Nat} {acc : List ByteArray} {t : State}
    (c : Cr e m a P lv w i s used acc t) {o k : Nat} {rt : Reg} {off : BitVec 64} (ho : HPlain o)
    (code : instrAt o = some (.str .X64 rt (.Offset .sp off))) (hoff : off = BitVec.ofNat 64 k)
    (pc : t.pc = e.base + BitVec.ofNat 64 o) (h1 : 96 ≤ k) (hk : k + 8 ≤ 192) (hk2 : k + 8 ≤ 152 ∨ 160 ≤ k) :
    ∃ u, Seg e.base e.sha (ret e) t u [aev e.base o (S0 e.state) true (S0 e.state + BitVec.ofNat 64 k)] ∧
      Cr e m a P lv w i s used acc u ∧ u.pc = e.base + BitVec.ofNat 64 (o + 4) ∧
      u.mem = t.mem.write64 (S0 e.state + BitVec.ofNat 64 k) (t.readReg64 rt) ∧
      (∀ j, u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) ∧ LvSame lv t u := by
  obtain ⟨u, p1, c1, pc1, m1, g1⟩ := fstoreC_x A c.ctx ho code hoff pc h1 hk
  exact ⟨u, p1, Cr.fstore he A big c c1 h1 hk hk2 m1 g1, pc1, m1, g1, lvSame_wr he A big c hk hk2 m1⟩

end

end Ssz.ARM64.ssz_build_proof
