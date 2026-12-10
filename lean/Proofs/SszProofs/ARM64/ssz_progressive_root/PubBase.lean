import SszProofs.ARM64.ssz_progressive_root.Zero
import SszProofs.ARM64.MerkleRecPub
import SszProofs.ARM64.MerkleRecPubHash
import SszProofs.ARM64.MerkleRecPubCall
import SszProofs.ARM64.ssz_level_root.PubAgree

/-!
The two-run frame of `ProgPubStep` for `ssz_progressive_root`: `P2` (two admissible entries with
the same placement and SP whose memories agree on `RdP m₁ a`), the public numbers
(`lo`, `dp`, `cnt`) and the `Level` equal in both runs, and `LvEq`/`LvK` for the level bytes.
-/

namespace Ssz.ARM64.ssz_progressive_root

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.MerkleRec Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract Ssz.Layout Ssz.Contract.L0 Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite

set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

structure P2 (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : ProgressiveRoot.Args) : Prop where
  he₁ : ProgressiveRoot.entry m₁ a
  he₂ : ProgressiveRoot.entry m₂ a
  A₁ : Adm e₁ m₁ a
  A₂ : Adm e₂ m₂ a
  hb : e₁.base = e₂.base
  hs : e₁.sha = e₂.sha
  hsp : e₁.state.sp = e₂.state.sp
  ag : ∀ p, RdP m₁ a p → m₁ p = m₂ p

/-- The first 80 bytes of `level` are equal. -/
def LvE (a : ProgressiveRoot.Args) (M₁ M₂ : Bytes) : Prop :=
  ∀ i, i < 80 → M₁ (addr (a.level + i)) = M₂ (addr (a.level + i))

/-- One run keeps the first 80 bytes of `level`. -/
def LvK (a : ProgressiveRoot.Args) (M N : Arm64.Memory) : Prop :=
  ∀ i, i < 80 → N.read8 (addr (a.level + i)) = M.read8 (addr (a.level + i))

theorem LvK.refl (a : ProgressiveRoot.Args) (M : Arm64.Memory) : LvK a M M := fun _ _ => rfl

theorem LvK.trans {a : ProgressiveRoot.Args} {M N O : Arm64.Memory} (h1 : LvK a M N) (h2 : LvK a N O) :
    LvK a M O := fun i hi => (h2 i hi).trans (h1 i hi)

theorem LvK.of_eq {a : ProgressiveRoot.Args} {M N : Arm64.Memory} (h : N = M) : LvK a M N := by
  subst h; exact LvK.refl a N

theorem LvE.keep {a : ProgressiveRoot.Args} {M₁ M₂ N₁ N₂ : Arm64.Memory}
    (h : LvE a (fun p => M₁.read8 p) (fun p => M₂.read8 p)) (k₁ : LvK a M₁ N₁) (k₂ : LvK a M₂ N₂) :
    LvE a (fun p => N₁.read8 p) (fun p => N₂.read8 p) :=
  fun i hi => by show N₁.read8 _ = N₂.read8 _; rw [k₁ i hi, k₂ i hi]; exact h i hi

namespace P2

variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : ProgressiveRoot.Args} (P : P2 e₁ e₂ m₁ m₂ a)
include P

theorem agS : AgreeOn (RdP m₁ a) m₁ m₂ := fun p hp => (P.ag p hp).symm

theorem level80 : SameBytes m₁ m₂ a.level 80 :=
  sameBytes_of_agree (P.agS.mono fun _ hp => Or.inr (Or.inl hp)) (by have := level_fit P.he₁; omega)

theorem range16 : SameBytes m₁ m₂ a.range 16 :=
  sameBytes_of_agree (P.agS.mono fun _ hp => Or.inr (Or.inr (Or.inl hp))) (range_fit P.he₁)

theorem desc : AgreeOn (descriptorBytes m₁ a.desc) m₁ m₂ :=
  P.agS.mono fun _ hp => Or.inl (Or.inl hp)

theorem L : ProgressiveRoot.L m₂ a = ProgressiveRoot.L m₁ a := Ssz.Proofs.Reference.Frame.levelAt_same P.level80

theorem lo : lo m₂ a = lo m₁ a := u64At_same (sb_sub P.range16 (Nat.le_refl _) (by omega))

theorem dp : dp m₂ a = dp m₁ a := u64_in P.range16 8 (by omega)

theorem cnt : cnt m₂ a = cnt m₁ a := by show (ProgressiveRoot.L m₂ a).count = _; rw [P.L]

theorem lv : progLv m₂ a = progLv m₁ a := levelsOf_agree P.he₁.1.1 P.desc a.node

theorem bnd : Bnd m₂ a = Bnd m₁ a := by unfold Bnd; rw [P.lv]

theorem S0 : S0 e₁.state = S0 e₂.state := by rw [S0_eq, S0_eq, P.hsp]

theorem stack (p : Address) : stack e₂ p ↔ stack e₁ p := by
  rw [stack_iff P.A₂ p, stack_iff P.A₁ p, P.bnd, P.hsp]

theorem rL : rL e₁.state = rL e₂.state := by
  show e₁.state.readReg64 (.gpr 1#5) = e₂.state.readReg64 (.gpr 1#5); rw [reg1 P.A₁, reg1 P.A₂]

theorem rR : rR e₁.state = rR e₂.state := by
  show e₁.state.readReg64 (.gpr 2#5) = e₂.state.readReg64 (.gpr 2#5); rw [reg2 P.A₁, reg2 P.A₂]

theorem headTr : headTr e₁.base e₁.state = headTr e₂.base e₂.state := by
  unfold Ssz.ARM64.ssz_progressive_root.headTr; rw [P.S0, P.rR, P.rL, P.hb]

theorem lvEq0 : LvE a m₁ m₂ := fun i hi => (P.level80 i hi).symm

end P2

end Ssz.ARM64.ssz_progressive_root
