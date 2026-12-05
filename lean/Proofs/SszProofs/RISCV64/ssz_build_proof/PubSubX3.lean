import SszProofs.RISCV64.ssz_build_proof.PubSubX2

/-! `ssz_build_proof` public trace on RISC-V: the exit half of `ssz_subtree_root` at the tight bound.
`ExitSn` is the exit statement, `sub_exitNx` the two-run step of `ssz_subtree_root` for it (the proof of
`sub_pubNw` with the `level` bytes), `exitAll` its joint induction at the tight bound. -/

namespace Ssz.RISCV64.ssz_hash_tree_root.PubT

open Ssz.Layout
open Ssz.Contract.L0
open Ssz.RISCV64 (Event runCall)
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.MachineL (EqualAt Admissible)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf measure Fn)
open Ssz.Proofs.Reference.CallSite.Bounds
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_hash_tree_root.Tight

/-- Two runs of `ssz_subtree_root` at bound `b` from memories that agree on `RdSn` end with the same
first 80 bytes of `level`. -/
def ExitSn (b : Nat) (m₁ : Bytes) (a : Ssz.Contract.SubtreeRoot.Args) : Prop :=
  ∀ (m₂ : Bytes) (e₁ e₂ : Env), Ssz.Contract.SubtreeRoot.entry m₂ a →
    Admissible Image.ssz_subtree_root (Sub.args a) b (Ssz.Contract.SubtreeRoot.spec.readable m₁ a)
      (Ssz.Contract.SubtreeRoot.spec.writable m₁ a) e₁ m₁ →
    Admissible Image.ssz_subtree_root (Sub.args a) b (Ssz.Contract.SubtreeRoot.spec.readable m₂ a)
      (Ssz.Contract.SubtreeRoot.spec.writable m₂ a) e₂ m₂ →
    e₁.base = e₂.base → e₁.cpu.reg 2 = e₂.cpu.reg 2 → (∀ p, RdSn m₁ a p → m₁ p = m₂ p) →
    ∀ n₁ n₂ o₁ o₂ t₁ t₂, runCall e₁.base e₁.cpu 0 n₁ = some (o₁, t₁) →
      runCall e₂.base e₂.cpu 0 n₂ = some (o₂, t₂) →
      ∀ i < 80, o₁.mem.read8 (addr (a.level + i)) = o₂.mem.read8 (addr (a.level + i))

/-- The two-run step of `ssz_subtree_root` at the tight bound, for the exit bytes. -/
def SubExitStepN : Prop :=
  ∀ (b : Nat) (m : Bytes) (a : Ssz.Contract.SubtreeRoot.Args), Ssz.Contract.SubtreeRoot.entry m a →
    subT (lvS m a) ≤ b → b ≤ Ssz.Contract.SubtreeRoot.spec.stackBound .riscv64 m a →
    (∀ mc (ac : Ssz.Contract.LevelLeaf.Args), Ssz.Contract.LevelLeaf.entry mc ac → ac.desc = a.desc →
      ac.node = a.node → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.LevelLeaf.spec .riscv64 sbLeaf (Leaf.machine (b - 128)) mc ac) →
    (∀ mc (ac : Ssz.Contract.LevelLeaf.Args), Ssz.Contract.LevelLeaf.entry mc ac → ac.desc = a.desc →
      ac.node = a.node → AgreeOn (descriptorBytes m a.desc) m mc → PubLn (b - 128) mc ac) →
    ExitSn b m a

end Ssz.RISCV64.ssz_hash_tree_root.PubT

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.Proofs.Reference.CallSite.Bounds

/-- **The two-run step of `ssz_subtree_root` for the exit bytes** (the proof of `sub_pubNw`, with the
`level` bytes of `key_exitLx`). -/
theorem sub_exitNx : Ssz.RISCV64.ssz_hash_tree_root.PubT.SubExitStepN := by
  intro b m₁ a ent₁ hb1 _hb2 eqL pubL m₂ e₁ e₂ ent₂ adm₁ adm₂ hB hSP ag n₁ n₂ o₁ o₂ t₁ t₂ run₁ run₂
  have adm₁' : Adm b e₁ m₁ a := adm₁
  have adm₂' : Adm b e₂ m₂ a := adm₂
  obtain ⟨hl1, -⟩ := sub_stack .riscv64 ent₁
  have hss := stack_sub_hash .riscv64 hl1
  have hb : 128 + 576 ≤ b := by
    simp only [frameSub, hpStack] at hss
    have : Ssz.Contract.SubtreeRoot.D m₁ a = descriptorAt m₁ a.desc := rfl
    unfold lvS Ssz.RISCV64.ssz_hash_tree_root.Tight.subT at hb1; (try rw [this] at hl1); omega
  have P : PCNw b e₁ e₂ m₁ m₂ a := ⟨ent₁, ent₂, adm₁', adm₂', hb, hB, hSP, ag⟩
  obtain ⟨hdesc, -, -⟩ := P.sharedNw
  have eqL₂ : LeafEq b m₂ a := fun mc ac he hd hn hag => eqL mc ac he hd hn (fun p hp => by
    have hp2 : descriptorBytes m₂ a.desc p := by rw [hdesc]; exact hp
    rw [hag p hp2]; exact (ag p (Or.inl hp)).symm)
  obtain ⟨u₁, u₂, ⟨A₁, k₁, cs₁, g₁⟩, ⟨A₂, k₂, cs₂, g₂⟩, f₁, f₂, lv⟩ := key_exitLx P eqL eqL₂ pubL
  obtain ⟨d₁, dn₁, hm₁⟩ := finishM adm₁' (by omega) f₁
  obtain ⟨d₂, dn₂, hm₂⟩ := finishM adm₂' (by omega) f₂
  obtain ⟨evs₁, dr₁, -, -, -⟩ := g₁.done dn₁
  obtain ⟨evs₂, dr₂, -, -, -⟩ := g₂.done dn₂
  have u₁' := Ssz.RISCV64.runWith_unique run₁ dr₁
  have u₂' := Ssz.RISCV64.runWith_unique run₂ dr₂
  simp only [Prod.mk.injEq] at u₁' u₂'
  obtain ⟨rfl, -⟩ := u₁'
  obtain ⟨rfl, -⟩ := u₂'
  intro i hi
  rw [hm₁, hm₂]
  exact lv i hi

end Ssz.RISCV64.ssz_subtree_root
