import SszProofs.RISCV64.ssz_build_proof.PubA
import SszProofs.RISCV64.MerkleRecPub2

/-! Shared definitions of the two-run proof of `ssz_build_proof.publicTrace` (RISC-V).

- `Pr e₁ e₂ m₁ m₂ a`: two admissible entries at the contract bound with the same load base and `sp`
  whose memories agree on the readable bytes.
- `SegP e₁ e₂ u₁ t₁ u₂ t₂ A n cs`: a segment of each run with ONE access list `A`, one length `n`
  and one call list `cs` (`SegP.trans`).
- `DonP e₁ e₂ A n cs`: both runs finish with that list. `publicTrace_of`: a `DonP` for every `Pr`
  gives `spec.PublicTrace machine`.
- the public values the runs share: `Pr.index_same`, `dD_same`, `scr_same`, `nd_same`, `nScr_same`,
  `sp1_same`.
The block lemmas have exact access lists in `PubA` (`X_acc_A`, extracted by `extract_lists`); two
runs have equal lists when the base, `sp` and the public values of the list agree (`simp only [X_acc_A,
sp1, hbase, hsp, ...]`). -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (Event runCall)
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Seg (Seg Done)

local notation "ofN" => BitVec.ofNat 64

/-- Two entries of the pair: one public state, memories equal on the readable bytes. -/
structure Pr (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : Args) : Prop where
  ent₁ : entry m₁ a
  ent₂ : entry m₂ a
  adm₁ : Adm bound e₁ m₁ a
  adm₂ : Adm bound e₂ m₂ a
  base : e₂.base = e₁.base
  sp : e₂.cpu.reg 2 = e₁.cpu.reg 2
  ag : ∀ p, readable m₁ a p → m₁ p = m₂ p

/-- A segment of each run with one access list, one length and one call list. -/
def SegP (e₁ e₂ : Env) (u₁ t₁ u₂ t₂ : CPU) (A : List Access) (n : Nat) (cs : List String) : Prop :=
  Seg e₁.base e₁.cpu.mem u₁ 0 t₁ 0 A n cs ∧ Seg e₂.base e₂.cpu.mem u₂ 0 t₂ 0 A n cs

theorem SegP.trans {e₁ e₂ : Env} {u₁ t₁ v₁ u₂ t₂ v₂ : CPU} {A B : List Access} {n k : Nat} {cs ds : List String}
    (p : SegP e₁ e₂ u₁ t₁ u₂ t₂ A n cs) (q : SegP e₁ e₂ t₁ v₁ t₂ v₂ B k ds) :
    SegP e₁ e₂ u₁ v₁ u₂ v₂ (A ++ B) (n + k) (cs ++ ds) :=
  ⟨p.1.trans q.1, p.2.trans q.2⟩

theorem SegP.mk' {e₁ e₂ : Env} {u₁ t₁ u₂ t₂ : CPU} {A B : List Access} {n : Nat} {cs : List String}
    (g₁ : Seg e₁.base e₁.cpu.mem u₁ 0 t₁ 0 A n cs) (g₂ : Seg e₂.base e₂.cpu.mem u₂ 0 t₂ 0 B n cs) (h : B = A) :
    SegP e₁ e₂ u₁ t₁ u₂ t₂ A n cs := ⟨g₁, h ▸ g₂⟩

theorem SegP.mk'' {e₁ e₂ : Env} {u₁ t₁ u₂ t₂ : CPU} {A B : List Access} {n k : Nat} {cs ds : List String}
    (g₁ : Seg e₁.base e₁.cpu.mem u₁ 0 t₁ 0 A n cs) (g₂ : Seg e₂.base e₂.cpu.mem u₂ 0 t₂ 0 B k ds) (h : B = A)
    (hn : k = n) (hc : ds = cs) : SegP e₁ e₂ u₁ t₁ u₂ t₂ A n cs := by
  subst h hn hc; exact ⟨g₁, g₂⟩

/-- Both runs finish with one access list, one length and one call list. -/
def DonP (e₁ e₂ : Env) (A : List Access) (n : Nat) (cs : List String) : Prop :=
  ∃ o₁ o₂, Done e₁.base e₁.cpu o₁ A n cs ∧ Done e₂.base e₂.cpu o₂ A n cs

theorem SegP.done {e₁ e₂ : Env} {u₁ t₁ u₂ t₂ o₁ o₂ : CPU} {A B : List Access} {n k : Nat} {cs ds : List String}
    (h₁ : e₁.cpu = u₁) (h₂ : e₂.cpu = u₂) (p : SegP e₁ e₂ u₁ t₁ u₂ t₂ A n cs)
    (d₁ : Done e₁.base t₁ o₁ B k ds) (d₂ : Done e₂.base t₂ o₂ B k ds) :
    DonP e₁ e₂ (A ++ B) (n + k) (cs ++ ds) := by
  subst h₁ h₂
  exact ⟨o₁, o₂, p.1.done d₁, p.2.done d₂⟩

/-- **From a `DonP` for every pair to the public trace.** -/
theorem publicTrace_of
    (H : ∀ {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}, Pr e₁ e₂ m₁ m₂ a → ∃ A n cs, DonP e₁ e₂ A n cs) :
    spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ same agree ex₁ ex₂
  have adm₁' : Adm bound e₁ m₁ a := adm₁
  have adm₂' : Adm bound e₂ m₂ a := adm₂
  obtain ⟨hb, -, hregs⟩ := same
  have hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2 := hregs 2 (by decide)
  have pr : Pr e₁ e₂ m₁ m₂ a :=
    ⟨ent₁, ent₂, adm₁', adm₂', hb.symm, hsp.symm, fun p hp => agree p hp (fun h => h)⟩
  obtain ⟨A, n, cs, o₁, o₂, ⟨evs₁, d₁, a₁, l₁, c₁⟩, ⟨evs₂, d₂, a₂, l₂, c₂⟩⟩ := H pr
  obtain ⟨n₁, t₁, run₁, -, -, rfl⟩ := ex₁
  obtain ⟨n₂, t₂, run₂, -, -, rfl⟩ := ex₂
  have u₁ := Ssz.RISCV64.runWith_unique run₁ d₁
  have d₂' : runCall e₁.base e₂.cpu 0 n = some (o₂, evs₂) := by rw [hb]; exact d₂
  have u₂ := Ssz.RISCV64.runWith_unique (by rw [← hb] at run₂; exact run₂) d₂'
  simp only [Prod.mk.injEq] at u₁ u₂
  obtain ⟨-, rfl⟩ := u₁
  obtain ⟨-, rfl⟩ := u₂
  have hacc : Machine.accesses t₁ = Machine.accesses t₂ := by
    show t₁.flatMap (·.1) = t₂.flatMap (·.1)
    rw [a₁, a₂]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Footprint.dataBytes_congr hacc hsp hb
  · exact Footprint.dataBytes_congr hacc hsp hb
  · show Machine.calls e₁.base t₁ = Machine.calls e₂.base t₂
    rw [c₁, c₂]
  · show t₁.length = t₂.length
    rw [l₁, l₂]

/-! ## The public values the two runs share -/

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (pr : Pr e₁ e₂ m₁ m₂ a)
include pr

theorem Pr.sp1_same : sp1 e₂ = sp1 e₁ := by unfold sp1; rw [pr.sp]

theorem Pr.u64_ag {x : Nat} (R : ReadOk m₁ a x) : u64At m₂ x = u64At m₁ x :=
  (Ssz.RISCV64.ssz_value_level.u64At_agree fun i hi => pr.ag _ (R.rd i hi)).symm

theorem Pr.index_same : index m₂ a = index m₁ a := pr.u64_ag (rd_gindex pr.ent₁)

theorem Pr.dD_same : dD m₂ a = dD m₁ a := by unfold dD; rw [pr.index_same]

theorem Pr.scr_same : scr m₂ a = scr m₁ a := pr.u64_ag (rd_scr pr.ent₁)

theorem Pr.nOff_same : nOff m₂ a = nOff m₁ a := pr.u64_ag (rd_desc pr.ent₁.1.1 (k := 8) (by omega) rfl)

theorem Pr.rootI_same : rootI m₂ a = rootI m₁ a := pr.u64_ag (rd_desc pr.ent₁.1.1 (k := 40) (by omega) rfl)

theorem Pr.fOff_same : fOff m₂ a = fOff m₁ a := pr.u64_ag (rd_desc pr.ent₁.1.1 (k := 24) (by omega) rfl)

theorem Pr.nd_same : nd m₂ a = nd m₁ a := by unfold nd; rw [pr.nOff_same, pr.rootI_same]

theorem Pr.nScr_same : nScr m₂ a = nScr m₁ a := by
  unfold nScr; rw [pr.nd_same]; exact pr.u64_ag (rd_node pr.ent₁.1.1 (k := 64) (by omega) rfl)

end

end Ssz.RISCV64.ssz_build_proof
