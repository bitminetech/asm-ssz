import SszProofs.RISCV64.ssz_hash_tree_root.PubC
import SszProofs.RISCV64.MerkleRecPub2

/-! `ssz_hash_tree_root`: public values of two runs from memories that agree on the readable
bytes, and the same trace of the two `ssz_value_level` calls.

- `nOff_same` ... `scr_same`: the descriptor words and the scratch size word.
- `pubAgreeN`: `ssz_value_level.pub_agree` over narrow sets: the descriptor, the first `Ctx` word
  and the slot words 0 and 16 (the slot word 3 and the `Ctx` bytes 48 to 63 differ between runs).
- `callV_same`: two runs of `ssz_value_level` with the same `pubOf` have the same trace. -/

namespace Ssz.RISCV64.ssz_hash_tree_root

open Crypto.RISCV64
open Ssz.Contract.HashTreeRoot
open Ssz.Layout
open Ssz.RISCV64 (runCall Event)
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.Machine (Env Bytes Address)

local notation "ofN" => BitVec.ofNat 64

section
variable {m₁ m₂ : Bytes} {a : Args}

theorem u64_ag {x : Nat} (R : ReadOk m₁ a x) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    u64At m₁ x = u64At m₂ x :=
  Ssz.RISCV64.ssz_value_level.u64At_agree fun i hi => ag _ (R.rd i hi)

theorem nOff_same (hv : DescriptorValid m₁ a.type) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    nOff m₂ a = nOff m₁ a := (u64_ag (rd_desc hv (k := 8) (by omega) rfl) ag).symm

theorem rootI_same (hv : DescriptorValid m₁ a.type) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    rootI m₂ a = rootI m₁ a := (u64_ag (rd_desc hv (k := 40) (by omega) rfl) ag).symm

theorem fOff_same (hv : DescriptorValid m₁ a.type) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    fOff m₂ a = fOff m₁ a := (u64_ag (rd_desc hv (k := 24) (by omega) rfl) ag).symm

theorem nd_same (hv : DescriptorValid m₁ a.type) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    nd m₂ a = nd m₁ a := by
  unfold nd; rw [nOff_same hv ag, rootI_same hv ag]

theorem nScr_same (hv : DescriptorValid m₁ a.type) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    nScr m₂ a = nScr m₁ a := by
  unfold nScr; rw [nd_same hv ag]; exact (u64_ag (rd_node hv (k := 64) (by omega) rfl) ag).symm

theorem nSsz_same (hv : DescriptorValid m₁ a.type) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    nSsz m₂ a = nSsz m₁ a := by
  unfold nSsz; rw [nd_same hv ag]; exact (u64_ag (rd_node hv (k := 24) (by omega) rfl) ag).symm

theorem scr_same (ent : entry m₁ a) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) : scr m₂ a = scr m₁ a :=
  (u64_ag (rd_scr ent) ag).symm

theorem fv_same (hv : DescriptorValid m₁ a.type) (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    fv m₂ a = fv m₁ a := by
  unfold fv; rw [nSsz_same hv ag]

end

/-! ## `ssz_value_level`: the public values over narrow sets -/

section
open Ssz.RISCV64.ssz_value_level (DFacts dfacts node_eq elem_kind elem_lt pubOf pub_node pubOf_e pubOf_e0 Pub.ext'
  usesElem eAddr safe)

variable {m₁ m₂ : Bytes} {a : Ssz.Contract.ValueLevel.Args}

/-- A word of a node record lies in the descriptor bytes. -/
theorem nodeWord_ag {i : Nat} (F : DFacts m₁ a i) {j k : Nat} (hj : j < (Ssz.Contract.ValueLevel.D m₁ a).nodesCount)
    (hk : k ≤ 64) (hk8 : k % 8 = 0) (agD : ∀ p, descriptorBytes m₁ a.desc p → m₁ p = m₂ p) :
    u64At m₁ ((Ssz.Contract.ValueLevel.D m₁ a).nodeAddr j + k) = u64At m₂ ((Ssz.Contract.ValueLevel.D m₁ a).nodeAddr j + k) := by
  refine Ssz.RISCV64.ssz_value_level.u64At_agree fun i' hi' => agD _ ?_
  have := F.nodesEnd
  have := F.dF
  have h72 : 72 * j + 72 ≤ 72 * (Ssz.Contract.ValueLevel.D m₁ a).nodesCount := by omega
  unfold descriptorBytes Within
  unfold Descriptor.nodeAddr nodeStride at *
  simp only [Ssz.Contract.ValueLevel.D] at *
  have hb : (descriptorAt m₁ a.desc).base = a.desc := rfl
  try rw [hb] at *
  rw [toNat_of (by omega)]
  omega

/-- **`pubOf` over narrow sets.** -/
theorem pubAgreeN (ent : Ssz.Contract.ValueLevel.entry m₁ a)
    (agD : ∀ p, descriptorBytes m₁ a.desc p → m₁ p = m₂ p)
    (s0 : u64At m₁ a.slot = u64At m₂ a.slot) (s16 : u64At m₁ (a.slot + 16) = u64At m₂ (a.slot + 16))
    (c0 : u64At m₁ a.ctx = u64At m₂ a.ctx) (c8 : u64At m₁ (a.ctx + 8) = u64At m₂ (a.ctx + 8)) :
    pubOf m₁ a = pubOf m₂ a := by
  obtain ⟨i, F⟩ := dfacts ent
  have hn := node_eq F
  have nW : ∀ k, k ≤ 64 → k % 8 = 0 → u64At m₁ (a.node + k) = u64At m₂ (a.node + k) := fun k hk hk8 => by
    rw [F.node]
    exact nodeWord_ag F F.hi hk hk8 agD
  have e1 : (pubOf m₁ a).p = (pubOf m₂ a).p := by unfold pubOf; exact s0
  have e2 : (pubOf m₁ a).form = (pubOf m₂ a).form := by unfold pubOf; exact s16
  have e3 : (pubOf m₁ a).kind = (pubOf m₂ a).kind := by
    unfold pubOf; have := nW 0 (by omega) rfl; simpa using this
  have e4 : (pubOf m₁ a).ssz = (pubOf m₂ a).ssz := by unfold pubOf; exact nW 24 (by omega) rfl
  have e5 : (pubOf m₁ a).chunks = (pubOf m₂ a).chunks := by unfold pubOf; exact nW 56 (by omega) rfl
  have e6 : (pubOf m₁ a).elem = (pubOf m₂ a).elem := by unfold pubOf; exact nW 16 (by omega) rfl
  have e7 : (pubOf m₁ a).nodes = (pubOf m₂ a).nodes := by unfold pubOf; exact c0
  have e10 : (pubOf m₁ a).len = (pubOf m₂ a).len := by unfold pubOf; exact nW 8 (by omega) rfl
  have e11 : (pubOf m₁ a).flds = (pubOf m₂ a).flds := by unfold pubOf; exact c8
  have hE : usesElem (pubOf m₁ a).form (pubOf m₁ a).kind (pubOf m₁ a).ssz →
      u64At m₁ (eAddr (pubOf m₁ a).nodes (pubOf m₁ a).elem + 24) = u64At m₂ (eAddr (pubOf m₁ a).nodes (pubOf m₁ a).elem + 24) ∧
      u64At m₁ (eAddr (pubOf m₁ a).nodes (pubOf m₁ a).elem) = u64At m₂ (eAddr (pubOf m₁ a).nodes (pubOf m₁ a).elem) := by
    intro hu
    have hk := elem_kind ent F hu
    have he := elem_lt F.all hn hk
    obtain ⟨-, -, -, pe, -, -, pn, -, -⟩ := pub_node (m := m₁) (a := a)
    have hea : eAddr (pubOf m₁ a).nodes (pubOf m₁ a).elem =
        (Ssz.Contract.ValueLevel.D m₁ a).nodeAddr (nodeAt m₁ a.node).element := by
      rw [pn, pe, F.nodes]; unfold eAddr Descriptor.nodeAddr nodeStride; rfl
    rw [hea]
    exact ⟨nodeWord_ag F he (k := 24) (by omega) rfl agD, by simpa using nodeWord_ag F he (k := 0) (by omega) rfl agD⟩
  by_cases hu : usesElem (pubOf m₁ a).form (pubOf m₁ a).kind (pubOf m₁ a).ssz
  · have hu₂ : usesElem (pubOf m₂ a).form (pubOf m₂ a).kind (pubOf m₂ a).ssz := by rwa [← e2, ← e3, ← e4]
    obtain ⟨s1, k1⟩ := pubOf_e m₁ a hu
    obtain ⟨s2, k2⟩ := pubOf_e m₂ a hu₂
    obtain ⟨h24, h0⟩ := hE hu
    refine Ssz.RISCV64.ssz_value_level.Pub.ext' e1 e2 e3 e4 e5 e6 e7 ?_ ?_ e10 e11
    · rw [s1, s2, ← e6, ← e7]; exact h24
    · rw [k1, k2, ← e6, ← e7]; exact h0
  · have hu₂ : ¬usesElem (pubOf m₂ a).form (pubOf m₂ a).kind (pubOf m₂ a).ssz := by rwa [← e2, ← e3, ← e4]
    obtain ⟨s1, k1⟩ := pubOf_e0 m₁ a hu
    obtain ⟨s2, k2⟩ := pubOf_e0 m₂ a hu₂
    exact Ssz.RISCV64.ssz_value_level.Pub.ext' e1 e2 e3 e4 e5 e6 e7 (by rw [s1, s2]) (by rw [k1, k2]) e10 e11

end

/-! ## The same trace of two `ssz_value_level` runs -/

open Ssz.RISCV64.ssz_value_level (Good res safe pubOf) in
/-- Two finished runs of `ssz_value_level` from admissible entries with the same load base, at
memories with the same `pubOf`, have the same accesses, calls and length. -/
theorem callV_same {ec₁ ec₂ : Env} {mc₁ mc₂ : Bytes} {a : Ssz.Contract.ValueLevel.Args}
    (ent₁ : Ssz.Contract.ValueLevel.entry mc₁ a) (ent₂ : Ssz.Contract.ValueLevel.entry mc₂ a)
    (adm₁ : Ssz.RISCV64.ssz_value_level.Adm ec₁ mc₁ a) (adm₂ : Ssz.RISCV64.ssz_value_level.Adm ec₂ mc₂ a)
    (hb : ec₁.base = ec₂.base) (hP : pubOf mc₁ a = pubOf mc₂ a)
    {n₁ n₂ : Nat} {o₁ o₂ : CPU} {t₁ t₂ : List Event}
    (r₁ : runCall ec₁.base ec₁.cpu 0 n₁ = some (o₁, t₁)) (r₂ : runCall ec₂.base ec₂.cpu 0 n₂ = some (o₂, t₂)) :
    SameT ec₁.base t₁ t₂ := by
  obtain ⟨W₁, hin₁, ⟨A, n, hn, hr⟩, -⟩ := res ec₁.base a (pubOf mc₁ a)
  have g₁ : Good ec₁.base ec₁ mc₁ a (pubOf mc₁ a) := ⟨rfl, ent₁, adm₁, rfl, safe ent₁⟩
  have g₂ : Good ec₁.base ec₂ mc₂ a (pubOf mc₁ a) := ⟨hb.symm, ent₂, adm₂, hP.symm, hP ▸ safe ent₂⟩
  obtain ⟨-, o₁', ⟨evs₁, run₁, acc₁, len₁, calls₁⟩, -⟩ := hr ec₁ mc₁ g₁
  obtain ⟨-, o₂', ⟨evs₂, run₂, acc₂, len₂, calls₂⟩, -⟩ := hr ec₂ mc₂ g₂
  have run₂' : runCall ec₂.base ec₂.cpu 0 n = some (o₂', evs₂) := by rw [← hb]; exact run₂
  have u₁ := Ssz.RISCV64.runWith_unique r₁ run₁
  have u₂ := Ssz.RISCV64.runWith_unique r₂ run₂'
  simp only [Prod.mk.injEq] at u₁ u₂
  obtain ⟨-, rfl⟩ := u₁
  obtain ⟨-, rfl⟩ := u₂
  refine ⟨?_, ?_, ?_⟩
  · show t₁.flatMap (·.1) = t₂.flatMap (·.1)
    rw [acc₁, acc₂]
  · show Machine.calls ec₁.base t₁ = Machine.calls ec₁.base t₂
    rw [calls₁, calls₂]
  · rw [len₁, len₂]

end Ssz.RISCV64.ssz_hash_tree_root
