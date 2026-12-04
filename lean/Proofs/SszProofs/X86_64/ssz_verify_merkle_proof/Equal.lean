import SszProofs.X86_64.ssz_verify_merkle_proof.Final
import SszProofs.X86_64.ssz_hash_pair.Equal

/-! `Ssz.X86_64.ssz_verify_merkle_proof.equal`: the x86-64 `ssz_verify_merkle_proof`
meets its contract `Ssz.Contract.VerifyMerkleProof.spec` (ARCHITECTURE.md section 8),
and its trace depends only on public data (`Spec.PublicTrace`). The result is
proved against the loop-level reference `Ssz.Reference.verifyWalk` through
`VerifyWalk.result_iff_walk`. -/
namespace Ssz.X86_64.ssz_verify_merkle_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.VerifyMerkleProof Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- The instruction bound: 59 instructions outside the loop, and per branch node at
most 30 instructions plus `crypto_sha256` on 64 bytes. -/
def stepBound (m : Bytes) (a : Args) : Nat := 59 + branchCount m a.branch * (30 + Crypto.X86_64.callSteps 64)

theorem setup_of {e : Env} {m : Bytes} {a : Args} (entry : spec.entry m a) (adm : machine.admissible e m a) :
    Setup e m a := ⟨entry, adm.1, adm.2⟩

/-- The walk of the contract inputs. -/
abbrev walkOf (m : Bytes) (a : Args) : Except Nat Nat :=
  verifyWalk (rootAt m a.leaf) (branchNodes m a.branch) (gindexAt m a.gindex) (rootAt m a.root)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

omit h in
/-- Every finished run of an entry is the run of a `Final`. -/
theorem exec_eq {f : Cpu} {trace : List (Val × Instr)} {A : List DataAccess} {n c : Nat}
    (fin : Final e m a f trace A n c) {f' : Cpu} {run : Ssz.Contract.Run} (ex : Exec e f' run) :
    f' = f ∧ run = project e f trace := by
  obtain ⟨tr, r, cl, rfl⟩ := ex
  obtain ⟨rfl, rfl⟩ := finished_unique r cl fin.run fin.closes
  exact ⟨rfl, rfl⟩

omit h in
theorem guarantees_of {f : Cpu} {trace : List (Val × Instr)} {A : List DataAccess} {n c : Nat}
    (fin : Final e m a f trace A n c) (hn : n ≤ stepBound m a)
    (hres : spec.result m a (f.regs.get .rax).toNat f.mem.read)
    (hun : ∀ p, ¬writable m a p → ¬stack e p → f.mem.read p = m p) :
    spec.Guarantees .x86_64 stepBound (stack e) m a (project e f trace) := by
  have ok (w : Bool) (p : Address) (hp : p ∈ dataBytes e w (observe e.cpu (trace.map Prod.snd))) :
      if w then writable m a p else readable m a p := by
    obtain ⟨⟨acc, hacc, hw, j, hj, rfl⟩, ns, nc⟩ := mem_dataBytes hp
    rw [fin.acc] at hacc
    rcases fin.safe acc hacc j hj with s | c | ok
    · exact absurd s ns
    · exact absurd c nc
    · rw [hw] at ok; exact ok
  refine ⟨hres, fun p hp => by simpa using ok true p hp, fun p hp => Or.inl (by simpa using ok false p hp), hun,
    fun _ p hp => absurd hp id, ?_, ?_, ?_⟩
  · intro c hc; have := fin.calls c hc; simp [spec, this]
  · exact stackUse_le e _ 704 fin.depth
  · show trace.length ≤ _; rw [fin.len]; exact hn

theorem valid_not_stack (i : Nat) (hi : i < 8) : ¬stack e (BitVec.ofNat 64 (a.valid + i)) := by
  intro st
  exact (h.adm.stackApart _ st).2.2 (within_of h.validFits (by omega) (by omega))

/-- A refusal leaves every byte but the stack as at entry. -/
theorem result_err {f : Cpu} (code : Nat) (hc : code < 2 ^ 64) (hw : walkOf m a = .error code)
    (ax : f.regs.get .rax = BitVec.ofNat 64 code) (mf : f.mem = F (e := e)) :
    spec.result m a (f.regs.get .rax).toNat f.mem.read := by
  have hw' : verifyWalk (rootAt m a.leaf) (branchNodes m a.branch) (gindexAt m a.gindex) (rootAt m a.root) = _ := hw
  rw [Ssz.Proofs.Reference.VerifyWalk.result_iff_walk, hw']
  refine ⟨by rw [ax, toNat_ofNat_lt hc], fun i hi => ?_⟩
  show f.mem.read (BitVec.ofNat 64 (a.valid + i)) = m (BitVec.ofNat 64 (a.valid + i))
  rw [mf]; exact h.keep_data keep_F _ (h.valid_not_stack i hi)

theorem unchanged_err {f : Cpu} (mf : f.mem = F (e := e)) :
    ∀ p, ¬writable m a p → ¬stack e p → f.mem.read p = m p :=
  fun p _ ns => by rw [mf]; exact h.keep_data keep_F p ns

theorem unchanged_ok {f : Cpu} {M : Mem} (hk : Keep e M) {v : Val}
    (mf : f.mem = M.writeSize .q (BitVec.ofNat 64 a.valid) v) :
    ∀ p, ¬writable m a p → ¬stack e p → f.mem.read p = m p := by
  intro p nw ns
  have : p.toNat < a.valid ∨ a.valid + 8 ≤ p.toNat := by
    unfold writable Within at nw; omega
  rw [mf, store_nat_outside _ _ h.validFits _ _ this]
  exact h.keep_data hk p ns

theorem result_ok {f : Cpu} {M : Mem} (b : Prop) [Decidable b] (hw : walkOf m a = .ok (if b then 1 else 0))
    (ax : f.regs.get .rax = 0) (mf : f.mem = M.writeSize .q (BitVec.ofNat 64 a.valid) (validOf (decide b))) :
    spec.result m a (f.regs.get .rax).toNat f.mem.read := by
  have hw' : verifyWalk (rootAt m a.leaf) (branchNodes m a.branch) (gindexAt m a.gindex) (rootAt m a.root) = _ := hw
  rw [Ssz.Proofs.Reference.VerifyWalk.result_iff_walk, hw']
  refine ⟨by rw [ax]; rfl, ?_⟩
  have rd := u64_read_local f.mem.read f.mem a.valid (fun _ _ => rfl)
  rw [mf, load_store] at rd
  have := congrArg BitVec.toNat rd
  rw [toNat_ofNat_lt (u64At_lt _ _), ← mf] at this
  rw [← this]
  unfold validOf
  by_cases hb : b <;> simp [hb]

end Setup

theorem walk_zero (m : Bytes) (a : Args) (g0 : gOf m a = 0) : walkOf m a = .error Ssz.Status.NOT_A_GINDEX := by
  unfold gOf at g0; simp [walkOf, verifyWalk, g0]

theorem walk_root (m : Bytes) (a : Args) (g0 : gOf m a ≠ 0) (d0 : Nat.log2 (gOf m a) = 0) :
    walkOf m a = .error Ssz.Status.ROOT_HAS_NO_BRANCH := by
  unfold gOf at g0 d0; simp [walkOf, verifyWalk, g0, d0]

theorem walk_length (m : Bytes) (a : Args) (g0 : gOf m a ≠ 0) (d0 : Nat.log2 (gOf m a) ≠ 0)
    (dl : dOf m a ≠ Nat.log2 (gOf m a)) : walkOf m a = .error Ssz.Status.BRANCH_LENGTH := by
  have hl : (branchNodes m a.branch).length = dOf m a := nodes_length m a
  unfold gOf at g0 d0 dl; simp [walkOf, verifyWalk, g0, d0, hl, dl]

theorem walk_ok (m : Bytes) (a : Args) (g0 : gOf m a ≠ 0) (d0 : Nat.log2 (gOf m a) ≠ 0)
    (dl : dOf m a = Nat.log2 (gOf m a)) :
    walkOf m a = .ok (if verifyClimb (gOf m a) 0 (leafOf m a) (nodesOf m a) = rootAt m a.root then 1 else 0) := by
  have hl : (branchNodes m a.branch).length = dOf m a := nodes_length m a
  unfold gOf at g0 d0 dl ⊢; simp [walkOf, verifyWalk, g0, d0, hl, dl, leafOf, nodesOf]

/-- `ssz_verify_merkle_proof` on x86-64 meets its contract: from every admissible
entry that meets the entry conditions, the call finishes, every finished run meets
the guarantees of section 8, and the call returns under the System V ABI. -/
theorem equal : spec.Equal .x86_64 stepBound machine := by
  intro e m a entry adm
  have h := setup_of entry adm
  by_cases g0 : gOf m a = 0
  · obtain ⟨f, trace, fin, ax, mf⟩ := h.path_zero g0
    refine ⟨⟨f, _, trace, fin.run, fin.closes, rfl⟩, fun f' run ex => ?_⟩
    obtain ⟨rfl, rfl⟩ := Setup.exec_eq fin ex
    exact ⟨Setup.guarantees_of fin (by unfold stepBound; omega)
      (h.result_err _ (by decide) (walk_zero m a g0) ax mf) (h.unchanged_err mf), fin.returned⟩
  by_cases d0 : Nat.log2 (gOf m a) = 0
  · obtain ⟨f, trace, fin, ax, mf⟩ := h.path_root g0 d0
    refine ⟨⟨f, _, trace, fin.run, fin.closes, rfl⟩, fun f' run ex => ?_⟩
    obtain ⟨rfl, rfl⟩ := Setup.exec_eq fin ex
    exact ⟨Setup.guarantees_of fin (by unfold stepBound; omega)
      (h.result_err _ (by decide) (walk_root m a g0 d0) ax mf) (h.unchanged_err mf), fin.returned⟩
  by_cases dl : dOf m a = Nat.log2 (gOf m a)
  · obtain ⟨f, trace, M, fin, ax, hk, mf⟩ := h.path_ok g0 d0 dl
    refine ⟨⟨f, _, trace, fin.run, fin.closes, rfl⟩, fun f' run ex => ?_⟩
    obtain ⟨rfl, rfl⟩ := Setup.exec_eq fin ex
    have ll : loopLen (gOf m a) (dOf m a) ≤ branchCount m a.branch * (30 + Crypto.X86_64.callSteps 64) :=
      loopLen_le (gOf m a) (dOf m a)
    exact ⟨Setup.guarantees_of fin (by unfold stepBound; omega)
      (h.result_ok _ (walk_ok m a g0 d0 dl) ax mf) (h.unchanged_ok hk mf), fin.returned⟩
  · obtain ⟨f, trace, fin, ax, mf⟩ := h.path_length g0 d0 dl
    refine ⟨⟨f, _, trace, fin.run, fin.closes, rfl⟩, fun f' run ex => ?_⟩
    obtain ⟨rfl, rfl⟩ := Setup.exec_eq fin ex
    exact ⟨Setup.guarantees_of fin (by unfold stepBound; omega)
      (h.result_err _ (by decide) (walk_length m a g0 d0 dl) ax mf) (h.unchanged_err mf), fin.returned⟩

/-! ## Public trace -/

theorem calls_eq {l₁ l₂ : List String} (h₁ : ∀ c ∈ l₁, c = "crypto_sha256") (h₂ : ∀ c ∈ l₂, c = "crypto_sha256")
    (hl : l₁.length = l₂.length) : l₁ = l₂ := by
  rw [List.eq_replicate_iff.mpr ⟨rfl, h₁⟩, List.eq_replicate_iff.mpr ⟨rfl, h₂⟩, hl]

theorem public_of {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {f₁ f₂ : Cpu} {t₁ t₂ : List (Val × Instr)}
    {A₁ A₂ : List DataAccess} {n₁ n₂ c₁ c₂ : Nat}
    (fin₁ : Final e₁ m₁ a f₁ t₁ A₁ n₁ c₁) (fin₂ : Final e₂ m₂ a f₂ t₂ A₂ n₂ c₂)
    (hl : e₁.link = e₂.link) (hr : e₁.cpu.regs.get .rsp = e₂.cpu.regs.get .rsp) (hb : e₁.bound = e₂.bound)
    (hA : A₁ = A₂) (hn : n₁ = n₂) (hc : c₁ = c₂) :
    (project e₁ f₁ t₁).reads = (project e₂ f₂ t₂).reads ∧ (project e₁ f₁ t₁).writes = (project e₂ f₂ t₂).writes ∧
      (project e₁ f₁ t₁).calls = (project e₂ f₂ t₂).calls ∧ (project e₁ f₁ t₁).steps = (project e₂ f₂ t₂).steps := by
  have acc : accessList (observe e₁.cpu (t₁.map Prod.snd)) = accessList (observe e₂.cpu (t₂.map Prod.snd)) := by
    rw [fin₁.acc, fin₂.acc, hA]
  refine ⟨dataBytes_congr hl hr hb acc false, dataBytes_congr hl hr hb acc true, ?_, ?_⟩
  · show calls e₁.link _ = calls e₂.link _
    exact calls_eq fin₁.calls fin₂.calls (by rw [fin₁.ncalls, fin₂.ncalls, hc])
  · show t₁.length = t₂.length
    rw [fin₁.len, fin₂.len, hn]

/-- `ssz_verify_merkle_proof` on x86-64: reads, writes, callees and the instruction
count are the same for two entries with the same public state and the same readable
bytes. -/
theorem publicTrace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ entry₁ entry₂ adm₁ adm₂ same agree ex₁ ex₂
  have h₁ := setup_of entry₁ adm₁
  have h₂ := setup_of entry₂ adm₂
  obtain ⟨hl, hb, -, hr, -, -⟩ := same
  have agr (x n : Nat) (hx : ∀ i < n, readable m₁ a (BitVec.ofNat 64 (x + i))) : readLE m₁ x n = readLE m₂ x n :=
    ssz_hash_pair.readLE_congr m₁ m₂ x n (fun i hi => agree _ (hx i hi) id)
  have gE : gOf m₁ a = gOf m₂ a := agr _ 8 (fun i hi => h₁.readable_gindex i hi)
  have dE : dOf m₁ a = dOf m₂ a := agr _ 8 (fun i hi => by rw [Nat.add_assoc]; exact h₁.readable_header _ (by omega))
  have oE : branchOffset m₁ a.branch = branchOffset m₂ a.branch :=
    agr _ 8 (fun i hi => by rw [Nat.add_assoc]; exact h₁.readable_header _ (by omega))
  have bE : bOf m₁ a = bOf m₂ a := by unfold bOf; rw [oE]
  have spE : Setup.SP (e := e₁) = Setup.SP (e := e₂) := by unfold Setup.SP; rw [hr]
  by_cases g0 : gOf m₁ a = 0
  · obtain ⟨f, t, fin₁, -, -⟩ := h₁.path_zero g0
    obtain ⟨f', t', fin₂, -, -⟩ := h₂.path_zero (gE ▸ g0)
    obtain ⟨rfl, rfl⟩ := Setup.exec_eq fin₁ ex₁
    obtain ⟨rfl, rfl⟩ := Setup.exec_eq fin₂ ex₂
    exact public_of fin₁ fin₂ hl hr hb (by rw [spE, hr]) rfl rfl
  by_cases d0 : Nat.log2 (gOf m₁ a) = 0
  · obtain ⟨f, t, fin₁, -, -⟩ := h₁.path_root g0 d0
    obtain ⟨f', t', fin₂, -, -⟩ := h₂.path_root (gE ▸ g0) (gE ▸ d0)
    obtain ⟨rfl, rfl⟩ := Setup.exec_eq fin₁ ex₁
    obtain ⟨rfl, rfl⟩ := Setup.exec_eq fin₂ ex₂
    exact public_of fin₁ fin₂ hl hr hb (by rw [spE, hr]) rfl rfl
  by_cases dl : dOf m₁ a = Nat.log2 (gOf m₁ a)
  · obtain ⟨f, t, M, fin₁, -, -, -⟩ := h₁.path_ok g0 d0 dl
    obtain ⟨f', t', M', fin₂, -, -, -⟩ := h₂.path_ok (gE ▸ g0) (gE ▸ d0) (gE ▸ dE ▸ dl)
    obtain ⟨rfl, rfl⟩ := Setup.exec_eq fin₁ ex₁
    obtain ⟨rfl, rfl⟩ := Setup.exec_eq fin₂ ex₂
    exact public_of fin₁ fin₂ hl hr hb (by rw [spE, hr, hl, gE, dE, bE]) (by rw [gE, dE]) dE
  · obtain ⟨f, t, fin₁, -, -⟩ := h₁.path_length g0 d0 dl
    obtain ⟨f', t', fin₂, -, -⟩ := h₂.path_length (gE ▸ g0) (gE ▸ d0) (gE ▸ dE ▸ dl)
    obtain ⟨rfl, rfl⟩ := Setup.exec_eq fin₁ ex₁
    obtain ⟨rfl, rfl⟩ := Setup.exec_eq fin₂ ex₂
    exact public_of fin₁ fin₂ hl hr hb (by rw [spE, hr]) rfl rfl

end Ssz.X86_64.ssz_verify_merkle_proof
