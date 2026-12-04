import SszProofs.X86_64.ssz_verify_merkle_proof.Entry
import SszProofs.X86_64.ShaRun

/-! A piece of a run: a run of the linked machine from `s` to `t` with its data
accesses `A` and its length `n`, balanced in calls and returns, within the stack
bound, and calling only `crypto_sha256`. Pieces compose by `++`. -/
namespace Ssz.X86_64.ssz_verify_merkle_proof
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.VerifyMerkleProof
open Crypto.ARM64.Imported (DataAccess)

structure Piece (e : Env) (s t : Cpu) (tr : List (Val × Instr)) (A : List DataAccess) (n c : Nat) : Prop where
  run : Ssz.X86_64.Run e.link s tr t
  acc : accessList (observe s (tr.map Prod.snd)) = A
  len : tr.length = n
  closes : ∀ d rest, Machine.closes d (tr ++ rest) = Machine.closes d rest
  depth : ∀ x ∈ observe s (tr.map Prod.snd), (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 704
  calls : ∀ c ∈ Machine.calls e.link (observe s (tr.map Prod.snd)), c = "crypto_sha256"
  ncalls : (Machine.calls e.link (observe s (tr.map Prod.snd))).length = c

theorem Piece.nil (e : Env) (s : Cpu) : Piece e s s [] [] 0 0 :=
  ⟨.nil s, rfl, rfl, fun _ _ => rfl, by simp [observe], by simp [observe, Machine.calls], by simp [observe, Machine.calls]⟩

theorem Piece.append {e : Env} {s t u : Cpu} {tr tr' : List (Val × Instr)} {A A' : List DataAccess} {n n' c c' : Nat}
    (p : Piece e s t tr A n c) (q : Piece e t u tr' A' n' c') : Piece e s u (tr ++ tr') (A ++ A') (n + n') (c + c') := by
  have obs : observe s ((tr ++ tr').map Prod.snd) = observe s (tr.map Prod.snd) ++ observe t (tr'.map Prod.snd) := by
    rw [List.map_append, observe_append, Run.final p.run]
  refine ⟨p.run.append q.run, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [obs, accessList_append, p.acc, q.acc]
  · rw [List.length_append, p.len, q.len]
  · intro d rest; rw [List.append_assoc, p.closes, q.closes]
  · intro x hx; rw [obs] at hx
    rcases List.mem_append.mp hx with hx | hx
    · exact p.depth x hx
    · exact q.depth x hx
  · intro c hc; rw [obs, calls_append] at hc
    rcases List.mem_append.mp hc with hc | hc
    · exact p.calls c hc
    · exact q.calls c hc
  · rw [obs, calls_append, List.length_append, p.ncalls, q.ncalls]

/-- The depth bound from an RSP `k` bytes below the entry RSP. -/
theorem depth_of {e : Env} (room : 696 ≤ (e.cpu.regs.get .rsp).toNat) {x : Val} (k : Nat) (hk : k ≤ 696)
    (hx : x = BitVec.ofNat 64 ((e.cpu.regs.get .rsp).toNat - k)) :
    (e.cpu.regs.get .rsp + 8 - x).toNat ≤ 704 := by
  have := (e.cpu.regs.get .rsp).isLt
  have hx' : x = e.cpu.regs.get .rsp - BitVec.ofNat 64 k := by
    rw [hx]; apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]; omega
  rw [hx', show e.cpu.regs.get .rsp + 8 - (e.cpu.regs.get .rsp - BitVec.ofNat 64 k) = BitVec.ofNat 64 (8 + k) by
    rw [BitVec.ofNat_add]; bv_omega, toNat_ofNat_lt (by omega)]
  omega

/-- A listed straight block with no call and no return is a piece. -/
theorem block_piece (e : Env) (j : Nat) (blk : List Instr) (ok : listed vmp j blk = true) (s : Cpu)
    (pc : s.rip = pcAt e.link j) (straight : Straight e.link blk s)
    (plain : ∀ i ∈ blk, Crypto.X86_64.isReturn i = false ∧ isCall i = false) (A : List DataAccess)
    (hA : accessList (observe s blk) = A)
    (dep : ∀ x ∈ observe s blk, (e.cpu.regs.get .rsp + 8 - x.1.regs.get .rsp).toNat ≤ 704) :
    ∃ tr, Piece e s (runBlock blk s) tr A blk.length 0 := by
  obtain ⟨tr, run, eq⟩ := block_run e.link j blk ok s pc straight
  have pl : ∀ x ∈ tr, Crypto.X86_64.isReturn x.2 = false ∧ isCall x.2 = false := by
    intro x hx; apply plain; rw [← eq]; exact List.mem_map_of_mem hx
  have cn : Machine.calls e.link (observe s (tr.map Prod.snd)) = [] := by
    apply calls_none
    intro x hx
    rw [eq] at hx
    apply (plain x.2 _).2
    rw [← observe_instr blk s]
    exact List.mem_map_of_mem hx
  refine ⟨tr, run, by rw [eq]; exact hA, by rw [← List.length_map (f := Prod.snd), eq], fun d rest =>
    closes_plain d tr rest pl, by rw [eq]; exact dep, by rw [cn]; simp, by rw [cn]; rfl⟩

/-- One listed instruction with no call and no return is a piece. -/
theorem one_piece (e : Env) (j : Nat) (i : Instr) (ok : listed vmp j [i] = true) (s : Cpu)
    (pc : s.rip = pcAt e.link j) (live : s.ms = none) (text : TextLoaded e.link s.mem)
    (r : Crypto.X86_64.isReturn i = false) (c : isCall i = false)
    (dep : (e.cpu.regs.get .rsp + 8 - s.regs.get .rsp).toNat ≤ 704) :
    Piece e s (X86.step i s) [(s.rip, i)] (accessOf i s) 1 0 := by
  have cn : Machine.calls e.link (observe s ([(s.rip, i)].map Prod.snd)) = [] := by
    apply calls_none
    intro x hx
    simp only [List.map_cons, List.map_nil, observe, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact c
  refine ⟨one_run e.link j i ok s pc live text, ?_, rfl, fun d rest => ?_, ?_, by rw [cn]; simp, by rw [cn]; rfl⟩
  · simp [observe, accessList]
  · exact closes_cons_plain d _ i rest r c
  · intro x hx; simp only [List.map_cons, List.map_nil, observe, List.mem_cons, List.not_mem_nil, or_false] at hx
    subst hx; exact dep

/-! ## Accesses in the footprint -/

/-- Every byte of every access is a stack byte, a code byte, or by direction a
writable or a readable byte. -/
def Safe (e : Env) (m : Bytes) (a : Args) (A : List DataAccess) : Prop :=
  ∀ acc ∈ A, ∀ j < acc.bytes, stack e (acc.address + BitVec.ofNat 64 j) ∨ code e.link (acc.address + BitVec.ofNat 64 j) ∨
    (if acc.write then writable m a (acc.address + BitVec.ofNat 64 j) else readable m a (acc.address + BitVec.ofNat 64 j))

theorem Safe.append {e : Env} {m : Bytes} {a : Args} {A A' : List DataAccess} (h : Safe e m a A) (h' : Safe e m a A') :
    Safe e m a (A ++ A') := by
  intro acc hacc
  rcases List.mem_append.mp hacc with x | x
  · exact h acc x
  · exact h' acc x

theorem Safe.nil (e : Env) (m : Bytes) (a : Args) : Safe e m a [] := by intro acc h; simp at h

end Ssz.X86_64.ssz_verify_merkle_proof
