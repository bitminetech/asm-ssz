import SszProofs.RISCV64.SailProjection
import SszModels.RISCV64.Decode
import SszProofs.RISCV64.Execution
import Proofs.RISCV64.SailExecution
import Proofs.RISCV64.SailCall
import Proofs.RISCV64.Permissions

/-! Facts about the linked image and the symbolic memory that the whole-run
Sail correspondence uses: static operand validity, the decode certificates of
every listed function, the lookup of a listed instruction, and the image
placement invariant `Placed`, which every permitted symbolic step keeps. -/

namespace Ssz.RISCV64.SailRun

open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Ssz.RISCV64 (Op Routine linked localAt routineBase shaBase Loaded)
open Crypto.ARM64.Imported (allPerm_true_iff address_reconstruct read8_write8 perm_write8)

/-! ## Static facts of the listing -/

/-- Operand facts Sail retirement needs: immediates round-trip and control
displacements are even. Every call links `ra`. -/
def Op.valid : Op → Bool
  | .base (.scalar ⟨o, _⟩) => validOperands o
  | .base (.jal d disp) => d == 1 && disp.toNat % 2 == 0
  | .base (.lui _ _) => false
  | .bge _ _ disp => disp.toNat % 2 == 0
  | _ => true

set_option maxRecDepth 100000 in
theorem linked_valid : ∀ rp ∈ linked, ∀ p ∈ rp.2, Op.valid p.2 = true := by decide +kernel

set_option maxRecDepth 100000 in
/-- Every routine lies inside the asm-ssz text, at an even offset. -/
theorem routines_inside : ∀ r ∈ Image.routines, r.offset % 2 = 0 ∧
    r.offset + r.image.size ≤ Image.shaOffset := by decide +kernel

theorem linked_routines : ∀ rp ∈ linked, rp.1 ∈ Image.routines := by
  intro rp h
  simp only [linked, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h <;>
    simp [Image.routines]

theorem linked_decodes : ∀ rp ∈ linked, Decode.Decodes rp.1 rp.2 := by
  intro rp h
  simp only [linked, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;> subst h
  exacts [Decode.ssz_encode_value_full, Decode.ssz_serialize_size_full, Decode.ssz_serialize_full,
    Decode.ssz_decode_value_full, Decode.ssz_deserialize_size_full, Decode.ssz_deserialize_full,
    Decode.ssz_hash_pair_full, Decode.ssz_value_level_full, Decode.ssz_child_level_full,
    Decode.ssz_level_leaf_full, Decode.ssz_level_root_full, Decode.ssz_subtree_root_full, Decode.ssz_progressive_root_full, Decode.ssz_active_fields_word_full,
    Decode.ssz_hash_tree_root_full, Decode.ssz_get_generalized_index_full,
    Decode.ssz_build_proof_full, Decode.ssz_verify_merkle_proof_full]

theorem mem_of_lookup {l : List (Nat × Op)} {a : Nat} {b : Op} (h : l.lookup a = some b) :
    (a, b) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons x xs ih =>
    obtain ⟨k, v⟩ := x
    by_cases e : a = k
    · subst e
      simp [List.lookup] at h
      subst h
      exact List.mem_cons_self ..
    · have : (a == k) = false := by simpa using e
      simp only [List.lookup, this] at h
      exact List.mem_cons_of_mem _ (ih h)

/-- A listed instruction belongs to one function and one listing entry. -/
theorem localAt_spec {off : Nat} {op : Op} (h : localAt off = some op) :
    ∃ rp ∈ linked, rp.1.offset ≤ off ∧ off < rp.1.offset + rp.1.image.size ∧
      (off - rp.1.offset, op) ∈ rp.2 := by
  unfold localAt at h
  obtain ⟨rp, mem, found⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨r, program⟩ := rp
  simp only at found
  split at found
  · next inside =>
    exact ⟨(r, program), mem, inside.1, inside.2, mem_of_lookup found⟩
  · cases found

/-! ## Memory -/

theorem Width.perm_store' (w : Width) (m : Memory) (a p v : Addr) :
    (w.store m a v).perm p = m.perm p := by
  cases w <;> simp [Width.store, Arm64.Memory.write32, Arm64.Memory.write64]

/-- A permitted store never changes an executable byte: `canWrite` excludes `x`. -/
theorem store_keeps_exec (w : Width) (m : Memory) (a p v : Addr)
    (write : m.canWrite a w.bytes = true) (exec : m.canExec p 1 = true) :
    (w.store m a v).read8 p = m.read8 p := by
  have px : (fun q : Option Arm64.Perm => q.x) (m.perm p) = true := by
    have := (allPerm_true_iff m (·.x) p 1).mp exec 0 (by decide)
    simpa using this
  have apart : ∀ i < w.bytes, p ≠ a + BitVec.ofNat 64 i := by
    intro i hi same
    have byte := (allPerm_true_iff m (fun q => q.w && !q.x) a w.bytes).mp write i hi
    rw [← same] at byte
    simp only at px
    simp [px] at byte
  cases w
  · have h0 := apart 0 (by decide)
    simp only [BitVec.add_zero] at h0
    simp [Width.store, read8_write8, h0]
  · have h0 := apart 0 (by decide); have h1 := apart 1 (by decide)
    have h2 := apart 2 (by decide); have h3 := apart 3 (by decide)
    simp only [BitVec.add_zero] at h0
    simp [Width.store, Arm64.Memory.write32, read8_write8, h0, h1, h2, h3]
  · have h0 := apart 0 (by decide); have h1 := apart 1 (by decide)
    have h2 := apart 2 (by decide); have h3 := apart 3 (by decide)
    have h4 := apart 4 (by decide); have h5 := apart 5 (by decide)
    have h6 := apart 6 (by decide); have h7 := apart 7 (by decide)
    simp only [BitVec.add_zero] at h0
    simp [Width.store, Arm64.Memory.write64, read8_write8, h0, h1, h2, h3, h4, h5, h6, h7]

/-- Bytes from `ssz_encode_value` to the end of the `crypto_sha256` image. -/
def imageSpan : Nat := Image.shaOffset + Crypto.RISCV64.image.size

/-- The linked image is loaded, executable and in ordinary RAM, and every mapped
byte lies in the board's RAM window. -/
structure Placed (base : Addr) (mem : Memory) : Prop where
  loaded : Loaded base mem
  window : RAMWindow base imageSpan
  aligned : base.toNat % 16 = 0
  exec : mem.canExec base imageSpan = true
  ram : ∀ p, (mem.perm p).isSome → 0x80000000 ≤ p.toNat ∧ p.toNat < 0x100000000

theorem canExec_of_perm {m m' : Memory} (same : ∀ p, m'.perm p = m.perm p) (a : Addr) (n : Nat) :
    m'.canExec a n = m.canExec a n := by
  unfold Arm64.Memory.canExec
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp only [Arm64.Memory.allPerm, same, ih]

theorem Placed.exec_byte {base : Addr} {mem : Memory} (h : Placed base mem) {k : Nat}
    (hk : k < imageSpan) : mem.canExec (base + BitVec.ofNat 64 k) 1 = true := by
  apply (allPerm_true_iff mem (·.x) _ 1).mpr
  intro i hi
  have i0 : i = 0 := by omega
  subst i0
  simpa using (allPerm_true_iff mem (·.x) base imageSpan).mp h.exec k hk

theorem routine_address (base : Addr) (r : Routine) (i : Nat) :
    routineBase base r + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (r.offset + i) := by
  rw [routineBase, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem sha_address (base : Addr) (i : Nat) :
    shaBase base + BitVec.ofNat 64 i = base + BitVec.ofNat 64 (Image.shaOffset + i) := by
  rw [shaBase, BitVec.add_assoc, ← BitVec.ofNat_add]

/-- A permitted store keeps the placement. -/
theorem Placed.store {base : Addr} {mem : Memory} (h : Placed base mem) (w : Width) (a v : Addr)
    (write : mem.canWrite a w.bytes = true) : Placed base (w.store mem a v) := by
  have perm := Width.perm_store' w mem a
  refine ⟨⟨?_, ?_⟩, h.window, h.aligned, ?_, ?_⟩
  · intro r hr i hi
    rw [routine_address] at *
    have inside := (routines_inside r hr).2
    rw [store_keeps_exec w mem a _ v write (h.exec_byte (by unfold imageSpan; omega))]
    have := h.loaded.1 r hr i hi
    rwa [routine_address] at this
  · intro j hj
    have byte := h.loaded.2 j hj
    rw [sha_address] at byte ⊢
    rw [store_keeps_exec w mem a _ v write (h.exec_byte (by unfold imageSpan; omega))]
    exact byte
  · rw [canExec_of_perm (perm · v)]
    exact h.exec
  · intro p hp
    rw [perm p v] at hp
    exact h.ram p hp

end Ssz.RISCV64.SailRun
