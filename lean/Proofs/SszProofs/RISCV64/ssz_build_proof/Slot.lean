import SszProofs.RISCV64.ssz_build_proof.Pass0

/-! `ssz_build_proof` at label 30 (offsets 0x192a to the `jal ssz_value_level` at 0x1946):
TOP_SLOT writes the slot at `sp`, `s2` := `scratch + 160`, and the arguments. The run starts
from any `At30` state (either pass). -/

namespace Ssz.RISCV64.ssz_build_proof

open Crypto.RISCV64
open Ssz.Contract.BuildProof
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.VL2
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_build_proof.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites)

local notation "ofN" => BitVec.ofNat 64

/-- The root node's `ssz_size`. -/
def nSsz (m : Bytes) (a : Args) : Nat := u64At m (nd m a + 24)

/-- The form word of the slot. -/
def fvB (m : Bytes) (a : Args) : Addr :=
  (if (ofN (nSsz m a)).toNat < (0x1 : Addr).toNat then (1 : Addr) else 0) <<< (1 : BitVec 6).toNat

/-- The registers known at label 30. -/
def viewS (m : Bytes) (a : Args) (e : Env) : Regs :=
  regsOf [(0, 0), (2, sp1 e), (9, ofN (a.scratch + 96)), (19, ofN a.value), (20, ofN a.branch),
    (21, ofN a.scratch), (22, ofN (index m a)), (23, ofN (nd m a)), (24, ofN (dD m a))]

/-- The registers at the `jal ssz_value_level`. -/
def viewV (m : Bytes) (a : Args) (e : Env) : Regs :=
  regsOf [(0, 0), (2, sp1 e), (9, ofN (a.scratch + 96)), (19, ofN a.value), (20, ofN a.branch),
    (21, ofN a.scratch), (22, ofN (index m a)), (23, ofN (nd m a)), (24, ofN (dD m a)),
    (18, ofN (a.scratch + 160)), (10, ofN (a.scratch + 96)), (11, ofN (nd m a)), (12, sp1 e),
    (13, ofN (a.scratch + 160))]

/-- The stores of TOP_SLOT. -/
def slotWB (e : Env) (m : Bytes) (a : Args) : List (Addr × Addr) :=
  [(sp1 e + 0x0, ofN a.value), (sp1 e + 0x8, ofN a.value), (sp1 e + 0x10, fvB m a)]

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args} {P : Nat} {u : CPU}

/-- An `At30` state is the start of a run from itself. -/
theorem At30.st (h : At30 b e m a P u) : St Tr e.base u 0x192a [] (viewS m a e) u := by
  refine ⟨h.pc, rfl, Ssz.RISCV64.Bytes.Auth.refl _, fun _ _ => rfl, ?_⟩
  intro x v hx
  have := regsOf_weaken (R := fun x => some (u.reg x)) (l := [(0, 0), (2, sp1 e), (9, ofN (a.scratch + 96)),
      (19, ofN a.value), (20, ofN a.branch), (21, ofN a.scratch), (22, ofN (index m a)), (23, ofN (nd m a)),
      (24, ofN (dD m a))]) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨⟨by decide, by simp [CPU.reg]⟩, ⟨by decide, by rw [← h.r2]; rfl⟩, ⟨by decide, by rw [← h.r9]; rfl⟩,
      ⟨by decide, by rw [← h.r19]; rfl⟩, ⟨by decide, by rw [← h.r20]; rfl⟩, ⟨by decide, by rw [← h.r21]; rfl⟩,
      ⟨by decide, by rw [← h.r22]; rfl⟩, ⟨by decide, by rw [← h.r23]; rfl⟩, ⟨by decide, by rw [← h.r24]; rfl⟩⟩) x v hx
  simpa using this

/-- The side conditions of a load of a readable u64 from a memory with `Inv`, after stack stores. -/
theorem ldInv (adm : Adm b e m a) {M : Memory} (inv : Inv b e m a M) (au : Auth e.cpu.mem M) {x : Nat}
    (h : ReadOk m a x) {W : List (Addr × Addr)} (hW : Away W (ofN x)) {ad : Addr} (hd : ad = ofN x) :
    ad.toNat % 8 = 0 ∧ M.canRead ad 8 = true ∧
      (writes M W).read64 ad = ofN (u64At m x) ∧ Q b e m a (.read ad .double) := by
  obtain ⟨l, c, -, q⟩ := ldOk adm h (W := []) (fun w hw => absurd hw List.not_mem_nil) hd
  refine ⟨l, au.read _ _ c, ?_, q⟩
  subst hd
  have fit := h.fit
  rw [Ssz.RISCV64.Mem.writes_read64_outside _ _ _ hW,
    Ssz.RISCV64.Bytes.read64_eq e.cpu.mem M _ (fun i hi => by
      rw [← BitVec.ofNat_add, inv.keep _ (Or.inl (h.rd i hi)), adm.memory])]
  exact read64_u64 adm.memory x

theorem rd_nssz (ent : entry m a) : ReadOk m a (nd m a + 24) := rd_node ent.1.1 (by omega) rfl

theorem slotWB_stack (adm : Adm b e m a) (hb : 192 ≤ b) :
    ∀ w ∈ slotWB e m a, ∀ i < 8, Machine.stack b e (w.1 + ofN i) := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  intro w hw i hi
  simp only [slotWB, List.mem_cons, List.not_mem_nil, or_false] at hw
  rcases hw with rfl | rfl | rfl
  · exact fr_stack hb big (k := 0) (by omega) hi
  · exact fr_stack hb big (k := 8) (by omega) hi
  · exact fr_stack hb big (k := 16) (by omega) hi

set_option maxRecDepth 100000 in
/-- Label 30 to the `jal ssz_value_level`. -/
theorem slotRun (ent : entry m a) (adm : Adm b e m a) (hb : 192 ≤ b) (h : At30 b e m a P u) :
    ∃ A, RQ Tr e.base u (Q b e m a) 0x192a [] (viewS m a e) 0x1946 (slotWB e m a) (viewV m a e) A 11 := by
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  obtain ⟨s1a, s1c, s1q⟩ := st_fr adm hb h.auth (k := 0) (by omega) (by omega) (ad := sp1 e + 0x0) rfl
  obtain ⟨s2a, s2c, s2q⟩ := st_fr adm hb h.auth (k := 8) (by omega) (by omega) (ad := sp1 e + 0x8) rfl
  obtain ⟨s3a, s3c, s3q⟩ := st_fr adm hb h.auth (k := 16) (by omega) (by omega) (ad := sp1 e + 0x10) rfl
  have hW2 : Away [(sp1 e + 0x0, ofN a.value), (sp1 e + 0x8, ofN a.value)] (ofN (nd m a + 24)) :=
    away_stack adm (rd_nssz ent) (fun w hw i hi => slotWB_stack adm hb w (by
      simp only [slotWB, List.mem_cons, List.not_mem_nil, or_false] at hw ⊢
      rcases hw with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)) i hi)
  obtain ⟨l1, c1, v1, q1'⟩ := ldInv adm h.inv h.auth (rd_nssz ent) hW2 (ad := ofN (nd m a) + 0x18) (by addrEqH)
  have C0 : RQ Tr e.base u (Q b e m a) 0x192a [] (viewS m a e) 0x192a [] (viewS m a e) [] 0 :=
    ⟨Run.refl _ _ _, fun x hx => absurd hx List.not_mem_nil⟩
  have C := (((((((((((C0.trans
    (q2 hf (store at_aa (by imgB) (by decide) rfl rfl s1a s1c) s1q)).trans
    (q2 hf (store at_ac (by imgB) (by decide) rfl rfl s2a s2c) s2q)).trans
    (q2 hf (load at_ae (by imgB) (by decide) rfl (by decide) rfl l1 c1 v1) q1')).trans
    (q1 hf (sltiuR at_b2 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (slliR at_b6 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q2 hf (store at_b8 (by imgB) (by decide) rfl rfl s3a s3c) s3q)).trans
    (q1 hf (addiRv at_ba (by imgB) (by decide) rfl (by decide) rfl (val := ofN (a.scratch + 160)) (by addrEqH)))).trans
    (q1 hf (mvR at_be (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_c0 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_c2 (by imgB) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (mvR at_c4 (by imgB) (by decide) rfl (by decide) rfl)))
  exact ⟨_, RQ.weaken C (by unfold viewV; wkr)⟩

end

end Ssz.RISCV64.ssz_build_proof
