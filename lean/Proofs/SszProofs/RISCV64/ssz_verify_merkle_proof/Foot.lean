import SszProofs.RISCV64.ssz_verify_merkle_proof.Run
import SszProofs.RISCV64.Footprint

/-! Every access of `ssz_verify_merkle_proof` stays in the contract's footprint, its
stack region or the image: the reads of `leaf`, `gindex`, `root` and the `Branch`
header and nodes, the write of `valid`, and the rest in the stack or the image. -/

namespace Ssz.RISCV64.ssz_verify_merkle_proof

open Crypto.RISCV64
open Ssz.Contract.VerifyMerkleProof
open Ssz.Layout (Within gindexAt branchCount branchOffset)
open Ssz.RISCV64 (shaBase)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.SailRun (imageSpan)
open Ssz.RISCV64.FrameMacros (slot enterAcc leaveAcc)
open Ssz.RISCV64.Copy32 (copyAcc)
open Ssz.RISCV64.Footprint (Ok ok_fetch ok_read ok_write)

section
variable {e : Env} {m : Bytes} {a : Args}

abbrev OkA (e : Env) (m : Bytes) (a : Args) (x : Access) : Prop := Ok bound e (readable m a) (writable m a) x

theorem okR (q : Addr) (w : Width) (h : ∀ i < w.bytes, Machine.stack bound e (q + BitVec.ofNat 64 i) ∨
    readable m a (q + BitVec.ofNat 64 i)) : OkA e m a (.read q w) :=
  ok_read _ _ fun i hi hs _ => (h i hi).resolve_left hs |> .inl

theorem okW (q : Addr) (w : Width) (h : ∀ i < w.bytes, Machine.stack bound e (q + BitVec.ofNat 64 i) ∨
    writable m a (q + BitVec.ofNat 64 i)) : OkA e m a (.write q w) :=
  ok_write _ _ fun i hi hs _ => (h i hi).resolve_left hs

theorem okF (b : Addr) (n : Nat) : OkA e m a (.fetch b n) := ok_fetch _ _

theorem ok_nil : ∀ x ∈ ([] : List Access), OkA e m a x := List.forall_mem_nil _

theorem ok_append {l1 l2 : List Access} (h1 : ∀ x ∈ l1, OkA e m a x) (h2 : ∀ x ∈ l2, OkA e m a x) :
    ∀ x ∈ l1 ++ l2, OkA e m a x := List.forall_mem_append.mpr ⟨h1, h2⟩

theorem ok2 {x1 x2 : Access} (h1 : OkA e m a x1) (h2 : OkA e m a x2) : ∀ x ∈ [x1, x2], OkA e m a x := by
  simp only [List.forall_mem_cons]; exact ⟨h1, h2, ok_nil⟩

theorem ok_fetches {l : List Access} (h : ∀ x ∈ l, ∃ b n, x = .fetch b n) : ∀ x ∈ l, OkA e m a x := by
  intro x hx; obtain ⟨b, n, rfl⟩ := h x hx; exact okF b n

theorem stack_slot (big : 704 ≤ (e.cpu.reg 2).toNat) {k i : Nat} (hk : k < 11) (hi : i < 8) :
    Machine.stack bound e (slot (e.cpu.reg 2) k + BitVec.ofNat 64 i) :=
  stack_of_top (Ssz.RISCV64.FrameMacros.slot_top _ (by omega) hi (by omega))

theorem stack_frj (big : 704 ≤ (e.cpu.reg 2).toNat) {k : Nat} (j : Addr) (hk : k + j.toNat + 8 ≤ 224) {i : Nat}
    (hi : i < 8) : Machine.stack bound e (fr (e.cpu.reg 2).toNat k + j + BitVec.ofNat 64 i) := by
  unfold Machine.stack bound fr; bv_omega

theorem ok_enter (big : 704 ≤ (e.cpu.reg 2).toNat) : ∀ x ∈ enterAcc e.base 0x1ad0 (e.cpu.reg 2), OkA e m a x := by
  simp only [enterAcc, List.forall_mem_cons, List.forall_mem_flatMap, List.mem_range'_1]
  exact ⟨okF _ _, fun k hk => ⟨okF _ _, okW _ _ fun i hi => .inl (stack_slot big (by omega) hi), ok_nil⟩⟩

theorem ok_leave (big : 704 ≤ (e.cpu.reg 2).toNat) : ∀ x ∈ leaveAcc e.base 0x1c46 (e.cpu.reg 2), OkA e m a x := by
  simp only [leaveAcc, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_flatMap, List.mem_range'_1]
  exact ⟨fun k hk => ⟨okF _ _, okR _ _ fun i hi => .inl (stack_slot big (by omega) hi), ok_nil⟩, okF _ _, okF _ _,
    ok_nil⟩

theorem ok_exit (big : 704 ≤ (e.cpu.reg 2).toNat) (N : Nat) (j : Bool) :
    ∀ x ∈ exitAcc e.base (e.cpu.reg 2) N j, OkA e m a x := by
  unfold exitAcc
  refine ok_append (ok_append (ok_fetches (by simp)) (ok_fetches ?_)) (ok_leave big)
  split <;> simp

theorem ok_depth (base : Addr) : ∀ j, ∀ x ∈ depthAcc base j, OkA e m a x
  | 0 => ok_nil
  | j + 1 => ok_append (ok_depth base j) (ok_fetches (by simp [depthIter]))

theorem ok_copy {base : Addr} {N : Nat} {S D : Addr}
    (hs : ∀ j : Addr, j.toNat ≤ 24 → j.toNat % 8 = 0 → ∀ i < 8, Machine.stack bound e (S + j + BitVec.ofNat 64 i) ∨
      readable m a (S + j + BitVec.ofNat 64 i))
    (hd : ∀ j : Addr, j.toNat ≤ 24 → j.toNat % 8 = 0 → ∀ i < 8, Machine.stack bound e (D + j + BitVec.ofNat 64 i)) :
    ∀ x ∈ copyAcc base N S D, OkA e m a x := by
  have r : ∀ j : Addr, j.toNat ≤ 24 → j.toNat % 8 = 0 → OkA e m a (.read (S + j) .double) :=
    fun j h1 h2 => okR _ _ fun i hi => hs j h1 h2 i hi
  have w : ∀ j : Addr, j.toNat ≤ 24 → j.toNat % 8 = 0 → OkA e m a (.write (D + j) .double) :=
    fun j h1 h2 => okW _ _ fun i hi => .inl (hd j h1 h2 i hi)
  simp only [copyAcc, List.forall_mem_cons]
  exact ⟨okF _ _, r 0 (by decide) (by decide), okF _ _, r 8 (by decide) (by decide), okF _ _,
    w 0 (by decide) (by decide), okF _ _, w 8 (by decide) (by decide), okF _ _, r 16 (by decide) (by decide),
    okF _ _, r 24 (by decide) (by decide), okF _ _, w 16 (by decide) (by decide), okF _ _,
    w 24 (by decide) (by decide), ok_nil⟩

theorem frame_src (big : 704 ≤ (e.cpu.reg 2).toNat) {k : Nat} (hk : k + 32 ≤ 224) :
    ∀ j : Addr, j.toNat ≤ 24 → j.toNat % 8 = 0 → ∀ i < 8,
      Machine.stack bound e (fr (e.cpu.reg 2).toNat k + j + BitVec.ofNat 64 i) ∨
        readable m a (fr (e.cpu.reg 2).toNat k + j + BitVec.ofNat 64 i) :=
  fun j hj _ i hi => .inl (stack_frj big j (by omega) hi)

theorem frame_dst (big : 704 ≤ (e.cpu.reg 2).toNat) {k : Nat} (hk : k + 32 ≤ 224) :
    ∀ j : Addr, j.toNat ≤ 24 → j.toNat % 8 = 0 → ∀ i < 8,
      Machine.stack bound e (fr (e.cpu.reg 2).toNat k + j + BitVec.ofNat 64 i) :=
  fun j hj _ i hi => stack_frj big j (by omega) hi

set_option maxRecDepth 10000 in
/-- The accesses of one checked `crypto_sha256` call of the loop: stack and image only. -/
theorem ok_sha (adm : Adm e m a) (big : 704 ≤ (e.cpu.reg 2).toNat) :
    ∀ x ∈ shaT e.base (e.cpu.reg 2).toNat, OkA e m a x := by
  unfold shaT
  split
  · next hex =>
    have hc := Classical.choose_spec hex
    generalize Classical.choose hex = c at hc ⊢
    obtain ⟨entryC, -, -, r2, r10, r11⟩ := hc
    have foot := call_data_footprint (shaBase e.base) c _ entryC.decoded_layout.1
    rw [show (shaMsg c (e.cpu.reg 2).toNat).bytes.size = 64 from msg_size _ _] at foot
    apply Ssz.RISCV64.Footprint.ok_sha foot
    have placed := adm.placed
    have w2 : e.base.toNat + imageSpan ≤ 0x100000000 := placed.window.2
    have shaN := sha_toNat w2
    have sp := span
    have spN := (e.cpu.reg 2).isLt
    have f0 : (fr (e.cpu.reg 2).toNat 0).toNat = (e.cpu.reg 2).toNat - 224 := fr_toNat spN (by omega) (by omega)
    have f88 : (fr (e.cpu.reg 2).toNat 88).toNat = (e.cpu.reg 2).toNat - 224 + 88 := fr_toNat spN (by omega) (by omega)
    have estN : (entryStack c).toNat = (e.cpu.reg 2).toNat - 704 := by
      unfold entryStack; rw [r2]; unfold fr; bv_omega
    have payload : inputPayload c = fr (e.cpu.reg 2).toNat 0 + BitVec.ofNat 64 24 := by
      unfold inputPayload; rw [entryC.offsetValue, r10]; rfl
    have pN : (fr (e.cpu.reg 2).toNat 0 + BitVec.ofNat 64 24).toNat = (e.cpu.reg 2).toNat - 224 + 24 := by
      unfold fr; bv_omega
    have imgSize : Crypto.RISCV64.image.size + 0x2480 = imageSpan := by unfold imageSpan Image.shaOffset; omega
    have stk : ∀ p : Addr, (e.cpu.reg 2).toNat - 704 ≤ p.toNat → p.toNat < (e.cpu.reg 2).toNat →
        Machine.stack bound e p := fun p h1 h2 => stack_of_nat e p big ⟨h1, h2⟩
    intro x hx
    cases x with
    | fetch => exact absurd hx (by simp [CallData])
    | read q w =>
      apply ok_read; intro i hi hs himg
      exfalso
      rcases hx with h | h | h | h
      · have := Ssz.RISCV64.Footprint.inRegion_byte (by omega) h hi
        exact hs (stk _ (by omega) (by omega))
      · rw [r10] at h
        have := Ssz.RISCV64.Footprint.inRegion_byte (by rw [f0]; omega) h hi
        rw [f0] at this
        exact hs (stk _ (by omega) (by omega))
      · rw [payload] at h
        have := Ssz.RISCV64.Footprint.inRegion_byte (by rw [pN]; omega) h hi
        rw [pN] at this
        exact hs (stk _ (by omega) (by omega))
      · have := Ssz.RISCV64.Footprint.inRegion_byte (by rw [shaN]; omega) h hi
        rw [shaN] at this
        exact himg (image_of (by omega) (by omega))
    | write q w =>
      apply ok_write; intro i hi hs himg
      exfalso
      rcases hx with h | h
      · have := Ssz.RISCV64.Footprint.inRegion_byte (by omega) h hi
        exact hs (stk _ (by omega) (by omega))
      · rw [r11] at h
        have := Ssz.RISCV64.Footprint.inRegion_byte (by rw [f88]; omega) h hi
        rw [f88] at this
        exact hs (stk _ (by omega) (by omega))
  · exact ok_nil

theorem ok_loop (ent : entry m a) (adm : Adm e m a) (big : 704 ≤ (e.cpu.reg 2).toNat) (g : Nat) :
    ∀ i, i ≤ branchCount m a.branch →
      ∀ x ∈ loopAcc e.base (e.cpu.reg 2).toNat a.branch (branchOffset m a.branch) g i, OkA e m a x := by
  have F := facts ent adm
  have bF := F.bF; have sizeHi := F.sizeHi; have offLo := F.offLo
  intro i
  induction i with
  | zero => intro _; exact ok_nil
  | succ i ih =>
    intro hi
    have nodeSrc : ∀ j : Addr, j.toNat ≤ 24 → j.toNat % 8 = 0 → ∀ k < 8,
        Machine.stack bound e (BitVec.ofNat 64 (a.branch + branchOffset m a.branch + 32 * i) + j + BitVec.ofNat 64 k) ∨
        readable m a (BitVec.ofNat 64 (a.branch + branchOffset m a.branch + 32 * i) + j + BitVec.ofNat 64 k) := by
      intro j hj _ k hk
      right; right; right; right; right
      unfold Within
      have : (BitVec.ofNat 64 (a.branch + branchOffset m a.branch + 32 * i) + j + BitVec.ofNat 64 k).toNat =
          a.branch + branchOffset m a.branch + 32 * i + j.toNat + k := by
        have : a.branch + branchOffset m a.branch + 32 * i + 32 ≤ 2 ^ 64 := by omega
        bv_omega
      rw [this]; omega
    refine ok_append (ih (by omega)) ?_
    unfold bodyAcc preBodyAcc
    refine ok_append (ok_append (ok_append (ok_append (ok_fetches (by simp [headAcc])) ?_)
      (ok_fetches (by simp [callAcc]))) (ok_sha adm big)) (ok_fetches (by simp [postAcc]))
    unfold copiesAcc
    split
    · exact ok_append (ok_append (ok_copy nodeSrc (frame_dst big (by omega)))
        (ok_copy (frame_src big (by omega)) (frame_dst big (by omega)))) (ok_fetches (by simp))
    · exact ok_append (ok_copy (frame_src big (by omega)) (frame_dst big (by omega)))
        (ok_copy nodeSrc (frame_dst big (by omega)))

/-- Every access of the call is allowed by the footprint. -/
theorem footprint (ent : entry m a) (adm : Adm e m a) :
    ∀ x ∈ runAcc e.base (e.cpu.reg 2) a (gindexAt m a.gindex) (branchCount m a.branch) (branchOffset m a.branch),
      OkA e m a x := by
  have F := facts ent adm
  have big : 704 ≤ (e.cpu.reg 2).toNat := by have := F.spLo; omega
  have gF := F.gF; have bF := F.bF; have sizeHi := F.sizeHi; have offLo := F.offLo; have lF := F.lF
  have rF := F.rF; have vF := F.vF
  have fe : ∀ (b : Addr) (n : Nat), ∀ x ∈ [Access.fetch b n], OkA e m a x := fun b n => ok_fetches (by simp)
  have frS : ∀ k, k + 8 ≤ 224 → ∀ i < 8, Machine.stack bound e (fr (e.cpu.reg 2).toNat k + BitVec.ofNat 64 i) :=
    fun k hk i hi => stack_fr_add e big (by omega)
  have pre0 : ∀ x ∈ preAcc0 e.base (e.cpu.reg 2) a.gindex, OkA e m a x := by
    refine ok_append (ok_enter big) ?_
    simp only [List.forall_mem_cons]
    refine ⟨okF _ _, okR _ _ fun i hi => .inr (.inr (.inl ?_)), ok_nil⟩
    unfold Within; simp only [Width.bytes] at hi; bv_omega
  have hdr : ∀ q : Addr, q.toNat ≤ 16 → q.toNat % 8 = 0 → OkA e m a (.read (BitVec.ofNat 64 a.branch + q) .double) := by
    intro q hq _
    refine okR _ _ fun i hi => .inr (.inr (.inr (.inr (.inl ?_))))
    unfold Within; simp only [Width.bytes] at hi; bv_omega
  have a1 : ∀ x ∈ acc1 e.base (e.cpu.reg 2) a.gindex (gindexAt m a.gindex), OkA e m a x :=
    ok_append (ok_append (ok_append pre0 (fe _ _)) (ok_fetches (by simp))) (ok_append (ok_depth _ _) (fe _ _))
  have a2 : ∀ x ∈ acc2 e.base (e.cpu.reg 2) a.gindex (gindexAt m a.gindex) a.branch, OkA e m a x := by
    refine ok_append (ok_append a1 (fe _ _)) ?_
    simp only [List.forall_mem_cons]
    exact ⟨okF _ _, hdr 0x10 (by decide) (by decide), ok_nil⟩
  have wr : ∀ k, k + 8 ≤ 224 → ∀ x ∈ [Access.fetch (e.base + BitVec.ofNat 64 0) 2,
      Access.write (fr (e.cpu.reg 2).toNat k) .double], OkA e m a x := by
    intro k hk; simp only [List.forall_mem_cons]
    exact ⟨okF _ _, okW _ _ fun i hi => .inl (frS k hk i hi), ok_nil⟩
  unfold runAcc
  split
  · exact ok_append (ok_append pre0 (fe _ _)) (ok_exit big _ _)
  split
  · exact ok_append (ok_append a1 (fe _ _)) (ok_exit big _ _)
  split
  · exact ok_append (ok_append a2 (fe _ _)) (ok_exit big _ _)
  refine ok_append (ok_append (ok_append a2 ?_) (ok_loop ent adm big _ _ le_rfl)) (ok_append ?_ (ok_exit big _ _))
  · unfold setupAcc
    repeat' refine ok_append ?_ ?_
    all_goals first | (apply ok_fetches; simp; done) | skip
    · exact ok2 (okF _ _) (hdr 0x8 (by decide) (by decide))
    · refine ok_copy (fun j hj _ i hi => .inr (.inl ?_)) (frame_dst big (by omega))
      unfold Within; bv_omega
    · exact ok2 (okF _ _) (okW _ _ fun i hi => .inl (frS 0 (by omega) i hi))
    · exact ok2 (okF _ _) (okW _ _ fun i hi => .inl (frS 8 (by omega) i hi))
    · exact ok2 (okF _ _) (okW _ _ fun i hi => .inl (frS 16 (by omega) i hi))
  · have rt : ∀ q : Addr, q.toNat ≤ 24 → OkA e m a (.read (BitVec.ofNat 64 a.root + q) .double) := by
      intro q hq
      refine okR _ _ fun i hi => .inr (.inr (.inr (.inl ?_)))
      unfold Within; simp only [Width.bytes] at hi; bv_omega
    have fr8 : ∀ k, k + 8 ≤ 224 → OkA e m a (.read (fr (e.cpu.reg 2).toNat k) .double) :=
      fun k hk => okR _ _ fun i hi => .inl (frS k hk i hi)
    unfold cmpAcc
    repeat' refine ok_append ?_ ?_
    all_goals first | (apply ok_fetches; simp; done) | skip
    · exact ok2 (okF _ _) (fr8 88 (by omega))
    · exact ok2 (okF _ _) (rt 0x0 (by decide))
    · exact ok2 (okF _ _) (fr8 96 (by omega))
    · exact ok2 (okF _ _) (rt 0x8 (by decide))
    · exact ok2 (okF _ _) (fr8 104 (by omega))
    · exact ok2 (okF _ _) (rt 0x10 (by decide))
    · exact ok2 (okF _ _) (fr8 112 (by omega))
    · exact ok2 (okF _ _) (rt 0x18 (by decide))
    · refine ok2 (okF _ _) (okW _ _ fun i hi => .inr ?_)
      unfold writable Within; simp only [Width.bytes] at hi; bv_omega

end

end Ssz.RISCV64.ssz_verify_merkle_proof
