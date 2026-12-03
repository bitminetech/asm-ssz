import SszProofs.ARM64.ssz_verify_merkle_proof.Paths

/-!
Every asm-ssz event of `ssz_verify_merkle_proof` (`ownTrace`) accesses only
stack bytes, the `crypto_sha256` image, bytes the call may read (`Rd`) or, for
writes, `valid`; its stack pointer stays within 640 bytes below the entry SP;
its only call target is `crypto_sha256`. And the number of events is bounded
by the branch `count`.
-/

namespace Ssz.ARM64.ssz_verify_merkle_proof

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The bytes the call may read, at the machine level. -/
def Rd (s : State) (p : BitVec 64) : Prop :=
  Within (argL s) 32 p ∨ Within (argG s + 0#64) 8 p ∨ Within (argR s) 32 p ∨ Within (argB s) 24 p ∨
    ∃ k, k < (cntOf s).toNat ∧ Within (nodeAddr s k) 32 p

/-- The bytes the call may write, at the machine level. -/
def Wr (s : State) (p : BitVec 64) : Prop := Within (argV s + 0#64) 8 p

/-- One access within the allowed bytes. -/
def AccOk (sha : BitVec 64) (s : State) (acc : DataAccess) : Prop :=
  ∀ p, Within acc.address acc.bytes p →
    InStack s.sp p ∨ Within sha 896 p ∨ ((acc.write = true → Wr s p) ∧ (acc.write = false → Rd s p))

/-- One event within the allowed bytes, stack depth and call targets. -/
structure EvGood (sha : BitVec 64) (s : State) (ev : Event) : Prop where
  acc : ∀ acc ∈ ev.accesses, AccOk sha s acc
  low : (s.sp - ev.low).toNat ≤ 640
  target : ev.target = none ∨ ev.target = some sha

variable {sha : BitVec 64} {s : State}

/-! ## Accesses -/

theorem acc_stack (room : 640 ≤ s.sp.toNat) (w : Bool) (d n : Nat) (h : d + n ≤ 224) :
    AccOk sha s ⟨w, frameOf s.sp + BitVec.ofNat 64 d, n⟩ := fun p hp =>
  Or.inl (window_stack room d n h hp)

theorem acc_stack2 (room : 640 ≤ s.sp.toNat) (w : Bool) (d e n : Nat) (h : d + e + n ≤ 224) :
    AccOk sha s ⟨w, frameOf s.sp + BitVec.ofNat 64 d + BitVec.ofNat 64 e, n⟩ := by
  rw [show (⟨w, frameOf s.sp + BitVec.ofNat 64 d + BitVec.ofNat 64 e, n⟩ : DataAccess) =
    ⟨w, frameOf s.sp + BitVec.ofNat 64 (d + e), n⟩ by rw [add_lit]]
  exact acc_stack room w _ n h

theorem acc_stack3 (room : 640 ≤ s.sp.toNat) (w : Bool) (d e f n : Nat) (h : d + e + f + n ≤ 224) :
    AccOk sha s ⟨w, frameOf s.sp + BitVec.ofNat 64 d + BitVec.ofNat 64 e + BitVec.ofNat 64 f, n⟩ := by
  rw [show (⟨w, frameOf s.sp + BitVec.ofNat 64 d + BitVec.ofNat 64 e + BitVec.ofNat 64 f, n⟩ : DataAccess) =
    ⟨w, frameOf s.sp + BitVec.ofNat 64 (d + e + f), n⟩ by simp only [add_lit, Nat.add_assoc]]
  exact acc_stack room w _ n h

theorem acc_stack0 (room : 640 ≤ s.sp.toNat) (w : Bool) (n : Nat) (h : n ≤ 224) :
    AccOk sha s ⟨w, frameOf s.sp, n⟩ := by
  have := acc_stack (sha := sha) room w 0 n (by omega)
  rwa [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at this

theorem acc_below (room : 640 ≤ s.sp.toNat) (w : Bool) : AccOk sha s ⟨w, frameOf s.sp - 416#64, 416⟩ := by
  intro p hp
  left
  have hS := s.sp.isLt
  simp only at hp
  rw [within_iff_nat (by rw [below_toNat room]; omega), below_toNat room] at hp
  rw [inStack_iff room]; omega

theorem acc_image : AccOk sha s ⟨false, sha, 896⟩ := fun p hp => Or.inr (Or.inl hp)

theorem acc_read {a : BitVec 64} {n : Nat} (h : ∀ p, Within a n p → Rd s p) : AccOk sha s ⟨false, a, n⟩ :=
  fun p hp => Or.inr (Or.inr ⟨(fun hw => by cases hw), fun _ => h p hp⟩)

theorem acc_write {a : BitVec 64} {n : Nat} (h : ∀ p, Within a n p → Wr s p) : AccOk sha s ⟨true, a, n⟩ :=
  fun p hp => Or.inr (Or.inr ⟨fun _ => h p hp, (fun hw => by cases hw)⟩)

/-- An 8-byte window inside a 32-byte (or 24-byte) region. -/
theorem sub8 {a p : BitVec 64} {c n : Nat} (hc : c + 8 ≤ n) (hn : n ≤ 32) (h : Within (a + BitVec.ofNat 64 c) 8 p) :
    Within a n p := within_shift_n h hc (by omega)

theorem sub8' {a p : BitVec 64} {c d n : Nat} (hc : c + d + 8 ≤ n) (hn : n ≤ 32)
    (h : Within (a + BitVec.ofNat 64 c + BitVec.ofNat 64 d) 8 p) : Within a n p := by
  rw [add_lit] at h; exact sub8 hc hn h

theorem sub8_0 {a p : BitVec 64} {n : Nat} (hc : 8 ≤ n) (hn : n ≤ 32) (h : Within a 8 p) : Within a n p := by
  unfold Within at *; omega

/-! ## Events -/

theorem low_fp (S : BitVec 64) : (S - frameOf S).toNat ≤ 640 := by
  have : S - frameOf S = BitVec.ofNat 64 224 := by bv_omega
  rw [this]; decide

theorem ev_plain (o : Nat) (base : BitVec 64) :
    EvGood sha s (plainEv base o s.sp) :=
  ⟨fun _ h => by simp [plainEv, plainEvent] at h, low_fp s.sp, Or.inl rfl⟩

theorem ev_pair (base : BitVec 64) (o : Nat) (w : Bool) (a : BitVec 64)
    (h1 : AccOk sha s ⟨w, a, 8⟩) (h2 : AccOk sha s ⟨w, a + 8#64, 8⟩) : EvGood sha s (pairEv base o s.sp w a) := by
  refine ⟨?_, low_fp s.sp, Or.inl rfl⟩
  intro acc h
  simp only [pairEv, pairEvent, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl
  · exact h1
  · exact h2

theorem ev_pairEvent (pc : BitVec 64) (w : Bool) (a : BitVec 64)
    (h1 : AccOk sha s ⟨w, a, 8⟩) (h2 : AccOk sha s ⟨w, a + 8#64, 8⟩) :
    EvGood sha s (pairEvent pc (frameOf s.sp) w a) := by
  refine ⟨?_, low_fp s.sp, Or.inl rfl⟩
  intro acc h
  simp only [pairEvent, List.mem_cons, List.mem_nil_iff, or_false] at h
  rcases h with rfl | rfl
  · exact h1
  · exact h2

theorem ev_one (base : BitVec 64) (o : Nat) (w : Bool) (a : BitVec 64) (h : AccOk sha s ⟨w, a, 8⟩) :
    EvGood sha s (oneEv base o s.sp w a) := by
  refine ⟨?_, low_fp s.sp, Or.inl rfl⟩
  intro acc hm
  simp only [oneEv, List.mem_cons, List.mem_nil_iff, or_false] at hm
  subst hm; exact h

theorem ev_call (room : 640 ≤ s.sp.toNat) (base : BitVec 64) : EvGood sha s (callEv base sha s.sp) := by
  refine ⟨?_, ?_, Or.inr rfl⟩
  · intro acc h
    simp only [callEv, callFoot, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl
    · exact acc_stack room false 96 24 (by omega)
    · exact acc_stack2 room false 96 24 64 (by omega)
    · exact acc_image
    · exact acc_below room false
    · exact acc_below room true
    · exact acc_stack room true 184 32 (by omega)
  · have : s.sp - (frameOf s.sp - 416#64) = BitVec.ofNat 64 640 := by bv_omega
    simp only [callEv]; rw [this]; decide

theorem ev_enter (room : 640 ≤ s.sp.toNat) (base : BitVec 64) :
    ∀ ev ∈ enterTrace base 7968 s.sp 224, EvGood sha s ev := by
  simp only [enterTrace, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨⟨?_, ?_, Or.inl rfl⟩, ⟨fun _ h => by simp [plainEvent] at h, low_fp s.sp, Or.inl rfl⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro acc h
    simp only [pairEvent, List.mem_cons, List.mem_nil_iff, or_false] at h
    rcases h with rfl | rfl
    · exact acc_stack0 room true 8 (by omega)
    · exact acc_stack room true 8 8 (by omega)
  · simp only [pairEvent, BitVec.sub_self]; decide
  all_goals exact ev_pairEvent _ _ _ (acc_stack room true _ 8 (by omega)) (acc_stack2 room true _ 8 8 (by omega))

theorem ev_leave (room : 640 ≤ s.sp.toNat) (base : BitVec 64) :
    ∀ ev ∈ leaveTrace base 8304 (frameOf s.sp) 224, EvGood sha s ev := by
  simp only [leaveTrace, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ⟨fun _ h => by simp [plainEvent] at h, ?_, Or.inl rfl⟩⟩
  rotate_left 5
  · exact ev_pairEvent _ _ _ (acc_stack0 room false 8 (by omega)) (acc_stack room false 8 8 (by omega))
  · have : s.sp - (frameOf s.sp + BitVec.ofNat 64 224) = 0#64 := by bv_omega
    simp only [plainEvent]; rw [this]; decide
  all_goals exact ev_pairEvent _ _ _ (acc_stack room false _ 8 (by omega)) (acc_stack2 room false _ 8 8 (by omega))


/-! ## Read and write accesses of the call -/

theorem rd_g : AccOk sha s ⟨false, argG s + 0#64, 8⟩ := acc_read fun _ h => Or.inr (Or.inl h)

theorem rd_hdr (c : Nat) (hc : c + 8 ≤ 24) : AccOk sha s ⟨false, argB s + BitVec.ofNat 64 c, 8⟩ :=
  acc_read fun _ h => Or.inr (Or.inr (Or.inr (Or.inl (sub8 hc (by omega) h))))

theorem rd_leaf0 : AccOk sha s ⟨false, argL s, 8⟩ := acc_read fun _ h => Or.inl (sub8_0 (by omega) le_rfl h)
theorem rd_leaf (c : Nat) (hc : c + 8 ≤ 32) : AccOk sha s ⟨false, argL s + BitVec.ofNat 64 c, 8⟩ :=
  acc_read fun _ h => Or.inl (sub8 hc le_rfl h)
theorem rd_leaf2 (c d : Nat) (hc : c + d + 8 ≤ 32) :
    AccOk sha s ⟨false, argL s + BitVec.ofNat 64 c + BitVec.ofNat 64 d, 8⟩ :=
  acc_read fun _ h => Or.inl (sub8' hc le_rfl h)

theorem rd_root (c : Nat) (hc : c + 8 ≤ 32) : AccOk sha s ⟨false, argR s + BitVec.ofNat 64 c, 8⟩ :=
  acc_read fun _ h => Or.inr (Or.inr (Or.inl (sub8 hc le_rfl h)))
theorem rd_root2 (c d : Nat) (hc : c + d + 8 ≤ 32) :
    AccOk sha s ⟨false, argR s + BitVec.ofNat 64 c + BitVec.ofNat 64 d, 8⟩ :=
  acc_read fun _ h => Or.inr (Or.inr (Or.inl (sub8' hc le_rfl h)))

theorem rd_node0 {k : Nat} (hk : k < (cntOf s).toNat) : AccOk sha s ⟨false, nodeAddr s k, 8⟩ :=
  acc_read fun _ h => Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, sub8_0 (by omega) le_rfl h⟩)))
theorem rd_node {k : Nat} (hk : k < (cntOf s).toNat) (c : Nat) (hc : c + 8 ≤ 32) :
    AccOk sha s ⟨false, nodeAddr s k + BitVec.ofNat 64 c, 8⟩ :=
  acc_read fun _ h => Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, sub8 hc le_rfl h⟩)))
theorem rd_node2 {k : Nat} (hk : k < (cntOf s).toNat) (c d : Nat) (hc : c + d + 8 ≤ 32) :
    AccOk sha s ⟨false, nodeAddr s k + BitVec.ofNat 64 c + BitVec.ofNat 64 d, 8⟩ :=
  acc_read fun _ h => Or.inr (Or.inr (Or.inr (Or.inr ⟨k, hk, sub8' hc le_rfl h⟩)))

theorem wr_v : AccOk sha s ⟨true, argV s + 0#64, 8⟩ := acc_write fun _ h => h

/-! ## Lists of events -/

theorem fa_nil {P : Event → Prop} : ∀ ev ∈ ([] : List Event), P ev := fun _ h => by cases h
theorem fa_cons {P : Event → Prop} {a : Event} {l : List Event} (h : P a) (t : ∀ ev ∈ l, P ev) :
    ∀ ev ∈ a :: l, P ev := List.forall_mem_cons.mpr ⟨h, t⟩
theorem fa_app {P : Event → Prop} {l₁ l₂ : List Event} (h₁ : ∀ ev ∈ l₁, P ev) (h₂ : ∀ ev ∈ l₂, P ev) :
    ∀ ev ∈ l₁ ++ l₂, P ev := List.forall_mem_append.mpr ⟨h₁, h₂⟩

theorem ev_pre (room : 640 ≤ s.sp.toNat) (base : BitVec 64) :
    ∀ ev ∈ preTrace base s.sp (argG s), EvGood sha s ev :=
  fa_app (ev_enter room base) (fa_cons (ev_one _ _ _ _ rd_g) (fa_cons (ev_plain _ _) fa_nil))

theorem ev_depth (base : BitVec 64) : ∀ ev ∈ depthTrace base s.sp, EvGood sha s ev :=
  fa_cons (ev_plain _ _) (fa_cons (ev_plain _ _) (fa_cons (ev_plain _ _) (fa_cons (ev_plain _ _) fa_nil)))

theorem ev_count (base : BitVec 64) : ∀ ev ∈ countTrace base s.sp (argB s), EvGood sha s ev :=
  fa_cons (ev_one _ _ _ _ (rd_hdr 16 (by omega))) (fa_cons (ev_plain _ _) (fa_cons (ev_plain _ _) fa_nil))

theorem ev_setup (room : 640 ≤ s.sp.toNat) (base : BitVec 64) :
    ∀ ev ∈ setupTrace base s.sp (argL s) (argB s), EvGood sha s ev := by
  unfold setupTrace copyTrace
  refine fa_app (fa_app ?_ ?_) ?_
  · exact fa_cons (ev_one _ _ _ _ (rd_hdr 8 (by omega))) (fa_cons (ev_plain _ _) (fa_cons (ev_plain _ _)
      (fa_cons (ev_plain _ _) (fa_cons (ev_plain _ _) fa_nil))))
  · exact fa_cons (ev_pairEvent _ _ _ rd_leaf0 (rd_leaf 8 (by omega)))
      (fa_cons (ev_pairEvent _ _ _ (acc_stack room true 184 8 (by omega)) (acc_stack2 room true 184 8 8 (by omega)))
      (fa_cons (ev_pairEvent _ _ _ (rd_leaf 16 (by omega)) (rd_leaf2 16 8 (by omega)))
      (fa_cons (ev_pairEvent _ _ _ (acc_stack2 room true 184 16 8 (by omega))
        (acc_stack3 room true 184 16 8 8 (by omega))) fa_nil)))
  · exact fa_cons (ev_plain _ _) (fa_cons (ev_plain _ _)
      (fa_cons (ev_one _ _ _ _ (acc_stack2 room true 96 0 8 (by omega))) (fa_cons (ev_plain _ _)
      (fa_cons (ev_one _ _ _ _ (acc_stack2 room true 96 8 8 (by omega))) (fa_cons (ev_plain _ _)
      (fa_cons (ev_one _ _ _ _ (acc_stack2 room true 96 16 8 (by omega))) (fa_cons (ev_plain _ _) fa_nil)))))))

theorem ev_copy_stack (room : 640 ≤ s.sp.toNat) (base : BitVec 64) (o d e : Nat) (hd : d + 32 ≤ 224)
    (he : e + 32 ≤ 224) :
    ∀ ev ∈ copyTrace base o (frameOf s.sp) (frameOf s.sp + BitVec.ofNat 64 d) (frameOf s.sp + BitVec.ofNat 64 e),
      EvGood sha s ev := by
  unfold copyTrace
  exact fa_cons (ev_pairEvent _ _ _ (acc_stack room false d 8 (by omega)) (acc_stack2 room false d 8 8 (by omega)))
    (fa_cons (ev_pairEvent _ _ _ (acc_stack room true e 8 (by omega)) (acc_stack2 room true e 8 8 (by omega)))
    (fa_cons (ev_pairEvent _ _ _ (acc_stack2 room false d 16 8 (by omega)) (acc_stack3 room false d 16 8 8 (by omega)))
    (fa_cons (ev_pairEvent _ _ _ (acc_stack2 room true e 16 8 (by omega)) (acc_stack3 room true e 16 8 8 (by omega)))
      fa_nil)))

theorem ev_copy_node (room : 640 ≤ s.sp.toNat) (base : BitVec 64) (o e k : Nat) (hk : k < (cntOf s).toNat)
    (he : e + 32 ≤ 224) :
    ∀ ev ∈ copyTrace base o (frameOf s.sp) (nodeAddr s k) (frameOf s.sp + BitVec.ofNat 64 e), EvGood sha s ev := by
  unfold copyTrace
  exact fa_cons (ev_pairEvent _ _ _ (rd_node0 hk) (rd_node hk 8 (by omega)))
    (fa_cons (ev_pairEvent _ _ _ (acc_stack room true e 8 (by omega)) (acc_stack2 room true e 8 8 (by omega)))
    (fa_cons (ev_pairEvent _ _ _ (rd_node hk 16 (by omega)) (rd_node2 hk 16 8 (by omega)))
    (fa_cons (ev_pairEvent _ _ _ (acc_stack2 room true e 16 8 (by omega)) (acc_stack3 room true e 16 8 8 (by omega)))
      fa_nil)))

theorem ev_iter (room : 640 ≤ s.sp.toNat) (base : BitVec 64) (k : Nat) (hk : k < (cntOf s).toNat) (bit : Bool) :
    ∀ ev ∈ iterTrace base sha s.sp (nodeAddr s k) bit, EvGood sha s ev := by
  unfold iterTrace iterPre iterPost
  refine fa_app (fa_app (fa_app (fa_app ?_ ?_) ?_) (fa_cons (ev_call room base) fa_nil)) ?_
  · exact fa_cons (ev_plain _ _) (fa_cons (ev_plain _ _) (fa_cons (ev_plain _ _) (fa_cons (ev_plain _ _)
      (fa_cons (ev_plain _ _) (fa_cons (ev_plain _ _) (fa_cons (ev_plain _ _) fa_nil))))))
  · cases bit
    · exact fa_app (ev_copy_stack room base _ 184 120 (by omega) (by omega)) (ev_copy_node room base _ 152 k hk (by omega))
    · exact fa_app (fa_app (ev_copy_node room base _ 120 k hk (by omega))
        (ev_copy_stack room base _ 184 152 (by omega) (by omega))) (fa_cons (ev_plain _ _) fa_nil)
  · exact fa_cons (ev_plain _ _) (fa_cons (ev_plain _ _) fa_nil)
  · exact fa_cons (ev_plain _ _) (fa_cons (ev_plain _ _) (fa_cons (ev_plain _ _) fa_nil))

theorem ev_loop (room : 640 ≤ s.sp.toNat) (base : BitVec 64) :
    ∀ m k, k + m ≤ (cntOf s).toNat →
      ∀ ev ∈ loopTrace base sha s.sp (argB s) (offOf s) (gOf s) k m, EvGood sha s ev
  | 0, _, _ => fa_nil
  | m + 1, k, h => fa_app (ev_iter room base k (by omega) _) (ev_loop room base m (k + 1) (by omega))

theorem ev_final (room : 640 ≤ s.sp.toNat) (base : BitVec 64) :
    ∀ ev ∈ finalTrace base s.sp (argR s) (argV s), EvGood sha s ev := by
  unfold finalTrace
  refine fa_app ?_ (ev_leave room base)
  exact fa_cons (ev_plain _ _) (fa_cons (ev_plain _ _)
    (fa_cons (ev_pair _ _ _ _ (acc_stack room false 184 8 (by omega)) (acc_stack2 room false 184 8 8 (by omega)))
    (fa_cons (ev_pair _ _ _ _ (rd_root 0 (by omega)) (rd_root2 0 8 (by omega)))
    (fa_cons (ev_plain _ _) (fa_cons (ev_plain _ _) (fa_cons (ev_plain _ _)
    (fa_cons (ev_pair _ _ _ _ (acc_stack room false 200 8 (by omega)) (acc_stack2 room false 200 8 8 (by omega)))
    (fa_cons (ev_pair _ _ _ _ (rd_root 16 (by omega)) (rd_root2 16 8 (by omega)))
    (fa_cons (ev_plain _ _) (fa_cons (ev_plain _ _) (fa_cons (ev_plain _ _) (fa_cons (ev_plain _ _)
    (fa_cons (ev_plain _ _) (fa_cons (ev_plain _ _) (fa_cons (ev_one _ _ _ _ wr_v)
    (fa_cons (ev_plain _ _) (fa_cons (ev_plain _ _) fa_nil)))))))))))))))))

theorem ev_own (room : 640 ≤ s.sp.toNat) (base : BitVec 64) : ∀ ev ∈ ownTrace base sha s, EvGood sha s ev := by
  unfold ownTrace ownTraceOf
  split
  · exact fa_app (fa_app (ev_pre room base) (fa_cons (ev_plain _ _) (fa_cons (ev_plain _ _) fa_nil)))
      (ev_leave room base)
  split
  · exact fa_app (fa_app (fa_app (ev_pre room base) (ev_depth base))
      (fa_cons (ev_plain _ _) (fa_cons (ev_plain _ _) fa_nil))) (ev_leave room base)
  split
  · exact fa_app (fa_app (fa_app (fa_app (ev_pre room base) (ev_depth base)) (ev_count base))
      (fa_cons (ev_plain _ _) fa_nil)) (ev_leave room base)
  · exact fa_app (fa_app (fa_app (fa_app (fa_app (ev_pre room base) (ev_depth base)) (ev_count base))
      (ev_setup room base)) (ev_loop room base _ 0 (by omega))) (ev_final room base)

end Ssz.ARM64.ssz_verify_merkle_proof
