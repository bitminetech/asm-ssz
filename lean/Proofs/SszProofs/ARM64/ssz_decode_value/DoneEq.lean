import SszProofs.ARM64.ssz_decode_value.Done

/-!
`equalAt_of_done`: `EqualAt` of the induction contract `bspec` at an admissible entry
from `Done` (label 289 or label 280): ENTER (5200 to 5224), the body, the tail, LEAVE and
RET.

- `equalAt_of_walk`: `EqualAt` from one walk to the return address with its guarantees.
- `restore`: the 16 bytes `ldp`/`stp` copy back at label 280.
- `frame_rd_u`, `cur_wr_u`: the frame bytes readable and the cursor bytes writable along
  the body.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.Contract.DecodeValue
open Ssz.ARM64.ssz_value_level (Ctx pev)
open Ssz.ARM64.MerkleRec (pairEv)
open Ssz.Reference (DState)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem restore (M : Memory) (S K : BitVec 64) (k : Nat) (hk : k < 16) :
    ((M.write64 (K + 0#64) (M.read64 S)).write64 (K + 0#64 + 8#64) (M.read64 (S + 8#64))).read8
      (K + BitVec.ofNat 64 k) = M.read8 (S + BitVec.ofNat 64 k) := by
  by_cases h8 : k < 8
  · have out : ¬Within (K + 0#64 + 8#64) 8 (K + BitVec.ofNat 64 k) := by
      unfold Within; bv_omega
    rw [read8_write64_out _ _ _ _ out]
    have e1 : K + BitVec.ofNat 64 k = (K + 0#64) + BitVec.ofNat 64 k := by bv_omega
    rw [e1, copy8 _ _ _ _ k h8]
  · have e1 : K + BitVec.ofNat 64 k = (K + 0#64 + 8#64) + BitVec.ofNat 64 (k - 8) := by bv_omega
    rw [e1, copy8 _ _ _ _ (k - 8) (by omega)]
    congr 1; bv_omega

section
variable {e : Env} {m : Bytes} {a : Args} {F : Nat → Bool} {W : BitVec 64 → Prop}

theorem frame_rd_u (A : Adm e m a) {u : State} (c : Ctx e.base e.sha (enterState e.state 192) F W u)
    {k : Nat} (hk : k < 192) : u.mem.canRead (S0 e.state + BitVec.ofNat 64 k) 1 = true := by
  apply (c.keep _).1
  rw [(enter_regs e.state 192).2.2.2.2.2]
  exact enter_canRead _ _ _ _ _ (A.stackPerm _ (frame_k A hk)).1

theorem cur_wr_u (A : Adm e m a) (hc : a.cursor + 16 ≤ 2 ^ 64) {u : State}
    (c : Ctx e.base e.sha (enterState e.state 192) F W u) {k : Nat} (hk : k < 16) :
    u.mem.canWrite (BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 k) 1 = true := by
  rw [(c.keep _).2, (enter_regs e.state 192).2.2.2.2.2, enter_canWrite]
  apply (A.writePerm _ (Or.inl _)).2
  unfold Ssz.Layout.Within; bv_omega

/-- `EqualAt` from one walk to the return address, with its guarantees. -/
theorem equalAt_of_walk (stB : Bytes → Args → Nat) {fin : State} {T : List Event}
    (walk : Walk e.base e.sha (ret e) e.state fin T)
    (gT : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a) T)
    (hlen : T.length ≤ stB m a) (fsp : fin.sp = e.state.sp) (fpc : fin.pc = ret e)
    (fregs : ∀ n, 19 ≤ n → n ≤ 30 → fin.readReg64 (x n) = e.state.readReg64 (x n))
    (f18 : fin.readReg64 (x 18) = e.state.readReg64 (x 18))
    (res : spec.result m a (fin.readReg64 (x 0)).toNat (fun p => fin.mem.read8 p))
    (unch : ∀ p, ¬writable m a p → ¬Contract.stack e p → fin.mem.read8 p = m p)
    (rb : (fin.readReg64 (x 0)).toNat ≠ 0 → ∀ p, state m a p → fin.mem.read8 p = m p) :
    EqualAt bspec stB bmachine e m a := by
  refine ⟨⟨fin, project e fin T, T, walk.1, rfl⟩, fun f run ex => ?_⟩
  obtain ⟨rfl, rfl⟩ := exec_unique ex walk
  exact ⟨⟨res, gT.wr, gT.rd, unch, rb, gT.cl, stackUse_le gT.st, hlen⟩, fpc, fsp,
    fun k h1 h2 => fregs k h1 (by omega), f18⟩

/-- `EqualAt` of the induction contract from either end of the body. -/
theorem equalAt_of_done (stB : Bytes → Args → Nat) (he : entry m a) (adm : bmachine.admissible e m a)
    (d : Done e m a stB) : EqualAt bspec stB bmachine e m a := by
  have A : Adm e m a := adm
  have frameOut : ∀ p, Within (S0 e.state) 96 p → ¬Wset e (writable m a) p := by
    intro p hp hw
    have hs : Contract.stack e p := in_frame A (by unfold Within at hp; omega)
    rcases hw with hw | ⟨_, hn⟩
    · exact (A.stackApart p hs).2.2 hw
    · exact hn hp
  have frameRd : ∀ k, k < 96 → e.state.mem.canRead (S0 e.state + BitVec.ofNat 64 k) 1 = true :=
    fun k hk => (A.stackPerm _ (frame_k A (by omega))).1
  have al : (S0 e.state).toNat % 16 = 0 := by
    have h1 := A.spAligned; have h2 := Nat.le_trans stack192 A.stackRoom
    unfold S0; bv_omega
  have hc : a.cursor + 16 ≤ 2 ^ 64 := by
    obtain ⟨_, _, _, _, _, h, _⟩ := he
    exact h
  have seg0 := (enter (ret := ret e) (W := Wset e (writable m a)) (ready A)).1
  -- bytes outside the write set and the stack are those at entry
  have keep0 : ∀ {u : State}, Ctx e.base e.sha (enterState e.state 192) F18 (Wset e (writable m a)) u →
      ∀ p, ¬writable m a p → ¬Contract.stack e p → u.mem.read8 p = m p := by
    intro u c p nw ns
    rw [c.same p (fun hw => by
      rcases hw with hw | ⟨hs, _⟩
      · exact nw hw
      · exact ns hs)]
    rw [(enter_regs e.state 192).2.2.2.2.2, enter_outside _ _ _ _ (fun hp => ns (in_frame A (by
      unfold Within at hp; unfold S0; omega))), A.memory]
  rcases d with ⟨u, evs, st, D⟩ | ⟨u, evs, c, D⟩
  · obtain ⟨fin, tw, fmem, fsp, fpc, fregs, f18, f0⟩ :=
      tail_ok D.ctx D.pc (by decide) rfl frameOut frameRd al
    have walk := seg0.walk (D.seg.walk tw)
    have st0 : (fin.readReg64 (x 0)).toNat = 0 := by rw [f0]; rfl
    refine equalAt_of_walk stB walk ((good_enter A).append (D.good.append (good_ok A))) ?_ fsp fpc fregs f18
      ?_ ?_ (fun h => absurd st0 h)
    · have := D.len
      simp [enterTrace, leaveTrace]; omega
    · rw [st0, fmem]
      exact result_ok' he D.walk D.pos D.next D.stores
    · intro p nw ns; rw [fmem]; exact keep0 D.ctx p nw ns
  · have hK := D.cur
    have e8 : BitVec.ofNat 64 a.cursor + 0#64 + 8#64 = BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 8 := by
      bv_omega
    have cw : ∀ j, j + 8 ≤ 16 → u.mem.canWrite (BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 j) 8 = true :=
      fun j hj => canWrite_range _ _ 16 j 8 hj (fun k hk => cur_wr_u A hc D.ctx hk)
    have lr : ∀ j, j + 8 ≤ 192 → u.mem.canRead (S0 e.state + BitVec.ofNat 64 j) 8 = true :=
      fun j hj => canRead_range _ _ 192 j 8 hj (fun k hk => frame_rd_u A D.ctx hk)
    have l8 : S0 e.state + 128#64 + 8#64 = S0 e.state + BitVec.ofNat 64 136 := by bv_omega
    obtain ⟨fin, tw, fmem, fsp, fpc, fregs, f18, f0⟩ :=
      tail_err D.ctx D.pc rfl rfl rfl frameOut frameRd al hK (lr 128 (by omega)) (by rw [l8]; exact lr 136 (by omega))
        (cw 0 (by omega)) (by rw [e8]; exact cw 8 (by omega))
        (fun p hp => Or.inl (Or.inl (cur_within hc hp)))
    have walk := seg0.walk (D.seg.walk tw)
    have sc : (fin.readReg64 (x 0)).toNat = c := by rw [f0]; exact D.code
    refine equalAt_of_walk stB walk ((good_enter A).append (D.good.append (good_err A hc))) ?_ fsp fpc fregs f18
      ?_ ?_ ?_
    · have := D.len
      simp [enterTrace, leaveTrace]; omega
    · rw [sc]; exact result_err he D.walk _
    · intro p nw ns
      have n1 : ¬Within (BitVec.ofNat 64 a.cursor + 0#64) 8 p := fun h => nw (Or.inl (cur_within hc (Or.inl h)))
      have n2 : ¬Within (BitVec.ofNat 64 a.cursor + 0#64 + 8#64) 8 p :=
        fun h => nw (Or.inl (cur_within hc (Or.inr h)))
      rw [fmem, read8_write64_out _ _ _ _ n2, read8_write64_out _ _ _ _ n1]
      exact keep0 D.ctx p nw ns
    · intro _ p hp
      have hp' : p = BitVec.ofNat 64 a.cursor + BitVec.ofNat 64 (p.toNat - a.cursor) := by
        unfold state Ssz.Layout.Within at hp; bv_omega
      have hk : p.toNat - a.cursor < 16 := by unfold state Ssz.Layout.Within at hp; omega
      rw [fmem, hp', restore _ _ _ _ hk]
      exact D.saved _ hk

end

end Ssz.ARM64.ssz_decode_value
