import SszProofs.RISCV64.ssz_subtree_root.Merge2

/-! `ssz_subtree_root`: the end of a merge (bit `j` of `k` is 0): `frontier[j] := h`, `k += 1`,
back to the loop head (`mergeEnd`). -/

namespace Ssz.RISCV64.ssz_subtree_root

open Crypto.RISCV64
open Ssz.Contract.SubtreeRoot
open Ssz.Contract.L0
open Ssz.Layout
open Ssz.Reference (Frontier leafLoop leafTurn mergeRun subtreeLeaves hashPair setSlot)
open Ssz.RISCV64 (localAt Alu)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_subtree_root.Listed
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.FrameMacros (slot savedReg)
open Ssz.Proofs.Reference.Frame (within_addr)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The kept registers from any view that holds the `cv` entries. -/
theorem Regs9.ofSt' {Tr : Reg → Bool} {base : Addr} {c0 t : CPU} {N : Nat} {W : List (Addr × Addr)} {R : Regs}
    (st : VL.St Tr base c0 N W R t) (hR : ∀ x v, regsOf (cv e m a) x = some v → R x = some v) (t8 : Tr 8 = false)
    (t27 : Tr 27 = false) (h0 : Regs9 e m a c0) : Regs9 e m a t :=
  ⟨st.known 2 _ (hR _ _ rfl), (st.frame 8 t8).trans h0.r8, (st.frame 27 t27).trans h0.r27,
    st.known 9 _ (hR _ _ rfl), st.known 18 _ (hR _ _ rfl), st.known 19 _ (hR _ _ rfl), st.known 20 _ (hR _ _ rfl),
    st.known 21 _ (hR _ _ rfl), st.known 22 _ (hR _ _ rfl), st.known 23 _ (hR _ _ rfl), st.known 25 _ (hR _ _ rfl),
    st.known 26 _ (hR _ _ rfl)⟩

/-- The memory state after a copy into frontier slot `j`. -/
theorem memOk_fr (ent : entry m a) (hlt : lo m a < cnt m a) (adm : Adm b e m a) (hb : 128 ≤ b) {M M' : Memory}
    (h : MemOk b e m a M) {j : Nat} (hj : j ≤ dp m a) (au : Auth e.cpu.mem M') (chg : Chg b e (writable m a) m M')
    (keep : ∀ p, ¬Within (fr a j) 32 p → M'.read8 p = M.read8 p) : MemOk b e m a M' := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have LY := lay ent
  have eS : sz m a = workSize m a.work := rfl
  have e1 : fr a j = a.work + 8 + 32 * j := rfl
  have nS : ∀ p, Machine.stack b e p → ¬Within (fr a j) 32 p := fun p hs hw =>
    wr_notStack adm (inWork ent (fr_in ent hj).1 (fr_in ent hj).2 hw) hs
  refine ⟨au, chg, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk
    rw [← h.slots k hk]
    exact Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => keep _ (nS _ (frame_stack hb (slot_frame big hk hi))))
  · rw [← h.lwSlot]
    exact Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => keep _ (nS _ (loc_stack hb big 0x10 (by decide) hi)))
  · rw [Ssz.Proofs.Reference.Frame.levelAt_same (m := fun p => M.read8 p) (fun i hi => keep _ ?_)]
    · exact h.walk
    · have lF : a.level + 96 ≤ 2 ^ 64 := ent.2.2.2.1
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h12, -⟩ := id ent
      intro hw
      have hp : (addr (a.level + i)).toNat = a.level + i := toNat_of (by omega)
      unfold Within at hw; rw [hp] at hw
      unfold Apart levelSize at h12; omega
  · intro hm
    obtain ⟨v1, v2⟩ := h.lwSize hm
    refine ⟨v1, Eq.trans (Ssz.Proofs.Reference.Frame.u64At_same (m := fun p => M.read8 p) (fun i hi => keep _ ?_)) v2⟩
    obtain ⟨-, wT⟩ := lw_writable ent hlt hm hi
    have : addr (lw m a + i) = ofN (lw m a) + ofN i := BitVec.ofNat_add _ _
    rw [this]
    intro hw; unfold Within at hw; rw [wT] at hw; omega
  · refine Eq.trans (Ssz.Proofs.Reference.Frame.u64At_same (m := fun p => M.read8 p) (fun i hi => keep _ ?_)) h.wsize
    obtain ⟨-, ht⟩ := ws_byte ent hi
    intro hw; unfold Within at hw; rw [ht] at hw; omega

/-- The view at the copy. -/
def viewS (e : Env) (m : Bytes) (a : Args) (k : Nat) (j : Nat) : Regs :=
  regsOf ((6, ofN j <<< (5 : BitVec 6).toNat + ofN (a.work + 8)) :: cv e m a ++ [(24, ofN k)])

theorem frv (ent : entry m a) {j : Nat} (hjd : j ≤ dp m a) :
    (ofN j <<< (5 : BitVec 6).toNat + ofN (a.work + 8) : Addr) = ofN (fr a j) := by
  have e1 : fr a j = a.work + 8 + 32 * j := rfl
  have eS : sz m a = workSize m a.work := rfl
  have := (fr_in ent hjd).2
  have := (lay ent).2.2.2.2
  have := depth_le64 ent
  rw [shl5 (by omega), add_ofN (by omega), e1]; congr 1; omega

theorem toStore (ent : entry m a) (adm : Adm b e m a) (hb : 128 ≤ b) {u : CPU} {k j : Nat} (M : MemOk b e m a u.mem)
    (hjs : u.mem.read64 (sp1 e + 0x18) = ofN j) (hk : k < 2 ^ 64) (hj64 : j < 64) (hjd : j ≤ dp m a)
    (hbit : k / 2 ^ j % 2 = 0) :
    ∃ A, RQ Tr e.base u (Q b e m a) 0x14d4 [] (viewT e m a k j) 0x14f8 [] (viewS e m a k j) A 4 := by
  have big : 128 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hf : ∀ ad k, Q b e m a (.fetch ad k) := fun ad k => Footprint.ok_fetch ad k
  have B : RQ Tr e.base u (Q b e m a) 0x14d4 [] (viewT e m a k j) 0x14f2 [] (viewT e m a k j)
      [.fetch (e.base + ofN 0x14d4) 4] 1 :=
    q1 hf (brT (c := .eq) (vx := Alu.eval .srl (ofN k) (ofN j) &&& 0x1) (vy := 0) at_c4 (by imgS) (by decide) rfl rfl
      (by rw [bitv hk hj64, tk_eq0 (bit_lt k j)]; exact decide_eq_true hbit) (by decide))
  have C := ((B.trans (q2 hf (load at_e2 (by imgS) (by decide) rfl (by decide) rfl
      (loc_al adm.spAligned big 0x18 (by decide) (by decide)) (loc_perm adm hb M.auth 0x18 (by decide)).1 hjs)
      (loc_q adm hb 0x18 (by decide)).1)).trans
    (q1 hf (slliR at_e4 (by imgS) (by decide) rfl (by decide) rfl))).trans
    (q1 hf (addR at_e6 (by imgS) (by decide) rfl (by decide) rfl rfl))
  refine ⟨_, RQ.weaken C ?_⟩
  unfold viewS cv; wkr

end

end Ssz.RISCV64.ssz_subtree_root
