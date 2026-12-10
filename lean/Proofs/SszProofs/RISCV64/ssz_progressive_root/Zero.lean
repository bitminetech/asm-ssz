import SszProofs.RISCV64.ssz_progressive_root.Fin
import SszProofs.RISCV64.MerkleRecBytes

/-! `ssz_progressive_root`: the entry into the first loop (`enterS`, 21 steps) and the path with no
data (`count ≤ lo`: four zero stores into `out`, then the end), `zeroPath`. -/

namespace Ssz.RISCV64.ssz_progressive_root

open Crypto.RISCV64
open Ssz.Contract.ProgressiveRoot
open Ssz.Layout
open Ssz.Reference (SearchInv spineLo spineWith zeroNode)
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_progressive_root.Listed
open Ssz.RISCV64.Machine (Env Bytes Address)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.Proofs.Reference.Frame (within_addr)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)
open Ssz.RISCV64.SailRun (Placed imageSpan)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The entry state is the start of `pre`. -/
theorem st0 (ent : entry m a) (adm : Adm b e m a) : St Tr e.base e.cpu 0x680 [] (view0 a e.cpu) e.cpu := by
  have F := facts ent adm
  refine ⟨adm.pc, rfl, Ssz.RISCV64.Bytes.Auth.refl _, fun _ _ => rfl, ?_⟩
  intro x v hx
  have := regsOf_weaken (R := fun x => some (e.cpu.reg x)) (l := [(0, 0), (2, e.cpu.reg 2), (9, e.cpu.reg 9),
      (18, e.cpu.reg 18), (19, e.cpu.reg 19), (20, e.cpu.reg 20), (21, e.cpu.reg 21), (22, e.cpu.reg 22),
      (23, e.cpu.reg 23), (24, e.cpu.reg 24), (25, e.cpu.reg 25), (26, e.cpu.reg 26),
      (10, ofN a.ctx), (11, ofN a.level), (12, ofN a.range), (13, ofN a.work), (14, ofN a.out)]) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨⟨by decide, by simp [CPU.reg]⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
      ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
      ⟨by decide, rfl⟩, ⟨by decide, by rw [← F.r10]; rfl⟩, ⟨by decide, by rw [← F.r11]; rfl⟩,
      ⟨by decide, by rw [← F.r12]; rfl⟩, ⟨by decide, by rw [← F.r13]; rfl⟩, ⟨by decide, by rw [← F.r14]; rfl⟩⟩) x v hx
  simpa using this

theorem wr_q {x : Nat} (hx : ∀ i < 8, writable m a (ofN x + ofN i)) : Q b e m a (.write (ofN x) .double) := by
  apply Footprint.ok_write
  intro i hi _ _
  exact hx i hi

theorem wr_perm (adm : Adm b e m a) {x : Nat} (hx : ∀ i < 8, writable m a (ofN x + ofN i)) :
    e.cpu.mem.canWrite (ofN x) 8 = true :=
  Ssz.RISCV64.Mem.canWrite_from _ _ _ (fun i hi => (adm.writePerm _ (hx i hi)).2)

theorem out_wr (ent : entry m a) {o : Nat} (ho : o + 8 ≤ 32) : ∀ i < 8, writable m a (ofN (a.out + o) + ofN i) := by
  intro i hi
  have oF : a.out + 32 ≤ 2 ^ 64 := ent.2.2.2.2.2.2.2.2.2.1.2
  left
  unfold Within
  rw [← BitVec.ofNat_add, toNat_of (by omega)]; omega

/-- ENTER to the first loop head, with data (`lo < count`). -/
theorem enterS (ent : entry m a) (adm : Adm b e m a) (hb : 144 ≤ b) (hlt : lo m a < cnt m a) :
    ∃ s k A, Seg e.base e.cpu.mem e.cpu 0 s 0 A 21 [] ∧ (∀ x ∈ A, Q b e m a x) ∧ AtS b e m a (lo m a) (dp m a) k s ∧
      s.mem = writes e.cpu.mem (enterWrites e.cpu) := by
  obtain ⟨A, R⟩ := pre ent adm hb
  have F := facts ent adm
  obtain ⟨-, -, -, -, -, -, -, ⟨k, hk, hd, hl⟩, -⟩ := id ent
  have C := R.trans (q1 hf' (brT at_2e (by imgP) (by decide) rfl rfl (c := .ltu) (vx := ofN (lo m a)) (vy := ofN (cnt m a))
    (T := 0x6c4) (by rw [tk_ltu F.loLt F.cntLt]; exact decide_eq_true hlt) (by decide)))
  have C' : RQ Tr e.base e.cpu (Q b e m a) 0x680 [] (view0 a e.cpu) 0x6c4 (enterWrites e.cpu) (vS e m a (lo m a) (dp m a)) (A ++ [.fetch (e.base + ofN 0x6ae) 4]) 21 := by
    refine RQ.weaken C ?_
    unfold vS cv viewB; wkr
  obtain ⟨s, g, st⟩ := C'.1 adm.placed e.cpu (st0 ent adm)
  have au := st.auth
  refine ⟨s, k, _, g, C'.2, ⟨st.pc, ⟨st.known 2 _ rfl, st.frame 8 (by decide), st.frame 27 (by decide), st.known 9 _ rfl,
    st.known 18 _ rfl, st.known 21 _ rfl, st.known 22 _ rfl, st.known 23 _ rfl⟩, st.known 19 _ rfl, st.known 20 _ rfl,
    st.known 5 _ rfl, ?_, ?_⟩, st.mem⟩
  · rw [st.mem]; exact memOk_enter ent adm hb (by rw [← st.mem]; exact au)
  · exact ⟨by have : dp m a = depth m a := rfl; omega, hl, hlt⟩


/-- The memory state after stores into `out`. -/
theorem memOk_out (ent : entry m a) (adm : Adm b e m a) (hb : 144 ≤ b) {M : Memory} (h : MemOk b e m a M)
    {W : List (Addr × Addr)} (hW : ∀ w ∈ W, ∀ i < 8, Within a.out 32 (w.1 + ofN i))
    (au : Auth e.cpu.mem (writes M W)) : MemOk b e m a (writes M W) := by
  have F := facts ent adm
  have big : 144 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hlev : Apart a.out 32 a.level levelSize := ent.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hwk : Apart a.work (workSize m a.work) a.out 32 := ent.2.2.2.2.2.2.2.2.2.2.1
  have keep : ∀ p, ¬Within a.out 32 p → (writes M W).read8 p = M.read8 p := by
    intro p hp
    exact writes_read8_keep (fun w hw j hj he => hp (he ▸ hW w hw j hj))
  refine ⟨au, Chg.writesW h.chg (fun w hw i hi => Or.inr (Or.inl (hW w hw i hi))), ?_, ?_, ?_⟩
  · intro k hk
    rw [← h.slots k hk]
    exact Ssz.RISCV64.Bytes.read64_eq _ _ _ (fun i hi => writes_read8_keep (fun w hw j hj he =>
      wr_notStack adm (Or.inl (he ▸ hW w hw j hj)) (frame_stack' hb (slot_frame big hk hi))))
  · rw [Ssz.Proofs.Reference.Frame.levelAt_same (m := fun p => M.read8 p) (fun i hi => ?_)]
    · exact h.walk
    · have hw : Within a.level 96 (addr (a.level + i)) := within_addr _ _ _ (by omega) (by have := F.lF; omega)
      exact keep _ (fun h2 => nw hlev h2 hw)
  · have n8 : ∀ i < 8, ¬Within a.out 32 (ofN a.work + ofN i) := by
      intro i hi h2
      have hw : Within a.work (workSize m a.work) (ofN a.work + ofN i) := by
        unfold Within
        rw [← BitVec.ofNat_add, toNat_of (by have := F.wend; have := F.szGe; unfold sz at *; omega)]
        have := F.szGe; unfold sz at *; omega
      exact nw hwk hw h2
    rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ (writes M W) (fun _ => rfl),
      Ssz.RISCV64.Bytes.read64_eq M _ _ (fun i hi => keep _ (n8 i hi)),
      ← Ssz.RISCV64.ContractBridge.u64At_read64 _ M (fun _ => rfl)]
    exact h.wsize


theorem out_in (ent : entry m a) {o : Nat} (ho : o + 8 ≤ 32) : ∀ i < 8, Within a.out 32 (ofN (a.out + o) + ofN i) := by
  intro i hi
  have oF : a.out + 32 ≤ 2 ^ 64 := ent.2.2.2.2.2.2.2.2.2.1.2
  unfold Within
  rw [← BitVec.ofNat_add, toNat_of (by omega)]; omega

theorem zero_root : Ssz.Reference.mixinBytes 0 = zeroNode := by
  unfold Ssz.Reference.mixinBytes zeroNode
  rfl

set_option maxHeartbeats 1600000 in
/-- **No data** (`count ≤ lo`): the zero root into `out`, up to the end. -/
theorem zeroPath (ent : entry m a) (adm : Adm b e m a) (hb : 144 ≤ b) (hle : cnt m a ≤ lo m a) :
    ∃ s A n, Seg e.base e.cpu.mem e.cpu 0 s 0 A n [] ∧ (∀ x ∈ A, Q b e m a x) ∧ n ≤ 26 ∧ AtFin b e m a s ∧
      (∀ p, ¬Within a.out 32 p → s.mem.read8 p = (writes e.cpu.mem (enterWrites e.cpu)).read8 p) := by
  obtain ⟨A, R⟩ := pre ent adm hb
  have F := facts ent adm
  have big : 144 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have oF := F.oF
  have o8 := F.oA
  have e0 : (ofN a.out + 0x0 : Addr) = ofN (a.out + 0) := by rw [Nat.add_zero]; exact addZ _
  have e8 : (ofN a.out + 0x8 : Addr) = ofN (a.out + 8) := by rw [BitVec.ofNat_add]; rfl
  have e16 : (ofN a.out + 0x10 : Addr) = ofN (a.out + 16) := by rw [BitVec.ofNat_add]; rfl
  have e24 : (ofN a.out + 0x18 : Addr) = ofN (a.out + 24) := by rw [BitVec.ofNat_add]; rfl
  have C := ((((R.trans (q1 hf' (brF at_2e (by imgP) (by decide) rfl rfl (c := .ltu) (vx := ofN (lo m a)) (vy := ofN (cnt m a))
    (by rw [tk_ltu F.loLt F.cntLt]; exact decide_eq_false (by omega))))).trans
    (q2 hf' (storeZ at_32 (by imgP) (by decide) rfl (by rw [e0]; exact al8 (by omega) (by omega))
      (by rw [e0]; exact wr_perm adm (out_wr ent (o := 0) (by omega)))) (by rw [e0]; exact wr_q (out_wr ent (o := 0) (by omega))))).trans
    (q2 hf' (storeZ at_36 (by imgP) (by decide) rfl (by rw [e8]; exact al8 (by omega) (by omega))
      (by rw [e8]; exact wr_perm adm (out_wr ent (o := 8) (by omega)))) (by rw [e8]; exact wr_q (out_wr ent (o := 8) (by omega))))).trans
    (q2 hf' (storeZ at_3a (by imgP) (by decide) rfl (by rw [e16]; exact al8 (by omega) (by omega))
      (by rw [e16]; exact wr_perm adm (out_wr ent (o := 16) (by omega)))) (by rw [e16]; exact wr_q (out_wr ent (o := 16) (by omega))))).trans
    (q2 hf' (storeZ at_3e (by imgP) (by decide) rfl (by rw [e24]; exact al8 (by omega) (by omega))
      (by rw [e24]; exact wr_perm adm (out_wr ent (o := 24) (by omega)))) (by rw [e24]; exact wr_q (out_wr ent (o := 24) (by omega))))
  have C2 := C.trans (q1 hf' (jumpR (T := 0x720) at_42 (by imgP) (by decide) (by decide)))
  have C3 := RQ.weaken (R2 := regsOf [(0, 0), (2, sp1 e)]) C2 (by unfold viewB; wkr)
  obtain ⟨s, g, st⟩ := C3.1 adm.placed e.cpu (st0 ent adm)
  have hm : s.mem = writes (writes e.cpu.mem (enterWrites e.cpu)) [(ofN a.out + 0x0, 0), (ofN a.out + 0x8, 0),
      (ofN a.out + 0x10, 0), (ofN a.out + 0x18, 0)] := by
    rw [st.mem]
    simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append]
    rw [Ssz.RISCV64.Mem.writes_append]
  obtain ⟨s0, -, st0'⟩ := R.1 adm.placed e.cpu (st0 ent adm)
  have M1 := memOk_enter ent adm hb (by rw [← st0'.mem]; exact st0'.auth)
  have hW : ∀ w ∈ [(ofN a.out + 0x0, (0 : Addr)), (ofN a.out + 0x8, 0), (ofN a.out + 0x10, 0), (ofN a.out + 0x18, 0)],
      ∀ i < 8, Within a.out 32 (w.1 + ofN i) := by
    intro w hw i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · rw [e0]; exact out_in ent (o := 0) (by omega) i hi
    · rw [e8]; exact out_in ent (o := 8) (by omega) i hi
    · rw [e16]; exact out_in ent (o := 16) (by omega) i hi
    · rw [e24]; exact out_in ent (o := 24) (by omega) i hi
  have M2 := memOk_out ent adm hb M1 hW (by rw [← hm]; exact st.auth)
  rw [← hm] at M2
  refine ⟨s, _, _, g, C3.2, by omega, ⟨st.pc, st.known 2 _ rfl, st.frame 8 (by decide), st.frame 27 (by decide),
    M2.slots, st.auth, M2.chg, rfl, ?_, M2.walk, M2.wsize⟩, ?_⟩
  · rw [hm, Ssz.Reference.spineWith_of_le _ _ hle, ← zero_root]
    exact rootAt_mixin_writes' (writes e.cpu.mem (enterWrites e.cpu)) [] (x := a.out) (len := 0) oF (by omega) (addZ _) rfl rfl rfl
  · intro p hp
    rw [hm]
    exact writes_read8_keep (fun w hw j hj he => hp (he ▸ hW w hw j hj))

end

end Ssz.RISCV64.ssz_progressive_root
