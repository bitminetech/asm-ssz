import SszProofs.RISCV64.ssz_progressive_root.Iter

/-! `ssz_progressive_root` loop 2: the exit and the next turn from the branch, the loop by induction
on the levels left (against `spineFold`), and the entry through the four zero stores. -/

set_option maxRecDepth 100000

namespace Ssz.RISCV64.ssz_progressive_root

open Crypto.RISCV64
open Ssz.Contract.ProgressiveRoot
open Ssz.Layout
open Ssz.Reference (spineLo subtreeWith hashPair spineFold zeroNode FoldInv SearchInv SearchGo fold_init fold_step_inv)
open Ssz.RISCV64 (localAt routineBase)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_progressive_root.Listed
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.Proofs.Reference.Frame (AgreeOn within_addr)
open Ssz.Proofs.Reference.CallSite.ProgressiveCall (stArgs)

local notation "ofN" => BitVec.ofNat 64

/-- The state at the loop exit (offset 0x720), `acc` in `out`. -/
structure AtX (b : Nat) (e : Env) (m : Bytes) (a : Args) (acc : ByteArray) (u : CPU) : Prop where
  pc : u.pc = e.base + ofN 0x720
  regs : Regs8 e m a u
  mem : MemOk b e m a u.mem
  out : rootAt (fun p => u.mem.read8 p) a.out = acc

theorem add_neg2 {d : Nat} (h2 : 2 ≤ d) (h : d < 2 ^ 64) : (ofN d + (0xfffffffffffffffe : Addr) : Addr) = ofN (d - 2) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, toNat_of h, toNat_of (by omega)]
  show (d + 18446744073709551614) % 2 ^ 64 = d - 2
  omega

theorem last_le {count lo d k : Nat} (hc : count < 2 ^ 64) (hi : SearchInv count lo d k) (hng : ¬SearchGo count lo d) :
    count ≤ spineLo (k + 1) := by
  obtain ⟨hd, hlo, hlt⟩ := hi
  rw [Ssz.Reference.spineLo_succ, ← hlo, ← Ssz.Reference.two_pow_two_mul, ← hd]
  unfold SearchGo at hng
  by_cases h : d < 64
  · have : ¬2 ^ d < count - lo := fun h' => hng ⟨h, h'⟩
    omega
  · have : 2 ^ 64 ≤ 2 ^ d := Nat.pow_le_pow_right (by omega) (by omega)
    omega

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The branch taken: the loop is done. -/
theorem exitRun (ent : entry m a) (adm : Adm b e m a) {lo d : Nat} {acc : ByteArray} {u : CPU}
    (h : AtB b e m a lo d acc u) (hdp : d = dp m a) :
    ∃ v A, Seg e.base e.cpu.mem u 0 v 0 A 1 [] ∧ (∀ x ∈ A, Q b e m a x) ∧ AtX b e m a acc v ∧ v.mem = u.mem := by
  have F := facts ent adm
  have dl := F.dpLt
  have B0 : RQ Tr e.base u (Q b e m a) 0x70e [] (vF e m a lo d) 0x70e [] (vF e m a lo d) [] 0 :=
    ⟨Run.refl _ _ _, fun x hx => absurd hx List.not_mem_nil⟩
  have B1 := B0.trans (q1 hf' (brT at_8e (by imgP) (by decide) rfl rfl (c := .eq) (vx := ofN d) (vy := ofN (dp m a))
    (T := 0x720) (by rw [tk_eq (by omega) dl]; exact decide_eq_true hdp) (by decide)))
  have st0 : St Tr e.base u 0x70e [] (vF e m a lo d) u := stOf h.pc (vF_holds h.regs h.s3 h.s4)
  obtain ⟨v, g, st⟩ := B1.1 (placed_of_chg adm h.mem.auth h.mem.chg) u st0
  have hm : v.mem = u.mem := by rw [st.mem]; rfl
  exact ⟨v, _, Seg.lift h.mem.auth g, B1.2, ⟨st.pc,
    Regs8.ofSt (l := [(19, ofN lo), (20, ofN d)]) st (by decide) (by decide) h.regs,
    by rw [hm]; exact h.mem, by rw [hm]; exact h.out⟩, hm⟩

set_option maxHeartbeats 3200000 in
/-- The branch not taken: `d -= 2`, `lo -= 2^d`, back to the loop head. -/
theorem nextRun (ent : entry m a) (adm : Adm b e m a) {lo d k : Nat} {acc acc' : ByteArray} {u : CPU}
    (hinv : FoldInv (leafF m a) (cnt m a) lo d k acc) (hd : dp m a < d)
    (h : AtB b e m a lo d acc' u) (hacc : acc' = hashPair (subtreeWith (leafF m a) (cnt m a) lo d) acc) :
    ∃ v A, Seg e.base e.cpu.mem u 0 v 0 A 6 [] ∧ (∀ x ∈ A, Q b e m a x) ∧
      AtF b e m a (lo - 2 ^ (d - 2)) (d - 2) (k - 1) acc' v ∧ v.mem = u.mem := by
  have F := facts ent adm
  have dl := F.dpLt
  have k32 := Ssz.Reference.level_le_32 F.cntLt (show spineLo k < cnt m a by rw [← hinv.2.1]; exact hinv.2.2.1)
  have hd2 := F.d2
  have hdk := hinv.1
  have hlo := hinv.2.1
  have lo64 : lo < 2 ^ 64 := by have := hinv.2.2.1; have := F.cntLt; omega
  have d64 : d < 2 ^ 64 := by omega
  have hk0 : 0 < k := by omega
  have h2d : 2 ≤ d := by omega
  have hle : 2 ^ (d - 2) ≤ lo := by
    have e1 : d - 2 = 2 * (k - 1) := by omega
    rw [e1, Ssz.Reference.two_pow_two_mul]
    have := Ssz.Reference.spineLo_succ (k - 1)
    rw [show k - 1 + 1 = k by omega] at this
    omega
  have e20 := add_neg2 h2d d64
  have s1 : Alu.eval .sll (1 : Addr) (ofN (d - 2)) = ofN (2 ^ (d - 2)) := sll_one (by omega)
  have e19 : (ofN lo - Alu.eval .sll (1 : Addr) (ofN (d - 2)) : Addr) = ofN (lo - 2 ^ (d - 2)) := by
    rw [s1, sub_ofN hle lo64]
  have B0 : RQ Tr e.base u (Q b e m a) 0x70e [] (vF e m a lo d) 0x70e [] (vF e m a lo d) [] 0 :=
    ⟨Run.refl _ _ _, fun x hx => absurd hx List.not_mem_nil⟩
  have B1 := B0.trans (q1 hf' (brF at_8e (by imgP) (by decide) rfl rfl (c := .eq) (vx := ofN d) (vy := ofN (dp m a))
    (by rw [tk_eq d64 dl]; exact decide_eq_false (by omega))))
  have B2 := B1.trans (q1 hf' (addiR at_92 (by imgP) (by decide) (by decide) (by decide) rfl))
  have B3 := B2.trans (q1 hf' (liR at_94 (by imgP) (by decide) (by decide) (by decide)))
  have B4 := B3.trans (q1 hf' (aluR at_96 (by imgP) (by decide) (by decide) (by decide) rfl rfl))
  have B5 := B4.trans (q1 hf' (subR at_9a (by imgP) (by decide) (by decide) (by decide) rfl rfl))
  have B6 := B5.trans (q1 hf' (jumpR (T := 0x6f0) at_9e (by imgP) (by decide) (by decide)))
  have B7 := RQ.weaken (R2 := vF e m a (lo - 2 ^ (d - 2)) (d - 2)) B6 (by
    unfold vF cv
    rw [e20, e19]
    wkr)
  have st0 : St Tr e.base u 0x70e [] (vF e m a lo d) u := stOf h.pc (vF_holds h.regs h.s3 h.s4)
  obtain ⟨v, g, st⟩ := B7.1 (placed_of_chg adm h.mem.auth h.mem.chg) u st0
  have hm : v.mem = u.mem := by rw [st.mem]; rfl
  refine ⟨v, _, Seg.lift h.mem.auth g, B7.2, ⟨st.pc,
    Regs8.ofSt (l := [(19, ofN (lo - 2 ^ (d - 2))), (20, ofN (d - 2))]) st (by decide) (by decide) h.regs,
    st.known 19 _ rfl, st.known 20 _ rfl, by rw [hm]; exact h.mem, ?_, by rw [hm]; exact h.out, by omega, hd2⟩, hm⟩
  rw [hacc]
  exact fold_step_inv (leafF m a) hinv hk0

set_option maxHeartbeats 3200000 in
/-- **The second loop**, by induction on the levels left. -/
theorem foldLoop (ent : entry m a) (adm : Adm b e m a) (hb : 144 ≤ b) {bS : Nat} (hbS : bS + 144 ≤ b)
    (hbh : ssz_hash_pair.bound + 144 ≤ b)
    {sbS : Bytes → Ssz.Contract.SubtreeRoot.Args → Nat} {KS : Nat}
    (hKS : ∀ mc r t, AgreeOn (descriptorBytes m a.desc) m mc → sbS mc (stArgs a r t) ≤ KS)
    (eqS : ∀ mc r t, Ssz.Contract.SubtreeRoot.entry mc (stArgs a r t) → AgreeOn (descriptorBytes m a.desc) m mc →
      EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbS (Sub.machine bS) mc (stArgs a r t)) :
    ∀ j lo d k acc u, d = dp m a + 2 * j → AtF b e m a lo d k acc u →
      ∃ v A n cs, Seg e.base e.cpu.mem u 0 v 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
        n ≤ (j + 1) * (19 + KS + ssz_hash_pair.steps) ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧
        AtX b e m a (spineFold (leafF m a) (cnt m a) (dp m a) lo d acc) v := by
  intro j
  induction j with
  | zero =>
    intro lo d k acc u hd h
    obtain ⟨v, A1, n1, cs1, g1, q1, hn1, hc1, h1⟩ := iter ent adm hb hbS hbh hKS eqS h
    obtain ⟨w, A2, g2, q2, h2, -⟩ := exitRun ent adm h1 (by omega)
    refine ⟨w, A1 ++ A2, n1 + 1, cs1 ++ [], g1.trans g2,
      fun y hy => (List.mem_append.mp hy).elim (q1 y) (q2 y), by omega, ?_, ?_⟩
    · intro c hc; rw [List.append_nil] at hc; exact hc1 c hc
    · rw [spineFold, if_pos (by omega)]; exact h2
  | succ j ih =>
    intro lo d k acc u hd h
    obtain ⟨v, A1, n1, cs1, g1, q1, hn1, hc1, h1⟩ := iter ent adm hb hbS hbh hKS eqS h
    obtain ⟨w, A2, g2, q2, h2, -⟩ := nextRun ent adm h.inv (by omega) h1 rfl
    obtain ⟨x, A3, n3, cs3, g3, q3, hn3, hc3, h3⟩ := ih _ _ _ _ w (by omega) h2
    refine ⟨x, A1 ++ (A2 ++ A3), n1 + (6 + n3), cs1 ++ ([] ++ cs3), g1.trans (g2.trans g3),
      fun y hy => ?_, ?_, ?_, ?_⟩
    · rcases List.mem_append.mp hy with hy | hy
      · exact q1 y hy
      · rcases List.mem_append.mp hy with hy | hy
        · exact q2 y hy
        · exact q3 y hy
    · have : (j + 1 + 1) * (19 + KS + ssz_hash_pair.steps) =
          (j + 1) * (19 + KS + ssz_hash_pair.steps) + (19 + KS + ssz_hash_pair.steps) := by ring
      omega
    · intro c hc
      rcases List.mem_append.mp hc with hc | hc
      · exact hc1 c hc
      · rw [List.nil_append] at hc; exact hc3 c hc
    · rw [spineFold, if_neg (by omega)]; exact h3

set_option maxHeartbeats 3200000 in
/-- **The entry of the second loop**: the four zero stores into `out`, from the first loop's exit. -/
theorem entryF (ent : entry m a) (adm : Adm b e m a) (hb : 144 ≤ b) {lo d k : Nat} {u : CPU}
    (h : AtE b e m a lo d k u) (hd0 : dp m a ≤ d) :
    ∃ v A, Seg e.base e.cpu.mem u 0 v 0 A 4 [] ∧ (∀ x ∈ A, Q b e m a x) ∧ AtF b e m a lo d k zeroNode v ∧
      (∀ p, ¬Within a.out 32 p → v.mem.read8 p = u.mem.read8 p) := by
  have F := facts ent adm
  have oF := F.oF
  have o8 := F.oA
  have big : 144 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have hI : FoldInv (leafF m a) (cnt m a) lo d k zeroNode := by
    obtain ⟨hd, hlo, hlt⟩ := h.inv
    have hle := last_le F.cntLt h.inv h.last
    rw [hd, hlo]
    rw [hlo] at hlt
    exact fold_init _ hlt hle
  have e0 : (ofN a.out + 0x0 : Addr) = ofN (a.out + 0) := by rw [Nat.add_zero]; exact addZ _
  have e8 : (ofN a.out + 0x8 : Addr) = ofN (a.out + 8) := by rw [BitVec.ofNat_add]; rfl
  have e16 : (ofN a.out + 0x10 : Addr) = ofN (a.out + 16) := by rw [BitVec.ofNat_add]; rfl
  have e24 : (ofN a.out + 0x18 : Addr) = ofN (a.out + 24) := by rw [BitVec.ofNat_add]; rfl
  have wp : ∀ {x : Nat}, (∀ i < 8, writable m a (ofN x + ofN i)) → u.mem.canWrite (ofN x) 8 = true :=
    fun hx => by rw [Ssz.RISCV64.Bytes.canWrite_of_auth h.mem.auth]; exact wr_perm adm hx
  have B0 : RQ Tr e.base u (Q b e m a) 0x6e0 [] (vF e m a lo d) 0x6e0 [] (vF e m a lo d) [] 0 :=
    ⟨Run.refl _ _ _, fun x hx => absurd hx List.not_mem_nil⟩
  have C := (((B0.trans
    (q2 hf' (storeZ at_60 (by imgP) (by decide) rfl (by rw [e0]; exact al8 (by omega) (by omega))
      (by rw [e0]; exact wp (out_wr ent (o := 0) (by omega)))) (by rw [e0]; exact wr_q (out_wr ent (o := 0) (by omega))))).trans
    (q2 hf' (storeZ at_64 (by imgP) (by decide) rfl (by rw [e8]; exact al8 (by omega) (by omega))
      (by rw [e8]; exact wp (out_wr ent (o := 8) (by omega)))) (by rw [e8]; exact wr_q (out_wr ent (o := 8) (by omega))))).trans
    (q2 hf' (storeZ at_68 (by imgP) (by decide) rfl (by rw [e16]; exact al8 (by omega) (by omega))
      (by rw [e16]; exact wp (out_wr ent (o := 16) (by omega)))) (by rw [e16]; exact wr_q (out_wr ent (o := 16) (by omega))))).trans
    (q2 hf' (storeZ at_6c (by imgP) (by decide) rfl (by rw [e24]; exact al8 (by omega) (by omega))
      (by rw [e24]; exact wp (out_wr ent (o := 24) (by omega)))) (by rw [e24]; exact wr_q (out_wr ent (o := 24) (by omega))))
  have st0 : St Tr e.base u 0x6e0 [] (vF e m a lo d) u := stOf h.pc (vF_holds h.regs h.s3 h.s4)
  obtain ⟨s, g, st⟩ := C.1 (placed_of_chg adm h.mem.auth h.mem.chg) u st0
  have hm : s.mem = writes u.mem [(ofN a.out + 0x0, 0), (ofN a.out + 0x8, 0), (ofN a.out + 0x10, 0),
      (ofN a.out + 0x18, 0)] := by
    rw [st.mem]
    simp only [List.nil_append, List.append_assoc, List.singleton_append, List.cons_append]
  have hW : ∀ w ∈ [(ofN a.out + 0x0, (0 : Addr)), (ofN a.out + 0x8, 0), (ofN a.out + 0x10, 0), (ofN a.out + 0x18, 0)],
      ∀ i < 8, Within a.out 32 (w.1 + ofN i) := by
    intro w hw i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · rw [e0]; exact out_in ent (o := 0) (by omega) i hi
    · rw [e8]; exact out_in ent (o := 8) (by omega) i hi
    · rw [e16]; exact out_in ent (o := 16) (by omega) i hi
    · rw [e24]; exact out_in ent (o := 24) (by omega) i hi
  have M2 := memOk_out ent adm hb h.mem hW (by rw [← hm]; exact LocalCallL.Auth.trans h.mem.auth st.auth)
  rw [← hm] at M2
  refine ⟨s, _, Seg.lift h.mem.auth g, C.2, ⟨st.pc,
    Regs8.ofSt (l := [(19, ofN lo), (20, ofN d)]) st (by decide) (by decide) h.regs,
    st.known 19 _ rfl, st.known 20 _ rfl, M2, hI, ?_, hd0, F.d2⟩, fun p hp => by
      rw [hm]; exact writes_read8_keep (fun w hw j hj he => hp (he ▸ hW w hw j hj))⟩
  rw [hm, ← zero_root]
  exact rootAt_mixin_writes' u.mem [] (x := a.out) (len := 0) oF (by omega) (addZ _) rfl rfl rfl

end

end Ssz.RISCV64.ssz_progressive_root
