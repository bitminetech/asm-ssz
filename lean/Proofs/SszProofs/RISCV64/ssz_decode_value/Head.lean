import SszProofs.RISCV64.ssz_decode_value.Ref

/-! The head of a call: ENTER 96 (0x1540..0x1558) and the setup (0x1558..0x1582), from the
entry state to the body start with `Frm` and the entry walk state (`head`).

The memory of the head (`HM`): every byte outside the stack as at entry, the saved
registers, and the frame words stored so far. -/

namespace Ssz.RISCV64.ssz_decode_value

open Crypto.RISCV64
open Ssz.Contract.DecodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.ssz_encode_value.E (Regs St Run)
open Ssz.RISCV64.ssz_decode_value.Listed
open Ssz.RISCV64.FrameMacros (slot savedReg enterAcc enterWrites InTop)

local notation "ofN" => BitVec.ofNat 64

set_option maxRecDepth 100000

/-- The entry view: the registers ENTER stores, s0, s11 and the arguments. -/
def viewIn (C : Call) : Regs := MerkleRec.regsOf
  [(2, sp0 C), (1, C.e.cpu.reg 1), (9, C.e.cpu.reg 9), (18, C.e.cpu.reg 18), (19, C.e.cpu.reg 19),
    (20, C.e.cpu.reg 20), (21, C.e.cpu.reg 21), (22, C.e.cpu.reg 22), (23, C.e.cpu.reg 23), (24, C.e.cpu.reg 24),
    (25, C.e.cpu.reg 25), (26, C.e.cpu.reg 26), (8, C.e.cpu.reg 8), (27, C.e.cpu.reg 27),
    (10, ofN C.a.ctx), (11, ofN C.a.node), (12, ofN C.a.slot), (13, ofN C.a.cursor)]

/-- The memory of the head. -/
def HM (C : Call) (l : List (Nat × Addr)) (mem : Memory) : Prop :=
  (∀ p, ¬Machine.stack C.B C.e p → mem.read8 p = C.m p) ∧
  (∀ k < 11, mem.read64 (slot (sp0 C) k) = C.e.cpu.reg (savedReg k)) ∧
  (∀ jv ∈ l, mem.read64 (sp1 C + ofN jv.1) = jv.2)

theorem listed_enter : ∀ k, k < 11 → localAt (0x1540 + 2 + 2 * k) =
    some (.base (.scalar ⟨.store .double (savedReg k) 2 (BitVec.ofNat 64 (192 - 96 + 8 * k)), 2⟩)) := by
  intro k hk
  match k, hk with
  | 0, _ => exact at_2
  | 1, _ => exact at_4
  | 2, _ => exact at_6
  | 3, _ => exact at_8
  | 4, _ => exact at_a
  | 5, _ => exact at_c
  | 6, _ => exact at_e
  | 7, _ => exact at_10
  | 8, _ => exact at_12
  | 9, _ => exact at_14
  | 10, _ => exact at_16

theorem sub_add_cancel' (a x : Addr) : a + x - a = x := by
  rw [BitVec.add_comm, BitVec.add_sub_cancel]

section
variable {C : Call} (g : Good C)
include g

/-- The entry state meets the entry view. -/
theorem Good.viewIn : ∀ x v, viewIn C x = some v → C.e.cpu.reg x = v := by
  have r10 : C.e.cpu.reg (BitVec.ofNat 5 10) = ofN C.a.ctx := g.adm.argRegs 0 (by simp [args])
  have r11 : C.e.cpu.reg (BitVec.ofNat 5 11) = ofN C.a.node := g.adm.argRegs 1 (by simp [args])
  have r12 : C.e.cpu.reg (BitVec.ofNat 5 12) = ofN C.a.slot := g.adm.argRegs 2 (by simp [args])
  have r13 : C.e.cpu.reg (BitVec.ofNat 5 13) = ofN C.a.cursor := g.adm.argRegs 3 (by simp [args])
  intro x v hx
  have h := MerkleRec.regsOf_weaken (R := fun x => some (C.e.cpu.reg x)) ?_ x v hx
  · simpa using h
  · simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    refine ⟨⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
      ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
      ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩,
      ⟨by decide, congrArg some r10⟩, ⟨by decide, congrArg some r11⟩, ⟨by decide, congrArg some r12⟩,
      ⟨by decide, congrArg some r13⟩⟩

theorem Good.pc0 : C.e.cpu.pc = C.e.base + ofN 0x1540 := g.adm.pc

theorem Good.notTop {p : Addr} (h : ¬Machine.stack C.B C.e p) : ¬InTop (sp0 C) p := by
  intro ht; apply h
  have := g.frameB; unfold frameBytes at this
  unfold InTop at ht; unfold Machine.stack; unfold sp0 at ht; omega

/-- `HM` keeps a word with no stack byte. -/
theorem HM.read {l : List (Nat × Addr)} {mem : Memory} (H : HM C l mem) {q : Addr}
    (h : ∀ i < 8, ¬Machine.stack C.B C.e (q + ofN i)) : mem.read64 q = C.e.cpu.mem.read64 q :=
  Ssz.RISCV64.Bytes.read64_eq _ _ _ fun i hi => by rw [H.1 _ (h i hi), g.adm.memory]

/-- A store to frame word `k` (below the saved registers, above the words stored so far). -/
theorem HM.store {l : List (Nat × Addr)} {mem : Memory} (H : HM C l mem) {k : Nat} (hk : k + 8 ≤ 96)
    (hap : ∀ jv ∈ l, jv.1 + 8 ≤ k) (v : Addr) : HM C ((k, v) :: l) (mem.write64 (sp1 C + ofN k) v) := by
  have hS : ∀ i < 8, Machine.stack C.B C.e (sp1 C + ofN k + ofN i) := fun i hi => g.slotStack (by omega) hi
  have big := g.spBig
  have e1 : ∀ j, j < 192 → (sp1 C + ofN j - sp1 C).toNat = j := fun j hj => by
    rw [sub_add_cancel', toNat_ofN_small (by omega)]
  refine ⟨fun p hp => ?_, fun j hj => ?_, fun jv hjv => ?_⟩
  · rw [read8_away mem hS hp]; exact H.1 p hp
  · rw [read64_away (X := fun q => ¬InTop (sp0 C) q) mem ?_ ?_]
    · exact H.2.1 j hj
    · intro i hi ht
      unfold InTop at ht
      rw [show sp1 C + ofN k + ofN i = sp1 C + ofN (k + i) by rw [BitVec.add_assoc, ← BitVec.ofNat_add]] at ht
      have e := sub_frame (sp0 C) (j := k + i) (by omega)
      unfold sp1 at ht; unfold sp0 at e ht; rw [e, toNat_ofN_small (by omega)] at ht; omega
    · intro i hi hn
      exact hn (FrameMacros.slot_top _ (by omega) hi (by omega))
  · simp only [List.mem_cons] at hjv
    rcases hjv with rfl | hjv
    · exact Ssz.RISCV64.Bytes.read64_write64 _ _ _
    · rw [read64_away (X := fun q => k ≤ (q - sp1 C).toNat ∧ (q - sp1 C).toNat < k + 8) mem ?_ ?_]
      · exact H.2.2 jv hjv
      · intro i hi
        beta_reduce
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, e1 _ (by omega)]; omega
      · intro i hi
        have := hap jv hjv
        beta_reduce
        rw [BitVec.add_assoc, ← BitVec.ofNat_add, e1 _ (by omega)]; omega

theorem Good.curNS {k : Nat} (hk : k + 8 ≤ 16) : ∀ i < 8, ¬Machine.stack C.B C.e (cur C + ofN k + ofN i) :=
  fun i hi hs => g.notW_stack hs (g.curW hk hi)

theorem Good.roNS {q : Addr} (h : RO8 C q) : ∀ i < 8, ¬Machine.stack C.B C.e (q + ofN i) :=
  fun i hi => g.roStack (h i hi)

/-- The end of the head: `Frm` and the entry walk state. -/
theorem HM.fin {mem : Memory} {f p n ps : Addr}
    (H : HM C [(56, f), (48, p), (40, n), (32, ps)] mem)
    (hf : f = C.e.cpu.mem.read64 (ofN C.a.slot + ofN 16)) (hp : p = C.e.cpu.mem.read64 (ofN C.a.slot))
    (hn : n = C.e.cpu.mem.read64 (cur C + ofN 8)) (hps : ps = C.e.cpu.mem.read64 (cur C)) :
    Frm C mem ∧ Cur C (st0 C) mem := by
  obtain ⟨H1, H2, H3⟩ := H
  have c0 : ∀ i < 8, ¬Machine.stack C.B C.e (cur C + ofN i) := by
    intro i hi; have := g.curNS (k := 0) (by decide) i hi; rwa [BitVec.add_zero] at this
  refine ⟨⟨fun q hq => Or.inl ?_, H2, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, fun _ q x h => ?_, fun _ x _ => rfl, fun _ q hq _ _ => H1 q hq⟩⟩
  · by_contra hs; exact hq (H1 q hs)
  · rw [H3 (32, ps) (by simp), hps]
  · rw [H3 (40, n) (by simp), hn]
  · rw [H3 (48, p) (by simp), hp]
  · rw [H3 (56, f) (by simp), hf]
  · have e1 := HM.read g (l := [(56, f), (48, p), (40, n), (32, ps)]) ⟨H1, H2, H3⟩ c0
    have e2 := ContractBridge.u64At_read64 C.m C.e.cpu.mem g.adm.memory C.a.cursor
    show mem.read64 (cur C) = ofN (u64At C.m C.a.cursor)
    rw [e1, e2, BitVec.ofNat_toNat, BitVec.setWidth_eq]; rfl
  · have e1 := HM.read g (l := [(56, f), (48, p), (40, n), (32, ps)]) ⟨H1, H2, H3⟩ (g.curNS (k := 8) (by decide))
    have e2 := ContractBridge.u64At_read64 C.m C.e.cpu.mem g.adm.memory (C.a.cursor + 8)
    show mem.read64 (cur C + ofN 8) = ofN (u64At C.m (C.a.cursor + 8))
    rw [e1, e2, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.ofNat_add]; rfl
  · simp [st0, Ssz.Proofs.Reference.DecodeWalk.lastStore] at h

end

/-! ## One-instruction blocks -/

section
variable {C : Call}

theorem RunC.cons {N N1 N2 : Nat} {R R1 R2 : Regs} {M M1 M2 : Memory → Prop} {k : Nat}
    (h1 : RunC C N R M N1 R1 M1 1) (h2 : RunC C N1 R1 M1 N2 R2 M2 k) : RunC C N R M N2 R2 M2 (k + 1) :=
  (h1.trans h2).le (by omega)

theorem RunC.f1 {N N' k : Nat} {R R' : Regs} {M M' : Memory → Prop}
    (h : Run C.e.base C.e.cpu.mem N R M N' R' M' [.fetch (C.e.base + ofN N) k] 1 []) : RunC C N R M N' R' M' 1 :=
  RunC.ofRun h (fun x hx => by simp only [List.mem_singleton] at hx; subst hx; exact Footprint.ok_fetch _ _)
    (le_refl _)

theorem RunC.f2 {N N' k : Nat} {R R' : Regs} {M M' : Memory → Prop} {a : Access}
    (h : Run C.e.base C.e.cpu.mem N R M N' R' M' [.fetch (C.e.base + ofN N) k, a] 1 []) (q : Q C a) :
    RunC C N R M N' R' M' 1 :=
  RunC.ofRun h (fun x hx => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · exact Footprint.ok_fetch _ _
    · exact q) (le_refl _)

/-- x0 reads 0: a run from a view with x0 known is a run from the view. -/
theorem RunC.zero {N N' k : Nat} {R R' : Regs} {M M' : Memory → Prop}
    (h : RunC C N (Function.update R 0 (some 0)) M N' R' M' k) : RunC C N R M N' R' M' k := by
  obtain ⟨A, n, cs, hn, hc, hq, hr⟩ := h
  refine ⟨A, n, cs, hn, hc, hq, fun pl s st => hr pl s ⟨st.pc, st.auth, fun x v hx => ?_, st.mem⟩⟩
  by_cases x0 : x = 0
  · subst x0
    simp only [Function.update_self, Option.some.injEq] at hx
    rw [← hx]; exact reg_zero _
  · rw [Function.update_of_ne x0] at hx; exact st.known x v hx

end

/-! ## ENTER and the setup -/

section
variable {C : Call} (g : Good C)
include g

/-- ENTER 96: 0x1540 → 0x1558. -/
theorem enterC : RunC C 0x1540 (viewIn C) (fun mem => mem = C.e.cpu.mem) 0x1558
    (Function.update (viewIn C) 2 (some (sp1 C))) (HM C []) 12 := by
  refine ⟨enterAcc C.e.base 0x1540 (sp0 C), 12, [], le_refl _, fun x hx => by simp at hx, ?_, ?_⟩
  · intro x hx
    simp only [enterAcc, List.mem_cons, List.mem_flatMap, List.mem_range'_1] at hx
    rcases hx with rfl | ⟨k, hk, hx⟩
    · exact Footprint.ok_fetch _ _
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact Footprint.ok_fetch _ _
      · exact Footprint.ok_write _ _ fun i hi hs _ =>
          absurd (g.slotTopStack (by omega) (by simpa [Width.bytes] using hi)) hs
  · intro pl s st
    have s2 : s.reg 2 = sp0 C := st.known 2 _ rfl
    have sv : ∀ k, k < 11 → s.reg (savedReg k) = C.e.cpu.reg (savedReg k) := by
      intro k hk
      match k, hk with
      | 0, _ => exact st.known 1 _ rfl
      | 1, _ => exact st.known 9 _ rfl
      | 2, _ => exact st.known 18 _ rfl
      | 3, _ => exact st.known 19 _ rfl
      | 4, _ => exact st.known 20 _ rfl
      | 5, _ => exact st.known 21 _ rfl
      | 6, _ => exact st.known 22 _ rfl
      | 7, _ => exact st.known 23 _ rfl
      | 8, _ => exact st.known 24 _ rfl
      | 9, _ => exact st.known 25 _ rfl
      | 10, _ => exact st.known 26 _ rfl
    have big := g.spBig
    have hf := g.frameB; unfold frameBytes at hf
    have canW : ∀ j, 0 < j → j ≤ 96 → C.e.cpu.mem.canWrite (s.reg 2 - ofN j) 1 = true := by
      intro j h0 hj
      apply (g.adm.stackPerm _ _).2
      unfold Machine.stack
      have e : C.e.cpu.reg 2 - (s.reg 2 - ofN j) = ofN j := by
        rw [s2]
        apply BitVec.eq_of_toNat_eq
        have := (C.e.cpu.reg 2).isLt
        unfold sp0
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      rw [e, toNat_ofN_small (by omega)]
      omega
    obtain ⟨t, sg, pt, t2, tx, tm⟩ := FrameMacros.enter (N := 0x1540) (F := 192) 0 pl st.auth st.pc
      (by have := span_ge; omega) (by decide) (by decide) (by decide) (by rw [s2]; omega)
      (by rw [s2]; exact g.spAl) at_0 listed_enter canW
    rw [s2] at sg
    refine ⟨t, sg, ⟨by rw [pt], sg.auth, ?_, ?_⟩⟩
    · intro x v hx
      by_cases x2 : x = 2
      · subst x2
        simp only [Function.update_self, Option.some.injEq] at hx
        rw [t2, s2, ← hx]; rfl
      · rw [Function.update_of_ne x2] at hx
        rw [tx x x2]; exact st.known x v hx
    · rw [tm, st.mem]
      refine ⟨fun p hp => ?_, fun k hk => ?_, fun jv h => by simp at h⟩
      · rw [FrameMacros.enter_read8 _ _ (by rw [s2]; omega) p (by rw [s2]; exact g.notTop hp), g.adm.memory]
      · have := FrameMacros.enter_read64 C.e.cpu.mem s (by rw [s2]; omega) hk
        rw [s2, sv k hk] at this; exact this

end

end Ssz.RISCV64.ssz_decode_value
