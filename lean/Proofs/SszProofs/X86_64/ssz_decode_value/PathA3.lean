import SszProofs.X86_64.ssz_decode_value.PathA2

/-! Group (a) on x86-64, part 3: the dispatch at 74 to 141.

- `JLeaf SB`: the continuation at 143 (the fixed size leaf: place, `ssz_size` not 0, not a
  container, not a vector).
- `Setup.pa_dispatch`: `J74` from `J244`, `J381`, `J824`, and `JLeaf`. -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt PartAt)
open Ssz.X86_64.ssz_get_generalized_index (e_sub ne_sub e_logic ne_logic)
open Crypto.ARM64.Imported (DataAccess)

/-- 143: the fixed size leaf (place, `ssz_size ≠ 0`, not a container, not a vector). -/
def JLeaf (SB : Bytes → Args → Nat) (e : Env) (m : Bytes) (a : Args) : Prop :=
  ∀ u n, Reach e m a u n → n ≤ 48 → Core e m a u → u.rip = pcOf dv e.link 143 →
    (slotRef m a).form = formPlace → (nd m a).sszSize ≠ 0 → (nd m a).kind ≠ kindContainer →
    (nd m a).kind ≠ kindVector → u.regs.get .r14 = nv (slotRef m a).p → u.regs.get .rbp = nv (scope m a) →
    u.regs.get .rdx = nv (nd m a).sszSize → u.regs.get .rcx = nv (nd m a).kind → CurAt e m a u (st0 m a) →
    Fin SB e m a

theorem pa_e_cmp {x k : Nat} (hx : x < 2 ^ 64) (hk : k < 2 ^ 64) (f : Flags) :
    Cc.e.eval (Flags.sub .q (nv x) (nv k) f) = decide (x = k) := by
  rw [e_sub]; exact decide_eq_decide.mpr (nv_eq_lit hx hk)

theorem pa_ne_cmp {x k : Nat} (hx : x < 2 ^ 64) (hk : k < 2 ^ 64) (f : Flags) :
    Cc.ne.eval (Flags.sub .q (nv x) (nv k) f) = !decide (x = k) := by
  rw [ne_sub]; exact congrArg Bool.not (decide_eq_decide.mpr (nv_eq_lit hx hk))

theorem pa_e_test {x : Nat} (hx : x < 2 ^ 64) (af : Bool) (f : Flags) :
    Cc.e.eval (Flags.logic .q (nv x) af f) = decide (x = 0) := by
  rw [e_logic]; exact decide_eq_decide.mpr (nv_eq_lit hx (show 0 < 2 ^ 64 by decide))

theorem pa_ne_test {x : Nat} (hx : x < 2 ^ 64) (af : Bool) (f : Flags) :
    Cc.ne.eval (Flags.logic .q (nv x) af f) = !decide (x = 0) := by
  rw [ne_logic]; exact congrArg Bool.not (decide_eq_decide.mpr (nv_eq_lit hx (show 0 < 2 ^ 64 by decide)))

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem pa_jmp {u : Cpu} (hc : Core e m a u) {j len : Nat} {d : Val}
    (ok : listed dv j [⟨.jmp (.rel d), len⟩] = true) (pc : u.rip = pcOf dv e.link j) (T : Nat) (hT : T < 2164)
    (tgt : BitVec.ofNat 64 (dv.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (dv.offset + T)) :
    ∃ tr s, DPiece e m a u s tr 1 ∧ Core e m a s ∧ s.mem = u.mem ∧ s.regs = u.regs ∧ s.rip = pcOf dv e.link T := by
  have p := jmp_piece (m := m) (a := a) j d len ok T hT tgt u pc hc.fr.live hc.fr.text
    (by rw [hc.fr.rsp]; exact h.dsp) h.adm.valid
  exact ⟨_, _, p, Core.same hc rfl hc.fr.live (by rw [p.run.df]; exact hc.fr.df) rfl rfl rfl rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
theorem pa_dispatch {SB : Bytes → Args → Nat} (j244 : J244 SB e m a) (j381 : J381 SB e m a)
    (j824 : J824 SB e m a) (jl : JLeaf SB e m a) : J74 SB e m a := by
  intro u n R hn core pc r14 r15 rbp rax rcx cur
  have he := h.entry
  have hf64 := form_lt m a
  have hk64 := kind_lt m a
  have hvf64 : (nd m a).valueFixed < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have hz64 : (nd m a).sszSize < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have hi := Ssz.Proofs.Reference.DecodeEntry3.nodeIndex_lt_of_entry m a he
  have hnself := node_self he
  have hp64 : (slotRef m a).p < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have st74 := Ssz.X86_64.ssz_get_generalized_index.testRR_step u core.fr.live .rax 3
  have hacc74 : accessOf i74 u = [] := Machine.accessOf_binRegReg u 3 .test .q .rax .rax
  by_cases hpl : (slotRef m a).form = formPlace
  · ---------------------------------------------------------------- place
    obtain ⟨tr1, s1, P1, C1, m1, g1, rp1⟩ := h.pa_cj_taken core i74_l pc rfl rfl hacc74 st74 i77_l 113 (by decide)
      (by rw [offset_eq]; rfl) (by rw [rax, pa_e_test hf64, hpl]; decide)
    have R1 := R.append P1
    -- 113: rdx := ssz_size
    obtain ⟨tr2, s2, P2, C2, m2, rp2, g2⟩ := h.pa_load (X := (D m a).nodeAddr (nodeIndex m a)) (k := 24)
      (V := (nd m a).sszSize) C1 i113_l rp1 (by decide) (by rw [g1, core.r12, hnself])
      (fun i hi' => h.pa_node_allowed 24 (by omega) i hi') (by rw [m1]; exact h.pa_node_read core cur 24 (by omega))
    have R2 := R1.append P2
    have rdx2 : s2.regs.get .rdx = nv (nd m a).sszSize := by rw [g2]; exact Regs.get_set_same _ _ _
    have g2' : ∀ g, g ≠ GPR.rdx → s2.regs.get g = u.regs.get g := fun g hg => by
      rw [g2, Regs.get_set_ne _ _ _ _ (Ne.symm hg), g1]
    have l2 := C2.fr.live
    have st118 := Ssz.X86_64.ssz_get_generalized_index.testRR_step s2 l2 .rdx 3
    have hacc118 : accessOf i118 s2 = [] := Machine.accessOf_binRegReg s2 3 .test .q .rdx .rdx
    by_cases hz : (nd m a).sszSize = 0
    · obtain ⟨tr3, s3, P3, C3, m3, g3, rp3⟩ := h.pa_cj_taken C2 i118_l rp2 rfl rfl hacc118 st118 i121_l 387
        (by decide) (by rw [offset_eq]; rfl) (by rw [rdx2, pa_e_test hz64]; exact decide_eq_true hz)
      exact j381 s3 _ (slotRef m a).p (slotRef m a).b (st0 m a) (R2.append P3) (by omega) C3 rp3
        (Or.inr ⟨hpl, hz, rfl, rfl, rfl⟩) (by rw [g3, g2' _ (by decide)]; exact r14)
        (by rw [g3, g2' _ (by decide)]; exact r15) (by rw [g3, g2' _ (by decide)]; exact rbp)
        (CurAt.same cur (by rw [m3, m2, m1]))
    · obtain ⟨tr3, s3, P3, C3, m3, g3, rp3⟩ := h.pa_cj_fall C2 i118_l rp2 rfl rfl hacc118 st118 i121_l
        (by rw [rdx2, pa_e_test hz64]; exact decide_eq_false hz)
      have R3 := R2.append P3
      have l3 := C3.fr.live
      have rcx3 : s3.regs.get .rcx = nv (nd m a).kind := by rw [g3, g2' _ (by decide)]; exact rcx
      have mm3 : s3.mem = u.mem := by rw [m3, m2, m1]
      have gg3 : ∀ g, g ≠ GPR.rdx → s3.regs.get g = u.regs.get g := fun g hg => by rw [g3]; exact g2' g hg
      have st127 := cmpRegImm_step s3 l3 .rcx 0x9#64 4
      have hacc127 : accessOf i127 s3 = [] := Machine.accessOf_binRegImm s3 4 .cmp .q .rcx 0x9#64
      by_cases hk9 : (nd m a).kind = kindContainer
      · obtain ⟨tr4, s4, P4, C4, m4, g4, rp4⟩ := h.pa_cj_taken C3 i127_l rp3 rfl rfl hacc127 st127 i131_l 842
          (by decide) (by rw [offset_eq]; rfl)
          (by rw [rcx3, pa_e_cmp hk64 (by decide : 9 < 2 ^ 64)]; exact decide_eq_true hk9)
        exact j824 s4 _ (slotRef m a).p (st0 m a) (R3.append P4) (by omega) C4 rp4
          ⟨hk9, rfl, Or.inr ⟨hpl, hz, rfl⟩⟩ (by rw [g4]; exact (gg3 _ (by decide)).trans r14)
          (by rw [g4]; exact (gg3 _ (by decide)).trans rbp) (CurAt.same cur (by rw [m4, mm3]))
      · obtain ⟨tr4, s4, P4, C4, m4, g4, rp4⟩ := h.pa_cj_fall C3 i127_l rp3 rfl rfl hacc127 st127 i131_l
          (by rw [rcx3, pa_e_cmp hk64 (by decide : 9 < 2 ^ 64)]; exact decide_eq_false hk9)
        have R4 := R3.append P4
        have l4 := C4.fr.live
        have rcx4 : s4.regs.get .rcx = nv (nd m a).kind := by rw [g4]; exact rcx3
        have mm4 : s4.mem = u.mem := by rw [m4, mm3]
        have gg4 : ∀ g, g ≠ GPR.rdx → s4.regs.get g = u.regs.get g := fun g hg => by rw [g4]; exact gg3 g hg
        have st137 := cmpRegImm_step s4 l4 .rcx 0x7#64 4
        have hacc137 : accessOf i137 s4 = [] := Machine.accessOf_binRegImm s4 4 .cmp .q .rcx 0x7#64
        by_cases hk7 : (nd m a).kind = kindVector
        · obtain ⟨tr5, s5, P5, C5, m5, g5, rp5⟩ := h.pa_cj_taken C4 i137_l rp4 rfl rfl hacc137 st137 i141_l 250
            (by decide) (by rw [offset_eq]; rfl)
            (by rw [rcx4, pa_e_cmp hk64 (by decide : 7 < 2 ^ 64)]; exact decide_eq_true hk7)
          exact j244 s5 _ (R4.append P5) (by omega) C5 rp5 hpl hz hk7 (by rw [g5]; exact (gg4 _ (by decide)).trans r14)
            (by rw [g5]; exact (gg4 _ (by decide)).trans r15) (by rw [g5]; exact (gg4 _ (by decide)).trans rbp)
            (by rw [g5, g4, g3]; exact rdx2)
            (CurAt.same cur (by rw [m5, mm4]))
        · obtain ⟨tr5, s5, P5, C5, m5, g5, rp5⟩ := h.pa_cj_fall C4 i137_l rp4 rfl rfl hacc137 st137 i141_l
            (by rw [rcx4, pa_e_cmp hk64 (by decide : 7 < 2 ^ 64)]; exact decide_eq_false hk7)
          exact jl s5 _ (R4.append P5) (by omega) C5 rp5 hpl hz hk9 hk7
            (by rw [g5]; exact (gg4 _ (by decide)).trans r14) (by rw [g5]; exact (gg4 _ (by decide)).trans rbp)
            (by rw [g5, g4, g3]; exact rdx2) (by rw [g5]; exact rcx4) (CurAt.same cur (by rw [m5, mm4]))
  · ---------------------------------------------------------------- nested or top
    obtain ⟨tr1, s1, P1, C1, m1, g1, rp1⟩ := h.pa_cj_fall core i74_l pc rfl rfl hacc74 st74 i77_l
      (by rw [rax, pa_e_test hf64]; exact decide_eq_false hpl)
    have R1 := R.append P1
    -- 79: rax := value_fixed
    obtain ⟨tr2, s2, P2, C2, m2, rp2, g2⟩ := h.pa_load (X := (D m a).nodeAddr (nodeIndex m a)) (k := 48)
      (V := (nd m a).valueFixed) C1 i79_l rp1 (by decide) (by rw [g1, core.r12, hnself])
      (fun i hi' => h.pa_node_allowed 48 (by omega) i hi') (by rw [m1]; exact h.pa_node_read core cur 48 (by omega))
    have R2 := R1.append P2
    have l2 := C2.fr.live
    have rax2 : s2.regs.get .rax = nv (nd m a).valueFixed := by rw [g2]; exact Regs.get_set_same _ _ _
    have r14s2 : s2.regs.get .r14 = nv (slotRef m a).p := by
      rw [g2, Regs.get_set_ne _ _ _ _ (by decide), g1]; exact r14
    -- 84: rax := rax + r14
    have st84 := Ssz.X86_64.ssz_get_generalized_index.addRR_step s2 l2 .rax .r14 3
    obtain ⟨tr3, s3, P3, C3, m3, rp3, g3, -⟩ := h.pa_regstep C2 i84_l rp2 rfl rfl
      (Machine.accessOf_binRegReg s2 3 .add .q .rax .r14) (len := 3) (dst := .rax) (by decide)
      (v := nv ((slotRef m a).p + (nd m a).valueFixed))
      (by rw [st84]; show s2.regs.set .rax (s2.regs.get .rax + s2.regs.get .r14) = _
          rw [rax2, r14s2, ← BitVec.ofNat_add, Nat.add_comm])
      (by rw [st84]; show s2.rip + _ = _; rw [rp2, pcOf_next]) (by rw [st84]) (by rw [st84]; exact l2)
    have R3 := R2.append P3
    have rax3 : s3.regs.get .rax = nv ((slotRef m a).p + (nd m a).valueFixed) := by
      rw [g3]; exact Regs.get_set_same _ _ _
    have mm3 : s3.mem = u.mem := by rw [m3, m2, m1]
    -- 87: cursor.next := rax
    obtain ⟨tr4, s4, P4, C4, rp4, g4, m4⟩ := h.pa_store_cur (d := 8) C3 (Or.inr rfl) i87_l rp3
    have R4 := R3.append P4
    have cur4 : CurAt e m a s4 { st0 m a with next := (slotRef m a).p + (nd m a).valueFixed } :=
      h.pa_cur_next cur (by rw [m4, mm3, rax3])
    have l4 := C4.fr.live
    have gg4 : ∀ g, g ≠ GPR.rax → s4.regs.get g = u.regs.get g := fun g hg => by
      rw [g4, g3, Regs.get_set_ne _ _ _ _ (Ne.symm hg), g2, Regs.get_set_ne _ _ _ _ (Ne.symm hg), g1]
    have rcx4 : s4.regs.get .rcx = nv (nd m a).kind := by rw [gg4 _ (by decide)]; exact rcx
    have mm4 : s4.mem = s3.mem.writeSize .q (nv (a.cursor + 8)) (nv ((slotRef m a).p + (nd m a).valueFixed)) := by
      rw [m4, rax3]
    have st91 := cmpRegImm_step s4 l4 .rcx 0x9#64 4
    have hacc91 : accessOf i91 s4 = [] := Machine.accessOf_binRegImm s4 4 .cmp .q .rcx 0x9#64
    by_cases hk9 : (nd m a).kind = kindContainer
    · obtain ⟨tr5, s5, P5, C5, m5, g5, rp5⟩ := h.pa_cj_taken C4 i91_l rp4 rfl rfl hacc91 st91 i95_l 842
        (by decide) (by rw [offset_eq]; rfl)
        (by rw [rcx4, pa_e_cmp hk64 (by decide : 9 < 2 ^ 64)]; exact decide_eq_true hk9)
      exact j824 s5 _ (slotRef m a).p { st0 m a with next := (slotRef m a).p + (nd m a).valueFixed }
        (R4.append P5) (by omega) C5 rp5 ⟨hk9, rfl, Or.inl ⟨hpl, rfl⟩⟩
        (by rw [g5, gg4 _ (by decide)]; exact r14) (by rw [g5, gg4 _ (by decide)]; exact rbp)
        (CurAt.same cur4 m5)
    · obtain ⟨tr5, s5, P5, C5, m5, g5, rp5⟩ := h.pa_cj_fall C4 i91_l rp4 rfl rfl hacc91 st91 i95_l
        (by rw [rcx4, pa_e_cmp hk64 (by decide : 9 < 2 ^ 64)]; exact decide_eq_false hk9)
      have R5 := R4.append P5
      have l5 := C5.fr.live
      have r14s5 : s5.regs.get .r14 = nv (slotRef m a).p := by rw [g5, gg4 _ (by decide)]; exact r14
      -- 101: r15 := r14
      have st101 := movReg_step s5 l5 .r15 .r14 3
      obtain ⟨tr6, s6, P6, C6, m6, rp6, g6, -⟩ := h.pa_regstep C5 i101_l rp5 rfl rfl
        (Machine.accessOf_movReg s5 3 .r15 .r14) (len := 3) (dst := .r15) (by decide) (v := nv (slotRef m a).p)
        (by rw [st101]; show s5.regs.set .r15 (s5.regs.get .r14) = _; rw [r14s5])
        (by rw [st101]; show s5.rip + _ = _; rw [rp5, pcOf_next]) (by rw [st101]) (by rw [st101]; exact l5)
      have R6 := R5.append P6
      have l6 := C6.fr.live
      have r14s6 : s6.regs.get .r14 = nv (slotRef m a).p := by
        rw [g6, Regs.get_set_ne _ _ _ _ (by decide)]; exact r14s5
      -- 104: r14 := r14 + 8
      have st104 := Ssz.X86_64.addRI_step s6 l6 .r14 0x8#64 4
      obtain ⟨tr7, s7, P7, C7, m7, rp7, g7, -⟩ := h.pa_regstep C6 i104_l rp6 rfl rfl
        (Machine.accessOf_binRegImm s6 4 .add .q .r14 0x8#64) (len := 4) (dst := .r14) (by decide)
        (v := nv ((slotRef m a).p + 8))
        (by rw [st104]; show s6.regs.set .r14 (s6.regs.get .r14 + 0x8#64) = _; rw [r14s6, ← BitVec.ofNat_add])
        (by rw [st104]; show s6.rip + _ = _; rw [rp6, pcOf_next]) (by rw [st104]) (by rw [st104]; exact l6)
      have R7 := R6.append P7
      -- 108: jmp 387
      obtain ⟨tr8, s8, P8, C8, m8, g8, rp8⟩ := h.pa_jmp C7 i108_l rp7 387 (by decide) (by rw [offset_eq]; rfl)
      have mmm : s8.mem = s4.mem := by rw [m8, m7, m6, m5]
      exact j381 s8 _ ((slotRef m a).p + 8) (slotRef m a).p { st0 m a with next := (slotRef m a).p + (nd m a).valueFixed }
        (R7.append P8) (by omega) C8 rp8 (Or.inl ⟨hpl, hk9, rfl, rfl, rfl⟩)
        (by rw [g8, g7]; exact Regs.get_set_same _ _ _)
        (by rw [g8, g7, Regs.get_set_ne _ _ _ _ (by decide), g6]; exact Regs.get_set_same _ _ _)
        (by rw [g8, g7, Regs.get_set_ne _ _ _ _ (by decide), g6, Regs.get_set_ne _ _ _ _ (by decide), g5,
              gg4 _ (by decide)]; exact rbp)
        (CurAt.same cur4 mmm)

end Setup

end Ssz.X86_64.ssz_decode_value
