import SszProofs.X86_64.ssz_decode_value.PathA4

/-! Group (a) on x86-64, part 5: the type checks of the leaf (offsets 176 to 223).

- `JLeaf3`: the continuation at 223 (the checks passed: no `NOT_A_BIT`, no `PADDING_BITS`).
- `Setup.pa_leaf_types`: `JLeaf2` from `JLeaf3`: a `Boolean` byte above 1 is refused (182 to 185,
  `NOT_A_BIT`); a `BitVector` whose length is not a multiple of 8 and whose last byte has a set
  bit at or above `length mod 8` is refused (193 to 217, `PADDING_BITS`). -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

/-- The registers the leaf keeps from 176 to 223. -/
structure LRegs (m : Bytes) (a : Args) (u : Cpu) : Prop where
  r14 : u.regs.get .r14 = nv (slotRef m a).p
  rsi : u.regs.get .rsi = nv (pos m a)
  rdi : u.regs.get .rdi = nv (pos m a + (nd m a).sszSize)
  rdx : u.regs.get .rdx = nv (nd m a).sszSize

theorem LRegs.eq {m : Bytes} {a : Args} {u s : Cpu} (l : LRegs m a u) (hs : s.regs = u.regs) : LRegs m a s :=
  ⟨by rw [hs]; exact l.r14, by rw [hs]; exact l.rsi, by rw [hs]; exact l.rdi, by rw [hs]; exact l.rdx⟩

theorem LRegs.set {m : Bytes} {a : Args} {u s : Cpu} (l : LRegs m a u) {dst : GPR} {v : Val}
    (hs : s.regs = u.regs.set dst v) (hd : dst ≠ GPR.r14 ∧ dst ≠ GPR.rsi ∧ dst ≠ GPR.rdi ∧ dst ≠ GPR.rdx) :
    LRegs m a s :=
  ⟨by rw [hs, Regs.get_set_ne _ _ _ _ hd.1]; exact l.r14, by rw [hs, Regs.get_set_ne _ _ _ _ hd.2.1]; exact l.rsi,
    by rw [hs, Regs.get_set_ne _ _ _ _ hd.2.2.1]; exact l.rdi, by rw [hs, Regs.get_set_ne _ _ _ _ hd.2.2.2]; exact l.rdx⟩

/-- 223: the checks of the leaf passed. -/
def JLeaf3 (SB : Bytes → Args → Nat) (e : Env) (m : Bytes) (a : Args) : Prop :=
  ∀ u n, Reach e m a u n → n ≤ 80 → Core e m a u → u.rip = pcOf dv e.link 223 →
    (slotRef m a).form = formPlace → (nd m a).sszSize ≠ 0 → (nd m a).kind ≠ kindContainer →
    (nd m a).kind ≠ kindVector → scope m a = (nd m a).sszSize → pos m a + (nd m a).sszSize ≤ endAddr m a →
    ¬((nd m a).kind = kindBoolean ∧ 1 < (byteAt m (pos m a)).toNat) →
    ¬((nd m a).kind = kindBitVector ∧ (nd m a).length % 8 ≠ 0 ∧
      (byteAt m (pos m a + (nd m a).sszSize - 1)).toNat >>> ((nd m a).length % 8) ≠ 0) →
    LRegs m a u → CurAt e m a u (st0 m a) → Fin SB e m a

theorem pa_m8 (y : Nat) : y &&& 255 = y % 256 := by
  have := Nat.and_two_pow_sub_one_eq_mod y 8
  simpa using this

theorem pa_zx8 (b : BitVec 8) : b.setWidth 64 = nv b.toNat := by
  apply BitVec.eq_of_toNat_eq
  have := b.isLt
  rw [BitVec.toNat_setWidth, toNat_ofNat_lt (by omega)]
  exact Nat.mod_eq_of_lt (by omega)

theorem pa_shr_val {x k : Nat} (hx : x < 256) :
    ((nv x &&& Size.d.mask &&& Size.d.mask) >>> k) &&& Size.d.mask = nv (x >>> k) := by
  have hx32 : x < 2 ^ 32 := by omega
  have hs : x >>> k ≤ x := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
  rw [pa_mask_nv hx32, pa_mask_nv hx32]
  apply BitVec.eq_of_toNat_eq
  have h2 : Size.d.mask.toNat = 4294967295 := rfl
  simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, h2, pa_m32,
    Nat.mod_eq_of_lt (by omega : x < 2 ^ 64)]
  generalize x >>> k = y at hs ⊢
  omega

theorem pa_nvb {x : Nat} (hx : x < 256) : nv x &&& Size.b.mask &&& Size.d.mask = nv x := by
  apply BitVec.eq_of_toNat_eq
  have h1 : Size.b.mask.toNat = 255 := rfl
  have h2 : Size.d.mask.toNat = 4294967295 := rfl
  simp only [BitVec.toNat_and, BitVec.toNat_ofNat, h1, h2, pa_m8, pa_m32]
  omega

theorem pa_byte_lt (m : Bytes) (x : Nat) : (byteAt m x).toNat < 256 := (byteAt m x).toBitVec.isLt

theorem pa_nv_zero {x : Nat} (hx : x < 2 ^ 64) : decide (nv x = 0) = decide (x = 0) :=
  decide_eq_decide.mpr (nv_eq_lit hx (show 0 < 2 ^ 64 by decide))

namespace Machine
variable (s : Cpu) (len : Nat)

theorem accessOf_shrCl : accessOf ⟨.shift .shr .d (.reg .rax) .cl, len⟩ s = [] := by
  simp [accessOf, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, extraAccesses]

end Machine

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- A byte of the encoding at a label (memory unchanged since a state with `CurAt`). -/
theorem pa_enc_read {u s : Cpu} {st : DState} (cur : CurAt e m a u st) (hm : s.mem = u.mem) {x : Nat}
    (h1 : pos m a ≤ x) (h2 : x < endAddr m a) (hE : endAddr m a < 2 ^ 64) :
    s.mem.readSize .b (nv x) = nv (byteAt m x).toNat := by
  have hw : Within (pos m a) (endAddr m a - pos m a) (nv x) := by
    unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
  rw [pa_readb, hm, h.enc_byte cur _ hw, pa_zx8]
  rfl

theorem pa_enc_allowed {x : Nat} (h1 : pos m a ≤ x) (h2 : x < endAddr m a) (hE : endAddr m a < 2 ^ 64) :
    Allowed m a false (nv x) := by
  have hw : Within (pos m a) (endAddr m a - pos m a) (nv x) := by
    unfold Within; rw [toNat_ofNat_lt (by omega)]; omega
  exact allowed_rd (Or.inl (Or.inr (Or.inr (Or.inr hw))))

set_option maxHeartbeats 8000000 in
theorem pa_leaf_types {SB : Bytes → Args → Nat} (big : ∀ m a, 2 ^ 72 ≤ SB m a) (j3 : JLeaf3 SB e m a) :
    JLeaf2 SB e m a := by
  intro u n R hn core pc hpl hz hk9 hk7 hsc hfit r14 rsi rdi rdx rcx cur
  have he := h.entry
  have pe : pos m a ≤ endAddr m a := he.2.2.2.2.2.2.1
  have hP64 : pos m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have hE64 : endAddr m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have hz64 : (nd m a).sszSize < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have hk64 := kind_lt m a
  have hL64 : (nd m a).length < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have hbig := big m a
  have hi := Ssz.Proofs.Reference.DecodeEntry3.nodeIndex_lt_of_entry m a he
  have hnself := node_self he
  have hwalk : walk m a = decFinish (slotRef m a)
      (decLeaf m (nd m a) (slotRef m a).p (scope m a) (endAddr m a) (st0 m a)) := by
    rw [walk_step]; exact pa_step_leaf hpl hz hk9 hk7
  have hszpos : 0 < (nd m a).sszSize := Nat.pos_of_ne_zero hz
  have LR : LRegs m a u := ⟨r14, rsi, rdi, rdx⟩
  have st176 := cmpRegImm_step u core.fr.live .rcx 0x2#64 4
  have hacc176 : accessOf i176 u = [] := Machine.accessOf_binRegImm u 4 .cmp .q .rcx 0x2#64
  -- the two refusal helpers
  have noScope : ¬ ((nd m a).sszSize ≠ (nd m a).sszSize) := fun hh => hh rfl
  by_cases hb : (nd m a).kind = kindBoolean
  · ---------------------------------------------------------------- Boolean
    have hb2 : (nd m a).kind = 2 := hb
    obtain ⟨tr1, s1, P1, C1, m1, g1, rp1⟩ := h.pa_cj_fall core i176_l pc rfl rfl hacc176 st176 i180_l
      (by rw [rcx, pa_ne_cmp hk64 (by decide : 2 < 2 ^ 64), hb2]; decide)
    have R1 := R.append P1
    have l1 := C1.fr.live
    have rsi1 : s1.regs.get .rsi = nv (pos m a) := by rw [g1]; exact rsi
    have hread : s1.mem.readSize .b (nv (pos m a)) = nv (byteAt m (pos m a)).toNat :=
      h.pa_enc_read cur m1 (Nat.le_refl _) (by omega) hE64
    have st182 := pa_cmpMIb_step s1 l1 .rsi 0x0#64 0x1#64 3
    have haddr : s1.regs.get .rsi + 0x0#64 = nv (pos m a) := by rw [rsi1]; bv_omega
    have safe182 : SafeAcc e (Allowed m a) (accessOf i182 s1) := by
      rw [show accessOf i182 s1 = _ from Machine.accessOf_cmpMIb s1 3 .rsi 0x0#64 0x1#64]
      intro acc hacc i hi'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
      subst hacc
      right; right
      simp only at hi' ⊢
      have : i = 0 := by omega
      subst this
      rw [haddr, show nv (pos m a) + BitVec.ofNat 64 0 = nv (pos m a) by bv_omega]
      exact h.pa_enc_allowed (Nat.le_refl _) (by omega) hE64
    have hcA : Cc.a.eval (Flags.sub .b (s1.mem.readSize .b (s1.regs.get .rsi + 0x0#64)) (0x1#64 &&& Size.b.mask)
        s1.flags) = decide (1 < (byteAt m (pos m a)).toNat) := by
      rw [haddr, hread, pa_a_sub_b _ _ _ (by rw [toNat_ofNat_lt (by have := pa_byte_lt m (pos m a); omega)]; exact pa_byte_lt m (pos m a)) (by decide)]
      have : (0x1#64 &&& Size.b.mask).toNat = 1 := rfl
      rw [this, toNat_ofNat_lt (by have := pa_byte_lt m (pos m a); omega)]
    by_cases hbad : 1 < (byteAt m (pos m a)).toNat
    · obtain ⟨tr2, s2, P2, C2, m2, g2, rp2⟩ := h.pa_cjs_taken C1 i182_l rp1 rfl rfl safe182 st182 i185_l 2042
        (by decide) (by rw [offset_eq]; rfl) (by rw [hcA]; exact decide_eq_true hbad)
      have hwk : walk m a = .error Ssz.Status.NOT_A_BIT := by
        rw [hwalk]; unfold decLeaf
        rw [if_neg (fun hh => hh hsc),
          if_neg (show ¬ (endAddr m a < (st0 m a).pos + (nd m a).sszSize) by show ¬ (endAddr m a < pos m a + _); omega),
          if_pos (show (nd m a).kind = kindBoolean ∧ 1 < (byteAt m (st0 m a).pos).toNat from ⟨hb, hbad⟩)]
        rfl
      exact h.pa_refuse ((R1.append P2)) (by omega) C2.fr (c := Ssz.Status.NOT_A_BIT) (v := 0x10#64)
        (d := 0x52#64) (by decide) i2042_l i2047_l (by decide) (by rw [offset_eq]; rfl) rp2
        (by rw [m2, m1]; exact cur.keepM (pa_meas_of_err he hwk)) hwk
    · obtain ⟨tr2, s2, P2, C2, m2, g2, rp2⟩ := h.pa_cjs_fall C1 i182_l rp1 rfl rfl safe182 st182 i185_l
        (by rw [hcA]; exact decide_eq_false hbad)
      have R2 := R1.append P2
      obtain ⟨tr3, s3, P3, C3, m3, g3, rp3⟩ := h.pa_jmp C2 i191_l rp2 223 (by decide) (by rw [offset_eq]; rfl)
      exact j3 s3 _ (R2.append P3) (by omega) C3 rp3 hpl hz hk9 hk7 hsc hfit (fun hh => hbad hh.2)
        (fun hh => by rw [hb2] at hh; exact absurd hh.1 (by decide))
        ((LR.eq g1).eq (g2.trans (by rfl)) |>.eq g3)
        (CurAt.same cur (by rw [m3, m2, m1]))
  · ---------------------------------------------------------------- not Boolean
    have hb2 : ¬ (nd m a).kind = 2 := hb
    obtain ⟨tr1, s1, P1, C1, m1, g1, rp1⟩ := h.pa_cj_taken core i176_l pc rfl rfl hacc176 st176 i180_l 193
      (by decide) (by rw [offset_eq]; rfl)
      (by rw [rcx, pa_ne_cmp hk64 (by decide : 2 < 2 ^ 64), decide_eq_false hb2]; rfl)
    have R1 := R.append P1
    have l1 := C1.fr.live
    have rcx1 : s1.regs.get .rcx = nv (nd m a).kind := by rw [g1]; exact rcx
    have st193 := cmpRegImm_step s1 l1 .rcx 0x5#64 4
    have hacc193 : accessOf i193 s1 = [] := Machine.accessOf_binRegImm s1 4 .cmp .q .rcx 0x5#64
    by_cases hv : (nd m a).kind = kindBitVector
    swap
    · have hv2 : ¬ (nd m a).kind = 5 := hv
      obtain ⟨tr2, s2, P2, C2, m2, g2, rp2⟩ := h.pa_cj_taken C1 i193_l rp1 rfl rfl hacc193 st193 i197_l 223
        (by decide) (by rw [offset_eq]; rfl)
        (by rw [rcx1, pa_ne_cmp hk64 (by decide : 5 < 2 ^ 64), decide_eq_false hv2]; rfl)
      exact j3 s2 _ (R1.append P2) (by omega) C2 rp2 hpl hz hk9 hk7 hsc hfit (fun hh => hb hh.1)
        (fun hh => hv hh.1) ((LR.eq g1).eq g2) (CurAt.same cur (by rw [m2, m1]))
    have hv2 : (nd m a).kind = 5 := hv
    obtain ⟨tr2, s2, P2, C2, m2, g2, rp2⟩ := h.pa_cj_fall C1 i193_l rp1 rfl rfl hacc193 st193 i197_l
      (by rw [rcx1, pa_ne_cmp hk64 (by decide : 5 < 2 ^ 64), hv2]; decide)
    have R2 := R1.append P2
    have mm2 : s2.mem = u.mem := by rw [m2, m1]
    -- 199: rcx := length
    obtain ⟨tr3, s3, P3, C3, m3, rp3, g3⟩ := h.pa_load (X := (D m a).nodeAddr (nodeIndex m a)) (k := 8)
      (V := (nd m a).length) C2 i199_l rp2 (by decide) (by rw [g2, g1, core.r12, hnself])
      (fun i hi' => h.pa_node_allowed 8 (by omega) i hi') (by rw [mm2]; exact h.pa_node_read core cur 8 (by omega))
    have R3 := R2.append P3
    have l3 := C3.fr.live
    have LR3 : LRegs m a s3 := ((LR.eq g1).eq g2).set g3 (by decide)
    have rcx3 : s3.regs.get .rcx = nv (nd m a).length := by rw [g3]; exact Regs.get_set_same _ _ _
    have mm3 : s3.mem = u.mem := by rw [m3, mm2]
    -- 204: and ecx, 7
    have st204 := Ssz.X86_64.MerkleSteps.andRId_step s3 l3 .rcx 0x7#64 3
    obtain ⟨tr4, s4, P4, C4, m4, rp4, g4, hs4⟩ := h.pa_regstep C3 i204_l rp3 rfl rfl
      (Machine.accessOf_binRegImm s3 3 .and .d .rcx 0x7#64) (len := 3) (dst := .rcx) (by decide)
      (v := nv ((nd m a).length % 8))
      (by rw [st204]; show s3.regs.set .rcx (s3.regs.get .rcx &&& Size.d.mask &&& (0x7#64 &&& Size.d.mask) &&&
            Size.d.mask &&& Size.d.mask) = _
          rw [rcx3, pa_and7])
      (by rw [st204]; show s3.rip + _ = _; rw [rp3, pcOf_next]) (by rw [st204]) (by rw [st204]; exact l3)
    have R4 := R3.append P4
    have l4 := C4.fr.live
    have LR4 : LRegs m a s4 := LR3.set g4 (by decide)
    have mm4 : s4.mem = u.mem := by rw [m4, mm3]
    have hcE : Cc.e.eval s4.flags = decide ((nd m a).length % 8 = 0) := by
      rw [hs4, st204]
      show Cc.e.eval (Flags.logic .d (s3.regs.get .rcx &&& Size.d.mask &&& (0x7#64 &&& Size.d.mask) &&&
        Size.d.mask) _ s3.flags) = _
      rw [pa_e_logic_d, rcx3, pa_and7, pa_nv_zero (by omega)]
    by_cases hL8 : (nd m a).length % 8 = 0
    · obtain ⟨tr5, s5, P5, C5, m5, g5, rp5⟩ := h.pa_jcc_taken C4 i207_l rp4 223 (by decide)
        (by rw [offset_eq]; rfl) (by rw [hcE]; exact decide_eq_true hL8)
      exact j3 s5 _ (R4.append P5) (by omega) C5 rp5 hpl hz hk9 hk7 hsc hfit (fun hh => hb hh.1)
        (fun hh => hh.2.1 hL8) (LR4.eq g5) (CurAt.same cur (by rw [m5, mm4]))
    obtain ⟨tr5, s5, P5, C5, m5, g5, rp5⟩ := h.pa_jcc_fall C4 i207_l rp4 (by rw [hcE]; exact decide_eq_false hL8)
    have R5 := R4.append P5
    have l5 := C5.fr.live
    have LR5 : LRegs m a s5 := LR4.eq g5
    have mm5 : s5.mem = u.mem := by rw [m5, mm4]
    have rcx5 : s5.regs.get .rcx = nv ((nd m a).length % 8) := by rw [g5, g4]; exact Regs.get_set_same _ _ _
    -- 209: eax := byte at rdi - 1
    have hlast : pos m a + (nd m a).sszSize - 1 < endAddr m a := by omega
    have haddr209 : s5.regs.get .rdi + 0xffffffffffffffff#64 = nv (pos m a + (nd m a).sszSize - 1) := by
      rw [LR5.rdi]; bv_omega
    have st209 := pa_movzxb_step s5 l5 .rdi 0xffffffffffffffff#64 4
    have hread209 : s5.mem.readSize .b (nv (pos m a + (nd m a).sszSize - 1)) =
        nv (byteAt m (pos m a + (nd m a).sszSize - 1)).toNat :=
      h.pa_enc_read cur mm5 (by omega) hlast hE64
    obtain ⟨tr6, p6, C6⟩ := h.pa_gstep C5 i209_l rp5 rfl rfl (by
        rw [show accessOf i209 s5 = _ from Machine.accessOf_movzxb s5 4 .rdi 0xffffffffffffffff#64]
        intro acc hacc i hi'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hacc
        subst hacc
        right; right
        simp only at hi' ⊢
        have : i = 0 := by omega
        subst this
        rw [haddr209, show nv (pos m a + (nd m a).sszSize - 1) + BitVec.ofNat 64 0 = nv (pos m a + (nd m a).sszSize - 1)
          by bv_omega]
        exact h.pa_enc_allowed (by omega) hlast hE64)
      (by rw [st209]) (by rw [st209]; exact l5)
      (by intro g hg; rw [st209]; exact pa_hg (dst := .rax) (by decide) g hg)
    generalize hs6 : X86.step i209 s5 = s6 at p6 C6 st209
    have R6 := R5.append p6
    have l6 := C6.fr.live
    have m6 : s6.mem = s5.mem := by rw [st209]
    have rp6 : s6.rip = pcOf dv e.link 213 := by rw [st209]; show s5.rip + _ = _; rw [rp5, pcOf_next]
    have hbyte : (byteAt m (pos m a + (nd m a).sszSize - 1)).toNat < 256 := pa_byte_lt _ _
    have g6 : s6.regs = s5.regs.set .rax (nv (byteAt m (pos m a + (nd m a).sszSize - 1)).toNat) := by
      rw [st209]
      show s5.regs.set .rax (s5.mem.readSize .b (s5.regs.get .rdi + 0xffffffffffffffff#64) &&& Size.b.mask &&&
        Size.d.mask) = _
      rw [haddr209, hread209, pa_nvb hbyte]
    have LR6 : LRegs m a s6 := LR5.set g6 (by decide)
    have rax6 : s6.regs.get .rax = nv (byteAt m (pos m a + (nd m a).sszSize - 1)).toNat := by
      rw [g6]; exact Regs.get_set_same _ _ _
    have rcx6 : s6.regs.get .rcx = nv ((nd m a).length % 8) := by
      rw [g6, Regs.get_set_ne _ _ _ _ (by decide)]; exact rcx5
    -- 213: shr %cl, %eax
    have hk0 : 0 < (nd m a).length % 8 := Nat.pos_of_ne_zero hL8
    have hk8 : (nd m a).length % 8 < 8 := Nat.mod_lt _ (by omega)
    obtain ⟨hr7, hrip7, hm7, hl7⟩ := pa_shrClD_step s6 l6 2 ((nd m a).length % 8) hk0 hk8 rcx6
    obtain ⟨tr7, p7, C7⟩ := h.pa_gstep C6 i213_l rp6 rfl rfl
      (by rw [show accessOf i213 s6 = [] from Machine.accessOf_shrCl s6 2]; exact safeAcc_nil _ _) hm7 hl7
      (by intro g hg; rw [hr7]; exact pa_hg (dst := .rax) (by decide) g hg)
    generalize hs7 : X86.step i213 s6 = s7 at p7 C7 hr7 hrip7 hm7 hl7
    have R7 := R6.append p7
    have rax7 : s7.regs.get .rax =
        nv ((byteAt m (pos m a + (nd m a).sszSize - 1)).toNat >>> ((nd m a).length % 8)) := by
      rw [hr7, Regs.get_set_same, rax6, pa_shr_val hbyte]
    have LR7 : LRegs m a s7 := LR6.set hr7 (by decide)
    have mm7 : s7.mem = u.mem := by rw [hm7, m6, mm5]
    -- 215: test %eax, %eax; 217: jne 2049
    have st215 := pa_testD_step s7 hl7 2
    have y32 : (byteAt m (pos m a + (nd m a).sszSize - 1)).toNat >>> ((nd m a).length % 8) < 2 ^ 32 := by
      have : (byteAt m (pos m a + (nd m a).sszSize - 1)).toNat >>> ((nd m a).length % 8) ≤
          (byteAt m (pos m a + (nd m a).sszSize - 1)).toNat := by
        rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_le_self _ _
      omega
    have hcN : Cc.ne.eval (Flags.logic .d (s7.regs.get .rax &&& Size.d.mask &&& Size.d.mask)
        (s7.oracle.bits s7.oracle.cursor) s7.flags) =
        !decide ((byteAt m (pos m a + (nd m a).sszSize - 1)).toNat >>> ((nd m a).length % 8) = 0) := by
      rw [pa_ne_logic_d, rax7, pa_mask_nv y32, pa_mask_nv y32, pa_mask_nv y32, pa_nv_zero (by omega)]
    by_cases hbp : (byteAt m (pos m a + (nd m a).sszSize - 1)).toNat >>> ((nd m a).length % 8) = 0
    · obtain ⟨tr8, s8, P8, C8, m8, g8, rp8⟩ := h.pa_cj_fall C7 i215_l (by rw [hrip7, rp6, pcOf_next]) rfl rfl
        (Machine.accessOf_binRegReg s7 2 .test .d .rax .rax) st215 i217_l (by rw [hcN, hbp]; rfl)
      exact j3 s8 _ (R7.append P8) (by omega) C8 rp8 hpl hz hk9 hk7 hsc hfit (fun hh => hb hh.1)
        (fun hh => hh.2.2 hbp) (LR7.eq g8) (CurAt.same cur (by rw [m8, mm7]))
    · obtain ⟨tr8, s8, P8, C8, m8, g8, rp8⟩ := h.pa_cj_taken C7 i215_l (by rw [hrip7, rp6, pcOf_next]) rfl rfl
        (Machine.accessOf_binRegReg s7 2 .test .d .rax .rax) st215 i217_l 2049 (by decide)
        (by rw [offset_eq]; rfl) (by rw [hcN, decide_eq_false hbp]; rfl)
      have hwk : walk m a = .error Ssz.Status.PADDING_BITS := by
        rw [hwalk]; unfold decLeaf
        rw [if_neg (fun hh => hh hsc),
          if_neg (show ¬ (endAddr m a < (st0 m a).pos + (nd m a).sszSize) by show ¬ (endAddr m a < pos m a + _); omega),
          if_neg (show ¬((nd m a).kind = kindBoolean ∧ 1 < (byteAt m (st0 m a).pos).toNat) from fun hh => hb hh.1),
          if_pos (show (nd m a).kind = kindBitVector ∧ (nd m a).length % 8 ≠ 0 ∧
            (byteAt m ((st0 m a).pos + (nd m a).sszSize - 1)).toNat >>> ((nd m a).length % 8) ≠ 0 from
            ⟨hv, hL8, hbp⟩)]
        rfl
      exact h.pa_refuse (R7.append P8) (by omega) C8.fr (c := Ssz.Status.PADDING_BITS) (v := 0xf#64)
        (d := 0x4b#64) (by decide) i2049_l i2054_l (by decide) (by rw [offset_eq]; rfl) rp8
        (by rw [m8, mm7]; exact cur.keepM (pa_meas_of_err he hwk)) hwk

end Setup

end Ssz.X86_64.ssz_decode_value
