import SszProofs.X86_64.ssz_decode_value.PathA3

/-! Group (a) on x86-64, part 4: the head of the fixed size leaf (label 10, offsets 143 to 175).

- `pa_step_leaf`: the walk of a leaf call is `decLeaf`; `pa_meas_of_err`: a refusal of the
  walk is a measure mode call.
- `Setup.pa_cjs_taken`, `Setup.pa_cjs_fall`: a flag-setting instruction that reads memory and the
  conditional jump after it; `Setup.pa_jcc_taken`, `Setup.pa_jcc_fall`: a lone conditional jump.
- `JLeaf2`: the continuation at 176 (`scope = ssz_size`, `pos + ssz_size ≤ ctx.end`; RSI =
  `pos`, RDI = `pos + ssz_size`, RDX = `ssz_size`, RCX = the kind).
- `Setup.pa_leaf_head`: `JLeaf` from `JLeaf2`: the `SCOPE` refusal (143 to 146) and the hardened
  `TRUNCATED` check (152 to 166: `end - pos` against `ssz_size`, then the sum). -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Crypto.ARM64.Imported (DataAccess)

theorem pa_step_leaf {D : Descriptor} {mm : Bytes} {c : DecChild} {en i : Nat} {s : SlotRef} {sc : Nat} {st : DState}
    (hpl : s.form = formPlace) (hz : (nodeRec D i).sszSize ≠ 0) (hk9 : (nodeRec D i).kind ≠ kindContainer)
    (hk7 : (nodeRec D i).kind ≠ kindVector) :
    decStep D mm c en i s sc st = decFinish s (decLeaf mm (nodeRec D i) s.p sc en st) := by
  unfold decStep; dsimp only
  rw [if_neg (fun h => h hpl), if_neg hz, if_neg hk9, if_neg hk7]

theorem pa_meas_of_err {m : Bytes} {a : Args} (he : entry m a) {c : Nat} (hwk : walk m a = .error c) :
    writes m a = false := by
  cases hw : writes m a
  · rfl
  · exfalso
    obtain ⟨r, hr, _⟩ := Ssz.Proofs.Reference.DecodeEntry3.walk_of_write m a he hw
    rw [walk_eq, hr] at hwk
    cases hwk

theorem pa_nv_sub {x y : Nat} (hxy : y ≤ x) (hx : x < 2 ^ 64) : nv x - nv y = nv (x - y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, toNat_ofNat_lt hx, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
  omega

theorem pa_lea_val (x y : Nat) : nv x + nv y * 1 + 0x0#64 = nv (x + y) := by
  bv_omega

theorem pa_b_cmp {x k : Nat} (hx : x < 2 ^ 64) (hk : k < 2 ^ 64) (f : Flags) :
    Cc.b.eval (Flags.sub .q (nv x) (nv k) f) = decide (x < k) := by
  rw [pa_b_sub, toNat_ofNat_lt hx, toNat_ofNat_lt hk]

/-- 176: after the `SCOPE` and `TRUNCATED` checks of the leaf. -/
def JLeaf2 (SB : Bytes → Args → Nat) (e : Env) (m : Bytes) (a : Args) : Prop :=
  ∀ u n, Reach e m a u n → n ≤ 56 → Core e m a u → u.rip = pcOf dv e.link 176 →
    (slotRef m a).form = formPlace → (nd m a).sszSize ≠ 0 → (nd m a).kind ≠ kindContainer →
    (nd m a).kind ≠ kindVector → scope m a = (nd m a).sszSize → pos m a + (nd m a).sszSize ≤ endAddr m a →
    u.regs.get .r14 = nv (slotRef m a).p → u.regs.get .rsi = nv (pos m a) →
    u.regs.get .rdi = nv (pos m a + (nd m a).sszSize) → u.regs.get .rdx = nv (nd m a).sszSize →
    u.regs.get .rcx = nv (nd m a).kind → CurAt e m a u (st0 m a) → Fin SB e m a

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem pa_cjs_taken {u : Cpu} (hc : Core e m a u) {j len1 : Nat} {i1 : Instr} (ok1 : listed dv j [i1] = true)
    (pc : u.rip = pcOf dv e.link j) (hr1 : Crypto.X86_64.isReturn i1 = false) (hcl1 : isCall i1 = false)
    (safe : SafeAcc e (Allowed m a) (accessOf i1 u)) {F : Flags} {O : Oracle}
    (hs : X86.step i1 u = {u with rip := u.rip + BitVec.ofNat 64 len1, flags := F, oracle := O})
    {cc : Cc} {d : Val} {len2 : Nat} (ok2 : listed dv (j + len1) [⟨.jcc cc d, len2⟩] = true) (T : Nat)
    (hT : T < 2164)
    (tgt : BitVec.ofNat 64 (dv.offset + (j + len1)) + BitVec.ofNat 64 len2 + d = BitVec.ofNat 64 (dv.offset + T))
    (hcond : cc.eval F = true) :
    ∃ tr s, DPiece e m a u s tr 2 ∧ Core e m a s ∧ s.mem = u.mem ∧ s.regs = u.regs ∧
      s.rip = pcOf dv e.link T := by
  have hrip : (X86.step i1 u).rip = pcOf dv e.link (j + len1) := by
    rw [hs]; show u.rip + _ = _; rw [pc, pcOf_next]
  have hm : (X86.step i1 u).mem = u.mem := by rw [hs]
  have hrg : (X86.step i1 u).regs = u.regs := by rw [hs]
  have hl : (X86.step i1 u).ms = none := by rw [hs]; exact hc.fr.live
  have p1 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member j i1 ok1 u pc hc.fr.live
    hc.fr.text hr1 hcl1 safe (by rw [hc.fr.rsp]; exact h.dsp)
  have p2 := jcc_taken_piece (m := m) (a := a) (j + len1) cc d len2 ok2 T hT tgt (X86.step i1 u) hrip hl
    (by rw [hm]; exact hc.fr.text) (by rw [hs]; exact hcond) (by rw [hrg, hc.fr.rsp]; exact h.dsp) h.adm.valid
  have P := p1.append p2
  refine ⟨_, _, P, ?_, hm, hrg, rfl⟩
  exact Core.same hc hm hl (by rw [P.run.df]; exact hc.fr.df) (by show (X86.step i1 u).regs.get _ = _; rw [hrg])
    (by show (X86.step i1 u).regs.get _ = _; rw [hrg]) (by show (X86.step i1 u).regs.get _ = _; rw [hrg])
    (by show (X86.step i1 u).regs.get _ = _; rw [hrg])

theorem pa_cjs_fall {u : Cpu} (hc : Core e m a u) {j len1 : Nat} {i1 : Instr} (ok1 : listed dv j [i1] = true)
    (pc : u.rip = pcOf dv e.link j) (hr1 : Crypto.X86_64.isReturn i1 = false) (hcl1 : isCall i1 = false)
    (safe : SafeAcc e (Allowed m a) (accessOf i1 u)) {F : Flags} {O : Oracle}
    (hs : X86.step i1 u = {u with rip := u.rip + BitVec.ofNat 64 len1, flags := F, oracle := O})
    {cc : Cc} {d : Val} {len2 : Nat} (ok2 : listed dv (j + len1) [⟨.jcc cc d, len2⟩] = true)
    (hcond : cc.eval F = false) :
    ∃ tr s, DPiece e m a u s tr 2 ∧ Core e m a s ∧ s.mem = u.mem ∧ s.regs = u.regs ∧
      s.rip = pcOf dv e.link (j + len1 + len2) := by
  have hrip : (X86.step i1 u).rip = pcOf dv e.link (j + len1) := by
    rw [hs]; show u.rip + _ = _; rw [pc, pcOf_next]
  have hm : (X86.step i1 u).mem = u.mem := by rw [hs]
  have hrg : (X86.step i1 u).regs = u.regs := by rw [hs]
  have hl : (X86.step i1 u).ms = none := by rw [hs]; exact hc.fr.live
  have p1 := one_piece (N := e.bound) (Al := Allowed m a) (C := CallOk) dv member j i1 ok1 u pc hc.fr.live
    hc.fr.text hr1 hcl1 safe (by rw [hc.fr.rsp]; exact h.dsp)
  have p2 := jcc_fall_piece (m := m) (a := a) (j + len1) cc d len2 ok2 (X86.step i1 u) hrip hl
    (by rw [hm]; exact hc.fr.text) (by rw [hs]; exact hcond) (by rw [hrg, hc.fr.rsp]; exact h.dsp)
  have P := p1.append p2
  refine ⟨_, _, P, ?_, hm, hrg, rfl⟩
  exact Core.same hc hm hl (by rw [P.run.df]; exact hc.fr.df) (by show (X86.step i1 u).regs.get _ = _; rw [hrg])
    (by show (X86.step i1 u).regs.get _ = _; rw [hrg]) (by show (X86.step i1 u).regs.get _ = _; rw [hrg])
    (by show (X86.step i1 u).regs.get _ = _; rw [hrg])

theorem pa_jcc_taken {u : Cpu} (hc : Core e m a u) {j len : Nat} {cc : Cc} {d : Val}
    (ok : listed dv j [⟨.jcc cc d, len⟩] = true) (pc : u.rip = pcOf dv e.link j) (T : Nat) (hT : T < 2164)
    (tgt : BitVec.ofNat 64 (dv.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (dv.offset + T))
    (hcond : cc.eval u.flags = true) :
    ∃ tr s, DPiece e m a u s tr 1 ∧ Core e m a s ∧ s.mem = u.mem ∧ s.regs = u.regs ∧ s.rip = pcOf dv e.link T := by
  have p := jcc_taken_piece (m := m) (a := a) j cc d len ok T hT tgt u pc hc.fr.live hc.fr.text hcond
    (by rw [hc.fr.rsp]; exact h.dsp) h.adm.valid
  exact ⟨_, _, p, Core.same hc rfl hc.fr.live (by rw [p.run.df]; exact hc.fr.df) rfl rfl rfl rfl, rfl, rfl, rfl⟩

theorem pa_jcc_fall {u : Cpu} (hc : Core e m a u) {j len : Nat} {cc : Cc} {d : Val}
    (ok : listed dv j [⟨.jcc cc d, len⟩] = true) (pc : u.rip = pcOf dv e.link j)
    (hcond : cc.eval u.flags = false) :
    ∃ tr s, DPiece e m a u s tr 1 ∧ Core e m a s ∧ s.mem = u.mem ∧ s.regs = u.regs ∧
      s.rip = pcOf dv e.link (j + len) := by
  have p := jcc_fall_piece (m := m) (a := a) j cc d len ok u pc hc.fr.live hc.fr.text hcond
    (by rw [hc.fr.rsp]; exact h.dsp)
  exact ⟨_, _, p, Core.same hc rfl hc.fr.live (by rw [p.run.df]; exact hc.fr.df) rfl rfl rfl rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
theorem pa_leaf_head {SB : Bytes → Args → Nat} (big : ∀ m a, 2 ^ 72 ≤ SB m a) (j2 : JLeaf2 SB e m a) :
    JLeaf SB e m a := by
  intro u n R hn core pc hpl hz hk9 hk7 r14 rbp rdx rcx cur
  have he := h.entry
  have pe : pos m a ≤ endAddr m a := he.2.2.2.2.2.2.1
  have e56 : endAddr m a ≤ 2 ^ 56 := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h16, _⟩ := he; exact h16
  have hP64 : pos m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have hE64 : endAddr m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have hz64 : (nd m a).sszSize < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have hk64 := kind_lt m a
  have hsc64 : scope m a < 2 ^ 64 := Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _
  have hbig := big m a
  have hwalk : walk m a = decFinish (slotRef m a)
      (decLeaf m (nd m a) (slotRef m a).p (scope m a) (endAddr m a) (st0 m a)) := by
    rw [walk_step]; exact pa_step_leaf hpl hz hk9 hk7
  have st143 := cmpRegReg_step u core.fr.live .rbp .rdx 3
  have hacc143 : accessOf i143 u = [] := Machine.accessOf_binRegReg u 3 .cmp .q .rbp .rdx
  by_cases hsc : scope m a = (nd m a).sszSize
  swap
  · -- 146: SCOPE
    obtain ⟨tr1, s1, P1, C1, m1, g1, rp1⟩ := h.pa_cj_taken core i143_l pc rfl rfl hacc143 st143 i146_l 2028
      (by decide) (by rw [offset_eq]; rfl)
      (by rw [rbp, rdx, pa_ne_cmp hsc64 hz64, decide_eq_false hsc]; rfl)
    have hwk : walk m a = .error Ssz.Status.SCOPE := by
      rw [hwalk]; unfold decLeaf; rw [if_pos hsc]; rfl
    exact h.pa_refuse (R.append P1) (by omega) C1.fr (c := Ssz.Status.SCOPE) (v := 0x2#64) (d := 0x60#64)
      (by decide) i2028_l i2033_l (by decide) (by rw [offset_eq]; rfl) rp1
      (by rw [m1]; exact cur.keepM (pa_meas_of_err he hwk)) hwk
  obtain ⟨tr1, s1, P1, C1, m1, g1, rp1⟩ := h.pa_cj_fall core i143_l pc rfl rfl hacc143 st143 i146_l
    (by rw [rbp, rdx, pa_ne_cmp hsc64 hz64, hsc]; simp)
  have R1 := R.append P1
  -- 152: rsi := cursor.pos
  obtain ⟨tr2, s2, P2, C2, m2, rp2, g2⟩ := h.pa_load (X := a.cursor) (k := 0) (V := pos m a) (base := .r13)
    C1 i152_l rp1 (by decide) (by rw [g1, core.fr.r13]) (fun i hi' => h.pa_cur_allowed 0 (Or.inl rfl) i hi')
    (by rw [m1]; exact h.pa_cur_read cur)
  have R2 := R1.append P2
  -- 156: rdi := ctx.end
  obtain ⟨tr3, s3, P3, C3, m3, rp3, g3⟩ := h.pa_load (X := a.ctx) (k := 24) (V := endAddr m a) (base := .rbx)
    C2 i156_l rp2 (by decide) (by rw [g2, Regs.get_set_ne _ _ _ _ (by decide), g1]; exact core.rbx)
    (fun i hi' => h.pa_ctx_allowed 24 (by omega) i hi')
    (by rw [m2, m1]; exact h.pa_ctx_read cur 24 (by omega))
  have R3 := R2.append P3
  have l3 := C3.fr.live
  have rsi3 : s3.regs.get .rsi = nv (pos m a) := by
    rw [g3, Regs.get_set_ne _ _ _ _ (by decide), g2]; exact Regs.get_set_same _ _ _
  have rdi3 : s3.regs.get .rdi = nv (endAddr m a) := by rw [g3]; exact Regs.get_set_same _ _ _
  -- 160: rdi := rdi - rsi
  have st160 := subRR_step s3 l3 .rdi .rsi 3
  obtain ⟨tr4, s4, P4, C4, m4, rp4, g4, -⟩ := h.pa_regstep C3 i160_l rp3 rfl rfl
    (Machine.accessOf_binRegReg s3 3 .sub .q .rdi .rsi) (len := 3) (dst := .rdi) (by decide)
    (v := nv (endAddr m a - pos m a))
    (by rw [st160]; show s3.regs.set .rdi (s3.regs.get .rdi - s3.regs.get .rsi) = _
        rw [rdi3, rsi3, pa_nv_sub pe hE64])
    (by rw [st160]; show s3.rip + _ = _; rw [rp3, pcOf_next]) (by rw [st160]) (by rw [st160]; exact l3)
  have R4 := R3.append P4
  have l4 := C4.fr.live
  have rdi4 : s4.regs.get .rdi = nv (endAddr m a - pos m a) := by rw [g4]; exact Regs.get_set_same _ _ _
  have rdx4 : s4.regs.get .rdx = nv (nd m a).sszSize := by
    rw [g4, Regs.get_set_ne _ _ _ _ (by decide), g3, Regs.get_set_ne _ _ _ _ (by decide), g2,
      Regs.get_set_ne _ _ _ _ (by decide), g1]; exact rdx
  -- 163: cmp rdi, rdx; 166: jb 2035
  have st163 := cmpRegReg_step s4 l4 .rdi .rdx 3
  have hacc163 : accessOf i163 s4 = [] := Machine.accessOf_binRegReg s4 3 .cmp .q .rdi .rdx
  by_cases htr : endAddr m a - pos m a < (nd m a).sszSize
  · obtain ⟨tr5, s5, P5, C5, m5, g5, rp5⟩ := h.pa_cj_taken C4 i163_l rp4 rfl rfl hacc163 st163 i166_l 2035
      (by decide) (by rw [offset_eq]; rfl)
      (by rw [rdi4, rdx4, pa_b_cmp (by omega) hz64]; exact decide_eq_true htr)
    have hlt : endAddr m a < pos m a + (nd m a).sszSize :=
      (Ssz.Proofs.Reference.DecodeBounds2.cmp_left _ _ _ pe).mpr htr
    have hwk : walk m a = .error Ssz.Status.TRUNCATED := by
      rw [hwalk]; unfold decLeaf
      rw [if_neg (fun hh => hh hsc), if_pos (show endAddr m a < (st0 m a).pos + (nd m a).sszSize from hlt)]; rfl
    exact h.pa_refuse (((R3.append P4).append P5)) (by omega) C5.fr (c := Ssz.Status.TRUNCATED) (v := 0x5#64)
      (d := 0x59#64) (by decide) i2035_l i2040_l (by decide) (by rw [offset_eq]; rfl) rp5
      (by rw [m5, m4, m3, m2, m1]; exact cur.keepM (pa_meas_of_err he hwk)) hwk
  · obtain ⟨tr5, s5, P5, C5, m5, g5, rp5⟩ := h.pa_cj_fall C4 i163_l rp4 rfl rfl hacc163 st163 i166_l
      (by rw [rdi4, rdx4, pa_b_cmp (by omega) hz64]; exact decide_eq_false htr)
    have R5 := R4.append P5
    have l5 := C5.fr.live
    have hfit : pos m a + (nd m a).sszSize ≤ endAddr m a := by
      have := (Ssz.Proofs.Reference.DecodeBounds2.cmp_left _ _ _ pe).not.mpr htr; omega
    have rsi5 : s5.regs.get .rsi = nv (pos m a) := by rw [g5, g4, Regs.get_set_ne _ _ _ _ (by decide)]; exact rsi3
    have rdx5 : s5.regs.get .rdx = nv (nd m a).sszSize := by rw [g5]; exact rdx4
    -- 172: rdi := rsi + rdx
    have st172 := Ssz.X86_64.ssz_get_generalized_index.leaIdx_step s5 l5 .rdi .rsi .rdx 0x0#64 4
    have hacc172 : accessOf i172 s5 = [] :=
      Machine.accessOf_lea s5 4 .rdi {base := some .rsi, index := some .rdx, scale := Scale.s1, disp := 0x0#64}
    obtain ⟨tr6, s6, P6, C6, m6, rp6, g6, -⟩ := h.pa_regstep C5 i172_l rp5 rfl rfl hacc172
      (len := 4) (dst := .rdi) (by decide) (v := nv (pos m a + (nd m a).sszSize))
      (by rw [st172]; show s5.regs.set .rdi (s5.regs.get .rsi + s5.regs.get .rdx * 1 + 0x0#64) = _
          rw [rsi5, rdx5, pa_lea_val])
      (by rw [st172]; show s5.rip + _ = _; rw [rp5, pcOf_next]) (by rw [st172]) (by rw [st172]; exact l5)
    have R6 := R5.append P6
    have mm6 : s6.mem = u.mem := by rw [m6, m5, m4, m3, m2, m1]
    exact j2 s6 _ R6 (by omega) C6 rp6 hpl hz hk9 hk7 hsc hfit
      (by rw [g6, Regs.get_set_ne _ _ _ _ (by decide), g5, g4, Regs.get_set_ne _ _ _ _ (by decide), g3,
            Regs.get_set_ne _ _ _ _ (by decide), g2, Regs.get_set_ne _ _ _ _ (by decide), g1]; exact r14)
      (by rw [g6, Regs.get_set_ne _ _ _ _ (by decide)]; exact rsi5)
      (by rw [g6]; exact Regs.get_set_same _ _ _)
      (by rw [g6, Regs.get_set_ne _ _ _ _ (by decide)]; exact rdx5)
      (by rw [g6, Regs.get_set_ne _ _ _ _ (by decide), g5, g4, Regs.get_set_ne _ _ _ _ (by decide), g3,
            Regs.get_set_ne _ _ _ _ (by decide), g2, Regs.get_set_ne _ _ _ _ (by decide), g1]; exact rcx)
      (CurAt.same cur mm6)

end Setup

end Ssz.X86_64.ssz_decode_value
