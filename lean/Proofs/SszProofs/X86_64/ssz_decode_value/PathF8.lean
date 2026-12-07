import SszProofs.X86_64.ssz_decode_value.PathF7
import SszProofs.X86_64.ssz_decode_value.PathF6

/-! Group (f) on x86-64: a fixed field of pass 1 up to its `call` (offsets 958 to 1013), the
`DE_CHILD` of label 42.

958 `mov 0x8(%rcx), %r8`, 962 `add %r14, %r8` (the child's `p = v + mem_offset`), 965 `mov (%rcx), %rsi`,
968 `imul $0x48`, 972 `add (%rbx), %rsi` (the node's address), 975 `mov 0x18(%rsi), %r9` (its
`ssz_size`), 979 to 997 the child slot `(p, v, place, ssz_size)` at `SP`, 1002 to 1011 the four
arguments. `Setup.pf_f42_setup`: `CallAt` at 1014 (14 steps). -/
namespace Ssz.X86_64.ssz_decode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue Ssz.Contract.L0 MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.X86_64.ssz_decode_value.PF
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt DecCall)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall childFuel)
open Crypto.ARM64.Imported (DataAccess)

set_option maxRecDepth 100000

theorem PF.set_self (R : Regs) (d g : GPR) : (R.set d (R.get d)).get g = R.get g := by
  by_cases h : g = d
  · subst h; exact Regs.get_set_same _ _ _
  · exact Regs.get_set_ne _ _ _ _ (Ne.symm h)

theorem PF.nodeAddr_eq {m : Bytes} {a : Args} (he : Ssz.Contract.DecodeValue.entry m a) (j : Nat) :
    (D m a).nodeAddr j = ctxNodes m a.ctx + 72 * j := by
  rw [ctxNodes_of_entry he]
  unfold Descriptor.nodeAddr
  have hb : (D m a).base = a.desc := rfl
  rw [hb]; simp only [nodeStride]; try omega

theorem PF.node_fit' {m : Bytes} {a : Args} (he : Ssz.Contract.DecodeValue.entry m a) {j : Nat}
    (hj : j < (D m a).nodesCount) : (D m a).nodeAddr j + 72 ≤ 2 ^ 64 := by
  obtain ⟨h1, h2, h3⟩ := node_fit (descValid_of_entry he) j hj
  have h2' : (D m a).nodeAddr j + 72 ≤ a.desc + (D m a).size := h2
  have h3' : a.desc + (D m a).size ≤ 2 ^ 64 := h3
  omega

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 16000000 in
/-- 958 to 1013: the child slot and the arguments of the `call` at 1014 for a fixed field `f` (the
record `k` of the container). -/
theorem pf_f42_setup_observed (rs : RegionOffStack e m a) (hk : (nd m a).kind = kindContainer) {s : Cpu}
    {V : Nat → Val} {st : DState} {k v : Nat} {f : TypeField} (hf : f = fieldAt m (PF.fa m a k))
    (hkl : k < (nd m a).length) (hj : f.node < (D m a).nodesCount)
    (hs : FSt e m a s V st) (pc : s.rip = pcOf dv e.link 958)
    (rcx : s.regs.get .rcx = nv (PF.fa m a k)) (r14 : s.regs.get .r14 = nv v)
    (top : TopCall m a f.node ⟨v + f.memOffset, v, formPlace⟩ (nodeRec (D m a) f.node).sszSize st)
    (hfit : v < 2 ^ 64 ∧ formPlace < 2 ^ 64 ∧ (nodeRec (D m a) f.node).sszSize < 2 ^ 64) :
    ∃ tr s' V', DPiece e m a s s' tr 14 ∧
      CallAt e m a s' 1014 f.node ⟨v + f.memOffset, v, formPlace⟩ (nodeRec (D m a) f.node).sszSize st ∧
      FSt e m a s' V' st ∧ V' 0x48 = V 0x48 ∧ V' 0x58 = V 0x58 ∧ V' 0x60 = V 0x60 ∧ V' 0x68 = V 0x68 ∧
      (∀ g, g ≠ .r8 → g ≠ .rsi → g ≠ .r9 → g ≠ .rdi → g ≠ .rdx → g ≠ .rcx → s'.regs.get g = s.regs.get g) ∧
      tr.map Prod.snd = [i958, i962, i965, i968, i972, i975, i979, i983, i988, i997, i1002, i1005, i1008, i1011] ∧
      accessList (observe s (tr.map Prod.snd)) =
        [⟨false, nv (PF.fa m a k) + 8#64, 8⟩, ⟨false, nv (PF.fa m a k) + 0#64, 8⟩, ⟨false, nv a.ctx + 0#64, 8⟩,
          ⟨false, nv ((D m a).nodeAddr f.node) + 0x18#64, 8⟩, ⟨true, SP e + 0#64, 8⟩, ⟨true, SP e + 8#64, 8⟩, ⟨true, SP e + 0x10#64, 8⟩, ⟨true, SP e + 0x18#64, 8⟩] := by
  have he := h.entry
  have hmo : f.memOffset = u64At m (PF.fa m a k + 8) := by rw [hf]; rfl
  have hnd : f.node = u64At m (PF.fa m a k) := by rw [hf]; rfl
  have hn72 := PF.node_fit' he hj
  have hnA := PF.nodeAddr_eq he f.node
  have hnA' : 72 * f.node < 2 ^ 64 := by
    have := Nat.zero_le (ctxNodes m a.ctx); omega
  -- 958: r8 := [rcx + 8]
  have w1 := h.pf_recWord hs.cur hk hkl 8 (by omega)
  obtain ⟨tr1, s1, p1, F1, rp1, rg1, fl1, mm1⟩ := h.pf_op hs (j := 958) i958_l pc rfl rfl
    (h.pf_safe_of (accessOf_load s 4 .r8 .rcx 0x8#64)
      (fun k hk => Or.inr (by rw [rcx, PF.nv_addl]; exact w1.2 k hk)))
    (movLoad_step s hs.core.fr.live .r8 .rcx 0x8#64 4) (rk (R := s.regs) (by decide))
  have x1 : s1.regs.get .r8 = nv f.memOffset := by
    rw [rg1, Regs.get_set_same, rcx, PF.nv_addl, w1.1, hmo]
  have o1 : ∀ g, g ≠ .r8 → s1.regs.get g = s.regs.get g := fun g hg => by rw [rg1]; exact rk_other hg
  -- 962: r8 += r14
  obtain ⟨tr2, s2, p2, F2, rp2, rg2, fl2, mm2⟩ := h.pf_op F1 (j := 962) i962_l rp1 rfl rfl
    (PF.safe_nil (accessOf_binRegReg s1 3 .add .q .r8 .r14))
    (addRR_step s1 F1.core.fr.live .r8 .r14 3) (rk (R := s1.regs) (by decide))
  have x2 : s2.regs.get .r8 = nv (v + f.memOffset) := by
    rw [rg2, Regs.get_set_same, x1, o1 .r14 (by decide), r14, ← BitVec.ofNat_add, Nat.add_comm]
  have o2 : ∀ g, g ≠ .r8 → s2.regs.get g = s.regs.get g := fun g hg => by rw [rg2, rk_other hg, o1 g hg]
  -- 965: rsi := [rcx]
  have w3 := h.pf_recWord F2.cur hk hkl 0 (by omega)
  rw [Nat.add_zero] at w3
  obtain ⟨tr3, s3, p3, F3, rp3, rg3, fl3, mm3⟩ := h.pf_op F2 (j := 965) i965_l rp2 rfl rfl
    (h.pf_safe_of (accessOf_load s2 3 .rsi .rcx 0x0#64)
      (fun k hk => Or.inr (by rw [o2 .rcx (by decide), rcx, BitVec.add_zero]; exact w3.2 k hk)))
    (movLoad_step s2 F2.core.fr.live .rsi .rcx 0x0#64 3) (rk (R := s2.regs) (by decide))
  have x3 : s3.regs.get .rsi = nv f.node := by
    rw [rg3, Regs.get_set_same, o2 .rcx (by decide), rcx, BitVec.add_zero, w3.1, hnd]
  have o3 : ∀ g, g ≠ .r8 → g ≠ .rsi → s3.regs.get g = s.regs.get g := fun g hg hg' => by
    rw [rg3, rk_other hg', o2 g hg]
  have y3 : s3.regs.get .r8 = nv (v + f.memOffset) := by rw [rg3, rk_other (by decide), x2]
  -- 968: rsi *= 0x48
  obtain ⟨tr4, s4, p4, F4, rp4, rg4, fl4, mm4⟩ := h.pf_op F3 (j := 968) i968_l rp3 rfl rfl
    (PF.safe_nil (accessOf_imulr s3 4 .rsi .rsi (some 0x48#64)))
    (imul3_step s3 F3.core.fr.live .rsi .rsi 0x48#64 4) (rk (R := s3.regs) (by decide))
  have x4 : s4.regs.get .rsi = nv (72 * f.node) := by
    rw [rg4, Regs.get_set_same, x3]; exact PF.mul72 _ hnA'
  have y4 : s4.regs.get .r8 = nv (v + f.memOffset) := by rw [rg4, rk_other (by decide), y3]
  have o4 : ∀ g, g ≠ .r8 → g ≠ .rsi → s4.regs.get g = s.regs.get g := fun g hg hg' => by
    rw [rg4, rk_other hg', o3 g hg hg']
  -- 972: rsi += [rbx]
  have w5 := h.pf_rbxWord F4.core F4.cur 0 (Or.inl rfl)
  rw [Nat.add_zero] at w5
  have z5 : s4.regs.get .rbx + BitVec.ofNat 64 0 = s4.regs.get .rbx := by simp
  rw [z5] at w5
  obtain ⟨tr5, s5, p5, F5, rp5, rg5, fl5, mm5⟩ := h.pf_op F4 (j := 972) i972_l rp4 rfl rfl
    (h.pf_safe_of (accessOf_addRM s4 3 .rsi .rbx)
      (fun k hk => Or.inr (by
        have e0 : s4.regs.get .rbx + 0 = s4.regs.get .rbx := BitVec.add_zero _
        rw [e0]; exact w5.2 k hk)))
    (addRM_step s4 F4.core.fr.live .rsi .rbx 3) (rk (R := s4.regs) (by decide))
  have x5 : s5.regs.get .rsi = nv ((D m a).nodeAddr f.node) := by
    rw [rg5, Regs.get_set_same, x4, w5.1, ← BitVec.ofNat_add, hnA]
    show nv (72 * f.node + u64At m a.ctx) = _
    rw [Nat.add_comm]; rfl
  have y5 : s5.regs.get .r8 = nv (v + f.memOffset) := by rw [rg5, rk_other (by decide), y4]
  have o5 : ∀ g, g ≠ .r8 → g ≠ .rsi → s5.regs.get g = s.regs.get g := fun g hg hg' => by
    rw [rg5, rk_other hg', o4 g hg hg']
  -- 975: r9 := [rsi + 0x18]
  have w6 := h.pf_nodeWord F5.cur hj 24 (by omega)
  obtain ⟨tr6, s6, p6, F6, rp6, rg6, fl6, mm6⟩ := h.pf_op F5 (j := 975) i975_l rp5 rfl rfl
    (h.pf_safe_of (accessOf_load s5 4 .r9 .rsi 0x18#64)
      (fun k hk => Or.inr (by rw [x5, PF.nv_addl]; exact w6.2 k hk)))
    (movLoad_step s5 F5.core.fr.live .r9 .rsi 0x18#64 4) (rk (R := s5.regs) (by decide))
  have x6 : s6.regs.get .r9 = nv (nodeRec (D m a) f.node).sszSize := by
    rw [rg6, Regs.get_set_same, x5, PF.nv_addl, w6.1]; rfl
  have y6 : s6.regs.get .r8 = nv (v + f.memOffset) := by rw [rg6, rk_other (by decide), y5]
  have z6 : s6.regs.get .rsi = nv ((D m a).nodeAddr f.node) := by rw [rg6, rk_other (by decide), x5]
  have o6 : ∀ g, g ≠ .r8 → g ≠ .rsi → g ≠ .r9 → s6.regs.get g = s.regs.get g := fun g hg hg' hg'' => by
    rw [rg6, rk_other hg'', o5 g hg hg']
  -- 979 to 997: the slot
  obtain ⟨tr7, s7, p7, F7, rp7, rg7, fl7, mm7⟩ := h.pf_stR rs F6 (j := 979) (len := 4) (d := 0) (by decide) i979_l rp6
  obtain ⟨tr8, s8, p8, F8, rp8, rg8, fl8, mm8⟩ := h.pf_stR rs F7 (j := 983) (len := 5) (d := 8) (by decide) i983_l rp7
  obtain ⟨tr9, s9, p9, F9, rp9, rg9, fl9, mm9⟩ := h.pf_stI rs F8 (j := 988) (len := 9) (d := 0x10) (w := 0#64)
    (by decide) i988_l rp8
  obtain ⟨tr10, s10, p10, F10, rp10, rg10, fl10, mm10⟩ := h.pf_stR rs F9 (j := 997) (len := 5) (d := 0x18) (by decide)
    i997_l rp9
  have o10 : ∀ g, s10.regs.get g = s6.regs.get g := fun g => by rw [rg10, rg9, rg8, rg7]
  -- 1002 to 1011: the arguments
  obtain ⟨tr11, s11, p11, F11, rp11, rg11, fl11, mm11⟩ := h.pf_op F10 (j := 1002) i1002_l rp10 rfl rfl
    (PF.safe_nil (accessOf_movReg s10 3 .rsi .rsi)) (movReg_step s10 F10.core.fr.live .rsi .rsi 3)
    (rk (R := s10.regs) (by decide))
  obtain ⟨tr12, s12, p12, F12, rp12, rg12, fl12, mm12⟩ := h.pf_op F11 (j := 1005) i1005_l rp11 rfl rfl
    (PF.safe_nil (accessOf_movReg s11 3 .rdi .rbx)) (movReg_step s11 F11.core.fr.live .rdi .rbx 3)
    (rk (R := s11.regs) (by decide))
  obtain ⟨tr13, s13, p13, F13, rp13, rg13, fl13, mm13⟩ := h.pf_op F12 (j := 1008) i1008_l rp12 rfl rfl
    (PF.safe_nil (accessOf_movReg s12 3 .rdx .rsp)) (movReg_step s12 F12.core.fr.live .rdx .rsp 3)
    (rk (R := s12.regs) (by decide))
  obtain ⟨tr14, s14, p14, F14, rp14, rg14, fl14, mm14⟩ := h.pf_op F13 (j := 1011) i1011_l rp13 rfl rfl
    (PF.safe_nil (accessOf_movReg s13 3 .rcx .r13)) (movReg_step s13 F13.core.fr.live .rcx .r13 3)
    (rk (R := s13.regs) (by decide))
  -- the registers
  have f11 : ∀ g, s11.regs.get g = s10.regs.get g := fun g => by rw [rg11]; exact PF.set_self _ _ _
  have o12 : ∀ g, g ≠ .rdi → s12.regs.get g = s11.regs.get g := fun g hg => by rw [rg12]; exact rk_other hg
  have o13 : ∀ g, g ≠ .rdx → s13.regs.get g = s12.regs.get g := fun g hg => by rw [rg13]; exact rk_other hg
  have o14 : ∀ g, g ≠ .rcx → s14.regs.get g = s13.regs.get g := fun g hg => by rw [rg14]; exact rk_other hg
  have gdi : s14.regs.get .rdi = nv a.ctx := by
    rw [o14 _ (by decide), o13 _ (by decide), rg12, Regs.get_set_same]; exact F11.core.rbx
  have gsi : s14.regs.get .rsi = nv ((D m a).nodeAddr f.node) := by
    rw [o14 _ (by decide), o13 _ (by decide), o12 _ (by decide), f11, o10]; exact z6
  have gdx : s14.regs.get .rdx = SP e := by
    rw [o14 _ (by decide), rg13, Regs.get_set_same]; exact F12.core.fr.rsp
  have gcx : s14.regs.get .rcx = nv a.cursor := by
    rw [rg14, Regs.get_set_same]; exact F13.core.fr.r13
  have a0 : s6.regs.get .r8 = nv (v + f.memOffset) := y6
  have a8 : s7.regs.get .r14 = nv v := by rw [rg7, o6 .r14 (by decide) (by decide) (by decide), r14]
  have a18 : s9.regs.get .r9 = nv (nodeRec (D m a) f.node).sszSize := by rw [rg9, rg8, rg7, x6]
  have sl0 : s14.mem.readSize .q (SP e) = nv (v + f.memOffset) := by
    rw [show SP e = nv (rE e - 168 + 0) by rw [Nat.add_zero]; rfl, F14.loc 0 (by decide)]
    simp [upd, a0]
  have sl8 : s14.mem.readSize .q (SP e + 8) = nv v := by
    rw [show SP e + (8 : Val) = nv (rE e - 168 + 0x8) from h.sp_add 8, F14.loc 8 (by decide)]
    simp [upd, a8]
  have sl16 : s14.mem.readSize .q (SP e + 0x10) = nv formPlace := by
    rw [show SP e + (0x10 : Val) = nv (rE e - 168 + 0x10) from h.sp_add 0x10, F14.loc 0x10 (by decide)]
    simp [upd]; rfl
  have sl24 : s14.mem.readSize .q (SP e + 0x18) = nv (nodeRec (D m a) f.node).sszSize := by
    rw [show SP e + (0x18 : Val) = nv (rE e - 168 + 0x18) from h.sp_add 0x18, F14.loc 0x18 (by decide)]
    simp [upd, a18]
  refine ⟨_, s14, _, ((((((((((((p1.append p2).append p3).append p4).append p5).append p6).append p7).append p8).append
    p9).append p10).append p11).append p12).append p13).append p14, ⟨F14.core, F14.cur, rp14, top, gdi, gsi, gdx, gcx,
    sl0, sl8, sl16, sl24, hfit⟩, F14, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [upd]
  · simp [upd]
  · simp [upd]
  · simp [upd]
  · intro g h1 h2 h3 h4 h5 h6
    rw [o14 _ h6, o13 _ h5, o12 _ h4, f11, o10, o6 g h1 h2 h3]

  ·
    have I1 := PF.mapped_piece p1 hs.core pc i958_l
    have I2 := PF.mapped_piece p2 F1.core rp1 i962_l
    have I3 := PF.mapped_piece p3 F2.core rp2 i965_l
    have I4 := PF.mapped_piece p4 F3.core rp3 i968_l
    have I5 := PF.mapped_piece p5 F4.core rp4 i972_l
    have I6 := PF.mapped_piece p6 F5.core rp5 i975_l
    have I7 := PF.mapped_piece p7 F6.core rp6 i979_l
    have I8 := PF.mapped_piece p8 F7.core rp7 i983_l
    have I9 := PF.mapped_piece p9 F8.core rp8 i988_l
    have I10 := PF.mapped_piece p10 F9.core rp9 i997_l
    have I11 := PF.mapped_piece p11 F10.core rp10 i1002_l
    have I12 := PF.mapped_piece p12 F11.core rp11 i1005_l
    have I13 := PF.mapped_piece p13 F12.core rp12 i1008_l
    have I14 := PF.mapped_piece p14 F13.core rp13 i1011_l
    simp only [List.map_append, I1, I2, I3, I4, I5, I6, I7, I8, I9, I10, I11, I12, I13, I14, List.cons_append, List.nil_append]
  ·
    have I1 := PF.mapped_piece p1 hs.core pc i958_l
    have A1 : accessList (observe s (tr1.map Prod.snd)) = [⟨false, nv (PF.fa m a k) + 8#64, 8⟩] := by
      simp [I1, observe, accessList, accessOf_load, rcx]
    have I2 := PF.mapped_piece p2 F1.core rp1 i962_l
    have A2 : accessList (observe s1 (tr2.map Prod.snd)) = [] := by
      simp [I2, observe, accessList, accessOf_binRegReg]
    have I3 := PF.mapped_piece p3 F2.core rp2 i965_l
    have A3 : accessList (observe s2 (tr3.map Prod.snd)) = [⟨false, nv (PF.fa m a k) + 0#64, 8⟩] := by
      simp [I3, observe, accessList, accessOf_load, o2 .rcx (by decide), rcx]
    have I4 := PF.mapped_piece p4 F3.core rp3 i968_l
    have A4 : accessList (observe s3 (tr4.map Prod.snd)) = [] := by
      simp [I4, observe, accessList, accessOf_imulr]
    have I5 := PF.mapped_piece p5 F4.core rp4 i972_l
    have A5 : accessList (observe s4 (tr5.map Prod.snd)) = [⟨false, nv a.ctx + 0#64, 8⟩] := by
      have access : accessOf i972 s4 = _ := accessOf_addRM s4 3 .rsi .rbx
      simp [I5, observe, accessList, access, F4.core.rbx]
    have I6 := PF.mapped_piece p6 F5.core rp5 i975_l
    have A6 : accessList (observe s5 (tr6.map Prod.snd)) = [⟨false, nv ((D m a).nodeAddr f.node) + 0x18#64, 8⟩] := by
      simp [I6, observe, accessList, accessOf_load, x5]
    have I7 := PF.mapped_piece p7 F6.core rp6 i979_l
    have A7 : accessList (observe s6 (tr7.map Prod.snd)) = [⟨true, SP e + 0#64, 8⟩] := by
      simp [I7, observe, accessList, accessOf_store, F6.core.fr.rsp]
    have I8 := PF.mapped_piece p8 F7.core rp7 i983_l
    have A8 : accessList (observe s7 (tr8.map Prod.snd)) = [⟨true, SP e + 8#64, 8⟩] := by
      simp [I8, observe, accessList, accessOf_store, F7.core.fr.rsp]
    have I9 := PF.mapped_piece p9 F8.core rp8 i988_l
    have A9 : accessList (observe s8 (tr9.map Prod.snd)) = [⟨true, SP e + 0x10#64, 8⟩] := by
      simp [I9, observe, accessList, accessOf_stImm, F8.core.fr.rsp]
    have I10 := PF.mapped_piece p10 F9.core rp9 i997_l
    have A10 : accessList (observe s9 (tr10.map Prod.snd)) = [⟨true, SP e + 0x18#64, 8⟩] := by
      simp [I10, observe, accessList, accessOf_store, F9.core.fr.rsp]
    have I11 := PF.mapped_piece p11 F10.core rp10 i1002_l
    have A11 : accessList (observe s10 (tr11.map Prod.snd)) = [] := by
      simp [I11, observe, accessList, accessOf_movReg]
    have I12 := PF.mapped_piece p12 F11.core rp11 i1005_l
    have A12 : accessList (observe s11 (tr12.map Prod.snd)) = [] := by
      simp [I12, observe, accessList, accessOf_movReg]
    have I13 := PF.mapped_piece p13 F12.core rp12 i1008_l
    have A13 : accessList (observe s12 (tr13.map Prod.snd)) = [] := by
      simp [I13, observe, accessList, accessOf_movReg]
    have I14 := PF.mapped_piece p14 F13.core rp13 i1011_l
    have A14 : accessList (observe s13 (tr14.map Prod.snd)) = [] := by
      simp [I14, observe, accessList, accessOf_movReg]
    have P2 := p1.append p2
    have O2 := piece_access_append p1 p2 A1 A2
    have P3 := P2.append p3
    have O3 := piece_access_append P2 p3 O2 A3
    have P4 := P3.append p4
    have O4 := piece_access_append P3 p4 O3 A4
    have P5 := P4.append p5
    have O5 := piece_access_append P4 p5 O4 A5
    have P6 := P5.append p6
    have O6 := piece_access_append P5 p6 O5 A6
    have P7 := P6.append p7
    have O7 := piece_access_append P6 p7 O6 A7
    have P8 := P7.append p8
    have O8 := piece_access_append P7 p8 O7 A8
    have P9 := P8.append p9
    have O9 := piece_access_append P8 p9 O8 A9
    have P10 := P9.append p10
    have O10 := piece_access_append P9 p10 O9 A10
    have P11 := P10.append p11
    have O11 := piece_access_append P10 p11 O10 A11
    have P12 := P11.append p12
    have O12 := piece_access_append P11 p12 O11 A12
    have P13 := P12.append p13
    have O13 := piece_access_append P12 p13 O12 A13
    have O14 := piece_access_append P13 p14 O13 A14
    simpa only [List.append_nil, List.nil_append, List.cons_append] using O14

theorem pf_f42_setup (rs : RegionOffStack e m a) (hk : (nd m a).kind = kindContainer) {s : Cpu}
    {V : Nat → Val} {st : DState} {k v : Nat} {f : TypeField} (hf : f = fieldAt m (PF.fa m a k))
    (hkl : k < (nd m a).length) (hj : f.node < (D m a).nodesCount)
    (hs : FSt e m a s V st) (pc : s.rip = pcOf dv e.link 958)
    (rcx : s.regs.get .rcx = nv (PF.fa m a k)) (r14 : s.regs.get .r14 = nv v)
    (top : TopCall m a f.node ⟨v + f.memOffset, v, formPlace⟩ (nodeRec (D m a) f.node).sszSize st)
    (hfit : v < 2 ^ 64 ∧ formPlace < 2 ^ 64 ∧ (nodeRec (D m a) f.node).sszSize < 2 ^ 64) :
    ∃ tr s' V', DPiece e m a s s' tr 14 ∧
      CallAt e m a s' 1014 f.node ⟨v + f.memOffset, v, formPlace⟩ (nodeRec (D m a) f.node).sszSize st ∧
      FSt e m a s' V' st ∧ V' 0x48 = V 0x48 ∧ V' 0x58 = V 0x58 ∧ V' 0x60 = V 0x60 ∧ V' 0x68 = V 0x68 ∧
      (∀ g, g ≠ .r8 → g ≠ .rsi → g ≠ .r9 → g ≠ .rdi → g ≠ .rdx → g ≠ .rcx → s'.regs.get g = s.regs.get g) := by
  obtain ⟨tr, u, W, P, C, F, A, B, D, E, R, _, _⟩ :=
    h.pf_f42_setup_observed rs hk hf hkl hj hs pc rcx r14 top hfit
  exact ⟨tr, u, W, P, C, F, A, B, D, E, R⟩

end Setup

end Ssz.X86_64.ssz_decode_value
