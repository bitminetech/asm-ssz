import SszProofs.X86_64.ssz_encode_value.HeadRun

/-! The dispatch of `ssz_encode_value` after the head (offsets 0x2e to 0x5b): to label 40
(a container), label 30 (a `PartRef`), label 20 (a fixed-size vector), or the copy of a
fixed-size value of a basic, byte vector or bit vector type. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

theorem Base.rip {e : Env} {m : Bytes} {a : Args} {u : Cpu} (hb : Base e m a u) (T : Val) :
    Base e m a {u with rip := T} := ⟨hb.live, hb.df, hb.rsp, hb.rbx, hb.r12, hb.r13, hb.mem, hb.kind⟩

/-- Label 40: a container whose fields start at `v`. -/
structure AtFields (e : Env) (m : Bytes) (a : Args) (u : Cpu) (v : Nat) : Prop where
  base : Base e m a u
  rip : u.rip = pcAt e.link 359
  r14 : u.regs.get .r14 = nv v
  out0 : Out m a u.mem ByteArray.empty

/-- Label 30: a `PartRef` at `r`, its offset from `b`. -/
structure AtPart (e : Env) (m : Bytes) (a : Args) (u : Cpu) (r b : Nat) : Prop where
  base : Base e m a u
  rip : u.rip = pcAt e.link 157
  r14 : u.regs.get .r14 = nv r
  r15 : u.regs.get .r15 = nv b
  out0 : Out m a u.mem ByteArray.empty

/-- Label 20 (offset 0x7d): a fixed-size vector at `p`. -/
structure AtVec (e : Env) (m : Bytes) (a : Args) (u : Cpu) (p : Nat) : Prop where
  base : Base e m a u
  rip : u.rip = pcAt e.link 125
  r14 : u.regs.get .r14 = nv p
  out0 : Out m a u.mem ByteArray.empty

/-- Offset 0x5d: the copy of a fixed-size value of `n` bytes at `p`. -/
structure AtLeaf (e : Env) (m : Bytes) (a : Args) (u : Cpu) (p n : Nat) : Prop where
  base : Base e m a u
  rip : u.rip = pcAt e.link 93
  r14 : u.regs.get .r14 = nv p
  rdx : u.regs.get .rdx = nv n
  out0 : Out m a u.mem ByteArray.empty

theorem nv_eq_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : nv x = nv y ↔ x = y :=
  ⟨fun h => by have := congrArg BitVec.toNat h; rwa [nv_toNat hx, nv_toNat hy] at this, fun h => h ▸ rfl⟩

theorem u64_lt (m : Bytes) (x : Nat) : u64At m x < 2 ^ 64 := ssz_child_level.u64_lt m x

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem jcc_base {u : Cpu} (hb : Base e m a u) (j : Nat) (c : Cc) (d : Val) (len : Nat)
    (ok : listed ev j [⟨.jcc c d, len⟩] = true) (T : Nat) (hT : T < 895)
    (target : BitVec.ofNat 64 (ev.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (ev.offset + T))
    (pc : u.rip = pcAt e.link j) :
    Piece e m a u {u with rip := pcAt e.link (if c.eval u.flags then T else j + len)} [(u.rip, ⟨.jcc c d, len⟩)] 1 :=
  jcc_piece j c d len ok T hT target u pc hb.live (h.text_of hb.mem) (by rw [hb.rsp]; exact h.depth_sp) h.adm.valid

theorem jmp_base {u : Cpu} (hb : Base e m a u) (j : Nat) (d : Val) (len : Nat)
    (ok : listed ev j [⟨.jmp (.rel d), len⟩] = true) (T : Nat) (hT : T < 895)
    (target : BitVec.ofNat 64 (ev.offset + j) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (ev.offset + T))
    (pc : u.rip = pcAt e.link j) :
    Piece e m a u {u with rip := pcAt e.link T} [(u.rip, ⟨.jmp (.rel d), len⟩)] 1 :=
  jmp_piece j d len ok T hT target u pc hb.live (h.text_of hb.mem) (by rw [hb.rsp]; exact h.depth_sp) h.adm.valid

/-- A path from a `Base` state whose instructions touch only registers. -/
theorem kind_lt : (nd m a).kind < 2 ^ 64 := by rw [← h.kind_eq]; exact u64_lt _ _

/-- The states the dispatch reaches, with its step count. -/
theorem dispatch : ∃ tr u n, Piece e m a e.cpu u tr n ∧
    ((sl m a).form ≠ 0 ∧ (nd m a).kind = kindContainer ∧ n = 19 ∧ AtFields e m a u (sl m a).p ∨
     (sl m a).form ≠ 0 ∧ (nd m a).kind ≠ kindContainer ∧ n = 22 ∧ AtPart e m a u ((sl m a).p + 8) (sl m a).p ∨
     (sl m a).form = 0 ∧ (nd m a).sszSize = 0 ∧ n = 20 ∧ AtPart e m a u (sl m a).p (sl m a).b ∨
     (sl m a).form = 0 ∧ (nd m a).sszSize ≠ 0 ∧ (nd m a).kind = kindContainer ∧ n = 22 ∧ AtFields e m a u (sl m a).p ∨
     (sl m a).form = 0 ∧ (nd m a).sszSize ≠ 0 ∧ (nd m a).kind = kindVector ∧ n = 24 ∧ AtVec e m a u (sl m a).p ∨
     (sl m a).form = 0 ∧ (nd m a).sszSize ≠ 0 ∧ (nd m a).kind ≠ kindContainer ∧ (nd m a).kind ≠ kindVector ∧ n = 24 ∧
       AtLeaf e m a u (sl m a).p (nd m a).sszSize) := by
  have kl := h.kind_lt
  have fl : (sl m a).form < 2 ^ 64 := u64_lt _ _
  have sl' : (nd m a).sszSize < 2 ^ 64 := by rw [← h.sszSize_eq]; exact u64_lt _ _
  have k9 : (nv (nd m a).kind = 9#64) ↔ (nd m a).kind = kindContainer :=
    nv_eq_iff (y := 9) kl (by decide)
  have k7 : (nv (nd m a).kind = 7#64) ↔ (nd m a).kind = kindVector :=
    nv_eq_iff (y := 7) kl (by decide)
  obtain ⟨tr0, u0, p0, hb0, pc0, r14, r15, rax, rcx, fz, o0⟩ := h.head
  have mo : ∀ X : Cpu, X.mem = u0.mem → Out m a X.mem ByteArray.empty := fun X hX => hX ▸ o0
  have pj := h.jcc_base hb0 46 .e 0x13 2 i46_l 67 (by decide) (by rw [ev_offset]; decide) pc0
  rw [fz] at pj
  by_cases hf : (sl m a).form = 0
  · have hz : decide (nv (sl m a).form = 0) = true := by simp [hf]
    rw [hz, if_pos rfl] at pj
    -- offsets 67 to 75: the size test
    have pa : PathOk e m a [(67, i67), (72, i72)] {u0 with rip := pcAt e.link 67} := by
      ev_path [hb0.live, hb0.rsp, hb0.r12, h.depth_sub 136 (by decide), SP, h.text_of hb0.mem]
      exact h.node_safe 24 (by decide)
    obtain ⟨tra, qa⟩ := path_piece _ _ (by decide +kernel) pa
    have N24 := h.node_load hb0.mem 24 (by decide)
    set ua := runPath [(67, i67), (72, i72)] {u0 with rip := pcAt e.link 67} with hua
    have hba : Base e m a ua := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        ev_path [hua, hb0.live, hb0.rsp, hb0.r12, hb0.rbx, hb0.r13, hb0.df, df_logic, hb0.mem, hb0.kind]
    have fa : ua.rip = pcAt e.link 75 ∧ ua.regs.get .rdx = nv (nd m a).sszSize ∧
        Cc.e.eval ua.flags = decide (nv (nd m a).sszSize = 0) ∧ ua.regs.get .r14 = nv (sl m a).p ∧
        ua.regs.get .r15 = nv (sl m a).b ∧ ua.regs.get .rcx = nv (nd m a).kind := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        ev_path [hua, hb0.live, hb0.r12, N24, h.sszSize_eq, ssz_get_generalized_index.e_logic, r14, r15, rcx]
    have pb := h.jcc_base hba 75 .e 0x50 2 i75_l 157 (by decide) (by rw [ev_offset]; decide) fa.1
    rw [fa.2.2.1] at pb
    by_cases hs : (nd m a).sszSize = 0
    · have hz' : decide (nv (nd m a).sszSize = 0) = true := by simp [hs]
      rw [hz', if_pos rfl] at pb
      refine ⟨_, _, _, ((p0.append pj).append qa).append pb, Or.inr (Or.inr (Or.inl ⟨hf, hs, rfl,
        ⟨hba.rip _, rfl, fa.2.2.2.1, fa.2.2.2.2.1, mo _ (by ev_path [hua, hb0.live])⟩⟩))⟩
    · have hz' : decide (nv (nd m a).sszSize = 0) = false := by
        simp only [decide_eq_false_iff_not]; intro c; exact hs ((nv_eq_iff sl' (by decide)).mp c)
      rw [hz'] at pb
      simp only [Bool.false_eq_true, if_false] at pb
      set ub := {ua with rip := pcAt e.link (75 + 2)} with hub
      have pc_b : PathOk e m a [(77, i77)] ub := by
        ev_path [hub, hba.live, hba.rsp, h.depth_sub 136 (by decide), SP, h.text_of hba.mem]
      obtain ⟨trc, qc⟩ := path_piece _ _ (by decide +kernel) pc_b
      set uc := runPath [(77, i77)] ub with huc
      have hbc : Base e m a uc := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          ev_path [huc, hub, hba.live, hba.rsp, hba.r12, hba.rbx, hba.r13, hba.df, df_sub, hba.mem, hba.kind]
      have fc : uc.rip = pcAt e.link 81 ∧ Cc.e.eval uc.flags = decide (nv (nd m a).kind = 9#64) ∧
          uc.regs.get .r14 = nv (sl m a).p ∧ uc.regs.get .rcx = nv (nd m a).kind ∧
          uc.regs.get .rdx = nv (nd m a).sszSize := by
        refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
          ev_path [huc, hub, hba.live, fa.2.2.2.2.2, fa.2.2.2.1, fa.2.1, ssz_get_generalized_index.e_sub]
      have pd := h.jcc_base hbc 81 .e 0x110 6 i81_l 359 (by decide) (by rw [ev_offset]; decide) fc.1
      rw [fc.2.1] at pd
      by_cases hk : (nd m a).kind = kindContainer
      · have hz2 : decide (nv (nd m a).kind = 9#64) = true := by simp only [decide_eq_true_eq]; exact k9.mpr hk
        rw [hz2, if_pos rfl] at pd
        exact ⟨_, _, _, ((((p0.append pj).append qa).append pb).append qc).append pd,
          Or.inr (Or.inr (Or.inr (Or.inl ⟨hf, hs, hk, rfl, ⟨hbc.rip _, rfl, fc.2.2.1, mo _ (by ev_path [huc, hub, hua, hb0.live])⟩⟩)))⟩
      · have hz2 : decide (nv (nd m a).kind = 9#64) = false := by
          simp only [decide_eq_false_iff_not]; exact fun c => hk (k9.mp c)
        rw [hz2] at pd
        simp only [Bool.false_eq_true, if_false] at pd
        set ud := {uc with rip := pcAt e.link (81 + 6)} with hud
        have pe_ : PathOk e m a [(87, i87)] ud := by
          ev_path [hud, hbc.live, hbc.rsp, h.depth_sub 136 (by decide), SP, h.text_of hbc.mem]
        obtain ⟨tre, qe⟩ := path_piece _ _ (by decide +kernel) pe_
        set ue := runPath [(87, i87)] ud with hue
        have hbe : Base e m a ue := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            ev_path [hue, hud, hbc.live, hbc.rsp, hbc.r12, hbc.rbx, hbc.r13, hbc.df, df_sub, hbc.mem, hbc.kind]
        have fe : ue.rip = pcAt e.link 91 ∧ Cc.e.eval ue.flags = decide (nv (nd m a).kind = 7#64) ∧
            ue.regs.get .r14 = nv (sl m a).p ∧ ue.regs.get .rdx = nv (nd m a).sszSize := by
          refine ⟨?_, ?_, ?_, ?_⟩ <;>
            ev_path [hue, hud, hbc.live, fc.2.2.1, fc.2.2.2.1, fc.2.2.2.2, ssz_get_generalized_index.e_sub]
        have pf := h.jcc_base hbe 91 .e 0x20 2 i91_l 125 (by decide) (by rw [ev_offset]; decide) fe.1
        rw [fe.2.1] at pf
        by_cases hv : (nd m a).kind = kindVector
        · have hz3 : decide (nv (nd m a).kind = 7#64) = true := by simp only [decide_eq_true_eq]; exact k7.mpr hv
          rw [hz3, if_pos rfl] at pf
          exact ⟨_, _, _, ((((((p0.append pj).append qa).append pb).append qc).append pd).append qe).append pf,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hf, hs, hv, rfl, ⟨hbe.rip _, rfl, fe.2.2.1, mo _ (by ev_path [hue, hud, huc, hub, hua, hb0.live])⟩⟩))))⟩
        · have hz3 : decide (nv (nd m a).kind = 7#64) = false := by
            simp only [decide_eq_false_iff_not]; exact fun c => hv (k7.mp c)
          rw [hz3] at pf
          simp only [Bool.false_eq_true, if_false] at pf
          exact ⟨_, _, _, ((((((p0.append pj).append qa).append pb).append qc).append pd).append qe).append pf,
            Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hf, hs, hk, hv, rfl, ⟨hbe.rip _, rfl, fe.2.2.1, fe.2.2.2, mo _ (by ev_path [hue, hud, huc, hub, hua, hb0.live])⟩⟩))))⟩
  · have hz : decide (nv (sl m a).form = 0) = false := by
      simp only [decide_eq_false_iff_not]; intro c; exact hf ((nv_eq_iff fl (by decide)).mp c)
    rw [hz] at pj
    simp only [Bool.false_eq_true, if_false] at pj
    set ub := {u0 with rip := pcAt e.link (46 + 2)} with hub
    have pc_b : PathOk e m a [(48, i48)] ub := by
      ev_path [hub, hb0.live, hb0.rsp, h.depth_sub 136 (by decide), SP, h.text_of hb0.mem]
    obtain ⟨trc, qc⟩ := path_piece _ _ (by decide +kernel) pc_b
    set uc := runPath [(48, i48)] ub with huc
    have hbc : Base e m a uc := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        ev_path [huc, hub, hb0.live, hb0.rsp, hb0.r12, hb0.rbx, hb0.r13, hb0.df, df_sub, hb0.mem, hb0.kind]
    have fc : uc.rip = pcAt e.link 52 ∧ Cc.e.eval uc.flags = decide (nv (nd m a).kind = 9#64) ∧
        uc.regs.get .r14 = nv (sl m a).p := by
      refine ⟨?_, ?_, ?_⟩ <;> ev_path [huc, hub, hb0.live, r14, rcx, ssz_get_generalized_index.e_sub]
    have pd := h.jcc_base hbc 52 .e 0x12d 6 i52_l 359 (by decide) (by rw [ev_offset]; decide) fc.1
    rw [fc.2.1] at pd
    by_cases hk : (nd m a).kind = kindContainer
    · have hz2 : decide (nv (nd m a).kind = 9#64) = true := by simp only [decide_eq_true_eq]; exact k9.mpr hk
      rw [hz2, if_pos rfl] at pd
      exact ⟨_, _, _, ((p0.append pj).append qc).append pd, Or.inl ⟨hf, hk, rfl, ⟨hbc.rip _, rfl, fc.2.2, mo _ (by ev_path [huc, hub, hb0.live])⟩⟩⟩
    · have hz2 : decide (nv (nd m a).kind = 9#64) = false := by
        simp only [decide_eq_false_iff_not]; exact fun c => hk (k9.mp c)
      rw [hz2] at pd
      simp only [Bool.false_eq_true, if_false] at pd
      set ud := {uc with rip := pcAt e.link (52 + 6)} with hud
      have pe_ : PathOk e m a [(58, i58), (61, i61)] ud := by
        ev_path [hud, hbc.live, hbc.rsp, h.depth_sub 136 (by decide), SP, h.text_of hbc.mem]
      obtain ⟨tre, qe⟩ := path_piece _ _ (by decide +kernel) pe_
      set ue := runPath [(58, i58), (61, i61)] ud with hue
      have hbe : Base e m a ue := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
          ev_path [hue, hud, hbc.live, hbc.rsp, hbc.r12, hbc.rbx, hbc.r13, hbc.df, df_add, hbc.mem, hbc.kind]
      have fe : ue.rip = pcAt e.link 65 ∧ ue.regs.get .r14 = nv ((sl m a).p + 8) ∧
          ue.regs.get .r15 = nv (sl m a).p := by
        refine ⟨?_, ?_, ?_⟩ <;> ev_path [hue, hud, hbc.live, fc.2.2]
      have pf := h.jmp_base hbe 65 0x5a 2 i65_l 157 (by decide) (by rw [ev_offset]; decide) fe.1
      exact ⟨_, _, _, ((((p0.append pj).append qc).append pd).append qe).append pf,
        Or.inr (Or.inl ⟨hf, hk, rfl, ⟨hbe.rip _, rfl, fe.2.1, fe.2.2, mo _ (by ev_path [hue, hud, huc, hub, hb0.live])⟩⟩)⟩

end Setup

end Ssz.X86_64.ssz_encode_value
