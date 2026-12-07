import SszProofs.X86_64.ssz_deserialize.Flow
import SszProofs.X86_64.ssz_deserialize.PreCall2

/-! The fixed size checks of DE_TOP (offsets 0xbf to 0xe9, plus `o`): from the size branch of a
fixed-size root to the call setup (0xe9) when the kind is a container or a vector or the count is
`ssz_size`, else to the error label (0x173) with status `TRUNCATED` (5), or `COUNT` (0x1c) for a
byte vector. 11 instructions at most. -/
namespace Ssz.X86_64.ssz_deserialize
open Ssz.X86_64.DeSer (dsr jcc8 jcc32 jmp8 jmp32 cmpRI cmpRR testRR movImmD subRR fixChk
  l_end_r l_fixE_r l_fixT_r l_varE_r l_varT_r l_zero_r size_r)
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 Ssz.Contract.Deserialize MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI)

/-- A DE_TOP at offset shift `o`: the listed check blocks and the jump targets. -/
structure ChkSite (r : Routine) (o : Nat) where
  member : r ∈ routines
  l_chk : listed r (0xbf + o) fixChk = true
  l_jne5 : listed r (0xd9 + o) [jcc32 .ne 0x94] = true
  l_c28 : listed r (0xdf + o) [movImmD 0x1c, jmp32 0x8a] = true
  bound : 0x173 + o < r.bytes.size
  t_9 : BitVec.ofNat 64 (r.offset + (0xc3 + o)) + BitVec.ofNat 64 2 + 0x24 = BitVec.ofNat 64 (r.offset + (0xe9 + o))
  t_7 : BitVec.ofNat 64 (r.offset + (0xc9 + o)) + BitVec.ofNat 64 2 + 0x1e = BitVec.ofNat 64 (r.offset + (0xe9 + o))
  t_n : BitVec.ofNat 64 (r.offset + (0xce + o)) + BitVec.ofNat 64 2 + 0x19 = BitVec.ofNat 64 (r.offset + (0xe9 + o))
  t_ne : BitVec.ofNat 64 (r.offset + (0xd9 + o)) + BitVec.ofNat 64 6 + 0x94 = BitVec.ofNat 64 (r.offset + (0x173 + o))
  t_jmp : BitVec.ofNat 64 (r.offset + (0xe4 + o)) + BitVec.ofNat 64 5 + 0x8a = BitVec.ofNat 64 (r.offset + (0x173 + o))

theorem listed_cons2 {r : Routine} {j j' : Nat} {i : Instr} {rest : List Instr} (h : listed r j (i :: rest) = true)
    (e : j + i.len = j') : listed r j [i] = true ∧ listed r j' rest = true := e ▸ listed_cons' h

theorem ChkSite.parts {r : Routine} {o : Nat} (S : ChkSite r o) :
    listed r (0xbf + o) [cmpRI .rcx 9] = true ∧ listed r (0xc3 + o) [jcc8 .e 0x24] = true ∧
    listed r (0xc5 + o) [cmpRI .rcx 7] = true ∧ listed r (0xc9 + o) [jcc8 .e 0x1e] = true ∧
    listed r (0xcb + o) [cmpRR .rdx .rax] = true ∧ listed r (0xce + o) [jcc8 .e 0x19] = true ∧
    listed r (0xd0 + o) [movImmD 5] = true ∧ listed r (0xd5 + o) [cmpRI .rcx 3] = true := by
  obtain ⟨a1, h1⟩ := listed_cons2 S.l_chk (j' := 0xc3 + o) (by show _ + 4 = _; omega)
  obtain ⟨a2, h2⟩ := listed_cons2 h1 (j' := 0xc5 + o) (by show _ + 2 = _; omega)
  obtain ⟨a3, h3⟩ := listed_cons2 h2 (j' := 0xc9 + o) (by show _ + 4 = _; omega)
  obtain ⟨a4, h4⟩ := listed_cons2 h3 (j' := 0xcb + o) (by show _ + 2 = _; omega)
  obtain ⟨a5, h5⟩ := listed_cons2 h4 (j' := 0xce + o) (by show _ + 3 = _; omega)
  obtain ⟨a6, h6⟩ := listed_cons2 h5 (j' := 0xd0 + o) (by show _ + 2 = _; omega)
  obtain ⟨a7, h7⟩ := listed_cons2 h6 (j' := 0xd5 + o) (by show _ + 5 = _; omega)
  obtain ⟨a8, -⟩ := listed_cons2 h7 (j' := 0xd9 + o) (by show _ + 4 = _; omega)
  exact ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩

theorem ChkSite.parts2 {r : Routine} {o : Nat} (S : ChkSite r o) :
    listed r (0xdf + o) [movImmD 0x1c] = true ∧ listed r (0xe4 + o) [jmp32 0x8a] = true := by
  obtain ⟨a1, h1⟩ := listed_cons2 S.l_c28 (j' := 0xe4 + o) (by show _ + 5 = _; omega)
  exact ⟨a1, h1⟩

/-- The state at the error label: `rax` is the status, `rcx` the kind; the walk's memory facts hold. -/
structure ErrSt (r : Routine) (e : Env) (m : Bytes) (a : Args) (wr : Nat) (X : Address → Prop) (j code : Nat)
    (w : Cpu) : Prop where
  live : w.ms = none
  df : w.flags.df = false
  rip : w.rip = pcOf r e.link j
  rsp : w.regs.get .rsp = SP e
  rax : w.regs.get .rax = nv code
  mm : Mm e m a wr X w.mem

theorem TOut.move {r : Routine} {e : Env} {m : Bytes} {a : Args} {wr : Nat} {X : Address → Prop} {v j : Nat} {w : Cpu}
    (hu : TOut r e m a wr X v j w) (j' : Nat) (F : Flags) (hF : F.df = false) :
    TOut r e m a wr X v j' {w with rip := pcOf r e.link j', flags := F} :=
  ⟨hu.live, hF, rfl, hu.rsp, hu.rbx, hu.r12, hu.r13, hu.r14, hu.r15, hu.rbp, hu.rsi, hu.rdx, hu.rcx, hu.rax, hu.mm,
    hu.words⟩

theorem TOut.err {r : Routine} {e : Env} {m : Bytes} {a : Args} {wr : Nat} {X : Address → Prop} {v j : Nat} {w : Cpu}
    (hu : TOut r e m a wr X v j w) (j' code : Nat) (F : Flags) (hF : F.df = false) :
    ErrSt r e m a wr X j' code {w with rip := pcOf r e.link j', flags := F, regs := w.regs.set .rax (nv code)} :=
  ⟨hu.live, hF, rfl, by show (w.regs.set .rax _).get .rsp = _; rw [Regs.get_set_ne _ _ _ _ (by decide)]; exact hu.rsp,
    by show (w.regs.set .rax _).get .rax = _; rw [Regs.get_set_same], hu.mm⟩

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h
variable {r : Routine} {o wr v : Nat} {X : Address → Prop}

theorem kind_lt : (rootNode m a.type).kind < 2 ^ 64 := by
  rw [h.rootNode_eq]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _

theorem ssz_lt : (rootNode m a.type).sszSize < 2 ^ 64 := by
  rw [h.rootNode_eq]; exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt _ _

theorem count_lt : countOf m a < 2 ^ 64 := by have := h.end56; unfold countOf startOf at *; omega

/-- A compare with an immediate and an `je`-like jump as a piece over a state `TOut`. -/
theorem cmpj_tout (hm : r ∈ routines) (j j2 j3 : Nat) (i : Instr) (c : Cc) (d : Val) (jl T : Nat) (hj2 : j + i.len = j2)
    (hj3 : j2 + jl = j3) (hT : T < r.bytes.size) (l1 : listed r j [i] = true)
    (l2 : listed r j2 [⟨.jcc c d, jl⟩] = true) (nr : Crypto.X86_64.isReturn i = false) (nc : isCall i = false)
    (tgt : BitVec.ofNat 64 (r.offset + j2) + BitVec.ofNat 64 jl + d = BitVec.ofNat 64 (r.offset + T))
    {w : Cpu} {v : Nat} (hu : TOut r e m a wr X v j w) (F : Flags) (hF : F.df = false)
    (hs : X86.step i w = {w with rip := w.rip + BitVec.ofNat 64 i.len, flags := F}) (hacc : accessOf i w = [])
    (cond : Bool) (hcond : c.eval F = cond) :
    ∃ tr w1, SPiece e m a w w1 tr 2 ∧ (cond = true → TOut r e m a wr X v T w1) ∧
      (cond = false → TOut r e m a wr X v j3 w1) ∧ tr.map Prod.snd = [i, ⟨.jcc c d, jl⟩] ∧ w1.mem = w.mem := by
  obtain ⟨tr, p, obs⟩ := cmp_jcc (m := m) (a := a) hm h.adm.valid j j2 j3 i c d jl T hj2 hj3 hT l1 l2 nr nc tgt w hu.rip hu.live
    (h.mm_text hu.mm) F hs (by rw [hacc]; exact safeAcc_nil _ _) (by rw [hu.rsp]; exact h.dsp)
  refine ⟨tr, _, p, fun hc => ?_, fun hc => ?_, obs, rfl⟩
  · rw [hcond, hc, if_pos rfl]; exact hu.move T F hF
  · rw [hcond, hc]; simp only [Bool.false_eq_true, if_false]; exact hu.move j3 F hF

theorem eq9 (x : Nat) (hx : x < 2 ^ 64) (y : Nat) (hy : y < 2 ^ 64) (F : Flags) :
    Cc.e.eval (Flags.sub .q (nv x) (nv y) F) = decide (x = y) := by
  rw [Ssz.X86_64.ssz_value_level.e_sub]
  exact decide_eq_decide.mpr (nv_inj hx hy)

theorem ne9 (x : Nat) (hx : x < 2 ^ 64) (y : Nat) (hy : y < 2 ^ 64) (F : Flags) :
    Cc.ne.eval (Flags.sub .q (nv x) (nv y) F) = !decide (x = y) := by
  rw [Ssz.X86_64.ssz_value_level.ne_sub]
  exact congrArg (!·) (decide_eq_decide.mpr (nv_inj hx hy))

end Setup

end Ssz.X86_64.ssz_deserialize
