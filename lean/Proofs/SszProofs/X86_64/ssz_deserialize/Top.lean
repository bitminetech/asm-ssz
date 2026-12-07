import SszProofs.X86_64.ssz_deserialize_size.TopBlocks
import SszProofs.X86_64.ssz_deserialize.Ctx

/-! DE_TOP, first part: `xor %r15d, %r15d` (first call only), then the twelve instructions
`topT` and `je`: from the state at 0x88 to the state at the fixed-size branch (0xbf) or the
variable-size branch (0x123). `Mm` is the memory the walk keeps (off the stack and off the
written bytes `X` it is the entry memory); `TWords` are the words DE_TOP stores. -/
namespace Ssz.X86_64.ssz_deserialize
open Ssz.X86_64.DeSer (dsz dsr jbI leaZ jcc8 jcc32 jmp8 jmp32 callI cmpRI cmpRR testRR movImmD zeroR15 subRR addRI8 preD ctxD topA fixChk argD fixB fixE fixT varB varE varT endB l_enter_s l_pre_s l_jb_s l_ctx_s l_top_s l_je_s l_chk_s l_jne5_s l_c28_s l_fixB_s l_fixCall_s l_fixE_s l_fixT_s l_varB_s l_varCall_s l_varE_s l_varT_s l_end_s l_zero_s l_ok_s l_leave_s l_ret_s size_s sizeChk zeroL wrB l_enter_r l_pre_r l_jb_r l_ctx_r l_top_r l_je_r l_chk_r l_jne5_r l_c28_r l_fixB_r l_fixCall_r l_fixE_r l_fixT_r l_varB_r l_varCall_r l_varE_r l_varT_r l_end_r l_zero_r l_sizeChk_r l_jb2_r l_zeroL_r l_wr_r l_top2_r l_je2_r l_chk2_r l_jne52_r l_c282_r l_fixB2_r l_fixCall2_r l_fixE2_r l_fixT2_r l_varB2_r l_varCall2_r l_varE2_r l_varT2_r l_end2_r l_zero2_r l_leave_r l_ret_r size_r ctx_plain arg_plain leaZ_step ctxN ctxM1 ctxF ctxM ctx_facts ctx_access ctx_rsp ctx_straight arg_facts arg_access arg_rsp arg_straight pre_plain pre_facts pre_access pre_rsp pre_straight topT topT_plain leaIdx1_step topS topC topM topT_facts topT_access topT_rsp topT_straight fixB_plain varB_plain fixM1 fixM varM fixB_facts varB_facts fixB_access varB_access fixB_rsp varB_rsp fixB_straight varB_straight )

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 Ssz.Contract.Deserialize MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI)
open Ssz.X86_64.ssz_hash_tree_root (rd_over u64_of_read read_same)

/-- The encoding's start and count, in the contract's terms. -/
def startOf (m : Bytes) (a : Args) : Nat := a.serialized + byteListOffset m a.serialized
def countOf (m : Bytes) (a : Args) : Nat := byteListCount m a.serialized

/-- The memory facts of every state of the walk: the bytes `X` (inside the write footprint,
containing the `Ctx` bytes) are the only ones off the stack that differ from the entry. -/
structure Mm (e : Env) (m : Bytes) (a : Args) (wr : Nat) (X : Address → Prop) (M : Mem) : Prop where
  xw : ∀ p, X p → writable m a p
  hX : ∀ p, CtxBytes a p → X p
  keep : ∀ p, ¬stack e p → ¬X p → M.read p = m p
  saved : Saved e M
  ctx : CtxWords e m a wr M

/-- The words DE_TOP stores: the slot's `p` and `b`, the scope, the cursor's `pos`, `ctx.end`. -/
structure TWords (e : Env) (m : Bytes) (a : Args) (v : Nat) (M : Mem) : Prop where
  p : M.readSize .q (SP e) = nv v
  b : M.readSize .q (SP e + 8) = nv v
  scope : M.readSize .q (SP e + 0x18) = nv (countOf m a)
  pos : M.readSize .q (SP e + 0x20) = nv (startOf m a)
  fin : M.readSize .q (nv (a.scratch + 120)) = nv (startOf m a + countOf m a)

/-- The state at the start of DE_TOP's loads (offset `0x8b + o`), with `r15 = v`. -/
structure TIn (r : Routine) (e : Env) (m : Bytes) (a : Args) (o wr : Nat) (X : Address → Prop) (v : Nat) (u : Cpu) :
    Prop where
  live : u.ms = none
  df : u.flags.df = false
  rip : u.rip = pcOf r e.link (0x8b + o)
  rsp : u.regs.get .rsp = SP e
  rbx : u.regs.get .rbx = nv (a.scratch + 96)
  r12 : u.regs.get .r12 = nv (rootAddr m a)
  r13 : u.regs.get .r13 = nv a.serialized
  r14 : u.regs.get .r14 = nv a.value
  r15 : u.regs.get .r15 = nv v
  rbp : u.regs.get .rbp = nv a.scratch
  mm : Mm e m a wr X u.mem

/-- The state at the branch on `ssz_size` (offset `j`): `rsi` start, `rdx` count, `rcx` kind,
`rax` `ssz_size`. -/
structure TOut (r : Routine) (e : Env) (m : Bytes) (a : Args) (wr : Nat) (X : Address → Prop) (v j : Nat) (w : Cpu) :
    Prop where
  live : w.ms = none
  df : w.flags.df = false
  rip : w.rip = pcOf r e.link j
  rsp : w.regs.get .rsp = SP e
  rbx : w.regs.get .rbx = nv (a.scratch + 96)
  r12 : w.regs.get .r12 = nv (rootAddr m a)
  r13 : w.regs.get .r13 = nv a.serialized
  r14 : w.regs.get .r14 = nv a.value
  r15 : w.regs.get .r15 = nv v
  rbp : w.regs.get .rbp = nv a.scratch
  rsi : w.regs.get .rsi = nv (startOf m a)
  rdx : w.regs.get .rdx = nv (countOf m a)
  rcx : w.regs.get .rcx = nv (rootNode m a.type).kind
  rax : w.regs.get .rax = nv (rootNode m a.type).sszSize
  mm : Mm e m a wr X w.mem
  words : TWords e m a v w.mem

theorem CtxWords.transfer' {e : Env} {m : Bytes} {a : Args} {wr : Nat} {M M' : Mem} (h : CtxWords e m a wr M)
    (fit : a.scratch + 144 ≤ 2 ^ 64)
    (s : ∀ p, CtxBytes a p → ¬Within (a.scratch + 120) 8 p → M'.read p = M.read p) : CtxWords e m a wr M' := by
  have w (x : Nat) (lo : a.scratch + 8 ≤ x ∧ x + 8 ≤ a.scratch + 32 ∨ a.scratch + 96 ≤ x ∧ x + 8 ≤ a.scratch + 120 ∨
      a.scratch + 128 ≤ x ∧ x + 8 ≤ a.scratch + 144) :
      M'.readSize .q (nv x) = M.readSize .q (nv x) :=
    read_same x (by omega) (fun j hj => s _ (by
      unfold CtxBytes Within; rw [toNat_ofNat_lt (by omega)]; omega) (by
      unfold Within; rw [toNat_ofNat_lt (by omega)]; omega))
  exact ⟨(w _ (by omega)).trans h.nodes, (w _ (by omega)).trans h.fields, (w _ (by omega)).trans h.write,
    (w _ (by omega)).trans h.sha, (w _ (by omega)).trans h.zero, (w _ (by omega)).trans h.s0,
    (w _ (by omega)).trans h.s8, (w _ (by omega)).trans h.s16⟩

theorem writtenExtent_le (m : Bytes) (a : Args) : Ssz.Contract.Deserialize.writtenExtent m a ≤ Ssz.Contract.Deserialize.valueExtent m a := by
  unfold Ssz.Contract.Deserialize.writtenExtent Ssz.Contract.Deserialize.valueExtent
  by_cases hs : (root m a).sszSize = 0
  · rw [if_pos hs, if_pos hs]
    split
    · exact Nat.min_le_right _ _
    · exact Nat.zero_le _
  · rw [if_neg hs, if_neg hs]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem apSizeType : Apart a.value (Ssz.Contract.Deserialize.valueExtent m a) a.type (descriptorAt m a.type).size := h.entry.2.2.2.2.2.2.2.1
theorem apSizeSer : Apart a.value (Ssz.Contract.Deserialize.valueExtent m a) a.serialized (byteListSize m a.serialized) :=
  h.entry.2.2.2.2.2.2.2.2.1
theorem apScrSer : Apart a.scratch (scratchSize m a.scratch) a.serialized (byteListSize m a.serialized) :=
  h.entry.2.2.2.2.2.2.2.2.2.2.1
theorem hdrOk : byteListOffset m a.serialized + byteListCount m a.serialized ≤ byteListSize m a.serialized ∧
    24 ≤ byteListOffset m a.serialized ∧ a.serialized + byteListSize m a.serialized ≤ 2 ^ 64 := by
  obtain ⟨_, lo, _, fits, fit⟩ := h.entry.2.1
  exact ⟨fits, lo, fit⟩
theorem end56 : startOf m a + countOf m a ≤ 2 ^ 56 := h.entry.2.2.2.2.2.2.2.2.2.2.2.1

/-- A byte in the serialized buffer or in the descriptor is not writable. -/
theorem ser_nw {p : Val} (hp : a.serialized ≤ p.toNat ∧ p.toNat < a.serialized + byteListSize m a.serialized) :
    ¬writable m a p := by
  have wl := writtenExtent_le m a
  have s1 := h.apSizeSer
  have s2 := h.apScrSer
  unfold Apart at s1 s2
  rintro (q | q)
  · unfold Within at q; omega
  · unfold scratchBytes Within at q; omega

theorem desc_nw {p : Val} (hp : a.type ≤ p.toNat ∧ p.toNat < a.type + (descriptorAt m a.type).size) :
    ¬writable m a p := by
  have wl := writtenExtent_le m a
  have s1 := h.apSizeType
  have s2 := h.apScrType
  unfold Apart at s1 s2
  rintro (q | q)
  · unfold Within at q; omega
  · unfold scratchBytes Within at q; omega

/-- A word of non-stack, non-`X` bytes of the entry memory. -/
theorem u64_mm {wr : Nat} {X : Address → Prop} {M : Mem} (hM : Mm e m a wr X M) (x : Nat)
    (hx : ∀ j < 8, ¬stack e (nv (x + j)) ∧ ¬X (nv (x + j))) : M.readSize .q (nv x) = nv (u64At m x) :=
  u64_read_local m M _ (fun j hj => hM.keep _ (hx j hj).1 (hx j hj).2)

theorem atc_mm {r : Routine} {u : Cpu} (hu : AtC r e m a u) (hb : Big m a) :
    Mm e m a 0 (CtxBytes a) u.mem := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  refine ⟨fun p cb => h.ctx_w hb p cb, fun p cb => cb, fun p ns nc => ?_, ?_, ?_⟩
  · rw [hu.mem, ctx_keep _ (by omega) p nc, h.keep0_M1 p ns, h.adm.memory]
  · intro p lo hi
    rw [hu.mem, ctx_keep _ (by omega) p (fun cb => by
      have := (h.stack_out p (h.stack_frame p (by omega) hi)).1
      rcases cb with cb | cb <;> (unfold Within at cb; omega))]
  · rw [hu.mem]; exact ctx_words _ (by omega)

end Setup

end Ssz.X86_64.ssz_deserialize
