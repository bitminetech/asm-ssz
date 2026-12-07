import SszProofs.X86_64.ssz_decode_value.DecodePubPartRefWrite
import SszProofs.X86_64.ssz_decode_value.PathA7
import SszProofs.X86_64.ssz_decode_value.DecodePubSequenceBodies
import SszProofs.X86_64.ssz_decode_value.PathB5

/-! The fixed-sequence loop allocates its elements and initializes the three loop locals. -/
namespace Ssz.X86_64.ssz_decode_value.DecodePub

set_option maxRecDepth 100000

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Reference Ssz.Contract.DecodeValue MerkleRec
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_get_generalized_index (imul_eq)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt)
open Crypto.ARM64.Imported (DataAccess)

structure FixedSeqLoop (e : Env) (m : Bytes) (a : Args) (u : Cpu) (r b : Nat) (stp : DState) (k : Nat)
    (s : DState) : Prop where
  core : Core e m a u
  pc : u.rip = pcOf dv e.link 1491
  cursor : CurAt e m a u s
  r15 : u.regs.get .r15 = nv b
  l48 : lw e u 0x48 = nv ((D m a).nodeAddr (nd m a).element)
  l50 : lw e u 0x50 = nv (cnt m a - k)
  l58 : lw e u 0x58 = nv (stp.next + k * (el m a).memSize)
  kle : k ≤ cnt m a
  pre : decFixedEntries (kid m a) (nd m a).element k stp.next (el m a).memSize b (el m a).sszSize
    (stF m a r b stp) = .ok s

private theorem stack_load_value {e : Env} {m : Bytes} {a : Args} (h : Setup e m a) {u : Cpu}
    (C : Core e m a u) {j len d : Nat} {dst : GPR} (fit : d + 8 ≤ 168)
    (hd : dst ≠ .rsp ∧ dst ≠ .r12 ∧ dst ≠ .r13 ∧ dst ≠ .rbx)
    (code : listed dv j [⟨.mov .q (.reg dst) (.mem {base := some .rsp, disp := nv d}), len⟩] = true)
    (pc : u.rip = pcOf dv e.link j) :
    ∃ t v, DPiece e m a u v t 1 ∧ Core e m a v ∧ v.rip = pcOf dv e.link (j + len) ∧ v.mem = u.mem ∧
      v.regs = u.regs.set dst (lw e u d) ∧
      t.map Prod.snd = [⟨.mov .q (.reg dst) (.mem {base := some .rsp, disp := nv d}), len⟩] ∧
      accessList (observe u (t.map Prod.snd)) = [⟨false, SP e + nv d, 8⟩] := by
  obtain ⟨t, v, P, C', ip, M, I, A⟩ := stack_load h C fit hd code pc
  refine ⟨_, _, P, C', ip, M, ?_, I, A⟩
  rw [← Run.final P.run, I]
  change (X86.step ⟨.mov .q (.reg dst) (.mem {base := some .rsp, disp := nv d}), len⟩ u).regs = _
  rw [movLoad_step u C.fr.live dst .rsp (nv d) len]
  show u.regs.set dst (u.mem.readSize .q (u.regs.get .rsp + nv d)) = _
  rw [C.fr.rsp, h.sp_add]

private theorem sequencePrefixRun {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {r b : Nat} {s : DState} (L : SequenceCount e m a u r b s 1427) :
    ∃ t v, DPiece e m a u v t 3 ∧ Core e m a v ∧ CurAt e m a v s ∧ v.rip = pcOf dv e.link 1441 ∧
      v.regs.get .r8 = nv s.next ∧ v.regs.get .rax = nv (cnt m a) ∧
      v.regs.get .r14 = nv r ∧ v.regs.get .r15 = nv b ∧
      lw e v 0x48 = nv ((D m a).nodeAddr (nd m a).element) ∧ lw e v 0x50 = nv (cnt m a) ∧ lw e v 0x58 = nv s.next ∧
      t.map Prod.snd = [i1427, i1432, i1436] ∧ accessList (observe u (t.map Prod.snd)) =
        [⟨true, SP e + 0x50#64, 8⟩, ⟨false, nv a.cursor + 8#64, 8⟩, ⟨true, SP e + 0x58#64, 8⟩] := by
  obtain ⟨t₁, v₁, P₁, C₁, U₁, pc₁, R₁, _, W₁, K₁, I₁, A₁⟩ :=
    h.stLocal_piece L.core L.cursor (d := 0x50) (by decide) i1427_l L.pc
  have l50₁ : lw e v₁ 0x50 = nv (cnt m a) := W₁.trans L.count
  have l48₁ : lw e v₁ 0x48 = nv ((D m a).nodeAddr (nd m a).element) :=
    (K₁ _ (by decide) (by decide)).trans L.localElement
  have c8 : v₁.mem.readSize .q (nv (a.cursor + 8)) = nv s.next := by
    rw [show nv (a.cursor + 8) = nv a.cursor + 8#64 by rw [← BitVec.ofNat_add]]
    simpa only [C₁.fr.r13] using h.cur8_word C₁ U₁
  obtain ⟨t₂, v₂, P₂, C₂, M₂, pc₂, R₂⟩ := h.pa_load (X := a.cursor) (k := 8) (V := s.next)
    C₁ i1432_l pc₁ (by decide) C₁.fr.r13
    (fun i hi => allowed_rd (Or.inl (h.cursor_readable _ (h.cur_within 8 i (Or.inr rfl) hi)))) c8
  have I₂ := mapped_one P₂ C₁ pc₁ i1432_l
  have A₂ : accessList (observe v₁ (t₂.map Prod.snd)) = [⟨false, nv a.cursor + 8#64, 8⟩] := by
    simp [I₂, observe, accessList, accessOf_load, C₁.fr.r13]
  have r8₂ : v₂.regs.get .r8 = nv s.next := by rw [R₂, Regs.get_set_same]
  obtain ⟨t₃, v₃, P₃, C₃, U₃, pc₃, R₃, _, W₃, K₃, I₃, A₃⟩ :=
    h.stLocal_piece C₂ (CurAt.same U₁ M₂) (d := 0x58) (by decide) i1436_l pc₂
  have l58₃ : lw e v₃ 0x58 = nv s.next := W₃.trans r8₂
  have l48₃ : lw e v₃ 0x48 = nv ((D m a).nodeAddr (nd m a).element) := by
    unfold lw
    rw [K₃ 0x48 (by decide) (by decide), M₂]
    exact l48₁
  have l50₃ : lw e v₃ 0x50 = nv (cnt m a) := by
    unfold lw
    rw [K₃ 0x50 (by decide) (by decide), M₂]
    exact l50₁
  have G (g : GPR) (hg : g ≠ .r8) : v₃.regs.get g = u.regs.get g := by
    rw [R₃, R₂, Regs.get_set_ne _ _ _ _ hg.symm, R₁]
  have r8₃ : v₃.regs.get .r8 = nv s.next := by rw [R₃]; exact r8₂
  refine ⟨_, _, (P₁.append P₂).append P₃, C₃, U₃, pc₃, r8₃,
    (G _ (by decide)).trans L.count, (G _ (by decide)).trans L.dest, (G _ (by decide)).trans L.base,
    l48₃, l50₃, l58₃, ?_, ?_⟩
  · simp [List.map_append, I₁, I₂, I₃]
  · simpa only [List.append_nil, List.nil_append, List.cons_append] using
      piece_access_append (P₁.append P₂) P₃ (piece_access_append P₁ P₂ A₁ A₂) A₃

private theorem sequenceSuffixRun {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {v₄ : Cpu} {r b : Nat} {s : DState} (C₄ : Core e m a v₄)
    (cur : CurAt e m a v₄ (s.store (partRefWrite r s.next b (cnt m a))))
    (pc₄ : v₄.rip = pcOf dv e.link 1461) (hel : (nd m a).element < (D m a).nodesCount)
    (r8₄ : v₄.regs.get .r8 = nv s.next) (r15₄ : v₄.regs.get .r15 = nv b)
    (l48₄ : lw e v₄ 0x48 = nv ((D m a).nodeAddr (nd m a).element))
    (l50₄ : lw e v₄ 0x50 = nv (cnt m a)) (l58₄ : lw e v₄ 0x58 = nv s.next) :
    ∃ t v, DPiece e m a v₄ v t 7 ∧ FixedSeqLoop e m a v r b s 0 (stF m a r b s) ∧
      t.map Prod.snd = [i1461, i1466, i1470, i1476, i1480, i1484, i1487] ∧
      accessList (observe v₄ (t.map Prod.snd)) =
        [⟨false, SP e + 0x48#64, 8⟩, ⟨false, nv ((D m a).nodeAddr (nd m a).element) + 0x20#64, 8⟩,
          ⟨false, SP e + 0x50#64, 8⟩, ⟨true, nv a.cursor + 8#64, 8⟩] := by
  obtain ⟨t₅, v₅, P₅, C₅, pc₅, M₅, R₅, I₅, A₅⟩ := stack_load_value h C₄ (d := 0x48) (by decide) (by decide) i1461_l pc₄
  have cx₅ : v₅.regs.get .rcx = nv ((D m a).nodeAddr (nd m a).element) := by rw [R₅, Regs.get_set_same, lw]; exact l48₄
  obtain ⟨t₆, v₆, P₆, C₆, M₆, pc₆, R₆⟩ := h.pa_load (X := (D m a).nodeAddr (nd m a).element) (k := 32)
    (V := (el m a).memSize) C₅ i1466_l pc₅ (by decide) cx₅
    (fun i hk => allowed_rd (Or.inl (h.node_safe hel 32 (by decide) i hk)))
    (h.node_word (CurAt.same cur M₅) hel 32 (by decide))
  have I₆ := mapped_one P₆ C₅ pc₅ i1466_l
  have A₆ : accessList (observe v₅ (t₆.map Prod.snd)) =
      [⟨false, nv ((D m a).nodeAddr (nd m a).element) + 0x20#64, 8⟩] := by
    simp [I₆, observe, accessList, accessOf_load, cx₅]
  have step₇ := imulM_step v₆ C₆.fr.live .rsp 0x50#64 6
  let v₇ := X86.step i1470 v₆
  have ax₆ : v₆.regs.get .rax = nv (el m a).memSize := by rw [R₆, Regs.get_set_same]
  have R₇ : v₇.regs = v₆.regs.set .rax (nv ((el m a).memSize * cnt m a)) := by
    rw [show v₇ = _ from step₇]
    show v₆.regs.set .rax (Value.imulPair .q (v₆.regs.get .rax) (v₆.mem.readSize .q (v₆.regs.get .rsp + 0x50#64))).1 = _
    rw [imul_eq, ax₆, C₆.fr.rsp, h.sp_add, M₆, M₅, show v₄.mem.readSize .q _ = _ from l50₄, ← BitVec.ofNat_mul]
  have M₇ : v₇.mem = v₆.mem := by rw [show v₇ = _ from step₇]
  have read₇ : accessOf i1470 v₆ = [⟨false, SP e + 0x50#64, 8⟩] := by
    rw [show accessOf i1470 v₆ = _ from Acc2.imulM v₆ 6 .rsp 0x50#64, C₆.fr.rsp]
  obtain ⟨t₇, P₇, C₇⟩ := h.pa_gstep C₆ i1470_l pc₆ rfl rfl (by
    rw [read₇]
    intro acc member k hk
    simp only [List.mem_singleton] at member
    subst acc
    left
    exact h.stack_local 0x50 (by decide) k hk)
    M₇ (by change v₇.ms = none; rw [show v₇ = _ from step₇]; exact C₆.fr.live)
    (by intro g hg; change v₇.regs.get g = _; rw [R₇]; exact pa_hg (dst := .rax) (by decide) g hg)
  have pc₇ : v₇.rip = pcOf dv e.link 1476 := by
    rw [show v₇ = _ from step₇]
    show v₆.rip + _ = _
    rw [pc₆, pcOf_next]
  have I₇ := mapped_one P₇ C₆ pc₆ i1470_l
  have A₇ : accessList (observe v₆ (t₇.map Prod.snd)) = [⟨false, SP e + 0x50#64, 8⟩] := by
    simp [I₇, observe, accessList, read₇]
  have step₈ := addRIq_step v₇ C₇.fr.live .rax 7#64 4
  obtain ⟨t₈, v₈, P₈, C₈, M₈, pc₈, R₈, _⟩ := h.pa_regstep C₇ i1476_l pc₇ rfl rfl
    (accessOf_binRegImm v₇ 4 .add .q .rax 7#64) (dst := .rax) (len := 4) (by decide)
    (by rw [step₈]) (by rw [step₈]; show v₇.rip + _ = _; rw [pc₇, pcOf_next])
    (by rw [step₈]) (by rw [step₈]; exact C₇.fr.live)
  have I₈ := mapped_one P₈ C₇ pc₇ i1476_l
  have A₈ : accessList (observe v₇ (t₈.map Prod.snd)) = [] := by simp [I₈, observe, accessList, accessOf_binRegImm]
  have step₉ := andRIq_step v₈ C₈.fr.live .rax 0xfffffffffffffff8#64 4
  obtain ⟨t₉, v₉, P₉, C₉, M₉, pc₉, R₉, _⟩ := h.pa_regstep C₈ i1480_l pc₈ rfl rfl
    (accessOf_binRegImm v₈ 4 .and .q .rax 0xfffffffffffffff8#64) (dst := .rax) (len := 4) (by decide)
    (by rw [step₉]) (by rw [step₉]; show v₈.rip + _ = _; rw [pc₈, pcOf_next])
    (by rw [step₉]) (by rw [step₉]; exact C₈.fr.live)
  have I₉ := mapped_one P₉ C₈ pc₈ i1480_l
  have A₉ : accessList (observe v₈ (t₉.map Prod.snd)) = [] := by simp [I₉, observe, accessList, accessOf_binRegImm]
  have step₁₀ := ssz_get_generalized_index.addRR_step v₉ C₉.fr.live .rax .r8 3
  obtain ⟨t₁₀, v₁₀, P₁₀, C₁₀, M₁₀, pc₁₀, R₁₀, _⟩ := h.pa_regstep C₉ i1484_l pc₉ rfl rfl
    (accessOf_binRegReg v₉ 3 .add .q .rax .r8) (dst := .rax) (len := 3) (by decide)
    (by rw [step₁₀]) (by rw [step₁₀]; show v₉.rip + _ = _; rw [pc₉, pcOf_next])
    (by rw [step₁₀]) (by rw [step₁₀]; exact C₉.fr.live)
  have I₁₀ := mapped_one P₁₀ C₉ pc₉ i1484_l
  have A₁₀ : accessList (observe v₉ (t₁₀.map Prod.snd)) = [] := by simp [I₁₀, observe, accessList, accessOf_binRegReg]
  obtain ⟨t₁₁, v₁₁, P₁₁, C₁₁, pc₁₁, R₁₁, M₁₁⟩ := h.pa_store_cur (d := 8) C₁₀ (Or.inr rfl) i1487_l pc₁₀
  have I₁₁ := mapped_one P₁₁ C₁₀ pc₁₀ i1487_l
  have A₁₁ : accessList (observe v₁₀ (t₁₁.map Prod.snd)) = [⟨true, nv a.cursor + 8#64, 8⟩] := by
    simp [I₁₁, observe, accessList, accessOf_store, C₁₀.fr.r13]
  have lastMem := M₁₀.trans (M₉.trans (M₈.trans (M₇.trans (M₆.trans M₅))))
  have ax₇ : v₇.regs.get .rax = nv ((el m a).memSize * cnt m a) := by rw [R₇, Regs.get_set_same]
  have ax₉ : v₉.regs.get .rax = nv (roundUp8 ((el m a).memSize * cnt m a)) := by
    rw [R₉, Regs.get_set_same, R₈, Regs.get_set_same, ax₇, round8]
  have keep : ∀ g, g ≠ .rax → g ≠ .rcx → v₉.regs.get g = v₄.regs.get g := by
    intro g ha hc
    rw [R₉, Regs.get_set_ne _ _ _ _ ha.symm, R₈, Regs.get_set_ne _ _ _ _ ha.symm,
      R₇, Regs.get_set_ne _ _ _ _ ha.symm, R₆, Regs.get_set_ne _ _ _ _ ha.symm, R₅, Regs.get_set_ne _ _ _ _ hc.symm]
  have ax₁₀ : v₁₀.regs.get .rax = nv (s.next + roundUp8 ((el m a).memSize * cnt m a)) := by
    rw [R₁₀, Regs.get_set_same, ax₉, keep _ (by decide) (by decide), r8₄, ← BitVec.ofNat_add, Nat.add_comm]
  have keptStack := h.hstk_cur (Or.inr rfl) M₁₁
  have after := cursor_next_after h (CurAt.same cur lastMem) M₁₁
  have exactCur : CurAt e m a v₁₁ (stF m a r b s) := by
    refine ⟨after.pos, ?_, after.stores, after.keep, after.inR⟩
    have word := after.next
    rw [ax₁₀, BitVec.toNat_ofNat, Nat.mod_mod] at word
    exact word
  have lws : ∀ off, off + 8 ≤ 168 → lw e v₁₁ off = lw e v₄ off := by
    intro off fit
    rw [lw, h.loc_keep keptStack off (by omega), lastMem]
  have r15 : v₁₁.regs.get .r15 = nv b := by
    rw [R₁₁, R₁₀, Regs.get_set_ne _ _ _ _ (by decide), keep _ (by decide) (by decide)]
    exact r15₄
  have C : FixedSeqLoop e m a v₁₁ r b s 0 (stF m a r b s) :=
    ⟨C₁₁, pc₁₁, exactCur, r15, (lws 0x48 (by decide)).trans l48₄,
      by rw [lws 0x50 (by decide), l50₄, Nat.sub_zero],
      by rw [lws 0x58 (by decide), l58₄, Nat.zero_mul, Nat.add_zero], Nat.zero_le _, rfl⟩
  have p₆ := P₅.append P₆
  have p₇ := p₆.append P₇
  have p₈ := p₇.append P₈
  have p₉ := p₈.append P₉
  have p₁₀ := p₉.append P₁₀
  have a₆ := piece_access_append P₅ P₆ A₅ A₆
  have a₇ := piece_access_append p₆ P₇ a₆ A₇
  have a₈ := piece_access_append p₇ P₈ a₇ A₈
  have a₉ := piece_access_append p₈ P₉ a₈ A₉
  have a₁₀ := piece_access_append p₉ P₁₀ a₉ A₁₀
  refine ⟨_, _, p₁₀.append P₁₁, C, ?_, ?_⟩
  · change ((((((t₅ ++ t₆) ++ t₇) ++ t₈) ++ t₉) ++ t₁₀) ++ t₁₁).map Prod.snd = _
    simp only [List.map_append, I₅, I₆, I₇, I₈, I₉, I₁₀, I₁₁, List.cons_append, List.nil_append]
  · simpa only [List.append_nil, List.nil_append, List.cons_append] using piece_access_append p₁₀ P₁₁ a₁₀ A₁₁

set_option maxHeartbeats 4000000 in
private theorem sequence_init_run {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {r b : Nat} {s : DState} (L : SequenceCount e m a u r b s 1427)
    (hel : (nd m a).element < (D m a).nodesCount) (mode : ctxWrite m a.ctx = 0) :
    ∃ t v, DPiece e m a u v t 12 ∧ FixedSeqLoop e m a v r b s 0 (stF m a r b s) ∧
      t.map Prod.snd = [i1427, i1432, i1436, i1441, i1446, i1461, i1466, i1470, i1476, i1480, i1484, i1487] ∧
      accessList (observe u (t.map Prod.snd)) =
        [⟨true, SP e + 0x50#64, 8⟩, ⟨false, nv a.cursor + 8#64, 8⟩, ⟨true, SP e + 0x58#64, 8⟩,
          ⟨false, nv a.ctx + 0x10#64, 8⟩, ⟨false, SP e + 0x48#64, 8⟩,
          ⟨false, nv ((D m a).nodeAddr (nd m a).element) + 0x20#64, 8⟩, ⟨false, SP e + 0x50#64, 8⟩,
          ⟨true, nv a.cursor + 8#64, 8⟩] := by
  obtain ⟨t₃, v₃, P₃, C₃, U₃, pc₃, r8₃, _, _, r15₃, l48₃, l50₃, l58₃, I₃, A₃⟩ := sequencePrefixRun h L
  obtain ⟨t₄, v₄, P₄, C₄, pc₄, M₄, R₄, I₄, A₄⟩ := mode_jump h C₃ U₃ pc₃ mode
    (d := 13) i1441_l i1446_l (T := 1461) (by decide) (by rw [offset_eq]; rfl)
  have noWrite : writes m a = false := by simp [writes, mode]
  have cur := pa_curAt_store_meas (CurAt.same U₃ M₄) noWrite (partRefWrite r s.next b (cnt m a))
  obtain ⟨t₅, v₅, P₅, endState, I₅, A₅⟩ := sequenceSuffixRun h C₄ cur pc₄ hel
    (by rw [R₄]; exact r8₃) (by rw [R₄]; exact r15₃)
    (by unfold lw; rw [M₄]; exact l48₃) (by unfold lw; rw [M₄]; exact l50₃) (by unfold lw; rw [M₄]; exact l58₃)
  refine ⟨_, _, (P₃.append P₄).append P₅, endState, ?_, ?_⟩
  · simp [List.map_append, I₃, I₄, I₅]
  · simpa only [List.append_nil, List.nil_append, List.cons_append] using
      piece_access_append (P₃.append P₄) P₅ (piece_access_append P₃ P₄ A₃ A₄) A₅

def fixedSequenceWriteInitCode : List Instr :=
  [i1427, i1432, i1436] ++ partRefWriterCode .r8 .rax ++ [i1461, i1466, i1470, i1476, i1480, i1484, i1487]

def fixedSequenceWriteInitAccess (e : Env) (m : Bytes) (a : Args) (r : Nat) : List DataAccess :=
  [⟨true, SP e + 0x50#64, 8⟩, ⟨false, nv a.cursor + 8#64, 8⟩, ⟨true, SP e + 0x58#64, 8⟩] ++
    partRefWriterAccess a r ++
      [⟨false, SP e + 0x48#64, 8⟩, ⟨false, nv ((D m a).nodeAddr (nd m a).element) + 0x20#64, 8⟩,
        ⟨false, SP e + 0x50#64, 8⟩, ⟨true, nv a.cursor + 8#64, 8⟩]

set_option maxHeartbeats 2500000 in
theorem sequenceWriteInitRun {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
    {u : Cpu} {r b : Nat} {s : DState} (L : SequenceCount e m a u r b s 1427)
    (hel : (nd m a).element < (D m a).nodesCount) (wr : writes m a = true)
    (part : PartAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) r b s)
    {fin : DState} (hfin : walk m a = .ok fin) (hmem : partRefWrite r s.next b (cnt m a) ∈ fin.writes)
    (pre : ∃ ws, fin.writes = (s.store (partRefWrite r s.next b (cnt m a))).writes ++ ws) :
    ∃ t v, DPiece e m a u v t 16 ∧ FixedSeqLoop e m a v r b s 0 (stF m a r b s) ∧
      t.map Prod.snd = fixedSequenceWriteInitCode ∧ accessList (observe u (t.map Prod.snd)) = fixedSequenceWriteInitAccess e m a r := by
  obtain ⟨t₃, v₃, P₃, C₃, U₃, pc₃, r8₃, ax₃, r14₃, r15₃, l48₃, l50₃, l58₃, I₃, A₃⟩ := sequencePrefixRun h L
  have countFit : cnt m a < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (sc_lt m a)
  obtain ⟨t₄, v₄, P₄, C₄, pc₄, cur₄, R₄, stk₄, I₄, A₄⟩ := partRefWriterObserved h C₃ U₃ pc₃ wr (by decide)
    r14₃ r15₃ r8₃ ax₃ (part_b_le h.entry part) (part_next_lt h.entry part) countFit hfin hmem pre
    i1441_l i1446_l i1448_l i1451_l i1454_l i1457_l
  obtain ⟨t₅, v₅, P₅, endState, I₅, A₅⟩ := sequenceSuffixRun h C₄ cur₄ pc₄ hel
    ((R₄ _ (by decide)).trans r8₃) ((R₄ _ (by decide)).trans r15₃)
    ((h.loc_keep stk₄ 0x48 (by decide)).trans l48₃) ((h.loc_keep stk₄ 0x50 (by decide)).trans l50₃)
    ((h.loc_keep stk₄ 0x58 (by decide)).trans l58₃)
  refine ⟨_, _, (P₃.append P₄).append P₅, endState, ?_, ?_⟩
  · simp [fixedSequenceWriteInitCode, List.map_append, I₃, I₄, I₅]
  · exact piece_access_append (P₃.append P₄) P₅ (piece_access_append P₃ P₄ A₃ A₄) A₅

theorem sequence_init_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {u₁ u₂ : Cpu} {r b : Nat} {s₁ s₂ : DState}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a)
    (kind : ((nd m₁ a).kind = kindVector ∨ (nd m₁ a).kind = kindList))
    (mode₁ : ctxWrite m₁ a.ctx = 0) (mode₂ : ctxWrite m₂ a.ctx = 0)
    (L₁ : SequenceCount e₁ m₁ a u₁ r b s₁ 1427) (L₂ : SequenceCount e₂ m₂ a u₂ r b s₂ 1427) :
    ∃ t₁ v₁ t₂ v₂, DPiece e₁ m₁ a u₁ v₁ t₁ 12 ∧ DPiece e₂ m₂ a u₂ v₂ t₂ 12 ∧
      FixedSeqLoop e₁ m₁ a v₁ r b s₁ 0 (stF m₁ a r b s₁) ∧
      FixedSeqLoop e₂ m₂ a v₂ r b s₂ 0 (stF m₂ a r b s₂) ∧
      SameObs e₁ e₂ (observe u₁ (t₁.map Prod.snd)) (observe u₂ (t₂.map Prod.snd)) := by
  have node : nd m₂ a = nd m₁ a := A.nodeRecord h₁.entry
  have kind₂ : (nd m₂ a).kind = kindVector ∨ (nd m₂ a).kind = kindList := by rwa [node]
  obtain ⟨t₁, v₁, P₁, C₁, I₁, O₁⟩ := sequence_init_run h₁ L₁ (pe_elem h₁.entry kind) mode₁
  obtain ⟨t₂, v₂, P₂, C₂, I₂, O₂⟩ := sequence_init_run h₂ L₂ (pe_elem h₂.entry kind₂) mode₂
  refine ⟨_, _, _, _, P₁, P₂, C₁, C₂, ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E I₁ I₂ ?_ ?_⟩
  · intro i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
    rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · rw [I₁] at O₁
    rw [I₂] at O₂
    have sp : SP e₁ = SP e₂ := by unfold SP; rw [E.rsp]
    rw [O₁, O₂, sp, A.elementAddr h₁.entry]

end Ssz.X86_64.ssz_decode_value.DecodePub
