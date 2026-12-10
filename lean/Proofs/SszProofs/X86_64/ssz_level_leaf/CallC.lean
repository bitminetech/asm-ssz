import SszProofs.X86_64.ssz_level_leaf.Packed2
import SszProofs.X86_64.ssz_child_level.Equal
import SszProofs.X86_64.MerkleRecCall
import SszProofs.Reference.CallSiteLeaf

/-! The value path of `ssz_level_leaf` up to `ssz_level_root`: the child block at 0x6e and
the `call` of `ssz_child_level` at 0x7e through `ssz_child_level.equal`. The callee's
stack region is `[R - 160, R - 56)` (R the entry RSP). -/
namespace Ssz.X86_64.ssz_level_leaf
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.LevelLeaf Ssz.Contract.L0 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite.LeafCall
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved leaI)
open Crypto.ARM64.Imported (DataAccess)


theorem calleeName_cl (link : Link) (valid : link.Valid) :
    calleeName link (link.base + BitVec.ofNat 64 child_level.offset) = "ssz_child_level" := by
  unfold calleeName
  have ne : link.base + BitVec.ofNat 64 child_level.offset ≠ link.sha := by
    intro c
    have t := valid.text
    have ap := valid.apart
    have := congrArg BitVec.toNat c
    rw [BitVec.toNat_add, show (BitVec.ofNat 64 child_level.offset).toNat = 0x250 from rfl] at this
    have ts : textSize = 0x2e40 := rfl
    have is : Crypto.X86_64.image.size = 1200 := ssz_hash_pair.Witness.image_size
    rw [Nat.mod_eq_of_lt (by omega)] at this
    omega
  rw [if_neg ne]
  have hf : (fun r : Routine => link.base + BitVec.ofNat 64 r.offset == link.base + BitVec.ofNat 64 child_level.offset) =
      (fun r : Routine => BitVec.ofNat 64 r.offset == BitVec.ofNat 64 child_level.offset) := by
    funext r
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨fun h => by have := congrArg (· - link.base) h; simpa using this, fun h => by rw [h]⟩
  rw [hf]
  decide +kernel

/-- The state at the call of `ssz_child_level` (offset 0x7e). -/
structure AtC (e : Env) (m : Bytes) (a : Args) (u : Cpu) : Prop where
  live : u.ms = none
  df : u.flags.df = false
  rip : u.rip = pcAt e.link 0x7e
  rsp : u.regs.get .rsp = SP e
  rbx : u.regs.get .rbx = nv a.ctx
  rbp : u.regs.get .rbp = nv (a.work + 8)
  r12 : u.regs.get .r12 = nv a.level
  r13 : u.regs.get .r13 = nv a.index
  r14 : u.regs.get .r14 = nv a.work
  r15 : u.regs.get .r15 = nv a.out
  rdi : u.regs.get .rdi = nv a.ctx
  rsi : u.regs.get .rsi = nv a.level
  rdx : u.regs.get .rdx = nv a.index
  rcx : u.regs.get .rcx = nv (a.work + 8)
  mem : u.mem = M1 e

/-- The state after `ssz_child_level` returns (offset 0x83): the status is in RAX. At a gap the
status is not 0 and the child buffer is as it was; else the status is 0 and the child `Level` is
written. The walk fields of `level` are as `childLevel` moves them in both cases. -/
structure AfterC (e : Env) (m : Bytes) (a : Args) (f : Cpu) : Prop where
  live : f.ms = none
  text : TextLoaded e.link f.mem
  df : f.flags.df = false
  rip : f.rip = pcAt e.link 0x83
  rsp : f.regs.get .rsp = SP e
  rbx : f.regs.get .rbx = nv a.ctx
  rbp : f.regs.get .rbp = nv (a.work + 8)
  r12 : f.regs.get .r12 = nv a.level
  r13 : f.regs.get .r13 = nv a.index
  r14 : f.regs.get .r14 = nv a.work
  r15 : f.regs.get .r15 = nv a.out
  saved : Saved e f.mem
  keepW : ∀ p, ¬stack e p → ¬Within (a.work + 8) 96 p → ¬walkBytes a.level p → f.mem.read p = m p
  gapRax : childGap (D m a) (L m a) (idx m a) = true → (f.regs.get .rax).toNat ≠ 0
  okRax : childGap (D m a) (L m a) (idx m a) = false → f.regs.get .rax = 0
  hold : childGap (D m a) (L m a) (idx m a) = false →
    HoldsLevel f.mem.read (leafChildLevelAt a.work) (childLevel (D m a) m (L m a) (idx m a)).1
  walkI : HoldsU64 f.mem.read (a.level + 64) (childLevel (D m a) m (L m a) (idx m a)).2.1
  walkV : HoldsU64 f.mem.read (a.level + 72) (childLevel (D m a) m (L m a) (idx m a)).2.2

/-- The state at the root block (offset 0xa9): the child is not a gap. -/
structure AtB (e : Env) (m : Bytes) (a : Args) (f : Cpu) : Prop where
  live : f.ms = none
  text : TextLoaded e.link f.mem
  df : f.flags.df = false
  rip : f.rip = pcAt e.link 0xa9
  rsp : f.regs.get .rsp = SP e
  rbx : f.regs.get .rbx = nv a.ctx
  rbp : f.regs.get .rbp = nv (a.work + 8)
  r12 : f.regs.get .r12 = nv a.level
  r13 : f.regs.get .r13 = nv a.index
  r14 : f.regs.get .r14 = nv a.work
  r15 : f.regs.get .r15 = nv a.out
  saved : Saved e f.mem
  keepW : ∀ p, ¬stack e p → ¬Within (a.work + 8) 96 p → ¬walkBytes a.level p → f.mem.read p = m p
  hold : HoldsLevel f.mem.read (leafChildLevelAt a.work) (childLevel (D m a) m (L m a) (idx m a)).1
  walkI : HoldsU64 f.mem.read (a.level + 64) (childLevel (D m a) m (L m a) (idx m a)).2.1
  walkV : HoldsU64 f.mem.read (a.level + 72) (childLevel (D m a) m (L m a) (idx m a)).2.2
  ng : childGap (D m a) (L m a) (idx m a) = false

/-- The state at the gap block (offset 0x88): the child is a gap. -/
structure AtG (e : Env) (m : Bytes) (a : Args) (f : Cpu) : Prop where
  live : f.ms = none
  text : TextLoaded e.link f.mem
  df : f.flags.df = false
  rip : f.rip = pcAt e.link 0x88
  rsp : f.regs.get .rsp = SP e
  r12 : f.regs.get .r12 = nv a.level
  r15 : f.regs.get .r15 = nv a.out
  saved : Saved e f.mem
  keepW : ∀ p, ¬stack e p → ¬Within (a.work + 8) 96 p → ¬walkBytes a.level p → f.mem.read p = m p
  walkI : HoldsU64 f.mem.read (a.level + 64) (childLevel (D m a) m (L m a) (idx m a)).2.1
  walkV : HoldsU64 f.mem.read (a.level + 72) (childLevel (D m a) m (L m a) (idx m a)).2.2
  g : childGap (D m a) (L m a) (idx m a) = true

/-- The callee environment of the call at 0x7e. -/
def cenvC (e : Env) (v : Cpu) : Env := ⟨e.link, X86.step callC v, e.authority, 104⟩

/-- The callee's contract memory. -/
abbrev mcC (v : Cpu) : Bytes := fun p => (X86.step callC v).mem.read p

/-- The child slot of a leaf that is not packed and not a gap is valid. -/
theorem child_valid {m : Bytes} {a : Args} (he : Ssz.Contract.LevelLeaf.entry m a) (hmode : (L m a).mode ≠ modePacked)
    (hg : childGap (D m a) (L m a) (idx m a) = false) :
    SlotValid (descriptorAt m a.desc) m (childOf m a).1 (childOf m a).2 := by
  obtain ⟨⟨hv, _⟩, hL, _, _, _, _, hk, _⟩ := id he
  by_cases hmp : (L m a).mode = modePositions
  · obtain ⟨f, hf⟩ := ChildSlot.positionField_of_not_gap (descriptorAt m a.desc) (L m a) (idx m a) hmp hg
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hs, _⟩ := ChildPositions.pos_record m a.desc a.node a.slot _ _ f hv hL hmp hf
    have h := ChildSlot.childSlot_pos (descriptorAt m a.desc) m (L m a) (idx m a) hmp f hf
    show SlotValid _ _ (ChildSlot.childSlot (descriptorAt m a.desc) m (L m a) (idx m a)).1
      (ChildSlot.childSlot (descriptorAt m a.desc) m (L m a) (idx m a)).2
    rw [h]; exact hs
  · exact (ChildMain.child_slot m a.desc a.node a.slot _ _ hv hL hmode hmp hk).2.1

/-- The work area of a leaf whose child is not a gap holds at least 176 bytes. -/
theorem work_big {m : Bytes} {a : Args} (he : Ssz.Contract.LevelLeaf.entry m a) (hm : (L m a).mode ≠ modePacked)
    (hg : childGap (D m a) (L m a) (idx m a) = false) :
    a.work + 176 ≤ a.work + workSize m a.work := by
  obtain ⟨_, e2, _, _, wE, wF⟩ := work_facts he hm
  have wN := work_need he hm hg
  obtain ⟨⟨hv, _⟩, _⟩ := id he
  have hcv := child_valid he hm hg
  have own := SubtreeContract.own_le_need m a.desc (childOf m a).1 hv hcv.1
  unfold subtreeOwnBytes at own
  have wN' : workNeed (descriptorAt m a.desc) (childOf m a).1 ≤ leafChildWorkSize (workSize m a.work) := wN
  unfold leafChildWorkSize levelSize at wN'
  omega

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} {N : Nat} (h : Setup e m a N)
include h

set_option maxHeartbeats 2000000 in
/-- The work area of a leaf that is a value holds at least 104 bytes. -/
theorem work_room (hm : (L m a).mode ≠ modePacked) :
    a.work + 104 ≤ a.work + workSize m a.work ∧ a.work + workSize m a.work ≤ 2 ^ 64 := by
  obtain ⟨c0, e2, c8, w8, wE, wF⟩ := work_facts h.entry hm
  obtain ⟨⟨hv, _⟩, hL, _, _, _, _, h5, h6, _⟩ := h.entry
  have hn := ChildShape.leaf_room m a.desc a.node a.slot (L m a) (idx m a) hv hL hm h5
  obtain ⟨⟨_, hneed, _⟩, _⟩ := h6 hm
  have hw : 8 + levelSize ≤ workSize m a.work := le_trans hn (le_trans (le_max_right _ _) hneed)
  unfold levelSize at hw
  exact ⟨by omega, wF⟩

/-- The child block: from 0x6e to the call at 0x7e. -/
theorem child_block {u : Cpu} (hu : AtJ e m a 0x6e u) : ∃ tr v, LPiece e m a N u v tr 5 ∧ AtC e m a v := by
  have dsp : (e.cpu.regs.get .rsp + 8 - SP e).toNat ≤ N := by rw [h.depth_sp]; have := h.big; omega
  have text : TextLoaded e.link u.mem := by rw [hu.mem]; exact h.keep0_text h.keep0_M1
  obtain ⟨tr, p⟩ := block_piece (N := N) (Al := Allowed m a) (C := CallOk) ll member 0x6e childB l_child u hu.rip
    (child_straight u hu.live e.link text) child_plain (by rw [child_access]; exact safeAcc_nil _ _)
    (fun x hx => by rw [child_rsp u hu.live x hx, hu.rsp]; exact dsp)
  obtain ⟨l, rip, mem, fl, rbp, rdi, rsi, rdx, rcx, oth⟩ := child_facts u hu.live
  have w8 : u.regs.get .r14 + 8 = nv (a.work + 8) := by rw [hu.r14, nv_add]; rfl
  refine ⟨tr, _, p, ⟨l, by rw [fl, hu.df], by rw [rip, hu.rip, pcOf_next], ?_, ?_, by rw [rbp, w8], ?_, ?_, ?_, ?_,
    by rw [rdi, hu.rbx], by rw [rsi, hu.r12], by rw [rdx, hu.r13], by rw [rcx, w8], by rw [mem, hu.mem]⟩⟩
  · rw [oth .rsp (by decide) (by decide) (by decide) (by decide) (by decide), hu.rsp]
  · rw [oth .rbx (by decide) (by decide) (by decide) (by decide) (by decide), hu.rbx]
  · rw [oth .r12 (by decide) (by decide) (by decide) (by decide) (by decide), hu.r12]
  · rw [oth .r13 (by decide) (by decide) (by decide) (by decide) (by decide), hu.r13]
  · rw [oth .r14 (by decide) (by decide) (by decide) (by decide) (by decide), hu.r14]
  · rw [oth .r15 (by decide) (by decide) (by decide) (by decide) (by decide), hu.r15]

theorem callC_step_eq (v : Cpu) (c : AtC e m a v) :
    X86.step callC v = {v with regs := v.regs.set .rsp (nv ((e.cpu.regs.get .rsp).toNat - 64)), mem := v.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 64)) (pcAt e.link 0x83), rip := e.link.base + BitVec.ofNat 64 child_level.offset} := by
  have r := h.room; have := h.big
  have tgt := callC_target e.link
  have st := call_step v c.live 0xfffffffffffffe3d 5 (by
    rw [c.rip, tgt]; exact h.adm.valid.canonicalText _ (by decide +kernel))
  have r8 : v.regs.get .rsp - 8 = nv ((e.cpu.regs.get .rsp).toNat - 64) := by
    rw [c.rsp]; unfold SP; rw [← h.rsp_sub 56 (by omega), ← h.rsp_sub 64 (by omega)]; bv_omega
  rw [callC, st, r8, c.rip, tgt, pcOf_next]

theorem cenvC_rsp (v : Cpu) (c : AtC e m a v) :
    (cenvC e v).cpu.regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 64) := by
  show (X86.step callC v).regs.get .rsp = _
  rw [h.callC_step_eq v c]; simp

theorem cstackC_iff (v : Cpu) (c : AtC e m a v) (p : Address) :
    stack (cenvC e v) p ↔ (e.cpu.regs.get .rsp).toNat - 160 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 56 := by
  have r := h.room; have := h.big
  have hr : ((cenvC e v).cpu.regs.get .rsp).toNat = (e.cpu.regs.get .rsp).toNat - 64 := by
    rw [h.cenvC_rsp v c, toNat_ofNat_lt (by omega)]
  rw [stack_iff_gen (cenvC e v) (by rw [hr]; show 104 ≤ _; omega) (by rw [hr]; omega), hr,
    show (cenvC e v).bound = 104 from rfl]
  constructor <;> intro q <;> omega

theorem cstackC_sub (v : Cpu) (c : AtC e m a v) (p : Address) (hp : stack (cenvC e v) p) : stack e p := by
  have := h.room; have := h.big
  rw [h.cstackC_iff v c] at hp; rw [h.stack_iff]; omega

/-- The call memory off the pushed return slot `[R - 64, R - 56)`. -/
theorem mcC_eq (v : Cpu) (c : AtC e m a v) (p : Val)
    (hp : p.toNat < (e.cpu.regs.get .rsp).toNat - 64 ∨ (e.cpu.regs.get .rsp).toNat - 56 ≤ p.toNat) :
    mcC v p = (M1 e).read p := by
  have r := h.room; have := h.big
  show (X86.step callC v).mem.read p = _
  rw [h.callC_step_eq v c, ← c.mem]
  exact store_nat_outside _ _ (by omega) _ _ (by omega)

theorem mcC_off (v : Cpu) (c : AtC e m a v) (p : Val) (ns : ¬stack e p) : mcC v p = m p := by
  have r := h.room; have := h.big
  have hp := (h.stack_iff p).not.mp ns
  rw [h.mcC_eq v c p (by omega), h.keep0_M1 p ns, h.adm.memory]

theorem adm_child (v : Cpu) (c : AtC e m a v) (hm : (L m a).mode ≠ modePacked)
    (incl : ∀ p, Ssz.Contract.ChildLevel.readable (mcC v) (clArgs a) p → readable m a p)
    (inclW : ∀ p, Ssz.Contract.ChildLevel.writable (mcC v) (clArgs a) p → writable m a p) :
    Admissible child_level (ssz_child_level.args (clArgs a)) (Ssz.Contract.ChildLevel.readable (mcC v) (clArgs a))
      (Ssz.Contract.ChildLevel.writable (mcC v) (clArgs a)) (cenvC e v) (mcC v) := by
  have r := h.room
  have := h.big
  have st := h.callC_step_eq v c
  have code_same : ∀ p, code e.link p → (X86.step callC v).mem.read p = e.cpu.mem.read p := by
    intro p hc
    have ns : ¬stack e p := fun st' => (h.adm.stackApart p st').1 hc
    exact (h.mcC_off v c p ns).trans (h.adm.memory p).symm
  have wr := h.work_room hm
  have cf : a.ctx + 64 ≤ 2 ^ 64 := h.entry.1.2.2.1
  have lf := h.levelFits
  have xf := h.indexFits
  exact {
    valid := h.adm.valid
    loaded := ssz_child_level.loaded_frame h.adm.loaded code_same
    live := by show (X86.step callC v).ms = none; rw [st]; exact c.live
    pc := by show (X86.step callC v).rip = _; rw [st]; rfl
    memory := fun _ => rfl
    argCount := by simp [ssz_child_level.args]
    argFit := by
      intro x hx
      simp only [ssz_child_level.args, clArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · unfold leafChildLevelAt; omega
    argValues := by
      intro i hi
      have g (q : GPR) (hq : q ≠ .rsp) : (cenvC e v).cpu.regs.get q = v.regs.get q := by
        show (X86.step callC v).regs.get q = _; rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hq)]
      match i, hi with
      | 0, _ => show (cenvC e v).cpu.regs.get .rdi = nv a.ctx; rw [g _ (by decide), c.rdi]
      | 1, _ => show (cenvC e v).cpu.regs.get .rsi = nv a.level; rw [g _ (by decide), c.rsi]
      | 2, _ => show (cenvC e v).cpu.regs.get .rdx = nv a.index; rw [g _ (by decide), c.rdx]
      | 3, _ => show (cenvC e v).cpu.regs.get .rcx = nv (a.work + 8); rw [g _ (by decide), c.rcx]
    direction := by show (X86.step callC v).flags.df = false; rw [st]; exact c.df
    aligned := by rw [h.cenvC_rsp v c, toNat_ofNat_lt (by omega)]; have := h.aligned; omega
    stackFits := by rw [h.cenvC_rsp v c, toNat_ofNat_lt (by omega)]; show 104 ≤ _ ∧ _; omega
    returnCanonical := by
      show canonical ((X86.step callC v).mem.readSize .q ((X86.step callC v).regs.get .rsp)) = true
      rw [st]; simp only [Regs.get_set_same]; rw [load_store]
      exact pcOf_canonical ll member e.link h.adm.valid _ (by rw [size_eq]; decide)
    stackApart := by
      intro p hp
      have cs' := h.cstackC_sub v c p hp
      exact ⟨(h.adm.stackApart p cs').1, fun rd => h.readable_not_stack (incl p rd) cs',
        fun wr => h.writable_not_stack (inclW p wr) cs'⟩
    dataApart := fun p wr hc => h.adm.dataApart p (inclW p wr) hc
    codePerm := h.adm.codePerm
    stackPerm := fun p hp => h.adm.stackPerm p (h.cstackC_sub v c p hp)
    readPerm := fun p rd => h.adm.readPerm p (incl p rd)
    writePerm := fun p hp => h.adm.writePerm p (inclW p hp) }

end Setup

end Ssz.X86_64.ssz_level_leaf
