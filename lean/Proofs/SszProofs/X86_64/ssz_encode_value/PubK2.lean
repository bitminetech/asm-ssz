import SszProofs.X86_64.ssz_encode_value.PubK1

/-! One turn of the composite element loop, one run, with the exact states.

`k_pre`: from the loop head at turn `k` to the `call` at offset 774: the path of the head, the
state after the head's test, the path `pB` and the state `kUc e u` at the call, with `AtCall`.
`k_post`: from the state after the status check to the head of turn `k + 1`: the path `pC`, the
state `runPath pC g` at the jump back and `LoopE` at turn `k + 1`.
`accA`, `accB`, `accC`: the access lists of the paths depend only on RSP and RBP. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.X86_64.MerkleRec (SameObs SameEnv SameRun)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody elemPre elemSlot elemStep)
open Crypto.ARM64.Imported (DataAccess)
set_option maxHeartbeats 4000000

/-- The state after the head's test and its fall-through jump. -/
def kUb (e : Env) (u : Cpu) : Cpu := {runPath [(727, i727)] u with rip := pcAt e.link (733 + 6)}

/-- The state at the `call`. -/
def kUc (e : Env) (u : Cpu) : Cpu := runPath pB (kUb e u)

/-- The frame after the three stores before the call. -/
def kM3 (e : Env) (u : Cpu) (X : Nat) : Mem :=
  ((u.mem.writeSize .q (nv (R e - 136)) (nv X)).writeSize .q (nv (R e - 136 + 8)) (nv X)).writeSize .q
    (nv (R e - 136 + 16)) 0#64

/-! ## Access lists -/

theorem accA (s₁ s₂ : Cpu) (l₁ : s₁.ms = none) (l₂ : s₂.ms = none)
    (r : s₁.regs.get .rsp = s₂.regs.get .rsp) : PathAcc [(727, i727)] s₁ s₂ := by
  ev_path [PathAcc, l₁, l₂, r]

theorem accB (s₁ s₂ : Cpu) (l₁ : s₁.ms = none) (l₂ : s₂.ms = none)
    (r : s₁.regs.get .rsp = s₂.regs.get .rsp) : PathAcc pB s₁ s₂ := by
  simp only [pB]
  ev_path [PathAcc, l₁, l₂, r]

theorem accC (s₁ s₂ : Cpu) (l₁ : s₁.ms = none) (l₂ : s₂.ms = none)
    (r : s₁.regs.get .rsp = s₂.regs.get .rsp) (b : s₁.regs.get .rbp = s₂.regs.get .rbp) : PathAcc pC s₁ s₂ := by
  simp only [pC]
  ev_path [PathAcc, l₁, l₂, r, b]

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

set_option maxHeartbeats 4000000 in
theorem k_pre {ee c A : Nat}
    (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A)
    (hes : (nodeRec (D m a) ee).sszSize ≠ 0) (hbk : ¬(nodeRec (D m a) ee).kind ≤ kindBoolean)
    (hee : ee < (D m a).nodesCount) (hfit : ∀ k ≤ c, A + k * (nodeRec (D m a) ee).memSize < 2 ^ 64)
    {u : Cpu} {k : Nat} (L : LoopE e m a u ee c A k) (hk : k < c) :
    PathOk e m a [(727, i727)] u ∧
    (runPath [(727, i727)] u).rip = pcAt e.link 733 ∧
    Cc.e.eval (runPath [(727, i727)] u).flags = false ∧
    (runPath [(727, i727)] u).mem = u.mem ∧ (runPath [(727, i727)] u).regs = u.regs ∧
    (runPath [(727, i727)] u).flags.df = false ∧ (runPath [(727, i727)] u).ms = none ∧
    Base e m a (runPath [(727, i727)] u) ∧
    PathOk e m a pB (kUb e u) ∧
    ((kUc e u).mem = kM3 e u (A + k * (nodeRec (D m a) ee).memSize) ∧ (kUc e u).rip = pcAt e.link 774 ∧
      (kUc e u).ms = none ∧ (kUc e u).flags.df = false ∧
      (kUc e u).regs.get .rsi = nv ((D m a).nodeAddr ee) ∧ (kUc e u).regs.get .rdi = nv a.ctx ∧
      (kUc e u).regs.get .rdx = SP e ∧ (kUc e u).regs.get .rcx = nv a.cursor ∧
      (kUc e u).regs.get .rsp = SP e ∧ (kUc e u).regs.get .rbx = nv a.ctx ∧
      (kUc e u).regs.get .r12 = nv a.node ∧ (kUc e u).regs.get .r13 = nv a.cursor ∧
      (kUc e u).regs.get .rbp = u.regs.get .rbp) ∧
    AtCall e m a (kUc e u) 774 ee (elemSlot (D m a) ee A k) (elemPre (D m a) (cw m a) ee A k .empty)
      (fun _ => False) := by
  have r := h.rR
  have hb := L.base
  have dsp := h.depth_sub 136 (by decide)
  set o := elemPre (D m a) (cw m a) ee A k .empty with ho
  have pA : PathOk e m a [(727, i727)] u := by
    ev_path [hb.live, L.rip, hb.rsp, SP, h.text_of hb.mem, dsp, Ssz.X86_64.ssz_get_generalized_index.cmpMI_step]
    exact h.safe_frame false 40 8 (by decide)
  set ua := runPath [(727, i727)] u with hua
  have cnt := h.local_read u.mem 40 (by decide)
  rw [L.cnt] at cnt
  have fa : ua.rip = pcAt e.link 733 ∧ Cc.e.eval ua.flags = decide (nv (c - k) = 0#64) ∧ ua.mem = u.mem ∧
      ua.regs = u.regs ∧ ua.flags.df = false ∧ ua.ms = none := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [hua, hb.live, L.rip, hb.rsp, SP, cnt, Ssz.X86_64.ssz_get_generalized_index.cmpMI_step,
        ssz_get_generalized_index.e_sub, df_sub, hb.df]
  have hba : Base e m a ua := ⟨fa.2.2.2.2.2, fa.2.2.2.2.1, by rw [fa.2.2.2.1]; exact hb.rsp,
    by rw [fa.2.2.2.1]; exact hb.rbx, by rw [fa.2.2.2.1]; exact hb.r12, by rw [fa.2.2.2.1]; exact hb.r13,
    by rw [fa.2.2.1]; exact hb.mem, by rw [fa.2.2.1]; exact hb.kind,
      by rw [fa.2.2.1]; exact hb.saved⟩
  have ck : c - k < 2 ^ 64 := by rw [← L.cnt]; exact u64_lt _ _
  have hz : decide (nv (c - k) = 0#64) = false := by
    simp only [decide_eq_false_iff_not]; intro c0
    have := (nv_eq_iff (y := 0) (by omega) (by decide)).mp c0; omega
  set ub := {ua with rip := pcAt e.link (733 + 6)} with hub
  have P48 : u.mem.readSize .q (nv (R e - 136 + 48)) = nv (A + k * (nodeRec (D m a) ee).memSize) := by
    rw [h.local_read u.mem 48 (by decide), L.ptr]
  have rbp0 := L.rbp
  have pB' : PathOk e m a pB ub := by
    simp only [pB]
    ev_path [hub, hua, hb.live, L.rip, hb.rsp, SP, dsp, Ssz.X86_64.ssz_get_generalized_index.cmpMI_step, P48,
      h.text_of hb.mem]
    have m1 := h.memOK_storeX hb.mem (R e - 136) (by omega) (by omega) (nv (A + k * (nodeRec (D m a) ee).memSize))
    have m2 := h.memOK_storeX m1 (R e - 136 + 8) (by omega) (by omega) (nv (A + k * (nodeRec (D m a) ee).memSize))
    have m3 := h.memOK_storeX m2 (R e - 136 + 16) (by omega) (by omega) 0#64
    refine ⟨h.safe_frameX false _ 8 (by omega) (by omega), h.safe_frameX true _ 8 (by omega) (by omega),
      h.text_of m1, h.safe_frameX true _ 8 (by omega) (by omega), h.text_of m2,
      h.safe_frameX true _ 8 (by omega) (by omega), ?_⟩
    repeat' apply And.intro
    all_goals exact h.text_of m3
  set X := A + k * (nodeRec (D m a) ee).memSize with hX
  have hXf : X < 2 ^ 64 := hfit k (by omega)
  set M3 := ((u.mem.writeSize .q (nv (R e - 136)) (nv X)).writeSize .q (nv (R e - 136 + 8)) (nv X)).writeSize .q
    (nv (R e - 136 + 16)) 0#64 with hM3
  set uc := runPath pB ub with huc
  have fc : uc.mem = M3 ∧ uc.rip = pcAt e.link 774 ∧ uc.ms = none ∧ uc.flags.df = false ∧
      uc.regs.get .rsi = nv ((D m a).nodeAddr ee) ∧ uc.regs.get .rdi = nv a.ctx ∧ uc.regs.get .rdx = SP e ∧
      uc.regs.get .rcx = nv a.cursor ∧ uc.regs.get .rsp = SP e ∧ uc.regs.get .rbx = nv a.ctx ∧
      uc.regs.get .r12 = nv a.node ∧ uc.regs.get .r13 = nv a.cursor ∧ uc.regs.get .rbp = u.regs.get .rbp := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pB, huc, hub, hua, hb.live, L.rip, hb.rsp, SP, P48, hb.df, df_sub, rbp0, hb.rbx, hb.r12, hb.r13,
        Ssz.X86_64.ssz_get_generalized_index.cmpMI_step]
    all_goals rfl
  have pc0 : PCall m a ee (elemSlot (D m a) ee A k) o := .elemFixed hbd hes hbk hk
  obtain ⟨cb0, ok0, _, _, hroom0, _⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.child_walk h.entry pc0
  have olen : o.size ≤ encodedLength m a := by omega
  have r0 := h.rR
  have atc : AtCall e m a uc 774 ee (elemSlot (D m a) ee A k) o (fun _ => False) := by
    refine ⟨⟨fc.2.2.1, fc.2.2.2.1, fc.2.2.2.2.2.2.2.2.1, fc.2.2.2.2.2.2.2.2.2.1, fc.2.2.2.2.2.2.2.2.2.2.1,
      fc.2.2.2.2.2.2.2.2.2.2.2.1, ?_, ?_, ?_⟩, fc.2.1, fc.2.2.2.2.1, fc.2.2.2.2.2.1, fc.2.2.2.2.2.2.1,
      fc.2.2.2.2.2.2.2.1, ?_, ?_, ?_, ?_⟩ <;> rw [fc.1]
    · exact h.memOK_storeX (h.memOK_storeX (h.memOK_storeX hb.mem _ (by omega) (by omega) _) _ (by omega)
        (by omega) _) _ (by omega) (by omega) _
    · rw [hM3, h.local_other _ 16 32 (by omega) (by omega) (by omega), h.local_other _ 8 32 (by omega) (by omega)
        (by omega)]
      have := h.local_other u.mem 0 32 (by omega) (by omega) (by omega) (nv X)
      rw [Nat.add_zero] at this; rw [this]; exact hb.kind
    · rw [hM3, h.local_other _ 16 72 (by omega) (by omega) (by omega), h.local_other _ 8 72 (by omega) (by omega)
        (by omega)]
      have := h.local_other u.mem 0 72 (by omega) (by omega) (by omega) (nv X)
      rw [Nat.add_zero] at this; rw [this]; exact hb.saved
    · rw [hM3, ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _,
        ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _,
        ssz_child_level.u64_store_same _ _ (by omega) _, nv_toNat hXf]; rfl
    · rw [hM3, ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _,
        ssz_child_level.u64_store_same _ _ (by omega) _, nv_toNat hXf]; rfl
    · rw [hM3, ssz_child_level.u64_store_same _ _ (by omega) _]; rfl
    · exact outH_of_out <| h.out_frameX (h.out_frameX (h.out_frameX L.out olen _ (by omega) (by omega) _) olen _ (by omega)
        (by omega) _) olen _ (by omega) (by omega) _
  exact ⟨pA, fa.1, by rw [fa.2.1, hz], fa.2.2.1, fa.2.2.2.1, fa.2.2.2.2.1, fa.2.2.2.2.2, hba, pB', fc, atc⟩

/-- The state after the status check at the `call` of site 774 (`test %rax, %rax; jne`). -/
def kG (e : Env) (f : Cpu) : Cpu := {X86.step i501 f with rip := pcAt e.link (782 + 6)}

theorem k_chk {f : Cpu} (hb : Base e m a f) (pc : f.rip = pcAt e.link 779) (z : f.regs.get .rax = 0) :
    (X86.step i501 f).ms = none ∧ (X86.step i501 f).rip = pcAt e.link 782 ∧
      TextLoaded e.link (X86.step i501 f).mem ∧ Cc.ne.eval (X86.step i501 f).flags = false ∧
      Base e m a (kG e f) ∧ (kG e f).mem = f.mem ∧ (kG e f).regs = f.regs ∧ (kG e f).rip = pcAt e.link 788 := by
  have st := Ssz.X86_64.testRR_step f hb.live .rax 3
  have lZ : (X86.step i501 f).ms = none := by rw [st]; exact hb.live
  have pZ : (X86.step i501 f).rip = pcAt e.link 782 := by rw [st]; show f.rip + _ = _; rw [pc, pc_next]
  have mZ : (X86.step i501 f).mem = f.mem := by rw [st]
  have rZ : (X86.step i501 f).regs = f.regs := by rw [st]
  have dZ : (X86.step i501 f).flags.df = false := by rw [st]; simp [Ssz.X86_64.df_logic, hb.df]
  have ne : Cc.ne.eval (X86.step i501 f).flags = false := by
    rw [st, ne_logic_q]; simp [z]
  have bZ : Base e m a (X86.step i501 f) := ⟨lZ, dZ, by rw [rZ]; exact hb.rsp, by rw [rZ]; exact hb.rbx,
    by rw [rZ]; exact hb.r12, by rw [rZ]; exact hb.r13, by rw [mZ]; exact hb.mem, by rw [mZ]; exact hb.kind,
    by rw [mZ]; exact hb.saved⟩
  have bG : Base e m a (kG e f) := by
    unfold kG
    exact Base.rip bZ (pcAt e.link (782 + 6))
  refine ⟨lZ, pZ, ?_, ne, bG, ?_, ?_, rfl⟩
  · rw [mZ]; exact h.text_of hb.mem
  · unfold kG; exact mZ
  · unfold kG; exact rZ

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem k_post {ee c A : Nat}
    (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .elems ee c A)
    (hes : (nodeRec (D m a) ee).sszSize ≠ 0) (hbk : ¬(nodeRec (D m a) ee).kind ≤ kindBoolean)
    (hee : ee < (D m a).nodesCount) (hfit : ∀ k ≤ c, A + k * (nodeRec (D m a) ee).memSize < 2 ^ 64)
    {u : Cpu} {k : Nat} (L : LoopE e m a u ee c A k) (hk : k < c)
    (fcmem : (kUc e u).mem = kM3 e u (A + k * (nodeRec (D m a) ee).memSize))
    (fcrbp : (kUc e u).regs.get .rbp = u.regs.get .rbp)
    {f : Cpu} (aft : AfterRet e m a (kUc e u) f 774) {cb : ByteArray}
    (hwalk : encWalk (D m a) m (fuelW m a) ee (elemSlot (D m a) ee A k) (elemPre (D m a) (cw m a) ee A k .empty) =
      elemPre (D m a) (cw m a) ee A k .empty ++ cb)
    (hroom : (elemPre (D m a) (cw m a) ee A k .empty).size + cb.size ≤ encodedLength m a)
    (hout : OutH m a f.mem (elemPre (D m a) (cw m a) ee A k .empty ++ cb) (fun _ => False))
    {g : Cpu} (hg : Base e m a g) (hgm : g.mem = f.mem) (hgr : g.regs = f.regs) (hgp : g.rip = pcAt e.link 788) :
    PathOk e m a pC g ∧ (runPath pC g).rip = pcAt e.link 802 ∧ Base e m a (runPath pC g) ∧
      LoopE e m a {runPath pC g with rip := pcAt e.link 727} ee c A (k + 1) ∧
      g.regs.get .rbp = nv ((D m a).nodeAddr ee) := by
  have r := h.rR
  have hb := L.base
  have dsp := h.depth_sub 136 (by decide)
  set o := elemPre (D m a) (cw m a) ee A k .empty with ho
  set X := A + k * (nodeRec (D m a) ee).memSize with hX
  have rbp0 := L.rbp
  have hXf : X < 2 ^ 64 := hfit k (by omega)
  have succ : elemPre (D m a) (cw m a) ee A (k + 1) .empty = o ++ cb := by
    rw [h.elemPre_succ]; exact hwalk
  have rbpf : g.regs.get .rbp = nv ((D m a).nodeAddr ee) := by
    rw [hgr, aft.saved .rbp (by simp [calleeSaved]), fcrbp, rbp0]
  have l56 : u64At g.mem.read (R e - 136 + 48) = X := by
    rw [hgm, aft.locals 48 (by omega), fcmem, kM3, ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _,
      ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _,
      ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _, L.ptr]
  have l40 : u64At g.mem.read (R e - 136 + 40) = c - k := by
    rw [hgm, aft.locals 40 (by omega), fcmem, kM3, ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _,
      ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _,
      ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _, L.cnt]
  have F48 := h.local_read g.mem 48 (by decide)
  rw [l56] at F48
  have F40 := h.local_read g.mem 40 (by decide)
  rw [l40] at F40
  have MS := h.nodeJ_load hg.mem hee 32 (by decide)
  have pC' : PathOk e m a pC g := by
    simp only [pC]
    ev_path [hg.live, hgp, hg.rsp, SP, dsp, rbpf, F48, F40, MS, h.text_of hg.mem,
      Ssz.X86_64.ssz_encode_value.addMR_step, Ssz.X86_64.ssz_encode_value.decM_step, Acc.addMR, Acc.decM]
    exact ⟨h.nodeJ_safe hee 32 (by decide),
      safeAcc_append (h.safe_frame false 48 8 (by decide)) (h.safe_frame true 48 8 (by decide)),
      h.text_of (h.memOK_store hg.mem 48 (by decide) _),
      safeAcc_append (h.safe_frame false 40 8 (by decide)) (h.safe_frame true 40 8 (by decide))⟩
  set mem := u64At m ((D m a).nodeAddr ee + 32) with hmem
  have memeq : mem = (nodeRec (D m a) ee).memSize := rfl
  have hX1 : X + mem < 2 ^ 64 := by have := hfit (k + 1) (by omega); rw [memeq, hX]; rw [Nat.add_mul] at this; omega
  set MC := (g.mem.writeSize .q (nv (R e - 136 + 48)) (nv (X + mem % 18446744073709551616))).writeSize .q
    (nv (R e - 136 + 40)) (nv (c - k) - 1#64) with hMC
  have F40' : (g.mem.writeSize .q (nv (R e - 136 + 48)) (nv (X + mem % 18446744073709551616))).readSize .q
      (nv (R e - 136 + 40)) = nv (c - k) := by
    rw [h.local_read _ 40 (by decide), h.local_other _ 48 40 (by omega) (by omega) (by omega), l40]
  set uC := runPath pC g with huC
  have fC : uC.mem = MC ∧ uC.rip = pcAt e.link 802 ∧ uC.ms = none ∧ uC.flags.df = false ∧
      uC.regs.get .rsp = SP e ∧ uC.regs.get .rbx = nv a.ctx ∧ uC.regs.get .r12 = nv a.node ∧
      uC.regs.get .r13 = nv a.cursor ∧ uC.regs.get .rbp = nv ((D m a).nodeAddr ee) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pC, huC, hg.live, hgp, hg.rsp, SP, rbpf, F48, F40, MS, hg.df, hg.rbx, hg.r12, hg.r13,
        Ssz.X86_64.ssz_encode_value.addMR_step, Ssz.X86_64.ssz_encode_value.decM_step, df_add, df_dec, df_mul, F40']
    all_goals rfl
  have hbC : Base e m a uC := ⟨fC.2.2.1, fC.2.2.2.1, fC.2.2.2.2.1, fC.2.2.2.2.2.1, fC.2.2.2.2.2.2.1,
    fC.2.2.2.2.2.2.2.1, by rw [fC.1]; exact h.memOK_store (h.memOK_store hg.mem 48 (by decide) _) 40 (by decide) _,
    by rw [fC.1, hMC, h.local_other _ 40 32 (by omega) (by omega) (by omega),
      h.local_other _ 48 32 (by omega) (by omega) (by omega)]; exact hg.kind,
    by rw [fC.1, hMC, h.local_other _ 40 72 (by omega) (by omega) (by omega),
      h.local_other _ 48 72 (by omega) (by omega) (by omega)]; exact hg.saved⟩
  have mm : mem % 18446744073709551616 = mem := Nat.mod_eq_of_lt (by omega)
  have ck : c - k < 2 ^ 64 := by rw [← L.cnt]; exact u64_lt _ _
  refine ⟨pC', fC.2.1, hbC, ⟨hbC.rip _, rfl, fC.2.2.2.2.2.2.2.2, ?_, ?_, ?_, by omega⟩, rbpf⟩
  · change u64At uC.mem.read (R e - 136 + 40) = c - (k + 1)
    rw [fC.1, hMC, h.local_same _ 40 (by omega), BitVec.toNat_sub, nv_toNat (by omega)]
    rw [nv_toNat ck]
    omega
  · change u64At uC.mem.read (R e - 136 + 48) = A + (k + 1) * (nodeRec (D m a) ee).memSize
    rw [fC.1, hMC, h.local_other _ 40 48 (by omega) (by omega) (by omega), h.local_same _ 48 (by omega), mm,
      nv_toNat hX1, memeq, hX, Nat.add_mul, Nat.one_mul, Nat.add_assoc]
  · change Out m a uC.mem _
    rw [succ, fC.1, hMC]
    have og : Out m a g.mem (o ++ cb) := by rw [hgm]; exact out_of_outH hout
    have fit : (o ++ cb).size ≤ encodedLength m a := by rw [ByteArray.size_append]; exact hroom
    have first := h.out_frame og fit 48 (by decide) (nv (X + mem % 18446744073709551616))
    exact h.out_frame first fit 40 (by decide) (nv (c - k) - 1#64)

end Setup

end Ssz.X86_64.ssz_encode_value
