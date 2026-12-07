import SszProofs.X86_64.ssz_encode_value.CallAdm
import SszProofs.Reference.CallSiteEncodeChildLen
import SszProofs.Reference.FrameCodecWalk

/-! A recursive call through `LocalCall.call` with the induction hypothesis: the piece from
the `call` to the instruction after it, and the state there. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Crypto.ARM64.Imported (DataAccess)

/-- The induction hypothesis: `EqualAt` of the induction machine at every entry of fewer levels. -/
def IH (SB : Bytes → Args → Nat) (m : Bytes) (a : Args) : Prop :=
  ∀ m' a', lv m' a' < lv m a → Ssz.Contract.EncodeValue.entry m' a' →
    LocalCall.EqualAt specL .x86_64 SB machineL m' a'

abbrev PCall (m : Bytes) (a : Args) (j : Nat) (t : SlotRef) (pre : ByteArray) : Prop :=
  Ssz.Proofs.Reference.CallSite.EncodeChild.ParentCall m a j t pre

abbrev fuelW (m : Bytes) (a : Args) : Nat := Ssz.Proofs.Reference.CallSite.EncodeChild.fuelC (D m a)

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem levels_node_pos {j : Nat} (hj : j < (D m a).nodesCount) :
    1 ≤ Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D m a) j := by
  have hN : Ssz.Proofs.Reference.MerkleSeq.AllValid (D m a) := h.dv.2.2.2.2.2.2.2.2.1
  obtain ⟨_, x, _, hx, _⟩ := hN j hj
  unfold Ssz.Proofs.Reference.CallSite.Measure.levelsOf
  rw [hx]
  exact Ssz.Proofs.Reference.CallSite.Bounds.info_levels_pos _ _ _ _ hx

/-- The reference facts of a call: the child's verdict and walk bytes, the walk after the call, the
levels, the child slot and the contract facts of the call. -/
theorem call_ref {u : Cpu} {J j : Nat} {t : SlotRef} {pre : ByteArray} {H : Nat → Prop} (c : AtCall e m a u J j t pre H)
    (hc : PCall m a j t pre) :
    288 ≤ e.bound ∧ ∃ cb ok, Ssz.Proofs.Reference.CallSite.EncodeChild.ChildOk (D m a) m j t cb ok ∧
      (writes m a = true → ok = true) ∧ ((nodeRec (D m a) j).sszSize ≠ 0 → ok = true) ∧
      encWalk (D m a) m (fuelW m a) j t pre = pre ++ cb ∧ pre.size + cb.size ≤ encodedLength m a ∧
      Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D m a) j + 1 ≤ lv m a ∧
      1 ≤ Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D m a) j ∧
      Ssz.Proofs.Reference.CallSite.EncodeChild.CallFacts m (mcall e u J).read a j (R e - 136) pre cb ok := by
  have he := h.entry
  have hpos := Ssz.Proofs.Reference.CallSite.EncodeChild.call_len_pos he hc
  obtain ⟨hcv, hsub⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.child_slot he hc
  obtain ⟨cb0, ok0, _, _, _, hlv0, _⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.child_walk he hc
  have lj := h.levels_node_pos hcv.1
  have hl2 : 2 ≤ lv m a := Nat.le_trans (Nat.succ_le_succ lj) hlv0
  have b2 : 288 ≤ e.bound := by rw [h.bound]; unfold boundL; omega
  have cs := h.child_setup b2 hpos c
  obtain ⟨cb, ok, h1, h3, h4, h5, hfx, hwo, h6⟩ :=
    Ssz.Proofs.Reference.CallSite.EncodeChild.encode_call_child he cs hc
  exact ⟨b2, cb, ok, h1, hwo, hfx, h3, h4, h5, lj, h6⟩

theorem nodeAddr_fit {j : Nat} (hj : j < (D m a).nodesCount) : (D m a).nodeAddr j + 72 ≤ 2 ^ 64 := by
  obtain ⟨l0, _, l2, l3⟩ := h.layout
  have hb : (D m a).base = a.desc := rfl
  unfold Descriptor.nodeAddr nodeStride
  rw [hb]
  have : 72 * j + 72 ≤ 72 * (D m a).nodesCount := by
    have := Nat.mul_le_mul_left 72 (show j + 1 ≤ (D m a).nodesCount by omega); omega
  omega

set_option maxHeartbeats 4000000 in
theorem call_admissible {u : Cpu} {J j : Nat} (hJ : CallSite J) {t : SlotRef} {pre cb : ByteArray}
    {H : Nat → Prop} {ok : Bool} (c : AtCall e m a u J j t pre H) (b2 : 288 ≤ e.bound) (hj : j < (D m a).nodesCount)
    (lj : 1 ≤ Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D m a) j)
    (hl : Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D m a) j + 1 ≤ lv m a)
    (cf : Ssz.Proofs.Reference.CallSite.EncodeChild.CallFacts m (mcall e u J).read a j (R e - 136) pre cb ok) :
    machineL.admissible (cenvL e m a u J j) (mcall e u J).read (cargs e m a j) := by
  have r := h.rR
  have r2 := h.room
  have hR : R e = (e.cpu.regs.get .rsp).toNat := rfl
  have al := h.aligned
  have hb := c.base
  have st := h.cstep hJ hb c.rip b2
  obtain ⟨_, crd, cwr⟩ := cf.2
  have hB : 144 * Ssz.Proofs.Reference.CallSite.Measure.levelsOf (D m a) j + 144 ≤ e.bound := by
    rw [h.bound]; unfold boundL; omega
  have cst := h.cstack_iff hJ hb c.rip _ hB (by omega)
  have csub : ∀ p, stack (cenvL e m a u J j) p → stack e p ∧ p.toNat < R e - 136 := by
    intro p hp
    have := (cst p).mp hp
    refine ⟨?_, this.2⟩
    rw [h.stack_iff]; omega
  have nf := h.nodeAddr_fit hj
  have xf := h.ctxFits
  have cuf := h.cursorFits
  have reg : ∀ g, g ≠ .rsp → (cenvL e m a u J j).cpu.regs.get g = u.regs.get g := by
    intro g hg; show (X86.step (callI J) u).regs.get g = _; rw [st]; simp [Regs.get_set_ne _ _ _ _ (Ne.symm hg)]
  have rspc : (cenvL e m a u J j).cpu.regs.get .rsp = nv (R e - 144) := by
    show (X86.step (callI J) u).regs.get .rsp = _; rw [st]; simp
  have same : ∀ p, code e.link p → (mcall e u J).read p = e.cpu.mem.read p := by
    intro p hc
    have ns : ¬stack e p := fun st' => (h.adm.stackApart p st').1 hc
    rw [h.mcall_other b2 u J p ns, hb.mem.keep p ns (fun w => h.adm.dataApart p w hc), h.adm.memory]
  refine ⟨{
    valid := h.adm.valid
    loaded := by
      show Loaded e.link (X86.step (callI J) u).mem
      rw [st]; exact ssz_child_level.loaded_frame h.adm.loaded same
    live := by show (X86.step (callI J) u).ms = none; rw [st]; exact hb.live
    pc := by show (X86.step (callI J) u).rip = _; rw [st]; rfl
    memory := by intro p; show (X86.step (callI J) u).mem.read p = _; rw [st]
    argCount := by simp [args]
    argFit := ?fit
    argValues := ?vals
    direction := by show (X86.step (callI J) u).flags.df = false; rw [st]; exact hb.df
    aligned := by rw [rspc, nv_toNat (by omega)]; omega
    stackFits := by
      rw [rspc, nv_toNat (by omega), show (cenvL e m a u J j).bound = 144 * _ from rfl]; omega
    returnCanonical := by
      show canonical ((X86.step (callI J) u).mem.readSize .q ((X86.step (callI J) u).regs.get .rsp)) = true
      rw [st]; simp only [Regs.get_set_same]; unfold mcall; rw [load_store]
      exact pc_canonical e.link h.adm.valid _ (call_facts hJ).2.2.1
    stackApart := ?sa
    dataApart := fun p w hc => h.adm.dataApart p (cwr p w) hc
    codePerm := h.adm.codePerm
    stackPerm := fun p hp => h.adm.stackPerm p (csub p hp).1
    readPerm := ?rp
    writePerm := fun p hp => h.adm.writePerm p (cwr p hp) }, ?bd⟩
  case fit =>
    intro x hx
    simp only [args, cargs, Ssz.Proofs.Reference.CallSite.EncodeCall.childArgs, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with e1 | e1 | e1 | e1 <;> rw [e1] <;> first | omega | (unfold D at nf; omega)
  case vals =>
    intro i hi
    match i, hi with
    | 0, _ => show (cenvL e m a u J j).cpu.regs.get .rdi = nv a.ctx; rw [reg _ (by decide), c.rdi]
    | 1, _ => show (cenvL e m a u J j).cpu.regs.get .rsi = nv ((D m a).nodeAddr j); rw [reg _ (by decide), c.rsi]
    | 2, _ => show (cenvL e m a u J j).cpu.regs.get .rdx = nv (R e - 136); rw [reg _ (by decide), c.rdx]; rfl
    | 3, _ => show (cenvL e m a u J j).cpu.regs.get .rcx = nv a.cursor; rw [reg _ (by decide), c.rcx]
  case sa =>
    intro p hp
    obtain ⟨se, lt⟩ := csub p hp
    refine ⟨(h.adm.stackApart p se).1, fun rd => ?_, fun wr => h.writable_not_stack (cwr p wr) se⟩
    rcases crd p rd with r1 | r2
    · exact h.readable_not_stack r1 se
    · unfold Within at r2; omega
  case rp =>
    intro p rd
    rcases crd p rd with r1 | r2
    · exact h.adm.readPerm p r1
    · refine (h.adm.stackPerm p ?_).1
      have : p = nv (R e - 136 + (p.toNat - (R e - 136))) := by
        apply BitVec.eq_of_toNat_eq; unfold Within at r2; rw [nv_toNat (by omega)]; omega
      rw [this]; unfold Within at r2; exact h.frame_stack _ (by omega)
  case bd =>
    show 144 * _ = boundL _ _
    unfold boundL; rw [h.lv_child b2 u J j hb.mem]

end Setup


open Ssz.Proofs.Reference.CallSite.EncodeCall in
open Ssz.Proofs.Reference.Frame in
/-- The child's `encodedLength` is the length of its walk bytes. -/
theorem child_len {m m' : Crypto.Baseline.Memory} {a : Args} {j sl o : Nat} {t : SlotRef}
    (he : Ssz.Contract.EncodeValue.entry m a) (hs : ChildSetup m m' a j t sl o)
    (hcv : SlotValid (descriptorAt m a.desc) m j t)
    (hsub : ∀ p, slotSpan (descriptorAt m a.desc) m j t p →
      slotSpan (descriptorAt m a.desc) m (nodeIndex m a) (slotRef m a) p)
    {cb : ByteArray} (hcw : encodeWalk (descriptorAt m a.desc) m j t = cb) :
    encodedLength m' (childArgs m a j sl) = cb.size := by
  obtain ⟨hx, hnode, h8, hf, hsv, c8, cF, cS, cSl, cV, hwo, hroomP, hw, hlv⟩ := id he
  have hDm : D m a = descriptorAt m a.desc := rfl
  rw [hDm] at hsv
  have hA : SlotAgree m m' a.desc (nodeIndex m a) (slotRef m a) :=
    ⟨hx.1, hsv, hs.shared.mono fun p hp => Or.inl hp, hs.span⟩
  have hC : SlotAgree m m' a.desc j t := hA.sub j t hcv hsub
  have hS := hA.same
  have hni : nodeIndex m' (childArgs m a j sl) = j := by
    show (descriptorAt m' a.desc).nodeIndex ((descriptorAt m a.desc).nodeAddr j) = j
    rw [nodeIndex_same hS, Ssz.Proofs.Reference.MerkleLevels.nodeIndex_nodeAddr]
  have hsr : slotRef m' (childArgs m a j sl) = t := hs.slot
  have hD : D m' (childArgs m a j sl) = descriptorAt m' a.desc := rfl
  unfold encodedLength
  rw [hni, hsr, hD, encodeWalk_frame hC, hcw]

end Ssz.X86_64.ssz_encode_value
