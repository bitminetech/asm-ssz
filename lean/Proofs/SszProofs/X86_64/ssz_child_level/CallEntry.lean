import SszProofs.X86_64.ssz_child_level.Var2

/-! The call of `ssz_value_level` at offset 0x11c: the state after the `call`, the callee's
contract entry at the memory of the call (`Frame.calleeFrame`), and its admissible entry. -/
namespace Ssz.X86_64.ssz_child_level
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.ChildLevel Ssz.Contract.L0 Ssz.Reference
  Ssz.Proofs.Reference
open Crypto.ARM64.Imported (DataAccess)

theorem loaded_frame {link : Link} {M M' : Mem} (hl : Loaded link M) (same : ∀ p, code link p → M'.read p = M.read p) :
    Loaded link M' := by
  refine ⟨TextLoaded.frame (fun p hp => same p (Or.inl hp)) hl.text, fun j hj => ?_, fun i hi => ?_⟩
  · rw [same _ (Or.inl ?_)]; exact hl.zero j hj
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    have := zero_fits
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (by omega)
  · rw [same _ (Or.inr ?_)]; exact hl.sha i hi
    rw [BitVec.add_comm, BitVec.add_sub_cancel, BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi

/-- The callee arguments. -/
abbrev cargs (e : Env) (m : Bytes) (a : Args) : Ssz.Contract.ValueLevel.Args :=
  Frame.calleeArgs a ((D m a).nodeAddr (cs m a).1) ((e.cpu.regs.get .rsp).toNat - 88)

/-- The callee environment after the `call` at state `s`. -/
def cenv (e : Env) (s : Cpu) : Env := ⟨e.link, X86.step callI s, e.authority, 8⟩

/-- The state at the `call`. -/
structure AtCall (e : Env) (m : Bytes) (a : Args) (s : Cpu) : Prop where
  live : s.ms = none
  df : s.flags.df = false
  rip : s.rip = pcAt e.link 0x11c
  gap : childGap (D m a) (L m a) (idx m a) = false
  rsp : s.regs.get .rsp = SP e
  rdi : s.regs.get .rdi = nv a.ctx
  rsi : s.regs.get .rsi = nv ((D m a).nodeAddr (cs m a).1)
  rdx : s.regs.get .rdx = SP e
  rcx : s.regs.get .rcx = nv a.child
  keep : Keep e a s.mem
  saved : Saved e s.mem
  slotP : u64At s.mem.read ((e.cpu.regs.get .rsp).toNat - 88) = (cs m a).2.p
  slotB : u64At s.mem.read ((e.cpu.regs.get .rsp).toNat - 88 + 8) = (cs m a).2.b
  slotF : u64At s.mem.read ((e.cpu.regs.get .rsp).toNat - 88 + 16) = (cs m a).2.form
  walkI : u64At s.mem.read (a.level + 64) = (cw m a).1
  walkV : u64At s.mem.read (a.level + 72) = (cw m a).2

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem call_step_eq (s : Cpu) (c : AtCall e m a s) :
    X86.step callI s = {s with regs := s.regs.set .rsp (nv ((e.cpu.regs.get .rsp).toNat - 96)), mem := s.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 96)) (pcAt e.link 0x121), rip := e.link.base + BitVec.ofNat 64 ssz_value_level.vl.offset} := by
  have r := h.room
  have tgt := call_target e.link
  have st := call_step s c.live 0xfffffffffffffd0f 5 (by
    rw [c.rip, tgt]; exact h.adm.valid.canonicalText _ (by decide +kernel))
  have r8 : s.regs.get .rsp - 8 = nv ((e.cpu.regs.get .rsp).toNat - 96) := by
    rw [c.rsp]; unfold SP; rw [← h.rsp_sub 88 (by omega), ← h.rsp_sub 96 (by omega)]; bv_omega
  rw [callI, st, r8, c.rip, tgt, pc_next]

theorem changed_ok (p : Address) (hc : stack e p ∨ walkBytes a.level p) :
    ¬sharedReads m a.ctx a.desc p ∧ ¬slotSpan (D m a) m a.node a.slot p ∧ ¬Within a.child levelSize p := by
  rcases hc with st | w
  · exact ⟨fun sh => h.readable_not_stack (Or.inl sh) st, fun sp => h.readable_not_stack (Or.inr (Or.inr (Or.inr sp))) st,
      fun wc => h.writable_not_stack (Or.inl wc) st⟩
  · have wl : Within a.level levelSize p := by unfold walkBytes Within at w; unfold Within levelSize; omega
    obtain ⟨a1, a2, a3, a4⟩ := h.entry.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have acl := h.entry.2.2.2.2.2.2.2.2.2.2.1
    have afv := h.entry.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
    refine ⟨fun sh => ?_, fun sp => afv p sp wl, fun wc => ?_⟩
    · unfold Within levelSize at wl
      rcases sh with d | c | s | z
      · unfold descriptorBytes Within at d; unfold Apart levelSize at a1; omega
      · unfold Within at c; unfold Apart levelSize at a2; omega
      · unfold Within at s; unfold Apart levelSize at a3; omega
      · unfold Within at z; unfold Apart levelSize at a4; omega
    · unfold Within levelSize at wl wc; unfold Apart levelSize at acl; omega

theorem slot_mod : ((e.cpu.regs.get .rsp).toNat - 88) % 8 = 0 := by
  have := h.aligned; have := h.room; omega

theorem call_frame (s : Cpu) (c : AtCall e m a s) :
    let mc : Bytes := fun p => (X86.step callI s).mem.read p
    Ssz.Contract.ValueLevel.entry mc (cargs e m a) ∧
      valueLevel (Ssz.Contract.ValueLevel.D mc (cargs e m a)) mc (Ssz.Contract.ValueLevel.nodeIndex mc (cargs e m a))
          (Ssz.Contract.ValueLevel.slotRef mc (cargs e m a)) = (childLevel (D m a) m (L m a) (idx m a)).1 ∧
      (∀ p, Ssz.Contract.ValueLevel.readable mc (cargs e m a) p →
        readable m a p ∨ Within ((e.cpu.regs.get .rsp).toNat - 88) 32 p) ∧
      (∀ p, ¬stack e p → ¬walkBytes a.level p → mc p = m p) := by
  intro mc
  have r := h.room
  have st := h.call_step_eq s c
  have hR : (e.cpu.regs.get .rsp).toNat - 96 + 8 ≤ (e.cpu.regs.get .rsp).toNat - 88 := by omega
  have mc_eq : ∀ p, mc p = (s.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 96)) (pcAt e.link 0x121)).read p := by
    intro p; show (X86.step callI s).mem.read p = _; rw [st]
  have unch : ∀ p, ¬stack e p → ¬walkBytes a.level p → mc p = m p := by
    intro p ns nw
    rw [mc_eq, store_nat_outside _ _ (by omega) _ _ ?_, c.keep p ns nw, h.adm.memory]
    have := (h.stack_iff p).not.mp ns; omega
  have slot_u (k : Nat) (hk : k ≤ 16) :
      u64At mc ((e.cpu.regs.get .rsp).toNat - 88 + k) = u64At s.mem.read ((e.cpu.regs.get .rsp).toNat - 88 + k) := by
    have : mc = (s.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 96)) (pcAt e.link 0x121)).read := funext mc_eq
    rw [this, u64_store_other _ _ _ (by omega) (by omega) (by omega)]
  have hslot : slotAt mc ((e.cpu.regs.get .rsp).toNat - 88) = (cs m a).2 := by
    have p0 := slot_u 0 (by omega); rw [Nat.add_zero] at p0
    show (⟨u64At mc _, u64At mc _, u64At mc _⟩ : SlotRef) = _
    rw [p0, slot_u 8 (by omega), slot_u 16 (by omega), c.slotP, c.slotB, c.slotF]
  have F := Frame.calleeFrame m mc a ((e.cpu.regs.get .rsp).toNat - 88) (fun p => stack e p ∨ walkBytes a.level p)
    h.entry c.gap (fun p hc => h.changed_ok p hc) (fun p hc => unch p (fun s => hc (Or.inl s)) (fun w => hc (Or.inr w)))
    (fun p hp => Or.inl (by rw [h.stack_iff]; unfold Within at hp; omega)) h.slot_mod (by unfold Fits; omega) hslot
  exact ⟨F.1, F.2.1, F.2.2, unch⟩

end Setup

end Ssz.X86_64.ssz_child_level
