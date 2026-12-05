import SszProofs.X86_64.ssz_encode_value.PubC2

/-! Public trace of the container, part 3: pass 1 for a variable field, the child slot, the status
check of a call, and the step to the next field after a fixed field's call. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.X86_64.MerkleRec (SameObs SameEnv SameRun)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody fixedPre fixedStep varBefore varPre varStep fieldSlot)
open Crypto.ARM64.Imported (DataAccess)
set_option maxHeartbeats 16000000

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

/-- Pass 1 for a variable field after the test: the two paths and the two jumps. -/
theorem pc_var1 {v k : Nat} {u u1 : Cpu} (L : LoopF1 e m a u v k) (hb1 : Base e m a u1)
    (rip1 : u1.rip = pcAt e.link 442) (mem1 : u1.mem = u.mem) :
    PathOk e m a pF4 u1 ∧ Base e m a (runPath pF4 u1) ∧ (runPath pF4 u1).rip = pcAt e.link 447 ∧
      PathOk e m a pF5 {runPath pF4 u1 with rip := pcAt e.link 510} ∧
      Base e m a (runPath pF5 {runPath pF4 u1 with rip := pcAt e.link 510}) ∧
      (runPath pF5 {runPath pF4 u1 with rip := pcAt e.link 510}).rip = pcAt e.link 515 := by
  have r0 := h.rR
  have dsp := h.depth_sub 136 (by decide)
  set o := fixedPre (cw m a) v (FS m a) k .empty with ho
  have CR : u1.mem.readSize .q (nv a.cursor) = nv (out m a + o.size) := by
    rw [mem1, h.cursor_read, L.out.1]
  have pA : PathOk e m a pF4 u1 := by
    simp only [pF4]
    ev_path [hb1.live, rip1, hb1.r13, hb1.rsp, SP, dsp, CR, h.text_of hb1.mem, Acc.addMI]
    exact safeAcc_append h.cursor_safe_r h.cursor_safe_w
  set ua := runPath pF4 u1 with hua
  set M1 := u1.mem.writeSize .q (nv a.cursor) (nv (out m a + o.size + 4)) with hM1
  have fa : ua.rip = pcAt e.link 447 ∧ ua.mem = M1 ∧ ua.regs = u1.regs ∧ ua.ms = none ∧ ua.flags.df = false := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pF4, hua, hb1.live, rip1, hb1.r13, CR, hb1.df, df_add]
    all_goals rfl
  have ok1 : MemOK e m a M1 := h.memOK_cursor hb1.mem _
  have hba : Base e m a ua := ⟨fa.2.2.2.1, fa.2.2.2.2, by rw [fa.2.2.1]; exact hb1.rsp,
    by rw [fa.2.2.1]; exact hb1.rbx, by rw [fa.2.2.1]; exact hb1.r12, by rw [fa.2.2.1]; exact hb1.r13,
    by rw [fa.2.1]; exact ok1, by rw [fa.2.1, hM1, h.local_cursor _ 32 (by decide)]; exact hb1.kind,
      by rw [fa.2.1, hM1, h.local_cursor _ 72 (by decide)]; exact hb1.saved⟩
  set ub := {ua with rip := pcAt e.link 510} with hub
  have I56 : ub.mem.readSize .q (nv (R e - 136 + 56)) = nv k := by
    rw [h.local_read _ 56 (by decide), hub]
    show nv (u64At ua.mem.read _) = _
    rw [fa.2.1, hM1, h.local_cursor _ 56 (by decide), mem1, L.idx]
  have I56' : M1.readSize .q (nv (R e - 136 + 56)) = nv k := by
    rw [h.local_read _ 56 (by decide), hM1, h.local_cursor _ 56 (by decide), mem1, L.idx]
  have pB : PathOk e m a pF5 ub := by
    simp only [pF5]
    ev_path [hba.live, hub, hba.rsp, SP, dsp, I56, h.text_of hba.mem, Acc.incM]
    exact safeAcc_append (h.safe_frame false 56 8 (by decide)) (h.safe_frame true 56 8 (by decide))
  set uc := runPath pF5 ub with huc
  set M2 := M1.writeSize .q (nv (R e - 136 + 56)) (nv (k + 1)) with hM2
  have fc : uc.rip = pcAt e.link 515 ∧ uc.mem = M2 ∧ uc.regs = ua.regs ∧ uc.ms = none ∧ uc.flags.df = false := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pF5, huc, hub, hba.live, hba.rsp, SP, I56, fa.2.1, I56', hba.df, df_inc]
    all_goals rfl
  have ok2 : MemOK e m a M2 := h.memOK_store ok1 56 (by decide) _
  have hbc : Base e m a uc := ⟨fc.2.2.2.1, fc.2.2.2.2, by rw [fc.2.2.1]; exact hba.rsp,
    by rw [fc.2.2.1]; exact hba.rbx, by rw [fc.2.2.1]; exact hba.r12, by rw [fc.2.2.1]; exact hba.r13,
    by rw [fc.2.1]; exact ok2, by rw [fc.2.1, hM2, h.local_other _ 56 32 (by omega) (by omega) (by omega), hM1, h.local_cursor _ 32 (by decide)]; exact hb1.kind,
      by rw [fc.2.1, hM2, h.local_other _ 56 72 (by omega) (by omega) (by omega), hM1, h.local_cursor _ 72 (by decide)]; exact hb1.saved⟩
  exact ⟨pA, hba, fa.1, pB, hbc, fc.1⟩

/-- The `PathOk` of the child slot (offsets `S` to `S + 44`). -/
theorem pc_slotok {v k S : Nat} (hS : SlotSite S)
    (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
    (hk : k < (FS m a).length) {u : Cpu} (hb : Base e m a u) (rip : u.rip = pcAt e.link S)
    (rcx : u.regs.get .rcx = nv ((D m a).fieldAddr ((nd m a).element + k))) (r14 : u.regs.get .r14 = nv v) :
    PathOk e m a (pS S) u := by
  have r := h.rR
  have dsp := h.depth_sub 136 (by decide)
  have hj := h.fk_lt hbd hk
  obtain ⟨vn, vm, _⟩ := h.field_vals (v := v) hk
  have fit := h.field_fit hbd hk
  have F8 := h.fieldJ_load hb.mem hj 8 (by decide)
  have vl : v < 2 ^ 64 := by omega
  have vm' : v % 18446744073709551616 = v := Nat.mod_eq_of_lt vl
  have hXf : u64At m ((D m a).fieldAddr ((nd m a).element + k) + 8) + v < 2 ^ 64 := by rw [← vm]; omega
  have m1 := h.memOK_storeX hb.mem (R e - 136) (by omega) (by omega)
    (nv (u64At m ((D m a).fieldAddr ((nd m a).element + k) + 8) + v))
  have m2 := h.memOK_storeX m1 (R e - 136 + 8) (by omega) (by omega) (nv v)
  have m3 := h.memOK_storeX m2 (R e - 136 + 16) (by omega) (by omega) 0#64
  have F0 := h.fieldJ_load m3 hj 0 (by decide)
  rw [Nat.add_zero] at F0
  have C0 := h.ctx_load0 m3
  set M3 := ((u.mem.writeSize .q (nv (R e - 136)) (nv (u64At m ((D m a).fieldAddr ((nd m a).element + k) + 8) + v))).writeSize .q (nv (R e - 136 + 8)) (nv v)).writeSize .q
    (nv (R e - 136 + 16)) 0#64 with hM3
  have F0' : M3.readSize .q (nv ((D m a).fieldAddr ((nd m a).element + k))) =
      nv (u64At m ((D m a).fieldAddr ((nd m a).element + k))) := by
    have := h.fieldJ_load m3 hj 0 (by decide)
    simpa using this
  have FS0 : SafeAcc e m a [⟨false, nv ((D m a).fieldAddr ((nd m a).element + k)), 8⟩] := by
    simpa using h.fieldJ_safe hj 0 (by decide)
  rcases hS with rfl | rfl <;>
  · ev_path [pS, hb.live, rip, hb.rsp, hb.rbx, hb.r12, hb.r13, SP, dsp, rcx, r14,
      F8, F0', C0, vm', ex469, h.text_of hb.mem, ← hM3, hb.df, df_add, df_mul]
    exact ⟨h.fieldJ_safe hj 8 (by decide), h.safe_frameX true _ 8 (by omega) (by omega),
      h.text_of m1, h.safe_frameX true _ 8 (by omega) (by omega), h.text_of m2,
      h.safe_frameX true _ 8 (by omega) (by omega), h.text_of m3, FS0, h.text_of m3, h.text_of m3, h.ctx_safe0,
      h.text_of m3, h.text_of m3, h.text_of m3, h.text_of m3⟩

/-- The two instructions of the status check: the state after the `test`. -/
theorem pc_chk {f : Cpu} (hb : Base e m a f) (tj : Nat) (pc : f.rip = pcAt e.link tj) :
    (X86.step i501 f).ms = none ∧ (X86.step i501 f).rip = pcAt e.link (tj + 3) ∧
      TextLoaded e.link (X86.step i501 f).mem := by
  have st := Ssz.X86_64.testRR_step f hb.live .rax 3
  refine ⟨by rw [st]; exact hb.live, ?_, by rw [st]; exact h.text_of hb.mem⟩
  rw [st]; show f.rip + _ = _; rw [pc, pc_next]

/-- The step to the next field after a fixed field's call (offsets 510 and 515): the path, and the
loop head with `k + 1`. -/
theorem pc_tail1 {v k : Nat} {u f : Cpu} (L : LoopF1 e m a u v k) (hk : k < (FS m a).length)
    (hv : fieldVariable (FS m a)[k] = false) {cb : ByteArray} (hbf : Base e m a f)
    (frip : f.rip = pcAt e.link 510)
    (lf : ∀ d, 24 ≤ d → d + 8 ≤ 144 → u64At f.mem.read (R e - 136 + d) = u64At u.mem.read (R e - 136 + d))
    (rg : ∀ g ∈ calleeSaved, f.regs.get g = u.regs.get g)
    (fout : OutH m a f.mem (fixedPre (cw m a) v (FS m a) k .empty ++ cb) (holes1 (FS m a) k))
    (hroom : (fixedPre (cw m a) v (FS m a) k .empty ++ cb).size ≤ encodedLength m a)
    (succ : fixedPre (cw m a) v (FS m a) (k + 1) .empty = fixedPre (cw m a) v (FS m a) k .empty ++ cb) :
    PathOk e m a pF5 f ∧ Base e m a (runPath pF5 f) ∧ (runPath pF5 f).rip = pcAt e.link 515 ∧
      ∃ tr t, Piece e m a f t tr (pF5.length + 1) ∧ LoopF1 e m a t v (k + 1) := by
  have r0 := h.rR
  have dsp := h.depth_sub 136 (by decide)
  have I56 : f.mem.readSize .q (nv (R e - 136 + 56)) = nv k := by
    rw [h.local_read _ 56 (by decide), lf 56 (by decide) (by decide), L.idx]
  have pB : PathOk e m a pF5 f := by
    simp only [pF5]
    ev_path [hbf.live, frip, hbf.rsp, SP, dsp, I56, h.text_of hbf.mem, Acc.incM]
    exact safeAcc_append (h.safe_frame false 56 8 (by decide)) (h.safe_frame true 56 8 (by decide))
  obtain ⟨trB, qB⟩ := path_piece _ f l_pF5 pB
  set uc2 := runPath pF5 f with huc2
  set M2 := f.mem.writeSize .q (nv (R e - 136 + 56)) (nv (k + 1)) with hM2
  have fc : uc2.rip = pcAt e.link 515 ∧ uc2.mem = M2 ∧ uc2.regs = f.regs ∧ uc2.ms = none ∧ uc2.flags.df = false := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
      ev_path [pF5, huc2, hbf.live, frip, hbf.rsp, SP, I56, hbf.df, df_inc]
    all_goals rfl
  have ok2 : MemOK e m a M2 := h.memOK_store hbf.mem 56 (by decide) _
  have hbc : Base e m a uc2 := ⟨fc.2.2.2.1, fc.2.2.2.2, by rw [fc.2.2.1]; exact hbf.rsp,
    by rw [fc.2.2.1]; exact hbf.rbx, by rw [fc.2.2.1]; exact hbf.r12, by rw [fc.2.2.1]; exact hbf.r13,
    by rw [fc.2.1]; exact ok2, by rw [fc.2.1, hM2, h.local_other _ 56 32 (by omega) (by omega) (by omega)]; exact hbf.kind,
      by rw [fc.2.1, hM2, h.local_other _ 56 72 (by omega) (by omega) (by omega)]; exact hbf.saved⟩
  have pE := h.jmp_base hbc 515 0xffffffffffffff96 2 l_515 411 (by decide) (by rw [ev_offset]; decide) fc.1
  have rg' : ∀ g ∈ calleeSaved, uc2.regs.get g = u.regs.get g := fun g hg => by
    rw [fc.2.2.1, rg g hg]
  have lo : ∀ d, 24 ≤ d → d + 8 ≤ 144 → (d + 8 ≤ 56 ∨ 64 ≤ d) →
      u64At uc2.mem.read (R e - 136 + d) = u64At u.mem.read (R e - 136 + d) := by
    intro d d1 hd hn
    rw [fc.2.1, hM2, h.local_other _ 56 d (by omega) hd (by omega), lf d d1 hd]
  refine ⟨pB, hbc, fc.1, _, _, qB.append pE, ⟨hbc.rip _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, by omega⟩⟩
  · show uc2.regs.get .rbp = _; rw [rg' _ (by simp [calleeSaved])]; exact L.rbp
  · show uc2.regs.get .r14 = _; rw [rg' _ (by simp [calleeSaved])]; exact L.r14
  · show u64At uc2.mem.read _ = _; rw [lo 40 (by decide) (by decide) (by decide)]; exact L.cnt
  · show u64At uc2.mem.read _ = _
    rw [fc.2.1, hM2, h.local_same _ 56 (by decide), nv_toNat (by have := L.hk; have := u64_lt u.mem.read (R e - 136 + 40); rw [L.cnt] at this; omega)]
  · show u64At uc2.mem.read _ = _; rw [lo 64 (by decide) (by decide) (by decide)]; exact L.start
  · show OutH m a uc2.mem _ _
    rw [succ, fc.2.1, hM2]
    exact h.outH_frameX (outH_mono fout (holes1_mono _ k)) hroom _
      (by omega) (by omega) _

end Setup

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- Pass 1 for a variable field `k`: the hole. -/
theorem pc_two_f1var (P : Pr e₁ e₂ m₁ m₂ a) {v k : Nat}
    (hbd : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .fields v)
    {u₁ u₂ : Cpu} (L₁ : LoopF1 e₁ m₁ a u₁ v k) (L₂ : LoopF1 e₂ m₂ a u₂ v k) (hk₁ : k < (FS m₁ a).length)
    (hk₂ : k < (FS m₂ a).length) (hv₁ : fieldVariable (FS m₁ a)[k] = true) :
    ∃ t₁ t₂, PcN e₁ e₂ u₁ t₁ u₂ t₂ 11 ∧ LoopF1 e₁ m₁ a t₁ v (k + 1) ∧ LoopF1 e₂ m₂ a t₂ v (k + 1) := by
  have hbd₂ := P.bodyEq hbd
  have hv₂ : fieldVariable (FS m₂ a)[k] = true := by rw [P.fieldEq hbd hk₁ hk₂]; exact hv₁
  obtain ⟨s₁, s₂, Tt, ⟨hb₁, rip₁, mem₁, -⟩, ⟨hb₂, rip₂, mem₂, -⟩⟩ := pc_two_f1test P hbd L₁ L₂ hk₁ hk₂
  rw [if_pos hv₁] at rip₁
  rw [if_pos hv₂] at rip₂
  obtain ⟨pA₁, ba₁, ra₁, pB₁, bc₁, rc₁⟩ := P.h₁.pc_var1 L₁ hb₁ rip₁ mem₁
  obtain ⟨pA₂, ba₂, ra₂, pB₂, bc₂, rc₂⟩ := P.h₂.pc_var1 L₂ hb₂ rip₂ mem₂
  have pa4 : PathAcc pF4 s₁ s₂ := by
    ev_path [PathAcc, pF4, hb₁.live, hb₂.live, hb₁.r13, hb₂.r13]
  have pa5 : PathAcc pF5 {runPath pF4 s₁ with rip := pcAt e₁.link 510} {runPath pF4 s₂ with rip := pcAt e₂.link 510} := by
    ev_path [PathAcc, pF5, ba₁.live, ba₂.live, ba₁.rsp, ba₂.rsp, P.cR, P.cSP, SP]
  have T := ((((Tt.append (pc_path P.E pF4 s₁ s₂ l_pF4 pA₁ pA₂ pa4)).append
    (pc_jmp P.E 447 0x3d 2 l_447 510 (by decide) (by rw [ev_offset]; decide) ra₁ ra₂ ba₁.live ba₂.live
      (P.h₁.text_of ba₁.mem) (P.h₂.text_of ba₂.mem) P.h₁.adm.valid P.h₂.adm.valid)).append
    (pc_path P.E pF5 _ _ l_pF5 pB₁ pB₂ pa5)).append
    (pc_jmp P.E 515 0xffffffffffffff96 2 l_515 411 (by decide) (by rw [ev_offset]; decide) rc₁ rc₂ bc₁.live bc₂.live
      (P.h₁.text_of bc₁.mem) (P.h₂.text_of bc₂.mem) P.h₁.adm.valid P.h₂.adm.valid))
  obtain ⟨T, c₁, c₂⟩ := pc_lift (C₁ := fun t => LoopF1 e₁ m₁ a t v (k + 1)) (C₂ := fun t => LoopF1 e₂ m₂ a t v (k + 1))
    (T.congr rfl rfl (by decide)) (P.h₁.f1_var hbd L₁ hk₁ hv₁) (P.h₂.f1_var hbd₂ L₂ hk₂ hv₂)
  exact ⟨_, _, T, c₁, c₂⟩

/-- The conclusion of `field_slot`. -/
def PcSlotC (e : Env) (m : Bytes) (a : Args) (v k S : Nat) (hk : k < (FS m a).length) (o : ByteArray)
    (H : Nat → Prop) (u t : Cpu) : Prop :=
  AtCall e m a t (S + 47) (FS m a)[k].node (fieldSlot v (FS m a)[k]) o H ∧
    (∀ g ∈ calleeSaved, t.regs.get g = u.regs.get g) ∧
    (∀ d, 24 ≤ d → d + 8 ≤ 144 → u64At t.mem.read (R e - 136 + d) = u64At u.mem.read (R e - 136 + d))

/-- The child slot and the call arguments in both runs. -/
theorem pc_two_slot (P : Pr e₁ e₂ m₁ m₂ a) {v k S : Nat} (hS : SlotSite S)
    (hbd : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .fields v)
    (hk₁ : k < (FS m₁ a).length) (hk₂ : k < (FS m₂ a).length) {u₁ u₂ : Cpu}
    (hb₁ : Base e₁ m₁ a u₁) (hb₂ : Base e₂ m₂ a u₂) (rip₁ : u₁.rip = pcAt e₁.link S) (rip₂ : u₂.rip = pcAt e₂.link S)
    (rcx₁ : u₁.regs.get .rcx = nv ((D m₁ a).fieldAddr ((nd m₁ a).element + k)))
    (rcx₂ : u₂.regs.get .rcx = nv ((D m₂ a).fieldAddr ((nd m₂ a).element + k)))
    (r14₁ : u₁.regs.get .r14 = nv v) (r14₂ : u₂.regs.get .r14 = nv v)
    {o₁ o₂ : ByteArray} {H₁ H₂ : Nat → Prop} (ho₁ : OutH m₁ a u₁.mem o₁ H₁) (ho₂ : OutH m₂ a u₂.mem o₂ H₂)
    (hl₁ : o₁.size ≤ encodedLength m₁ a) (hl₂ : o₂.size ≤ encodedLength m₂ a) :
    ∃ t₁ t₂, PcN e₁ e₂ u₁ t₁ u₂ t₂ 12 ∧ PcSlotC e₁ m₁ a v k S hk₁ o₁ H₁ u₁ t₁ ∧ PcSlotC e₂ m₂ a v k S hk₂ o₂ H₂ u₂ t₂ := by
  have hbd₂ := P.bodyEq hbd
  have pk₁ := P.h₁.pc_slotok hS hbd hk₁ hb₁ rip₁ rcx₁ r14₁
  have pk₂ := P.h₂.pc_slotok hS hbd₂ hk₂ hb₂ rip₂ rcx₂ r14₂
  have pa : PathAcc (pS S) u₁ u₂ := by
    rcases hS with rfl | rfl <;>
    · ev_path [PathAcc, pS, ex469, hb₁.live, hb₂.live, hb₁.rsp, hb₂.rsp, hb₁.rbx, hb₂.rbx, hb₁.r12, hb₂.r12,
        hb₁.r13, hb₂.r13, rcx₁, rcx₂, P.fieldAddrEq, P.ndEq, P.cR, P.cSP, SP]
  have T := pc_path P.E (pS S) u₁ u₂ (l_pS hS) pk₁ pk₂ pa
  obtain ⟨T, c₁, c₂⟩ := pc_lift (C₁ := PcSlotC e₁ m₁ a v k S hk₁ o₁ H₁ u₁) (C₂ := PcSlotC e₂ m₂ a v k S hk₂ o₂ H₂ u₂)
    (T.congr rfl rfl (by simp [pS])) (P.h₁.field_slot hS hbd hk₁ hb₁ rip₁ rcx₁ r14₁ ho₁ hl₁)
    (P.h₂.field_slot hS hbd₂ hk₂ hb₂ rip₂ rcx₂ r14₂ ho₂ hl₂)
  exact ⟨_, _, T, c₁, c₂⟩

/-- The two instructions of the status check of a call, with the state after the `test`. -/
theorem pc_two_chk (P : Pr e₁ e₂ m₁ m₂ a) {f₁ f₂ : Cpu} (b₁ : Base e₁ m₁ a f₁) (b₂ : Base e₂ m₂ a f₂) (tj : Nat)
    (lt : listed ev tj [i501] = true) (pc₁ : f₁.rip = pcAt e₁.link tj) (pc₂ : f₂.rip = pcAt e₂.link tj)
    (len : Nat) (d : Val) (lj : listed ev (tj + 3) [⟨.jcc .ne d, len⟩] = true) (T : Nat) (hT : T < 976)
    (target : BitVec.ofNat 64 (ev.offset + (tj + 3)) + BitVec.ofNat 64 len + d = BitVec.ofNat 64 (ev.offset + T)) :
    PcN e₁ e₂ f₁ {X86.step i501 f₁ with rip := pcAt e₁.link (if Cc.ne.eval (X86.step i501 f₁).flags then T else tj + 3 + len)}
      f₂ {X86.step i501 f₂ with rip := pcAt e₂.link (if Cc.ne.eval (X86.step i501 f₂).flags then T else tj + 3 + len)} 2 := by
  have X := pc_one P.E tj i501 lt pc₁ pc₂ b₁.live b₂.live (P.h₁.text_of b₁.mem) (P.h₂.text_of b₂.mem) rfl rfl
    (by simp [accessOf_binRegReg])
  obtain ⟨l₁, p₁, x₁⟩ := P.h₁.pc_chk b₁ tj pc₁
  obtain ⟨l₂, p₂, x₂⟩ := P.h₂.pc_chk b₂ tj pc₂
  exact (X.append (pc_jcc P.E (tj + 3) .ne d len lj T hT target p₁ p₂ l₁ l₂ x₁ x₂ P.h₁.adm.valid P.h₂.adm.valid)).congr
    rfl rfl rfl

/-- The status check after the call at a site `J` (496 or 647), in both runs. -/
theorem pc_two_check (P : Pr e₁ e₂ m₁ m₂ a) {J : Nat} (hJ : J = 496 ∨ J = 647) {f₁ f₂ : Cpu}
    (b₁ : Base e₁ m₁ a f₁) (b₂ : Base e₂ m₂ a f₂) (pc₁ : f₁.rip = pcAt e₁.link (J + 5))
    (pc₂ : f₂.rip = pcAt e₂.link (J + 5)) :
    ∃ g₁ g₂, PcN e₁ e₂ f₁ g₁ f₂ g₂ 2 ∧
      (Base e₁ m₁ a g₁ ∧ g₁.mem = f₁.mem ∧ g₁.regs = f₁.regs ∧
        g₁.rip = pcAt e₁.link (if f₁.regs.get .rax = 0 then J + chk J else 952)) ∧
      (Base e₂ m₂ a g₂ ∧ g₂.mem = f₂.mem ∧ g₂.regs = f₂.regs ∧
        g₂.rip = pcAt e₂.link (if f₂.regs.get .rax = 0 then J + chk J else 952)) := by
  rcases hJ with rfl | rfl
  · have T := pc_two_chk P b₁ b₂ 501 (by decide +kernel) pc₁ pc₂ 6 0x1ba#64 (by decide +kernel) 952 (by decide)
      (by rw [ev_offset]; decide)
    obtain ⟨T, c₁, c₂⟩ := pc_lift T (P.h₁.call_check (J := 496) (Or.inl rfl) b₁ pc₁)
      (P.h₂.call_check (J := 496) (Or.inl rfl) b₂ pc₂)
    exact ⟨_, _, T, c₁, c₂⟩
  · have T := pc_two_chk P b₁ b₂ 652 (by decide +kernel) pc₁ pc₂ 6 0x123#64 (by decide +kernel) 952 (by decide)
      (by rw [ev_offset]; decide)
    obtain ⟨T, c₁, c₂⟩ := pc_lift T (P.h₁.call_check (J := 647) (Or.inr (Or.inl rfl)) b₁ pc₁)
      (P.h₂.call_check (J := 647) (Or.inr (Or.inl rfl)) b₂ pc₂)
    exact ⟨_, _, T, c₁, c₂⟩

end

end Ssz.X86_64.ssz_encode_value
