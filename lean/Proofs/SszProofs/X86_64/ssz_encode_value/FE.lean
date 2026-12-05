import SszProofs.X86_64.ssz_encode_value.FD

/-! The child slot and arguments of a field call: offsets 441 to 485 (pass 1) and 570 to 614
(pass 2) run the same instructions. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody fixedPre fixedStep varBefore varPre varStep fieldSlot)
open Crypto.ARM64.Imported (DataAccess)

/-- The slot path from `S` (441 or 570). -/
def pS (S : Nat) : List (Nat × Instr) :=
  [(S, i449), (S + 4, i453), (S + 7, i456), (S + 11, i460), (S + 16, i465), (S + 25, i474), (S + 28, i477),
    (S + 32, i481), (S + 35, i484), (S + 38, i487), (S + 41, i490), (S + 44, i493)]
theorem ex469 (s : Cpu) : extraAccesses i477 s = [] := by simp [extraAccesses, Crypto.X86_64.operandAccess]

/-- The slot site: 441 with call 488, or 570 with call 617. -/
def SlotSite (S : Nat) : Prop := S = 449 ∨ S = 600

theorem l_pS {S : Nat} (hS : SlotSite S) : pathListed (pS S) = true := by
  rcases hS with rfl | rfl <;> decide +kernel

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem field_vals {v k : Nat} (hk : k < (FS m a).length) :
    (FS m a)[k].node = u64At m ((D m a).fieldAddr ((nd m a).element + k)) ∧
    (FS m a)[k].memOffset = u64At m ((D m a).fieldAddr ((nd m a).element + k) + 8) ∧
    (FS m a)[k].sszOffset = u64At m ((D m a).fieldAddr ((nd m a).element + k) + 16) := by
  rw [h.fs_get k hk]; exact ⟨rfl, rfl, rfl⟩

theorem field_fit {v k : Nat} (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
    (hk : k < (FS m a).length) : v + (FS m a)[k].memOffset < 2 ^ 64 := by
  obtain ⟨h1, h2⟩ := Ssz.Proofs.Reference.CallSite.EncodeChild.fields_reads h.entry hbd hk
  cases hv : fieldVariable (FS m a)[k]
  · have := (h1 hv).1
    exact Nat.lt_of_le_of_lt (Nat.le_add_right _ _) this
  · have := (h2 hv).1
    exact Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) this

set_option maxHeartbeats 8000000 in
/-- The slot of field `k` and the call arguments, from `S` to the call at `S + 47`. -/
theorem field_slot {v k S : Nat} (hS : SlotSite S) (hbd : encBody (D m a) m (nodeIndex m a) (slotRef m a) = .fields v)
    (hk : k < (FS m a).length) {u : Cpu} (hb : Base e m a u) (rip : u.rip = pcAt e.link S)
    (rcx : u.regs.get .rcx = nv ((D m a).fieldAddr ((nd m a).element + k))) (r14 : u.regs.get .r14 = nv v)
    {o : ByteArray} {H : Nat → Prop} (ho : OutH m a u.mem o H) (hlen : o.size ≤ encodedLength m a) :
    ∃ tr t, Piece e m a u t tr 12 ∧ AtCall e m a t (S + 47) (FS m a)[k].node (fieldSlot v (FS m a)[k]) o H ∧
      (∀ g ∈ calleeSaved, t.regs.get g = u.regs.get g) ∧
      (∀ d, 24 ≤ d → d + 8 ≤ 144 → u64At t.mem.read (R e - 136 + d) = u64At u.mem.read (R e - 136 + d)) := by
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
  set ua := runPath (pS S) u with hua
  have pA : PathOk e m a (pS S) u ∧ ua.rip = pcAt e.link (S + 47) ∧ ua.mem = M3 ∧
      ua.ms = none ∧ ua.flags.df = false ∧
      ua.regs.get .rsi = nv (u64At m ((D m a).fieldAddr ((nd m a).element + k))) * 0x48#64 + nv (u64At m a.ctx) ∧ ua.regs.get .rdi = nv a.ctx ∧
      ua.regs.get .rdx = SP e ∧ ua.regs.get .rcx = nv a.cursor ∧ ua.regs.get .rsp = SP e ∧
      ua.regs.get .rbx = nv a.ctx ∧ ua.regs.get .r12 = nv a.node ∧ ua.regs.get .r13 = nv a.cursor ∧
      (∀ g ∈ calleeSaved, ua.regs.get g = u.regs.get g) := by
    rcases hS with rfl | rfl <;> refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    all_goals try (ev_path [pS, hua, hb.live, rip, hb.rsp, hb.rbx, hb.r12, hb.r13, SP, dsp, rcx, r14,
      F8, F0', C0, vm', ex469, h.text_of hb.mem, ← hM3, hb.df, df_add, df_mul])
    all_goals try (refine ⟨h.fieldJ_safe hj 8 (by decide), h.safe_frameX true _ 8 (by omega) (by omega),
      h.text_of m1, h.safe_frameX true _ 8 (by omega) (by omega), h.text_of m2,
      h.safe_frameX true _ 8 (by omega) (by omega), h.text_of m3, FS0, h.text_of m3, h.text_of m3, h.ctx_safe0,
      h.text_of m3, h.text_of m3, h.text_of m3, h.text_of m3⟩)
    all_goals
      intro g hg
      have n1 : g ≠ .rax := by rintro rfl; simp [calleeSaved] at hg
      have n2 : g ≠ .rsi := by rintro rfl; simp [calleeSaved] at hg
      have n3 : g ≠ .rdi := by rintro rfl; simp [calleeSaved] at hg
      have n4 : g ≠ .rdx := by rintro rfl; simp [calleeSaved] at hg
      have n5 : g ≠ .rcx := by rintro rfl; simp [calleeSaved] at hg
      simp only [Regs.get_set_ne _ _ _ _ (Ne.symm n1), Regs.get_set_ne _ _ _ _ (Ne.symm n2),
        Regs.get_set_ne _ _ _ _ (Ne.symm n3), Regs.get_set_ne _ _ _ _ (Ne.symm n4),
        Regs.get_set_ne _ _ _ _ (Ne.symm n5)]
  obtain ⟨pAok, frip, fmem, fms, fdf, frsi, frdi, frdx, frcx, frsp, frbx, fr12, fr13, fsaved⟩ := pA
  obtain ⟨trA, qA⟩ := path_piece _ u (l_pS hS) pAok
  rw [h.node_ptr, ← vn] at frsi
  have loc : ∀ d, 24 ≤ d → d + 8 ≤ 144 → u64At ua.mem.read (R e - 136 + d) = u64At u.mem.read (R e - 136 + d) := by
    intro d d1 d2
    rw [fmem, hM3, h.local_other _ 16 d (by omega) d2 (by omega), h.local_other _ 8 d (by omega) d2 (by omega)]
    have := h.local_other u.mem 0 d (by omega) d2 (by omega)
      (nv (u64At m ((D m a).fieldAddr ((nd m a).element + k) + 8) + v))
    rw [Nat.add_zero] at this; rw [this]
  refine ⟨_, _, qA, ⟨⟨fms, fdf, frsp, frbx, fr12, fr13, by rw [fmem]; exact m3,
      by rw [loc 32 (by decide) (by decide)]; exact hb.kind,
      by rw [loc 72 (by decide) (by decide)]; exact hb.saved⟩, frip, frsi, frdi, frdx, frcx, ?_, ?_, ?_, ?_⟩,
    fsaved, loc⟩
  · show u64At ua.mem.read (R e - 136) = v + (FS m a)[k].memOffset
    rw [fmem, hM3, ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _,
      ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _,
      ssz_child_level.u64_store_same _ _ (by omega) _, nv_toNat hXf, vm, Nat.add_comm]
  · show u64At ua.mem.read (R e - 136 + 8) = v
    rw [fmem, hM3, ssz_child_level.u64_store_other _ _ _ (by omega) (by omega) (by omega) _,
      ssz_child_level.u64_store_same _ _ (by omega) _, nv_toNat vl]
  · show u64At ua.mem.read (R e - 136 + 16) = formPlace
    rw [fmem, hM3, ssz_child_level.u64_store_same _ _ (by omega) _]; rfl
  · rw [fmem, hM3]
    exact h.outH_frameX (h.outH_frameX (h.outH_frameX ho hlen _ (by omega) (by omega) _) hlen _ (by omega)
      (by omega) _) hlen _ (by omega) (by omega) _

end Setup

end Ssz.X86_64.ssz_encode_value
