import SszProofs.X86_64.ssz_hash_tree_root.Zero
import SszProofs.X86_64.ssz_child_level.CallRun
import SszProofs.X86_64.MerkleRecCall
import SszProofs.Reference.CallSiteHashTreeRoot2

/-! The `call` of `ssz_value_level` at 0xb6: the callee environment (stack region the 8-byte
return slot `[R - 96, R - 88)`), the call memory, and the call-site `Setup` of
`HashTreeRootCall` at that memory. -/
namespace Ssz.X86_64.ssz_hash_tree_root
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.HashTreeRoot Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference Ssz.Proofs.Reference.CallSite.HashTreeRootCall
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)

/-- Two ranges whose bytes have properties that exclude each other are apart. -/
theorem apart_of (x n y k : Nat) (n0 : 0 < n) (k0 : 0 < k) (hx : x + n ≤ 2 ^ 64) (hy : y + k ≤ 2 ^ 64) (P Q : Val → Prop)
    (hP : ∀ i < n, P (nv (x + i))) (hQ : ∀ i < k, Q (nv (y + i))) (hPQ : ∀ p, P p → Q p → False) :
    Apart x n y k := by
  unfold Apart
  by_contra c
  have z1 := hP (max x y - x) (by omega)
  have z2 := hQ (max x y - y) (by omega)
  rw [show x + (max x y - x) = max x y by omega] at z1
  rw [show y + (max x y - y) = max x y by omega] at z2
  exact hPQ _ z1 z2

/-- The callee environment of the call at 0xb6. -/
def cenvV (e : Env) (w : Cpu) : Env := ⟨e.link, X86.step callV w, e.authority, 8⟩

/-- The callee's contract memory. -/
abbrev mcV (w : Cpu) : Bytes := fun p => (X86.step callV w).mem.read p

/-- The slot address `R - 88`. -/
abbrev slotN (e : Env) : Nat := (e.cpu.regs.get .rsp).toNat - 88

namespace Setup
variable {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

theorem callV_step_eq (w : Cpu) (c : AtV e m a w) :
    X86.step callV w = {w with regs := w.regs.set .rsp (nv ((e.cpu.regs.get .rsp).toNat - 96)), mem := w.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 96)) (pcAt e.link 0xbb), rip := e.link.base + BitVec.ofNat 64 value_level.offset} := by
  have r := h.room
  have tgt := callV_target e.link
  have st := call_step w c.live 0xfffffffffffff6f5 5 (by
    rw [c.rip, tgt]; exact h.adm.valid.canonicalText _ (by decide +kernel))
  have r8 : w.regs.get .rsp - 8 = nv ((e.cpu.regs.get .rsp).toNat - 96) := by
    rw [c.rsp]; unfold SP; rw [← h.rsp_sub 88 (by omega), ← h.rsp_sub 96 (by omega)]; bv_omega
  rw [callV, st, r8, c.rip, tgt, pcOf_next]

theorem cenvV_rsp (w : Cpu) (c : AtV e m a w) :
    (cenvV e w).cpu.regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 96) := by
  show (X86.step callV w).regs.get .rsp = _
  rw [h.callV_step_eq w c]; simp

theorem cstackV_iff (w : Cpu) (c : AtV e m a w) (p : Address) :
    stack (cenvV e w) p ↔ (e.cpu.regs.get .rsp).toNat - 96 ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 88 := by
  have r := h.room
  have hr : ((cenvV e w).cpu.regs.get .rsp).toNat = (e.cpu.regs.get .rsp).toNat - 96 := by
    rw [h.cenvV_rsp w c, toNat_ofNat_lt (by omega)]
  rw [stack_iff_gen (cenvV e w) (by rw [hr]; show 8 ≤ _; omega) (by rw [hr]; omega), hr,
    show (cenvV e w).bound = 8 from rfl]
  constructor <;> intro q <;> omega

theorem cstackV_sub (w : Cpu) (c : AtV e m a w) (p : Address) (hp : stack (cenvV e w) p) : stack e p := by
  have := h.room
  rw [h.cstackV_iff w c] at hp; exact h.stack_frame p (by omega) (by omega)

/-- The call memory off the pushed return slot. -/
theorem mcV_eq (w : Cpu) (c : AtV e m a w) (p : Val)
    (hp : p.toNat < (e.cpu.regs.get .rsp).toNat - 96 ∨ (e.cpu.regs.get .rsp).toNat - 88 ≤ p.toNat) :
    mcV w p = w.mem.read p := by
  have r := h.room
  show (X86.step callV w).mem.read p = _
  rw [h.callV_step_eq w c]
  exact store_nat_outside _ _ (by omega) _ _ (by omega)

theorem mcV_off (w : Cpu) (c : AtV e m a w) (p : Val) (ns : ¬stack e p) : mcV w p = w.mem.read p := by
  have r := h.room
  have hp := (h.stack_iff p).not.mp ns
  exact h.mcV_eq w c p (by omega)

/-- The `Ctx` and `sha` bytes are scratch bytes. -/
theorem ctx_writable (hb : Big m a) (p : Val) (cb : CtxBytes a p) : writable m a p := by
  obtain ⟨s256, sfit, _⟩ := h.scr_big hb
  right; show Within a.scratch (scratchSize m a.scratch) p
  rcases cb with cb | cb <;> (unfold Within at cb ⊢; omega)

/-- Code bytes are as loaded in the call memory. -/
theorem mcV_code (hb : Big m a) (w : Cpu) (c : AtV e m a w) (p : Val) (hc : code e.link p) :
    mcV w p = e.cpu.mem.read p := by
  have ns := h.code_not_stack hc
  have nc : ¬CtxBytes a p := fun cb => h.adm.dataApart p (h.ctx_writable hb p cb) hc
  rw [h.mcV_off w c p ns, c.keep p ns nc, h.adm.memory]

/-- The call-site `Setup` at a memory that agrees with the entry on the readable bytes,
holds the `Ctx` words and keeps the code. -/
theorem htr_setup (hb : Big m a) (fl : a.type + (descriptorAt m a.type).fieldsOffset < 2 ^ 64) (M : Mem) (agree : ∀ p, readable m a p → M.read p = m p)
    (cw : CtxWords e m a M) (cd : ∀ p, code e.link p → M.read p = e.cpu.mem.read p) :
    Ssz.Proofs.Reference.CallSite.HashTreeRootCall.Setup m (fun p => M.read p) a (slotN e) := by
  obtain ⟨s256, sfit, s8⟩ := h.scr_big hb
  obtain ⟨d8, fit, n48, rA, rE, nE, fE⟩ := h.desc_facts
  have r := h.room
  have al := h.aligned
  have t := h.adm.valid.text
  have ze := zero_end
  have dsame (k : Nat) (hk : k + 8 ≤ (descriptorAt m a.type).size) :
      u64At (fun p => M.read p) (a.type + k) = u64At m (a.type + k) :=
    Frame.u64At_same (fun i hi => agree _ (h.desc_r _ (by omega) (by omega)))
  have rd (x v : Nat) (hx : x + 8 ≤ 2 ^ 64) (hv : v < 2 ^ 64) (hr : M.readSize .q (nv x) = nv v) :
      u64At (fun p => M.read p) x = v := u64_of_read M x v hx hv hr
  have zfit : e.link.base.toNat + zeroHashesOffset < 2 ^ 64 := by omega
  have zt : ZeroTable (fun p => M.read p) (e.link.base.toNat + zeroHashesOffset) :=
    zero_table e.link h.adm.valid e.cpu.mem h.adm.loaded.zero _ (fun j hj => by
      have eq : nv (e.link.base.toNat + zeroHashesOffset + j) = e.link.base + BitVec.ofNat 64 (zeroHashesOffset + j) := by
        apply BitVec.eq_of_toNat_eq
        rw [toNat_ofNat_lt (by omega), BitVec.toNat_add, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
      show M.read _ = _
      rw [eq]
      apply cd
      left; rw [BitVec.add_comm, BitVec.add_sub_cancel, toNat_ofNat_lt (by omega)]; omega)
  have hzero : ctxZero (fun p => M.read p) (ctxOf a) = e.link.base.toNat + zeroHashesOffset := by
    unfold ctxZero ctxOf scrCtx
    exact rd _ _ (by omega) zfit cw.zero
  have hsha : ctxSha (fun p => M.read p) (ctxOf a) = a.scratch + 8 := by
    unfold ctxSha ctxOf scrCtx; exact rd _ _ (by omega) (by omega) cw.sha
  have zcode : ∀ i < 65 * 32, code e.link (nv (e.link.base.toNat + zeroHashesOffset + i)) := by
    intro i hi
    left
    have eq : nv (e.link.base.toNat + zeroHashesOffset + i) = e.link.base + BitVec.ofNat 64 (zeroHashesOffset + i) := by
      apply BitVec.eq_of_toNat_eq
      rw [toNat_ofNat_lt (by omega), BitVec.toNat_add, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    rw [eq]; show ((e.link.base + _) - e.link.base).toNat < textSize
    rw [BitVec.add_comm, BitVec.add_sub_cancel, toNat_ofNat_lt (by omega)]; omega
  have rootW : ∀ i < 32, writable m a (nv (a.root + i)) := fun i hi => by
    have : a.root + 32 ≤ 2 ^ 64 := h.entry.2.2.1.2
    left; unfold Within; rw [toNat_ofNat_lt (by omega)]; try omega
  have rf : a.root + 32 ≤ 2 ^ 64 := h.entry.2.2.1.2
  have sN : slotN e = (e.cpu.regs.get .rsp).toNat - 88 := rfl
  refine ⟨agree, ?_, hsha, ?_, ?_, ?_, ?_, ?_⟩
  · unfold CtxFor
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · unfold ctxOf scrCtx; omega
    · unfold Fits ctxOf scrCtx; omega
    · unfold ctxNodes ctxOf scrCtx
      show _ = a.type + u64At (fun p => M.read p) (a.type + 8)
      rw [dsame 8 (by omega), rd _ _ (by omega) (by simp only [descriptorAt] at *; omega) cw.nodes]; rfl
    · unfold ctxFields ctxOf scrCtx
      show _ = a.type + u64At (fun p => M.read p) (a.type + 24)
      rw [dsame 24 (by simp only [descriptorAt] at *; omega),
        rd _ _ (by omega) fl cw.fields]; rfl
    · rw [hsha]
      refine ⟨by omega, by unfold Fits; omega, rd _ _ (by omega) (by decide) cw.s0,
        rd _ _ (by omega) (by decide) cw.s8, rd _ _ (by omega) (by decide) cw.s16⟩
    · rw [hzero]; exact zt
    · left; unfold ctxWrite ctxOf scrCtx; exact rd _ _ (by omega) (by decide) cw.write
  · rw [hzero]
    exact apart_of (e.link.base.toNat + zeroHashesOffset) (65 * 32) a.scratch (scratchSize m a.scratch)
      (by decide) (by omega) (by omega) (by omega) (code e.link) (writable m a) zcode
      (fun i hi => h.scr_w _ (by omega) (by omega)) (fun p c w => h.adm.dataApart p w c)
  · rw [hzero]
    exact apart_of (e.link.base.toNat + zeroHashesOffset) (65 * 32) a.root 32
      (by decide) (by decide) (by omega) (by omega) (code e.link) (writable m a) zcode
      rootW (fun p c w => h.adm.dataApart p w c)
  · show ((e.cpu.regs.get .rsp).toNat - 88) % 8 = 0; omega
  · show (e.cpu.regs.get .rsp).toNat - 88 + 32 ≤ 2 ^ 64; omega
  · exact apart_of (slotN e) 32 a.scratch (scratchSize m a.scratch) (by decide) (by omega) (by omega) (by omega)
      (stack e) (writable m a)
      (fun i hi => h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega))
      (fun i hi => h.scr_w _ (by omega) (by omega)) (fun p st w => h.writable_not_stack w st)

end Setup

end Ssz.X86_64.ssz_hash_tree_root
