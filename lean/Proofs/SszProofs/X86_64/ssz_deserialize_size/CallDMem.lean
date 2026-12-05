import SszProofs.X86_64.ssz_deserialize_size.PreCall2
import SszProofs.X86_64.ssz_deserialize_size.Hyp
import SszProofs.X86_64.ssz_hash_tree_root.CallV
import SszProofs.X86_64.MerkleRecCall
import SszProofs.Reference.CallSiteDecodeTop

/-! A call of `ssz_decode_value` at offset `j` of DE_TOP (any routine that has the site): the
callee environment (stack region `[R - 120 - B, R - 120)`, `B` the callee's grant `boundW`, at
most 3872; the 8-byte return slot at `R - 128`), the call memory `mcD`, and the facts about it. -/
namespace Ssz.X86_64.DeSer
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 Ssz.Contract.DeserializeSize MerkleRec
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved stI)
open Ssz.X86_64.ssz_hash_tree_root (rd_over u64_of_read read_same apart_of zero_table zero_end)

/-- A call of `ssz_decode_value` at offset `j` of `r` and the instruction after it. -/
structure DecSite (r : Routine) (j : Nat) where
  member : r ∈ routines
  dc : Val
  nxt : Instr
  l_call : listed r j [callI dc] = true
  l_nxt : listed r (j + 5) [nxt] = true
  nr : Crypto.X86_64.isReturn nxt = false
  tgt : BitVec.ofNat 64 (r.offset + j) + BitVec.ofNat 64 5 + dc = BitVec.ofNat 64 (Ssz.X86_64.ssz_decode_value.dv.offset + 0)
  lt : j + 5 < r.bytes.size

/-- The callee environment of a call with displacement `dc` from state `w`, grant `B`. -/
def cenvD (e : Env) (dc : Val) (w : Cpu) (B : Nat) : Env := ⟨e.link, X86.step (callI dc) w, e.authority, B⟩

/-- The callee's contract memory. -/
abbrev mcD (dc : Val) (w : Cpu) : Bytes := fun p => (X86.step (callI dc) w).mem.read p

/-- The slot address `R - 120` (`SP`) and the cursor address `R - 88`. -/
def slN (e : Env) : Nat := (e.cpu.regs.get .rsp).toNat - 120
def curN (e : Env) : Nat := (e.cpu.regs.get .rsp).toNat - 88

/-- The arguments of the callee (room 0: the measure mode). -/
def cargs (m : Bytes) (a : Args) (e : Env) : Ssz.Contract.DecodeValue.Args :=
  Ssz.Proofs.Reference.CallSite.DecodeTop.topArgs m a.type (a.scratch + 96) (slN e) (curN e) 0

theorem decode_pc_lt : 0 < Ssz.X86_64.ssz_decode_value.dv.bytes.size := by decide +kernel

theorem call_target {r : Routine} {j : Nat} (S : DecSite r j) (link : Link) :
    pcOf r link j + BitVec.ofNat 64 5 + S.dc = pcOf Ssz.X86_64.ssz_decode_value.dv link 0 := by
  unfold pcOf
  rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 _), S.tgt]

theorem slN_nv (e : Env) : SP e = nv (slN e) := rfl

namespace Setup
variable {r : Routine} {e : Env} {m : Bytes} {a : Args} (h : Setup e m a)
include h

section
variable {X : Address → Prop} {j wr v form : Nat}

theorem call_step_eq (S : DecSite r j) (w : Cpu) (c : AtCall r e m a wr X v j form w) :
    X86.step (callI S.dc) w = {w with regs := w.regs.set .rsp (nv ((e.cpu.regs.get .rsp).toNat - 128)), mem := w.mem.writeSize .q (nv ((e.cpu.regs.get .rsp).toNat - 128)) (pcOf r e.link (j + 5)), rip := pcOf Ssz.X86_64.ssz_decode_value.dv e.link 0} := by
  have rm := h.room
  have tgt := call_target S e.link
  have cn : canonical (pcOf Ssz.X86_64.ssz_decode_value.dv e.link 0) = true :=
    pcOf_canonical Ssz.X86_64.ssz_decode_value.dv (by simp [routines]) e.link h.adm.valid 0 decode_pc_lt
  have st := call_step w c.live S.dc 5 (by rw [c.rip, tgt]; exact cn)
  have r8 : w.regs.get .rsp - 8 = nv ((e.cpu.regs.get .rsp).toNat - 128) := by
    rw [c.rsp]; unfold SP; rw [← h.rsp_sub 120 (by omega), ← h.rsp_sub 128 (by omega)]; bv_omega
  rw [callI, st, r8, c.rip, tgt, pcOf_next]

theorem cenv_rsp (S : DecSite r j) (w : Cpu) (c : AtCall r e m a wr X v j form w) (B : Nat) :
    (cenvD e S.dc w B).cpu.regs.get .rsp = nv ((e.cpu.regs.get .rsp).toNat - 128) := by
  show (X86.step (callI S.dc) w).regs.get .rsp = _
  rw [h.call_step_eq S w c]; simp

theorem cstack_iff (S : DecSite r j) (w : Cpu) (c : AtCall r e m a wr X v j form w) {B : Nat} (hB : B ≤ 3872)
    (p : Address) :
    stack (cenvD e S.dc w B) p ↔ (e.cpu.regs.get .rsp).toNat - 120 - B ≤ p.toNat ∧ p.toNat < (e.cpu.regs.get .rsp).toNat - 120 := by
  have rm := h.room
  have hr : ((cenvD e S.dc w B).cpu.regs.get .rsp).toNat = (e.cpu.regs.get .rsp).toNat - 128 := by
    rw [h.cenv_rsp S w c, toNat_ofNat_lt (by omega)]
  rw [stack_iff_gen (cenvD e S.dc w B) (by rw [hr]; show B ≤ _; omega) (by rw [hr]; omega), hr,
    show (cenvD e S.dc w B).bound = B from rfl]
  have e1 : (e.cpu.regs.get .rsp).toNat - 128 + 8 - B = (e.cpu.regs.get .rsp).toNat - 120 - B := by omega
  have e2 : (e.cpu.regs.get .rsp).toNat - 128 + 8 = (e.cpu.regs.get .rsp).toNat - 120 := by omega
  rw [e1, e2]

theorem cstack_sub (S : DecSite r j) (w : Cpu) (c : AtCall r e m a wr X v j form w) {B : Nat} (hB : B ≤ 3872)
    (p : Address) (hp : stack (cenvD e S.dc w B) p) : stack e p := by
  have := h.room
  rw [h.cstack_iff S w c hB] at hp; exact h.stack_frame p (by omega) (by omega)

/-- The call memory off the pushed return slot. -/
theorem mc_eq (S : DecSite r j) (w : Cpu) (c : AtCall r e m a wr X v j form w) (p : Val)
    (hp : p.toNat < (e.cpu.regs.get .rsp).toNat - 128 ∨ (e.cpu.regs.get .rsp).toNat - 120 ≤ p.toNat) :
    mcD S.dc w p = w.mem.read p := by
  have rm := h.room
  show (X86.step (callI S.dc) w).mem.read p = _
  rw [h.call_step_eq S w c]
  exact store_nat_outside _ _ (by omega) _ _ (by omega)

theorem mc_off (S : DecSite r j) (w : Cpu) (c : AtCall r e m a wr X v j form w) (p : Val) (ns : ¬stack e p) :
    mcD S.dc w p = w.mem.read p := by
  have rm := h.room
  have hp := (h.stack_iff p).not.mp ns
  exact h.mc_eq S w c p (by omega)

/-- Code bytes are as loaded in the call memory. -/
theorem mc_code (S : DecSite r j) (w : Cpu) (c : AtCall r e m a wr X v j form w) (p : Val) (hc : code e.link p) :
    mcD S.dc w p = e.cpu.mem.read p := by
  have ns := h.code_not_stack hc
  rw [h.mc_off S w c p ns, c.mm.keep p ns (fun x => h.adm.dataApart p (c.mm.xw p x) hc), h.adm.memory]

end

/-- The zero hash table lies in the text. -/
theorem zcode : ∀ i < 65 * 32, code e.link (nv (e.link.base.toNat + zeroHashesOffset + i)) := by
  have t := h.adm.valid.text
  have ze := zero_end
  intro i hi
  left
  have eq : nv (e.link.base.toNat + zeroHashesOffset + i) = e.link.base + BitVec.ofNat 64 (zeroHashesOffset + i) := by
    apply BitVec.eq_of_toNat_eq
    rw [toNat_ofNat_lt (by omega), BitVec.toNat_add, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rw [eq]; show ((e.link.base + _) - e.link.base).toNat < textSize
  rw [BitVec.add_comm, BitVec.add_sub_cancel, toNat_ofNat_lt (by omega)]; omega

/-- A range on the stack (at or above `R - 3992`) is apart from a range of non-stack bytes. -/
theorem stack_apart (x n y k : Nat) (n0 : 0 < n) (k0 : 0 < k) (lo : (e.cpu.regs.get .rsp).toNat - 3992 ≤ x)
    (hi : x + n ≤ (e.cpu.regs.get .rsp).toNat + 8) (hy : y + k ≤ 2 ^ 64) (Q : Val → Prop)
    (hQ : ∀ i < k, Q (nv (y + i))) (hQs : ∀ p, Q p → ¬stack e p) : Apart x n y k := by
  have rm := h.room
  exact apart_of x n y k n0 k0 (by omega) hy (stack e) Q
    (fun i hi' => h.stack_frame _ (by rw [toNat_ofNat_lt (by omega)]; omega) (by rw [toNat_ofNat_lt (by omega)]; omega))
    hQ (fun p s q => hQs p q s)

theorem nodeRec_root : Ssz.Reference.nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root = rootNode m a.type := by
  obtain ⟨_, _, _, _, _, _, _, hr, _⟩ := h.desc_valid
  simp [rootNode, Descriptor.node?, hr, Ssz.Reference.nodeRec]

end Setup

end Ssz.X86_64.DeSer
