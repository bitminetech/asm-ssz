import SszProofs.RISCV64.ssz_progressive_root.Inj

/-! `ssz_progressive_root`: the second loop head `AtF` (0x6f0), the setup of the call of
`ssz_subtree_root` (two stores of the range, the argument registers; state `AtJ` at 0x6fe) and the
call memory `SubSetup` for it. -/

namespace Ssz.RISCV64.ssz_progressive_root

open Crypto.RISCV64
open Ssz.Contract.ProgressiveRoot
open Ssz.Layout
open Ssz.Reference (FoldInv spineLo spineWith spineFold zeroNode subtreeWith leafRoot)
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_progressive_root.Listed
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.Proofs.Reference.CallSite.ProgressiveCall (SubSetup HashSetup stArgs hpArgs)

local notation "ofN" => BitVec.ofNat 64

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

/-- The reference leaf function of the level. -/
abbrev leafF (m : Bytes) (a : Args) : Nat → ByteArray := leafRoot (D m a) m (valueFuel (D m a)) (L m a)

/-- The second loop head (offset 0x6f0): range `(lo, d)` of spine level `k`, with `acc` in `out`. -/
structure AtF (b : Nat) (e : Env) (m : Bytes) (a : Args) (lo d k : Nat) (acc : ByteArray) (u : CPU) : Prop where
  pc : u.pc = e.base + ofN 0x6f0
  regs : Regs8 e m a u
  s3 : u.reg 19 = ofN lo
  s4 : u.reg 20 = ofN d
  mem : MemOk b e m a u.mem
  inv : FoldInv (leafF m a) (cnt m a) lo d k acc
  out : rootAt (fun p => u.mem.read8 p) a.out = acc
  d0 : dp m a ≤ d
  ev : dp m a % 2 = 0

/-- The view at the sub call. -/
def vJ (e : Env) (m : Bytes) (a : Args) (lo d : Nat) : Regs :=
  regsOf (cv e m a ++ [(19, ofN lo), (20, ofN d), (10, ofN a.ctx), (11, ofN a.level), (12, sp1 e), (13, ofN a.work),
    (14, sp1 e + 0x10)])

/-- The view at the loop head. -/
def vF (e : Env) (m : Bytes) (a : Args) (lo d : Nat) : Regs :=
  regsOf (cv e m a ++ [(19, ofN lo), (20, ofN d)])

theorem vF_holds {u : CPU} (h : Regs8 e m a u) {x y : Nat} (hx : u.reg 19 = ofN x) (hy : u.reg 20 = ofN y) :
    ∀ p ∈ cv e m a ++ [(19, ofN x), (20, ofN y)], p.1 < 32 ∧ u.reg (BitVec.ofNat 5 p.1) = p.2 :=
  cvk_holds h hx hy

/-- The state at the sub call. -/
structure AtJ (b : Nat) (e : Env) (m : Bytes) (a : Args) (lo d : Nat) (s : CPU) : Prop where
  pc : s.pc = e.base + ofN 0x6fe
  regs : Regs8 e m a s
  s3 : s.reg 19 = ofN lo
  s4 : s.reg 20 = ofN d
  r10 : s.reg 10 = ofN a.ctx
  r11 : s.reg 11 = ofN a.level
  r12 : s.reg 12 = sp1 e
  r13 : s.reg 13 = ofN a.work
  r14 : s.reg 14 = sp1 e + 0x10
  mem : MemOk b e m a s.mem
  w0 : s.mem.read64 (sp1 e + 0x0) = ofN lo
  w8 : s.mem.read64 (sp1 e + 0x8) = ofN d

theorem w2_read (M : Memory) (S v1 v2 : Addr) :
    (writes M [(S + 0x0, v1), (S + 0x8, v2)]).read64 (S + 0x0) = v1 ∧
      (writes M [(S + 0x0, v1), (S + 0x8, v2)]).read64 (S + 0x8) = v2 := by
  constructor
  · have := Ssz.RISCV64.Mem.writes_read64_at M [] [(S + 0x8, v2)] (S + 0x0) v1 (by
      intro w hw i hi
      rw [List.mem_singleton] at hw
      subst hw
      show 8 ≤ (S + 0x0 + ofN i - (S + 0x8)).toNat
      have : S + 0x0 + ofN i - (S + 0x8) = ofN i - 8 := by bv_omega
      rw [this]; bv_omega)
    simpa using this
  · have := Ssz.RISCV64.Mem.writes_read64_at M [(S + 0x0, v1)] [] (S + 0x8) v2 (fun w hw => absurd hw List.not_mem_nil)
    simpa using this

theorem sp1_loc_stack (adm : Adm b e m a) (hb : 144 ≤ b) (o : Addr) (ho : o.toNat + 8 ≤ 48) (i : Nat) (hi : i < 8) :
    Machine.stack b e (sp1 e + o + ofN i) :=
  loc_stack hb (by have := adm.stackRAM; omega) o (by omega) hi

set_option maxHeartbeats 1600000 in
/-- **The setup of the call**: two stores and the five argument registers. -/
theorem foldSetup (ent : entry m a) (adm : Adm b e m a) (hb : 144 ≤ b) {lo d k : Nat} {acc : ByteArray} {u : CPU}
    (h : AtF b e m a lo d k acc u) :
    ∃ s A, Seg e.base e.cpu.mem u 0 s 0 A 7 [] ∧ (∀ x ∈ A, Q b e m a x) ∧ AtJ b e m a lo d s ∧
      (∀ p, ¬Machine.stack b e p → s.mem.read8 p = u.mem.read8 p) := by
  have F := facts ent adm
  have big : 144 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have lo64 : lo < 2 ^ 64 := by have := h.inv.2.2.1; have := F.cntLt; omega
  have hd64 : d ≤ 64 := by
    have := Ssz.Reference.level_le_32 F.cntLt (show spineLo k < cnt m a by rw [← h.inv.2.1]; exact h.inv.2.2.1)
    have := h.inv.1; omega
  have d64 : d < 2 ^ 64 := by omega
  have B0 : RQ Tr e.base u (Q b e m a) 0x6f0 [] (vF e m a lo d) 0x6f0 [] (vF e m a lo d) [] 0 :=
    ⟨Run.refl _ _ _, fun x hx => absurd hx List.not_mem_nil⟩
  have lq := loc_q adm hb
  have C := ((((((B0.trans (q2 hf' (store at_70 (by imgP) (by decide) rfl rfl
      (loc_al F.spA big 0x0 (by decide) (by decide)) (loc_perm adm hb h.mem.auth 0x0 (by decide)).2)
      (lq 0x0 (by decide)).2)).trans
    (q2 hf' (store at_72 (by imgP) (by decide) rfl rfl
      (loc_al F.spA big 0x8 (by decide) (by decide)) (loc_perm adm hb h.mem.auth 0x8 (by decide)).2)
      (lq 0x8 (by decide)).2)).trans
    (q1 hf' (mvR at_74 (by imgP) (by decide) rfl (by decide) rfl))).trans
    (q1 hf' (mvR at_76 (by imgP) (by decide) rfl (by decide) rfl))).trans
    (q1 hf' (mvR at_78 (by imgP) (by decide) rfl (by decide) rfl))).trans
    (q1 hf' (mvR at_7a (by imgP) (by decide) rfl (by decide) rfl))).trans
    (q1 hf' (addiR at_7c (by imgP) (by decide) rfl (by decide) rfl))
  have C' := RQ.weaken (R2 := vJ e m a lo d) C (by unfold vJ vF cv; wkr)
  have st0 : St Tr e.base u 0x6f0 [] (vF e m a lo d) u := stOf h.pc (vF_holds h.regs h.s3 h.s4)
  obtain ⟨s, g, st⟩ := C'.1 (placed_of_chg adm h.mem.auth h.mem.chg) u st0
  have hm : s.mem = writes u.mem [(sp1 e + 0x0, ofN lo), (sp1 e + 0x8, ofN d)] := by
    rw [st.mem]; rfl
  have hW : ∀ w ∈ [(sp1 e + 0x0, ofN lo), (sp1 e + 0x8, ofN d)], ∀ i < 8, Machine.stack b e (w.1 + ofN i) := by
    intro w hw i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact sp1_loc_stack adm hb 0x0 (by decide) i hi
    · exact sp1_loc_stack adm hb 0x8 (by decide) i hi
  have hS : ∀ w ∈ [(sp1 e + 0x0, ofN lo), (sp1 e + 0x8, ofN d)], ∀ j < 8, ∀ k < 11, ∀ i < 8,
      slot (e.cpu.reg 2) k + ofN i ≠ w.1 + ofN j := by
    intro w hw j hj k hk i hi
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact slot_ne_loc big 0x0 (by decide) hk hi hj
    · exact slot_ne_loc big 0x8 (by decide) hk hi hj
  have M := memOk_writes adm h.mem hW hS (by rw [← hm]; exact LocalCallL.Auth.trans h.mem.auth st.auth) ent
  rw [← hm] at M
  obtain ⟨r0, r8⟩ := w2_read u.mem (sp1 e) (ofN lo) (ofN d)
  rw [← hm] at r0 r8
  refine ⟨s, _, Seg.lift h.mem.auth g, C'.2, ⟨st.pc, Regs8.ofSt (l := [(19, ofN lo), (20, ofN d), (10, ofN a.ctx),
    (11, ofN a.level), (12, sp1 e), (13, ofN a.work), (14, sp1 e + 0x10)]) st (by decide) (by decide) h.regs,
    st.known 19 _ rfl, st.known 20 _ rfl, st.known 10 _ rfl, st.known 11 _ rfl, st.known 12 _ rfl,
    st.known 13 _ rfl, st.known 14 _ rfl, M, r0, r8⟩, fun p hp => by
      rw [hm]; exact writes_read8_keep (fun w hw j hj he => hp (he ▸ hW w hw j hj))⟩

end

end Ssz.RISCV64.ssz_progressive_root
