import SszProofs.RISCV64.ssz_progressive_root.Call
import SszProofs.RISCV64.ssz_progressive_root.CallF

/-! `ssz_progressive_root`: the call memory of the call of `ssz_subtree_root` (`subSetup`) and the
call as one segment (`callSub`), from the callee's `EqualAt` at that memory. -/

namespace Ssz.RISCV64.ssz_progressive_root

open Crypto.RISCV64
open Ssz.Contract.ProgressiveRoot
open Ssz.Layout
open Ssz.Contract.L0 (SpineStart)
open Ssz.Reference (spineLo)
open Ssz.RISCV64 (localAt routineBase)
open Ssz.RISCV64.VL
open Ssz.RISCV64.MerkleRec
open Ssz.RISCV64.ssz_progressive_root.Listed
open Ssz.RISCV64.Machine (Env Bytes Address calleeSaved)
open Ssz.RISCV64.MachineL (EqualAt)
open Ssz.RISCV64.Bytes (Auth)
open Ssz.RISCV64.Seg (Seg)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites)
open Ssz.Proofs.Reference.Frame (AgreeOn)
open Ssz.Proofs.Reference.CallSite.ProgressiveCall (SubSetup HashSetup stArgs hpArgs subtreeRoot_call)

local notation "ofN" => BitVec.ofNat 64

theorem apart_stk {T n X k : Nat} (hT : T + n < 2 ^ 64) (hn : 0 < n) (hk : 0 < k)
    (h : ∀ p : Address, Within T n p → ¬Within X k p) : Apart T n X k := by
  unfold Apart
  by_contra hc
  have hX : X < T + n := by omega
  have hm : max X T < 2 ^ 64 := by omega
  apply h (ofN (max X T))
  · unfold Within; rw [toNat_of hm]; omega
  · unfold Within; rw [toNat_of hm]; omega

theorem apart_symm {a n b k : Nat} (h : Apart a n b k) : Apart b k a n := by unfold Apart at *; omega

section
variable {b : Nat} {e : Env} {m : Bytes} {a : Args}

theorem sp1_v : ofN (sp1 e).toNat = sp1 e := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

theorem stkT (adm : Adm b e m a) (hb : 144 ≤ b) {T n : Nat} (h1 : (sp1 e).toNat ≤ T) (h2 : T + n ≤ (sp1 e).toNat + 48)
    {p : Address} (hp : Within T n p) : Machine.stack b e p := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have h3 := sp1_toNat (e := e) (by omega)
  unfold Within at hp
  unfold Machine.stack
  rw [h3] at h1 h2
  generalize e.cpu.reg 2 = S at big hp h1 h2 h3
  constructor <;> bv_omega

theorem stk_in (adm : Adm b e m a) (hb : 144 ≤ b) {j n : Nat} (hj : j + n ≤ 48) {p : Address}
    (hp : Within ((sp1 e).toNat + j) n p) : Machine.stack b e p :=
  stkT adm hb (by omega) (by omega) hp

theorem rd_apartT (adm : Adm b e m a) (hb : 144 ≤ b) {T n X k : Nat} (h1 : (sp1 e).toNat ≤ T)
    (h2 : T + n ≤ (sp1 e).toNat + 48) (hf : T + n < 2 ^ 64)
    (hn : 0 < n) (hk : 0 < k) (hr : ∀ p, Within X k p → readable m a p ∨ writable m a p) : Apart T n X k :=
  apart_stk hf hn hk (fun p hp hx => by
    rcases hr p hx with h | h
    · exact (adm.stackApart p (stkT adm hb h1 h2 hp)).2.1 h
    · exact (adm.stackApart p (stkT adm hb h1 h2 hp)).2.2 h)

theorem frameT (adm : Adm b e m a) (hb : 144 ≤ b) {T n : Nat} (h1 : (sp1 e).toNat ≤ T) (h2 : T + n ≤ (sp1 e).toNat + 48)
    {p : Address} (hp : Within T n p) : Frame e 144 p := by
  have big : b ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have h3 := sp1_toNat (e := e) (by omega)
  unfold Within at hp
  unfold Frame
  rw [h3] at h1 h2
  generalize e.cpu.reg 2 = S at big hp h1 h2 h3
  constructor <;> bv_omega

theorem argRegs5 {t : CPU} {x0 x1 x2 x3 x4 : Nat} (h0 : t.reg 10 = ofN x0) (h1 : t.reg 11 = ofN x1)
    (h2 : t.reg 12 = ofN x2) (h3 : t.reg 13 = ofN x3) (h4 : t.reg 14 = ofN x4) :
    ∀ i (h : i < [x0, x1, x2, x3, x4].length), t.reg (BitVec.ofNat 5 (10 + i)) = ofN [x0, x1, x2, x3, x4][i] := by
  intro i h
  simp only [List.length_cons, List.length_nil] at h
  match i, h with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4

theorem sp_facts (ent : entry m a) (adm : Adm b e m a) (hb : 144 ≤ b) :
    (sp1 e).toNat + 144 = (e.cpu.reg 2).toNat ∧ (sp1 e).toNat % 16 = 0 ∧ (sp1 e).toNat + 144 ≤ 2 ^ 32 := by
  have F := facts ent adm
  have big : 144 ≤ (e.cpu.reg 2).toNat := by have := adm.stackRAM; omega
  have h1 := sp1_toNat (e := e) big
  have := F.sp.2; have := F.spA
  omega

theorem desc_pos (ent : entry m a) : 0 < (descriptorAt m a.desc).size := by
  obtain ⟨-, -, hfix, -, hn, -, hf, -⟩ := ent.1.1
  have : 0 < descFixed := by unfold descFixed; omega
  omega

/-- The call memory of the call of `ssz_subtree_root` at the range `(lo, d)`. -/
theorem subSetup (ent : entry m a) (adm : Adm b e m a) (hb : 144 ≤ b) {lo d : Nat} {s : CPU}
    (h : AtJ b e m a lo d s) (hsp : SpineStart lo d) (hlo : lo < 2 ^ 64) (hd : d < 2 ^ 64) :
    SubSetup m (fun p => s.mem.read8 p) a (sp1 e).toNat ((sp1 e).toNat + 16) lo d := by
  have F := facts ent adm
  obtain ⟨s1, s2, s3⟩ := sp_facts ent adm hb
  have hsz : 72 ≤ workSize m a.work := F.szGe
  have e8 : ofN ((sp1 e).toNat + 8) = sp1 e + 0x8 := by rw [BitVec.ofNat_add, sp1_v]; rfl
  have hdesc : 0 < (descriptorAt m a.desc).size := desc_pos ent
  refine ⟨agreeOf adm h.mem.chg _ (fun p hp => hp.1) (fun p hp => hp.2), h.mem.walk,
    sameBytes_of_u64At_eq h.mem.wsize, hsp, by omega, by unfold Fits; omega, ⟨hlo, ?_⟩, ⟨hd, ?_⟩,
    ⟨by omega, by unfold Fits; omega⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ s.mem (fun _ => rfl), sp1_v]
    have : s.mem.read64 (sp1 e) = ofN lo := by simpa [addZ] using h.w0
    rw [this, toNat_of hlo]
  · rw [Ssz.RISCV64.ContractBridge.u64At_read64 _ s.mem (fun _ => rfl), e8, h.w8, toNat_of hd]
  · exact apart_symm (rd_apartT adm hb (T := (sp1 e).toNat + 16) (n := 32) (X := a.work) (k := workSize m a.work) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun p hp => Or.inr (Or.inr (Or.inl hp))))
  · exact rd_apartT adm hb (T := (sp1 e).toNat + 16) (n := 32) (X := a.level) (k := levelSize) (by omega) (by omega) (by omega) (by omega)
      (by unfold levelSize; omega) (fun p hp => Or.inl (Or.inr (Or.inl hp)))
  · exact apart_symm (rd_apartT adm hb (T := (sp1 e).toNat) (n := 16) (X := a.work) (k := workSize m a.work) (by omega) (by omega) (by omega)
      (by omega) (by omega) (fun p hp => Or.inr (Or.inr (Or.inl hp))))
  · unfold Apart; omega
  · refine ⟨rd_apartT adm hb (T := (sp1 e).toNat + 16) (n := 32) (X := a.desc) (k := (descriptorAt m a.desc).size) (by omega) (by omega) (by omega) (by omega)
      hdesc (fun p hp => Or.inl (Or.inl (Or.inl hp))),
      rd_apartT adm hb (T := (sp1 e).toNat + 16) (n := 32) (X := a.ctx) (k := 64) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun p hp => Or.inl (Or.inl (Or.inr (Or.inl hp)))),
      rd_apartT adm hb (T := (sp1 e).toNat + 16) (n := 32) (X := ctxSha m a.ctx) (k := 88) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun p hp => Or.inl (Or.inl (Or.inr (Or.inr (Or.inl hp))))),
      rd_apartT adm hb (T := (sp1 e).toNat + 16) (n := 32) (X := ctxZero m a.ctx) (k := 65 * 32) (by omega) (by omega) (by omega) (by omega) (by omega)
        (fun p hp => Or.inl (Or.inl (Or.inr (Or.inr (Or.inr hp)))))⟩
  · intro p hp hX
    exact (adm.stackApart p (stk_in adm hb (j := 16) (n := 32) (by omega) hX)).2.1 (Or.inr (Or.inr (Or.inr hp)))


/-- The sub call's arguments. -/
abbrev subArgs (e : Env) (a : Args) : Ssz.Contract.SubtreeRoot.Args := stArgs a (sp1 e).toNat ((sp1 e).toNat + 16)

theorem fit_sub (ent : entry m a) (adm : Adm b e m a) (hb : 144 ≤ b) :
    ∀ x ∈ Sub.args (subArgs e a), x < 2 ^ 64 := by
  have F := facts ent adm
  obtain ⟨s1, s2, s3⟩ := sp_facts ent adm hb
  have lF := F.lF
  unfold levelSize at lF
  have := F.wend; have := F.szGe; have := F.cF
  intro x hx
  simp only [Sub.args, subArgs, stArgs, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with h | h | h | h | h <;> rw [h] <;> omega

set_option maxHeartbeats 1600000 in
/-- **The call of `ssz_subtree_root`** as one segment, from the callee's `EqualAt` at the call memory. -/
theorem callSub (ent : entry m a) (adm : Adm b e m a) (hb : 144 ≤ b) {bS : Nat} (hbS : bS + 144 ≤ b)
    {sbS : Bytes → Ssz.Contract.SubtreeRoot.Args → Nat} {lo d : Nat} {s : CPU} (h : AtJ b e m a lo d s)
    (hsp : SpineStart lo d) (hlo : lo < 2 ^ 64) (hd : d < 2 ^ 64)
    (eqS : EqualAt Ssz.Contract.SubtreeRoot.spec .riscv64 sbS (Sub.machine bS) (fun p => s.mem.read8 p) (subArgs e a)) :
    ∃ out A n cs, Seg e.base e.cpu.mem s 0 out 0 A n cs ∧ (∀ x ∈ A, Q b e m a x) ∧
      n ≤ 1 + sbS (fun p => s.mem.read8 p) (subArgs e a) ∧ (∀ c ∈ cs, c ∈ spec.callees) ∧
      PostF Ssz.Contract.SubtreeRoot.spec b e (writable m a) m 144 bS (fun p => s.mem.read8 p) (subArgs e a) s out := by
  have F := facts ent adm
  obtain ⟨s1, s2, s3⟩ := sp_facts ent adm hb
  have hS := subSetup ent adm hb h hsp hlo hd
  obtain ⟨-, -, hRd, hWr⟩ := subtreeRoot_call ent hS
  have e16 : ofN ((sp1 e).toNat + 16) = sp1 e + 0x10 := by rw [BitVec.ofNat_add, sp1_v]; rfl
  obtain ⟨out, ec, trace, -, -, -, -, seg, ok, hn, hc, P⟩ := callStepF eqS adm h.mem.auth h.pc at_7e (by imgP)
    (by decide) (by decide) (fun _ => rfl) h.mem.chg (h.regs.sp.trans sp1_eq) hbS (by decide)
    (argRegs5 h.r10 h.r11 (h.r12.trans sp1_v.symm) h.r13 (h.r14.trans e16.symm))
    (fit_sub ent adm hb) (by simp only [Sub.args, List.length_cons, List.length_nil]; omega)
    (fun p hp => by
      rcases hRd p hp with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inr (frameT adm hb (T := (sp1 e).toNat) (n := 16) (by omega) (by omega) h')))
    (fun p hp => by
      rcases hWr p hp with h' | h'
      · exact Or.inl h'
      · exact Or.inr (frameT adm hb (T := (sp1 e).toNat + 16) (n := 32) (by omega) (by omega) h'))
  refine ⟨out, _, _, _, seg, ok, by omega, ?_, P⟩
  intro c hcs
  rcases List.mem_cons.mp hcs with h' | h'
  · rw [h', name_sub]; exact (by decide : "ssz_subtree_root" ∈ spec.callees)
  · exact (by decide : ∀ c ∈ Ssz.Contract.SubtreeRoot.spec.callees, c ∈ spec.callees) c (hc c h')

end

end Ssz.RISCV64.ssz_progressive_root
