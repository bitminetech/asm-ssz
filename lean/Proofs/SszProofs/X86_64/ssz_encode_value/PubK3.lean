import SszProofs.X86_64.ssz_encode_value.PubK2

/-! One turn of the composite element loop in both runs (`two_iter`): the head, the path before
the call, the call (`TwoCall`), the status check, the path after the call and the jump back, with
equal observations. -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.X86_64.MerkleRec (SameObs SameEnv SameRun)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody elemPre elemSlot elemStep)
open Crypto.ARM64.Imported (DataAccess)
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

/-- The status check (`test %rax, %rax; jne`) after the call at site 774 in both runs, status 0. -/
theorem two_chk (P : Pr e₁ e₂ m₁ m₂ a) {f₁ f₂ : Cpu} (b₁ : Base e₁ m₁ a f₁) (b₂ : Base e₂ m₂ a f₂)
    (p₁ : f₁.rip = pcAt e₁.link 779) (p₂ : f₂.rip = pcAt e₂.link 779)
    (z₁ : f₁.regs.get .rax = 0) (z₂ : f₂.regs.get .rax = 0) :
    Two e₁ e₂ f₁ (Setup.kG e₁ f₁) f₂ (Setup.kG e₂ f₂) := by
  obtain ⟨l₁, q₁, x₁, n₁, -⟩ := P.h₁.k_chk b₁ p₁ z₁
  obtain ⟨l₂, q₂, x₂, n₂, -⟩ := P.h₂.k_chk b₂ p₂ z₂
  have X := two_one P.E 779 i501 (by decide +kernel) p₁ p₂ b₁.live b₂.live (P.h₁.text_of b₁.mem)
    (P.h₂.text_of b₂.mem) rfl rfl (by simp [accessOf_binRegReg])
  have J := two_jcc P.E 782 .ne 0xa4#64 6 (by decide +kernel) 952 (by decide) (by rw [ev_offset]; decide)
    q₁ q₂ l₁ l₂ x₁ x₂ P.h₁.adm.valid P.h₂.adm.valid
  rw [n₁, n₂] at J
  exact X.append (Two.congr J (by simp [Setup.kG]) (by simp [Setup.kG]))

/-- One turn of the loop in both runs. -/
theorem two_iter (hc : TwoCall) (P : Pr e₁ e₂ m₁ m₂ a) (ihp : ChildPub m₁ a) {ee c A : Nat}
    (hbd : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .elems ee c A)
    (hes : (nodeRec (D m₁ a) ee).sszSize ≠ 0) (hbk : ¬(nodeRec (D m₁ a) ee).kind ≤ kindBoolean)
    (hee : ee < (D m₁ a).nodesCount) (hfit : ∀ k ≤ c, A + k * (nodeRec (D m₁ a) ee).memSize < 2 ^ 64)
    {k : Nat} (hk : k < c) {u₁ u₂ : Cpu} (L₁ : LoopE e₁ m₁ a u₁ ee c A k) (L₂ : LoopE e₂ m₂ a u₂ ee c A k) :
    ∃ t₁ t₂, Two e₁ e₂ u₁ t₁ u₂ t₂ ∧ LoopE e₁ m₁ a t₁ ee c A (k + 1) ∧ LoopE e₂ m₂ a t₂ ee c A (k + 1) := by
  have hbd₂ : encBody (D m₂ a) m₂ (nodeIndex m₂ a) (slotRef m₂ a) = .elems ee c A := by rw [P.body]; exact hbd
  have hee₂ : ee < (D m₂ a).nodesCount := by rw [P.desc.nodesCount]; exact hee
  have hn : nodeRec (D m₂ a) ee = nodeRec (D m₁ a) ee := P.nodeRec hee
  have hes₂ : (nodeRec (D m₂ a) ee).sszSize ≠ 0 := by rw [hn]; exact hes
  have hbk₂ : ¬(nodeRec (D m₂ a) ee).kind ≤ kindBoolean := by rw [hn]; exact hbk
  have hfit₂ : ∀ k ≤ c, A + k * (nodeRec (D m₂ a) ee).memSize < 2 ^ 64 := by
    intro k hk; rw [hn]; exact hfit k hk
  have sp : SP e₂ = SP e₁ := by unfold SP R; rw [P.E.rsp]
  have hpre := P.elemPre_eq hbd hes hbk hee (le_of_lt hk)
  have hslot := P.elemSlot_eq hee A k
  -- the head and the path before the call
  obtain ⟨pA₁, fr₁, hz₁, fm₁, fg₁, fd₁, fl₁, hba₁, pB₁, fc₁, atc₁⟩ := P.h₁.k_pre hbd hes hbk hee hfit L₁ hk
  obtain ⟨pA₂, fr₂, hz₂, fm₂, fg₂, fd₂, fl₂, hba₂, pB₂, fc₂, atc₂⟩ := P.h₂.k_pre hbd₂ hes₂ hbk₂ hee₂ hfit₂ L₂ hk
  have rsp₀ : u₁.regs.get .rsp = u₂.regs.get .rsp := by rw [L₁.base.rsp, L₂.base.rsp, sp]
  have X1 := path_two P.E [(727, i727)] u₁ u₂ l_e727 pA₁ pA₂ (accA _ _ L₁.base.live L₂.base.live rsp₀)
  have J1 := two_jcc P.E 733 .e 0xcc#64 6 l_e733 943 (by decide) (by rw [ev_offset]; decide) fr₁ fr₂ fl₁ fl₂
    (P.h₁.text_of hba₁.mem) (P.h₂.text_of hba₂.mem) P.h₁.adm.valid P.h₂.adm.valid
  have J1' := Two.congr J1 (by rw [hz₁]; rfl : _ = kUb e₁ u₁) (by rw [hz₂]; rfl : _ = kUb e₂ u₂)
  have X2 := path_two P.E pB (kUb e₁ u₁) (kUb e₂ u₂) l_pB pB₁ pB₂
    (accB _ _ (by show (runPath [(727, i727)] u₁).ms = none; exact fl₁)
      (by show (runPath [(727, i727)] u₂).ms = none; exact fl₂)
      (by show (runPath [(727, i727)] u₁).regs.get .rsp = (runPath [(727, i727)] u₂).regs.get .rsp
          rw [fg₁, fg₂]; exact rsp₀))
  obtain ⟨cm₁, -, -, -, -, -, -, -, -, -, -, -, cr₁⟩ := fc₁
  obtain ⟨cm₂, -, -, -, -, -, -, -, -, -, -, -, cr₂⟩ := fc₂
  -- the call
  have pc₁ : PCall m₁ a ee (elemSlot (D m₁ a) ee A k) (elemPre (D m₁ a) (cw m₁ a) ee A k .empty) :=
    .elemFixed hbd hes hbk hk
  have pc₂ : PCall m₂ a ee (elemSlot (D m₁ a) ee A k) (elemPre (D m₁ a) (cw m₁ a) ee A k .empty) := by
    rw [← hslot, ← hpre]; exact .elemFixed hbd₂ hes₂ hbk₂ hk
  have atc₂' : AtCall e₂ m₂ a (kUc e₂ u₂) 774 ee (elemSlot (D m₁ a) ee A k)
      (elemPre (D m₁ a) (cw m₁ a) ee A k .empty) (fun _ => False) := by
    rw [← hslot, ← hpre]; exact atc₂
  obtain ⟨f₁, f₂, cb, ok, T3, C₁, C₂⟩ := hc e₁ e₂ m₁ m₂ a P ihp (kUc e₁ u₁) (kUc e₂ u₂) 774 ee
    (elemSlot (D m₁ a) ee A k) (elemPre (D m₁ a) (cw m₁ a) ee A k .empty) (fun _ => False)
    (Or.inr (Or.inr (Or.inl rfl))) atc₁ atc₂' pc₁ pc₂
  obtain ⟨-, -, hfx₁, hwalk₁, hroom₁, -, -, aft₁, hok₁, -⟩ := C₁
  obtain ⟨-, -, -, hwalk₂, hroom₂, -, -, aft₂, hok₂, -⟩ := C₂
  have hok : ok = true := hfx₁ hes
  obtain ⟨rax₁, out₁⟩ := hok₁ hok
  obtain ⟨rax₂, out₂⟩ := hok₂ hok
  rw [← hslot, ← hpre] at hwalk₂
  rw [← hpre] at hroom₂ out₂
  -- the check
  have T4 := two_chk P aft₁.base aft₂.base aft₁.rip aft₂.rip rax₁ rax₂
  obtain ⟨-, -, -, -, bg₁, gm₁, gr₁, gp₁⟩ := P.h₁.k_chk aft₁.base aft₁.rip rax₁
  obtain ⟨-, -, -, -, bg₂, gm₂, gr₂, gp₂⟩ := P.h₂.k_chk aft₂.base aft₂.rip rax₂
  -- the path after the call and the jump back
  obtain ⟨pC₁, ri₁, bC₁, LN₁, rb₁⟩ := P.h₁.k_post hbd hes hbk hee hfit L₁ hk cm₁ cr₁ aft₁ hwalk₁ hroom₁ out₁
    bg₁ gm₁ gr₁ gp₁
  obtain ⟨pC₂, ri₂, bC₂, LN₂, rb₂⟩ := P.h₂.k_post hbd₂ hes₂ hbk₂ hee₂ hfit₂ L₂ hk cm₂ cr₂ aft₂ hwalk₂ hroom₂ out₂
    bg₂ gm₂ gr₂ gp₂
  have T5 := path_two P.E pC (Setup.kG e₁ f₁) (Setup.kG e₂ f₂) l_pC pC₁ pC₂
    (accC _ _ bg₁.live bg₂.live (by rw [bg₁.rsp, bg₂.rsp, sp]) (by rw [rb₁, rb₂, P.nodeAddrEq]))
  have T6 := two_jmp P.E 802 0xffffffffffffffb3#64 2 l_e802 727 (by decide) (by rw [ev_offset]; decide)
    ri₁ ri₂ bC₁.live bC₂.live (P.h₁.text_of bC₁.mem) (P.h₂.text_of bC₂.mem) P.h₁.adm.valid P.h₂.adm.valid
  exact ⟨_, _, ((((X1.append J1').append X2).append T3).append T4 |>.append T5).append T6, LN₁, LN₂⟩

end

end Ssz.X86_64.ssz_encode_value
