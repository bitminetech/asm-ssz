import SszProofs.X86_64.ssz_encode_value.PubC5

/-! Paired offset checks and offset stores in the second pass over container fields. -/
namespace Ssz.X86_64.ssz_encode_value

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Reference
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody varBefore)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

theorem two_field_patch (P : Pr e₁ e₂ m₁ m₂ a) {v k : Nat}
    (hbd : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .fields v)
    {u₁ u₂ : Cpu} (L₁ : LoopF2 e₁ m₁ a u₁ v k) (L₂ : LoopF2 e₂ m₂ a u₂ v k)
    (hk₁ : k < (FS m₁ a).length) (hk₂ : k < (FS m₂ a).length) (hv₁ : fieldVariable (FS m₁ a)[k] = true)
    (pre : varBefore (cw m₂ a) v (FS m₂ a) k .empty = varBefore (cw m₁ a) v (FS m₁ a) k .empty) :
    ∃ t₁ t₂, Two e₁ e₂ u₁ t₁ u₂ t₂ ∧
      (MidF e₁ m₁ a t₁ v k ∧ MidF e₂ m₂ a t₂ v k ∧ (varBefore (cw m₁ a) v (FS m₁ a) k .empty).size < 2 ^ 32 ∨
       Refused e₁ m₁ a t₁ 31 ∧ Refused e₂ m₂ a t₂ 31 ∧ 2 ^ 32 ≤ (varBefore (cw m₁ a) v (FS m₁ a) k .empty).size) := by
  have hbd₂ := P.bodyEq hbd
  have field := P.fieldEq hbd hk₁ hk₂
  have hv₂ : fieldVariable (FS m₂ a)[k] = true := by rw [field]; exact hv₁
  obtain ⟨s₁, s₂, select, B₁, B₂⟩ := pc_two_f2test P hbd L₁ L₂ hk₁ hk₂
  obtain ⟨b₁, pc₁, mem₁, rcx₁, regs₁⟩ := B₁
  obtain ⟨b₂, pc₂, mem₂, rcx₂, regs₂⟩ := B₂
  rw [if_pos hv₁] at pc₁
  rw [if_pos hv₂] at pc₂
  set o₁ := (varBefore (cw m₁ a) v (FS m₁ a) k .empty).size with O₁
  set o₂ := (varBefore (cw m₂ a) v (FS m₂ a) k .empty).size with O₂
  have O : o₂ = o₁ := congrArg ByteArray.size pre
  have cur₁ : u64At s₁.mem.read a.cursor = out m₁ a + o₁ := by rw [mem₁]; exact L₁.out.1
  have cur₂ : u64At s₂.mem.read a.cursor = out m₂ a + o₂ := by rw [mem₂]; exact L₂.out.1
  have st₁ : u64At s₁.mem.read (R e₁ - 136 + 64) = out m₁ a := by rw [mem₁]; exact L₁.start
  have st₂ : u64At s₂.mem.read (R e₂ - 136 + 64) = out m₂ a := by rw [mem₂]; exact L₂.start
  have fit₁ : out m₁ a + o₁ < 2 ^ 64 := (P.h₁.pc_o64 hbd hk₁ hv₁).1
  have fit₂ : out m₂ a + o₂ < 2 ^ 64 := (P.h₂.pc_o64 hbd₂ hk₂ hv₂).1
  obtain ⟨path₁, c₁, q₁, flag₁⟩ := P.h₁.pc_chk2 b₁ pc₁ cur₁ fit₁ st₁
  obtain ⟨path₂, c₂, q₂, flag₂⟩ := P.h₂.pc_chk2 b₂ pc₂ cur₂ fit₂ st₂
  have access : PathAcc pChk2 s₁ s₂ := by
    ev_path [PathAcc, pChk2, b₁.live, b₂.live, b₁.rsp, b₂.rsp, b₁.r13, b₂.r13, P.cR, P.cSP, SP]
  have T := (pc_path P.E pChk2 s₁ s₂ l_pChk2 path₁ path₂ access).append
    (pc_jcc P.E 580 .ne 0x169#64 6 l_580 947 (by decide) (by rw [ev_offset]; decide) q₁ q₂ c₁.live c₂.live
      (P.h₁.text_of c₁.mem) (P.h₂.text_of c₂.mem) P.h₁.adm.valid P.h₂.adm.valid)
  rw [flag₁, flag₂, O] at T
  by_cases fit : o₁ < 2 ^ 32
  · have fit' : o₂ < 2 ^ 32 := by rw [O]; exact fit
    have branch : decide (2 ^ 32 ≤ o₁) = false := decide_eq_false (by omega)
    rw [branch] at T
    let v₁ : Cpu := {runPath pChk2 s₁ with rip := pcAt e₁.link 586}
    let v₂ : Cpu := {runPath pChk2 s₂ with rip := pcAt e₂.link 586}
    have T6 : PcN e₁ e₂ s₁ v₁ s₂ v₂ 6 := T.congr (by simp [v₁]) (by simp [v₂]) (by decide)
    obtain ⟨T6, K₁, K₂⟩ := pc_lift T6
      (P.h₁.pc_chk2lt b₁ pc₁ cur₁ fit₁ st₁ fit) (P.h₂.pc_chk2lt b₂ pc₂ cur₂ fit₂ st₂ fit')
    obtain ⟨cb₁, cp₁, cm₁, ca₁, cd₁, cg₁⟩ := K₁
    obtain ⟨cb₂, cp₂, cm₂, ca₂, cd₂, cg₂⟩ := K₂
    have preserved₁ : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → v₁.regs.get g = u₁.regs.get g :=
      fun g na nc nd ns => (cg₁ g na nd ns).trans (regs₁ g na nc)
    have preserved₂ : ∀ g, g ≠ .rax → g ≠ .rcx → g ≠ .rdx → g ≠ .rsi → v₂.regs.get g = u₂.regs.get g :=
      fun g na nc nd ns => (cg₂ g na nd ns).trans (regs₂ g na nc)
    have xc₁ := (cg₁ .rcx (by decide) (by decide) (by decide)).trans rcx₁
    have xc₂ := (cg₂ .rcx (by decide) (by decide) (by decide)).trans rcx₂
    obtain ⟨ph₁, bh₁, pj₁, no₁, yes₁⟩ := P.h₁.pc_wr hbd L₁ hk₁ hv₁ cb₁ cp₁ (cm₁.trans mem₁) preserved₁ xc₁ ca₁ cd₁ fit
    obtain ⟨ph₂, bh₂, pj₂, no₂, yes₂⟩ := P.h₂.pc_wr hbd₂ L₂ hk₂ hv₂ cb₂ cp₂ (cm₂.trans mem₂) preserved₂ xc₂ ca₂ cd₂ fit'
    have flagAccess : PathAcc pH0 v₁ v₂ := by
      ev_path [PathAcc, pH0, cb₁.rbx, cb₂.rbx]
    have flag := pc_path P.E pH0 _ _ l_pH0 ph₁ ph₂ flagAccess
    have J := pc_jcc P.E 591 .e 0x7#64 2 l_591 600 (by decide) (by rw [ev_offset]; decide) pj₁ pj₂ bh₁.live bh₂.live
      (P.h₁.text_of bh₁.mem) (P.h₂.text_of bh₂.mem) P.h₁.adm.valid P.h₂.adm.valid
    cases write : writes m₁ a
    · have write' : writes m₂ a = false := P.writesEq.trans write
      obtain ⟨j₁, next₁⟩ := no₁ write
      obtain ⟨j₂, next₂⟩ := no₂ write'
      rw [j₁, j₂] at J
      have bridge : PcN e₁ e₂ v₁ {runPath pH0 v₁ with rip := pcAt e₁.link 600}
          v₂ {runPath pH0 v₂ with rip := pcAt e₂.link 600} (pH0.length + 1) := flag.append J
      exact ⟨_, _, (select.append T6).two.append bridge.two, Or.inl ⟨next₁, next₂, fit⟩⟩
    · have write' : writes m₂ a = true := P.writesEq.trans write
      obtain ⟨j₁, off₁, w₁, _, _, next₁⟩ := yes₁ write
      obtain ⟨j₂, off₂, w₂, _, _, next₂⟩ := yes₂ write'
      rw [j₁, j₂] at J
      have bridge : PcN e₁ e₂ v₁ {runPath pH0 v₁ with rip := pcAt e₁.link 593}
          v₂ {runPath pH0 v₂ with rip := pcAt e₂.link 593} (pH0.length + 1) := flag.append J
      have local₁ : (runPath pH0 v₁).regs.get .rcx = nv ((D m₁ a).fieldAddr ((nd m₁ a).element + k)) := by
        ev_path [pH0, cb₁.live, cb₁.rbx, xc₁]
      have local₂ : (runPath pH0 v₂).regs.get .rcx = nv ((D m₂ a).fieldAddr ((nd m₂ a).element + k)) := by
        ev_path [pH0, cb₂.live, cb₂.rbx, xc₂]
      have dest₁ : (runPath pH0 v₁).regs.get .rdx = nv (out m₁ a) := by ev_path [pH0, cb₁.live, cb₁.rbx, cd₁]
      have dest₂ : (runPath pH0 v₂).regs.get .rdx = nv (out m₂ a) := by ev_path [pH0, cb₂.live, cb₂.rbx, cd₂]
      have storeAccess : PathAcc pH1 {runPath pH0 v₁ with rip := pcAt e₁.link 593}
          {runPath pH0 v₂ with rip := pcAt e₂.link 593} := by
        rw [P.ndEq, P.fieldAddrEq, field] at off₂
        ev_path [PathAcc, pH1, bh₁.live, bh₂.live, local₁, local₂, off₁, off₂, dest₁, dest₂,
          P.ndEq, P.fieldAddrEq, P.outEq, acc_stIdx1]
      have patch := pc_path P.E pH1 _ _ l_pH1 w₁ w₂ storeAccess
      exact ⟨_, _, (select.append T6).two.append (bridge.append patch).two, Or.inl ⟨next₁, next₂, fit⟩⟩
  · have large : 2 ^ 32 ≤ o₁ := by omega
    have large' : 2 ^ 32 ≤ o₂ := by rw [O]; exact large
    have branch : decide (2 ^ 32 ≤ o₁) = true := decide_eq_true large
    rw [branch] at T
    have T6 : PcN e₁ e₂ s₁ {runPath pChk2 s₁ with rip := pcAt e₁.link 947}
        s₂ {runPath pChk2 s₂ with rip := pcAt e₂.link 947} 6 := T.congr (by simp) (by simp) (by decide)
    have noAccess : PathAcc [(947, i947)] {runPath pChk2 s₁ with rip := pcAt e₁.link 947}
        {runPath pChk2 s₂ with rip := pcAt e₂.link 947} := by ev_path [PathAcc]
    have no₁ := P.h₁.pc_ref (c₁.rip (pcAt e₁.link 947)) rfl
    have no₂ := P.h₂.pc_ref (c₂.rip (pcAt e₂.link 947)) rfl
    have T7 := T6.append (pc_path P.E [(947, i947)] _ _ (by decide +kernel) no₁ no₂ noAccess)
    obtain ⟨T7, r₁, r₂⟩ := pc_lift T7
      (P.h₁.pc_chk2ge b₁ pc₁ cur₁ fit₁ st₁ large) (P.h₂.pc_chk2ge b₂ pc₂ cur₂ fit₂ st₂ large')
    exact ⟨_, _, select.two.append T7.two, Or.inr ⟨r₁, r₂, large⟩⟩

end

end Ssz.X86_64.ssz_encode_value
