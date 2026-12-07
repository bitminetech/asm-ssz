import SszProofs.RISCV64.ssz_deserialize_size.PubCallee
import SszProofs.RISCV64.ssz_deserialize_size.PubCall
import SszProofs.RISCV64.ssz_deserialize_size.PubPost

namespace Ssz.RISCV64.ssz_deserialize_size

open Crypto.RISCV64
open Ssz.Contract.DeserializeSize
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (Op localAt Event)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (leaveAcc)
open Ssz.RISCV64.VL
open Ssz.Proofs.Reference.CallSite.DecodeTop (deSlot deState)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- Equal accesses, step counts and calls of two completed wrapper runs. -/
def TracePair (base : Addr) (e₁ e₂ : Env) : Prop :=
  ∃ t₁ t₂ A n cs, Done base e₁.cpu t₁ A n cs ∧ Done base e₂.cpu t₂ A n cs

section
variable {base : Addr} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {P : Pub}

/-- A local path to LEAVE has one trace for both admissible entries. -/
theorem finishPrePair (g₁ : Good base e₁ m₁ a P) (g₂ : Good base e₂ m₂ a P)
    {c k : Nat} {W : Env → Bytes → List (Addr × Addr)}
    (pre : RunG base a P 0x1930 (fun _ _ => []) (fun e _ => view0 a e.cpu)
      0x1a5c W (fun _ _ => viewF P c) k) : TracePair base e₁ e₂ := by
  obtain ⟨A, n, _, H⟩ := pre
  have one : ∀ e m, Good base e m a P →
      ∃ t, Done base e.cpu t (A ++ leaveAcc base 0x1a5c P.sp) (n + 13) [] := by
    intro e m g
    obtain ⟨R, _⟩ := H e m g
    have C := facts g.ent g.adm
    have V := pubv g
    have placed : Placed base e.cpu.mem := g.base ▸ g.adm.placed
    obtain ⟨s, seg, st⟩ := R placed e.cpu (st0 g)
    have big : 160 ≤ P.sp.toNat := by rw [V.1]; have := C.sp; unfold bound at this; omega
    have spA : P.sp.toNat % 16 = 0 := by rw [V.1]; exact C.spA
    have canR : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canRead (P.sp - ofN j) 1 = true := by
      intro j h0 hj
      refine (g.adm.stackPerm _ ?_).1
      unfold Machine.stack bound
      rw [← V.1]
      generalize P.sp = sp at big
      bv_omega
    have s2 : s.reg 2 = spc P := st.known 2 _ rfl
    obtain ⟨t, dT, -⟩ := leaveRun placed seg.auth st.pc P.sp (by rw [s2]; rfl) big spA canR
    exact ⟨t, seg.done dT⟩
  obtain ⟨t₁, d₁⟩ := one e₁ m₁ g₁
  obtain ⟨t₂, d₂⟩ := one e₂ m₂ g₂
  exact ⟨t₁, t₂, _, _, [], d₁, d₂⟩

/-- Match the exact callee accesses, steps and calls inside the common wrapper prefix. -/
theorem callPrefixPair (g₁ : Good base e₁ m₁ a P) (g₂ : Good base e₂ m₂ a P) (hp : P.nScr ≤ P.scr)
    (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    {x xn : List (Addr × Addr)} (hxx : x = xn) (hx : XN P xn)
    (forms : ∀ e m, Good base e m a P →
      u64At (mcOf base e a P xn) (slN P + 16) = (deSlot (descriptorAt m a.type) 0).form)
    (next : ∀ e m, Good base e m a P →
      (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).sszSize ≠ 0 →
      u64At (mcOf base e a P xn) (slN P + 40) =
        (nodeRec (descriptorAt m a.type) (descriptorAt m a.type).root).memSize)
    {J : Nat} {rel : Addr} (listed : localAt J = some (jalOp rel)) (hJ : J + 4 ≤ imageSpan) (hJ2 : J % 2 = 0)
    (hrel : ofN J + rel = ofN 0x1180) {k : Nat}
    (pre : RunG base a P 0x1930 (fun _ _ => []) (fun e _ => view0 a e.cpu)
      J (Wx base a P x) (fun _ _ => viewJ a P) k) :
    ∃ c₁ c₂ out₁ out₂ tr₁ tr₂ A n cs,
      Seg base e₁.cpu.mem e₁.cpu 0 out₁ 0 A n cs ∧
      Seg base e₂.cpu.mem e₂.cpu 0 out₂ 0 A n cs ∧
      Out base e₁ m₁ a P xn J out₁ tr₁ c₁ ∧ Out base e₂ m₂ a P xn J out₂ tr₂ c₂ := by
  obtain ⟨A, n, _, H⟩ := pre
  obtain ⟨c₁, out₁, tr₁, S₁, O₁⟩ := callToP g₁ hp hxx hx (forms e₁ m₁ g₁) (next e₁ m₁ g₁)
    listed hJ hJ2 hrel H
  obtain ⟨c₂, out₂, tr₂, S₂, O₂⟩ := callToP g₂ hp hxx hx (forms e₂ m₂ g₂) (next e₂ m₂ g₂)
    listed hJ hJ2 hrel H
  have ha : calleeA m₂ a P = calleeA m₁ a P :=
    (calleeA_eq g₂ (callFacts g₂ hp)).trans (calleeA_eq g₁ (callFacts g₁ hp)).symm
  have ent₂ := O₂.O.CF.entry
  have adm₂ := O₂.adm
  rw [ha] at ent₂ adm₂
  have hread := callTopAgree g₁ g₂ hp agree hx forms next
  obtain ⟨As, ns, css, HT⟩ := decTraceTop4224 _ _ O₁.O.CF.entry O₁.O.CF.rank base (spc P)
  obtain ⟨hA₁, hn₁, hcs₁⟩ := HT c₁ _ O₁.O.eb O₁.O.e2 O₁.O.CF.entry O₁.adm
    (fun _ _ => rfl) _ _ _ O₁.run
  obtain ⟨hA₂, hn₂, hcs₂⟩ := HT c₂ _ O₂.O.eb O₂.O.e2 ent₂ adm₂ hread _ _ _ O₂.run
  have hcs : Machine.calls base tr₂ = Machine.calls base tr₁ := by
    calc
      Machine.calls base tr₂ = Machine.calls c₂.base tr₂ := congrArg (fun b => Machine.calls b tr₂) O₂.O.eb.symm
      _ = css := hcs₂
      _ = Machine.calls c₁.base tr₁ := hcs₁.symm
      _ = Machine.calls base tr₁ := congrArg (fun b => Machine.calls b tr₁) O₁.O.eb
  refine ⟨c₁, c₂, out₁, out₂, tr₁, tr₂, _, _, _, S₁, ?_, O₁.O, O₂.O⟩
  rw [hA₁, hn₁]
  rw [hA₂, hn₂, hcs] at S₂
  exact S₂

/-- A common post-call path and LEAVE extend the two calls with the same trace. -/
theorem finishOutU (g : Good base e₁ m₁ a P) (hp : P.nScr ≤ P.scr)
    {xn : List (Addr × Addr)} {J : Nat} {out : CPU} {trace : List Event} {c₁ : Env}
    (O : Out base e₁ m₁ a P xn J out trace c₁) {c : Nat} (h10 : out.reg 10 = ofN c)
    {W R A n} (post : RT base out (J + 4) [] (viewA a P c) 0x1a5c W R A n)
    (hsp : R 2 = some (spc P)) :
    ∃ t, Done base out t (A ++ leaveAcc base 0x1a5c P.sp) (n + 13) [] := by
  have C := callFacts g hp
  have placed : Placed base e₁.cpu.mem := g.base ▸ g.adm.placed
  have st : St Tr2 base out (J + 4) [] (viewA a P c) out :=
    ⟨O.pc, rfl, Bytes.Auth.refl _, fun _ _ => rfl, known_after O c h10⟩
  obtain ⟨u, seg, stu⟩ := post.1 O.placed out st
  have authU : Bytes.Auth e₁.cpu.mem u.mem := Auth.trans' O.auth stu.auth
  have big : 160 ≤ P.sp.toNat := by have := C.spR; unfold bound at this; omega
  have canR : ∀ j, 0 < j → j ≤ 96 → e₁.cpu.mem.canRead (P.sp - ofN j) 1 = true := by
    intro j h0 hj
    refine (g.adm.stackPerm _ ((stk_iff g C _).mpr ⟨?_, ?_⟩)).1
    · generalize P.sp = sp at *
      bv_omega
    · generalize P.sp = sp at *
      bv_omega
  have u2 : u.reg 2 = spc P := stu.known 2 _ hsp
  obtain ⟨t, dT, -⟩ := leaveRun placed authU stu.pc P.sp (by rw [u2]; rfl) big C.spA canR
  exact ⟨t, seg.done dT |>.cast rfl rfl rfl⟩

end

end Ssz.RISCV64.ssz_deserialize_size
