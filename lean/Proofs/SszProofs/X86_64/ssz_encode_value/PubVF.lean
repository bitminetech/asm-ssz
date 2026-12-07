import SszProofs.X86_64.ssz_encode_value.PubVE

/-! Public trace of the variable size elements (label 70), two runs: one turn of the loop
(`two_var_iter`), the whole loop (`two_var_loop`), and `TwoVarRun` from `TwoCall`
(`two_var_run`).

One turn, in both runs: the test (835 to 845), the offset check (847 to 866), the write mode
test and the offset store (868 to 876), the child slot (878 to 910), the call (`TwoCall`), its
status check (918 to 921), the walk past the size header and the jump back (923 to 941).
The two runs keep one walk position and one byte string `nestBefore` (the child encodings
are equal by `TwoCall`). -/
namespace Ssz.X86_64.ssz_encode_value
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.EncodeValue Ssz.Contract.L0 Ssz.Reference
open Ssz.X86_64.MerkleRec (SameObs SameEnv SameRun)
open Ssz.Proofs.Reference.CallSite.EncodeChild (encBody nestBefore nestPre nestSlot nestStep InSpan)
open Crypto.ARM64.Imported (DataAccess)
set_option maxHeartbeats 4000000

theorem afterCall_of {e : Env} {m : Bytes} {a : Args} {u f g : Cpu} {J : Nat} {o : ByteArray} {H : Nat → Prop}
    (aft : AfterRet e m a u f J) (bg : Base e m a g) (mg : g.mem = f.mem) (rg : g.regs = f.regs)
    (pg : g.rip = pcAt e.link (J + chk J)) (out : OutH m a f.mem o H) : AfterCall e m a u g J o H :=
  ⟨bg, pg, fun x hx => by rw [rg]; exact aft.saved x hx, fun d hd => by rw [mg]; exact aft.locals d hd,
    by rw [mg]; exact out⟩

theorem refused_of {e : Env} {m : Bytes} {a : Args} {f g : Cpu} (bg : Base e m a g) (pg : g.rip = pcAt e.link 952)
    (rg : g.regs = f.regs) (rax : f.regs.get .rax = nv 31) : Refused e m a g 31 :=
  ⟨bg, pg, by rw [rg]; exact rax, by decide, by decide⟩

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}

set_option maxHeartbeats 8000000 in
/-- One turn of label 71 in both runs: to the loop head with `k + 1`, or both refuse. -/
theorem two_var_iter (hc : TwoCall) (P : Pr e₁ e₂ m₁ m₂ a) (ihp : ChildPub m₁ a) {ee c A k : Nat}
    (hbd : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .elems ee c A)
    (hs : (nodeRec (D m₁ a) ee).sszSize = 0) {u₁ u₂ : Cpu}
    (L₁ : LoopV e₁ m₁ a u₁ ee c A k) (L₂ : LoopV e₂ m₂ a u₂ ee c A k)
    (hw : walkFrom m₂ k A = walkFrom m₁ k A)
    (hn : nestBefore m₂ (cw m₂ a) ee c A k .empty = nestBefore m₁ (cw m₁ a) ee c A k .empty) (hk : k < c) :
    ∃ t₁ t₂, Two e₁ e₂ u₁ t₁ u₂ t₂ ∧
      ((LoopV e₁ m₁ a t₁ ee c A (k + 1) ∧ LoopV e₂ m₂ a t₂ ee c A (k + 1) ∧
          walkFrom m₂ (k + 1) A = walkFrom m₁ (k + 1) A ∧
          nestBefore m₂ (cw m₂ a) ee c A (k + 1) .empty = nestBefore m₁ (cw m₁ a) ee c A (k + 1) .empty ∧
          loopR m₁ a ee c A k = loopR m₁ a ee c A (k + 1) ∧ loopR m₂ a ee c A k = loopR m₂ a ee c A (k + 1)) ∨
       (DoneC e₁ m₁ a t₁ (loopR m₁ a ee c A k) ∧ DoneC e₂ m₂ a t₂ (loopR m₂ a ee c A k))) := by
  have hR := P.hR
  obtain ⟨hbd₂, hs₂⟩ := P.body₂ hbd hs
  obtain ⟨olen, ho64⟩ := P.h₁.nest_room hbd hs hk
  obtain ⟨u1₁, u1₂, T1, ⟨b1₁, r1₁, m1₁, g1₁⟩, ⟨b1₂, r1₂, m1₂, g1₂⟩⟩ := two_var_test P L₁ L₂ hk
  obtain ⟨o, ho₁⟩ : ∃ o, (nestBefore m₁ (cw m₁ a) ee c A k .empty).size = o := ⟨_, rfl⟩
  have ho₂ : (nestBefore m₂ (cw m₂ a) ee c A k .empty).size = o := by rw [hn, ho₁]
  have hcur₁ : u64At u1₁.mem.read a.cursor = out m₁ a + o := by rw [m1₁, ← ho₁]; exact L₁.out.1
  have hcur₂ : u64At u1₂.mem.read a.cursor = out m₂ a + o := by rw [m1₂, ← ho₂]; exact L₂.out.1
  have hst₁ : u64At u1₁.mem.read (R e₁ - 136 + 64) = out m₁ a := by rw [m1₁]; exact L₁.start
  have hst₂ : u64At u1₂.mem.read (R e₂ - 136 + 64) = out m₂ a := by rw [m1₂]; exact L₂.start
  obtain ⟨u2₁, u2₂, T2, cs⟩ := two_var_chk P b1₁ b1₂ r1₁ r1₂ hcur₁ hcur₂ (by rw [← ho₁]; exact ho64) hst₁ hst₂
  rcases cs with ⟨hlt, ⟨bb₁, ri₁, mm₁, rc₁, rd₁, rg₁⟩, ⟨bb₂, ri₂, mm₂, rc₂, rd₂, rg₂⟩⟩ | ⟨hge, Rf₁, Rf₂⟩
  swap
  · refine ⟨_, _, T1.append T2, Or.inr ⟨?_, ?_⟩⟩
    · rw [P.h₁.loopR_err hk (P.h₁.stepV_range (by rw [ho₁]; exact hge)), DoneC_err]; exact Rf₁
    · rw [P.h₂.loopR_err hk (P.h₂.stepV_range (by rw [ho₂]; exact hge)), DoneC_err]; exact Rf₂
  obtain ⟨v₁, v₂, T3, M₁, M₂⟩ := two_var_mid P hbd hs L₁ L₂ hk m1₁ g1₁ m1₂ g1₂ bb₁ ri₁ mm₁ bb₂ ri₂ mm₂ ho₁ ho₂
    rc₁ rc₂ rd₁ rd₂ rg₁ rg₂ hlt
  obtain ⟨w₁, w₂, T4, ⟨at₁, rbpc₁, locc₁⟩, ⟨at₂, rbpc₂, locc₂⟩⟩ := two_var_slot P hbd hs M₁ M₂
  have hns : nestSlot m₂ A k = nestSlot m₁ A k := by unfold nestSlot; rw [hw]
  have hpre : nestPre m₂ (cw m₂ a) ee c A k .empty = nestPre m₁ (cw m₁ a) ee c A k .empty := by
    rw [P.h₂.nest_pre_eq, P.h₁.nest_pre_eq, hn]
  have pc₁ : PCall m₁ a ee (nestSlot m₁ A k) (nestPre m₁ (cw m₁ a) ee c A k .empty) := .elemVar hbd hs hk
  have pc₂ : PCall m₂ a ee (nestSlot m₂ A k) (nestPre m₂ (cw m₂ a) ee c A k .empty) := .elemVar hbd₂ hs₂ hk
  rw [hns, hpre] at at₂ pc₂
  obtain ⟨f₁, f₂, cb, ok, T5, C₁, C₂⟩ := hc e₁ e₂ m₁ m₂ a P ihp w₁ w₂ 913 ee (nestSlot m₁ A k)
    (nestPre m₁ (cw m₁ a) ee c A k .empty) (holesV (k + 1) c) (Or.inr (Or.inr (Or.inr rfl))) at₁ at₂ pc₁ pc₂
  rw [← hns, ← hpre] at C₂
  obtain ⟨hcb₁, hwo₁, hfx₁, hwalk₁, hroom₁, hlvc₁, elen₁, aft₁, okc₁, rfc₁⟩ := C₁
  obtain ⟨hcb₂, hwo₂, hfx₂, hwalk₂, hroom₂, hlvc₂, elen₂, aft₂, okc₂, rfc₂⟩ := C₂
  have hrax : f₂.regs.get .rax = f₁.regs.get .rax := by
    cases ok
    · rw [rfc₁ rfl, rfc₂ rfl]
    · rw [(okc₁ rfl).1, (okc₂ rfl).1]
  obtain ⟨g₁, g₂, T6, ⟨bg₁, mg₁, rg₁', pg₁⟩, ⟨bg₂, mg₂, rg₂', pg₂⟩⟩ :=
    two_call_check P aft₁.base aft₂.base aft₁.rip aft₂.rip hrax
  have Tpre := ((((T1.append T2).append T3).append T4).append T5).append T6
  cases ok
  · have R₁ : Refused e₁ m₁ a g₁ 31 :=
      refused_of bg₁ (by rw [pg₁, rfc₁ rfl, if_neg (by decide)]) rg₁' (rfc₁ rfl)
    have R₂ : Refused e₂ m₂ a g₂ 31 :=
      refused_of bg₂ (by rw [pg₂, rfc₂ rfl, if_neg (by decide)]) rg₂' (rfc₂ rfl)
    refine ⟨g₁, g₂, Tpre, Or.inr ⟨?_, ?_⟩⟩
    · rw [P.h₁.loopR_err hk (P.h₁.stepV_false (by rw [ho₁]; exact hlt) hcb₁), DoneC_err]; exact R₁
    · rw [P.h₂.loopR_err hk (P.h₂.stepV_false (by rw [ho₂]; exact hlt) hcb₂), DoneC_err]; exact R₂
  · have a₁ : AfterCall e₁ m₁ a w₁ g₁ 913 (nestPre m₁ (cw m₁ a) ee c A k .empty ++ cb) (holesV (k + 1) c) :=
      afterCall_of aft₁ bg₁ mg₁ rg₁' (by rw [pg₁, (okc₁ rfl).1, if_pos rfl]) (okc₁ rfl).2
    have a₂ : AfterCall e₂ m₂ a w₂ g₂ 913 (nestPre m₂ (cw m₂ a) ee c A k .empty ++ cb) (holesV (k + 1) c) :=
      afterCall_of aft₂ bg₂ mg₂ rg₂' (by rw [pg₂, (okc₂ rfl).1, if_pos rfl]) (okc₂ rfl).2
    have hsucc₁ : nestBefore m₁ (cw m₁ a) ee c A (k + 1) .empty = nestPre m₁ (cw m₁ a) ee c A k .empty ++ cb :=
      (nest_succ m₁ (cw m₁ a) ee c A k .empty).trans hwalk₁
    have hsucc₂ : nestBefore m₂ (cw m₂ a) ee c A (k + 1) .empty = nestPre m₂ (cw m₂ a) ee c A k .empty ++ cb :=
      (nest_succ m₂ (cw m₂ a) ee c A k .empty).trans hwalk₂
    obtain ⟨⟨pO₁, F48₁, bC₁, rC₁⟩, tr₁, t₁, p₁, L'₁⟩ := P.h₁.var_back hbd hs M₁ rbpc₁ locc₁ a₁ hsucc₁ hroom₁
    obtain ⟨⟨pO₂, F48₂, bC₂, rC₂⟩, tr₂, t₂, p₂, L'₂⟩ := P.h₂.var_back hbd₂ hs₂ M₂ rbpc₂ locc₂ a₂ hsucc₂ hroom₂
    rw [hR, hw] at F48₂
    have F48₂' : g₂.mem.readSize .q (nv (R e₁ - 136 + 48)) + (0 : Val) = nv (walkFrom m₁ k A) := by
      rw [F48₂]
      exact BitVec.add_zero _
    have pa : PathAcc pV5 g₁ g₂ := by
      simp only [pV5]
      ev_path [PathAcc, bg₁.live, bg₂.live, bg₁.rsp, bg₂.rsp, F48₁, F48₂, F48₂', hw, hR, SP, Acc.addMR, Acc.incM]
    have T7 := pathN_two P.E pV5 g₁ g₂ l_pV5 pO₁ pO₂ pa
    have J := two_jmpN P.E 941 0xffffffffffffff94 2 l_941 835 (by decide) (by rw [ev_offset]; decide) rC₁ rC₂
      bC₁.live bC₂.live (P.h₁.text_of bC₁.mem) (P.h₂.text_of bC₂.mem) P.h₁.adm.valid P.h₂.adm.valid
    have T8 := (T7.append J).cast (rfl : pV5.length + 1 = 5)
    obtain ⟨_, isp₁, hstep₁, _⟩ := P.h₁.var_span hbd hs hk
    obtain ⟨_, _, hstep₂, _⟩ := P.h₂.var_span hbd₂ hs₂ hk
    have hY : u64At m₂ (walkFrom m₁ k A) = u64At m₁ (walkFrom m₁ k A) :=
      P.u64 isp₁.1 (fun q hq => Or.inr (Or.inr (Or.inr (Or.inr (isp₁.2 q hq)))))
    have hw' : walkFrom m₂ (k + 1) A = walkFrom m₁ (k + 1) A := by rw [hstep₂, hstep₁, hw, hY]
    have hn' : nestBefore m₂ (cw m₂ a) ee c A (k + 1) .empty = nestBefore m₁ (cw m₁ a) ee c A (k + 1) .empty := by
      rw [hsucc₂, hsucc₁, hpre]
    exact ⟨t₁, t₂, Tpre.append (T8.of_piece p₁ p₂),
      Or.inl ⟨L'₁, L'₂, hw', hn',
        P.h₁.loopR_ok hk (P.h₁.stepV_ok (by rw [ho₁]; exact hlt) hcb₁) hsucc₁.symm,
        P.h₂.loopR_ok hk (P.h₂.stepV_ok (by rw [ho₂]; exact hlt) hcb₂) hsucc₂.symm⟩⟩

/-- The loop of label 71 from turn `k`, in both runs. -/
theorem two_var_loop (hc : TwoCall) (P : Pr e₁ e₂ m₁ m₂ a) (ihp : ChildPub m₁ a) {ee c A : Nat}
    (hbd : encBody (D m₁ a) m₁ (nodeIndex m₁ a) (slotRef m₁ a) = .elems ee c A)
    (hs : (nodeRec (D m₁ a) ee).sszSize = 0) :
    ∀ r k (u₁ u₂ : Cpu), c - k = r → LoopV e₁ m₁ a u₁ ee c A k → LoopV e₂ m₂ a u₂ ee c A k →
      walkFrom m₂ k A = walkFrom m₁ k A →
      nestBefore m₂ (cw m₂ a) ee c A k .empty = nestBefore m₁ (cw m₁ a) ee c A k .empty →
      ∃ t₁ t₂, Two e₁ e₂ u₁ t₁ u₂ t₂ ∧ DoneC e₁ m₁ a t₁ (loopR m₁ a ee c A k) ∧
        DoneC e₂ m₂ a t₂ (loopR m₂ a ee c A k) := by
  obtain ⟨hbd₂, hs₂⟩ := P.body₂ hbd hs
  intro r
  induction r with
  | zero =>
    intro k u₁ u₂ hr L₁ L₂ _ _
    have hkc : k = c := by have := L₁.hk; omega
    subst hkc
    obtain ⟨t₁, t₂, T, d₁, d₂⟩ := two_var_exit P L₁ L₂
    refine ⟨t₁, t₂, T, ?_, ?_⟩
    · rw [P.h₁.loopR_end, DoneC_ok, P.h₁.w0_nest hbd hs]; exact d₁
    · rw [P.h₂.loopR_end, DoneC_ok, P.h₂.w0_nest hbd₂ hs₂]; exact d₂
  | succ r ih =>
    intro k u₁ u₂ hr L₁ L₂ hw hn
    have hk : k < c := by omega
    obtain ⟨t₁, t₂, T, cs⟩ := two_var_iter hc P ihp hbd hs L₁ L₂ hw hn hk
    rcases cs with ⟨L₁', L₂', hw', hn', l₁, l₂⟩ | ⟨d₁, d₂⟩
    · obtain ⟨y₁, y₂, T', d₁, d₂⟩ := ih (k + 1) t₁ t₂ (by omega) L₁' L₂' hw' hn'
      exact ⟨y₁, y₂, T.append T', by rw [l₁]; exact d₁, by rw [l₂]; exact d₂⟩
    · exact ⟨t₁, t₂, T, d₁, d₂⟩

/-- **`TwoVarRun`** from `TwoCall`: variable size elements, label 70 to label 90 or label 280. -/
theorem two_var_run (hc : TwoCall) : TwoVarRun := by
  intro e₁ e₂ m₁ m₂ a P ihp ee c A hbd hs u₁ u₂ V₁ V₂
  obtain ⟨hbd₂, hs₂⟩ := P.body₂ hbd hs
  obtain ⟨t₁, t₂, T0, L₁, L₂⟩ := two_var_entry P hbd hs V₁ V₂
  obtain ⟨y₁, y₂, T1, d₁, d₂⟩ := two_var_loop hc P ihp hbd hs (c - 0) 0 t₁ t₂ rfl L₁ L₂ rfl
    (by unfold nestBefore; simp)
  exact ⟨y₁, y₂, T0.append T1, by rw [P.h₁.walkC_var hbd hs]; exact d₁, by rw [P.h₂.walkC_var hbd₂ hs₂]; exact d₂⟩

end

end Ssz.X86_64.ssz_encode_value
