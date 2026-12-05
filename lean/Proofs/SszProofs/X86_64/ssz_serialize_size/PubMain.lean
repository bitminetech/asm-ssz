import SszProofs.X86_64.ssz_serialize_size.PubPair

/-! `ssz_serialize_size` on x86-64: the public trace from the callee's `equal` and its narrow
trace statement (`ssz_encode_value.TraceN`).

Two runs from entries with the same public state and memories that agree on the readable bytes
take the same branch at the size check (the size word and the root node's `scratch` word are
readable) and at the status test (the walk's verdict is a function of the descriptor and the
value, `encodeWalkC_top_frame`). The local parts have equal access lists (the block lemmas over
registers that hold public values); the `ssz_encode_value` call parts by `TraceN` at the call
memories, which agree on `pubRead` (`call_agree`). -/
namespace Ssz.X86_64.ssz_serialize_size
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.SerializeSize Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved zeroD retI)
open Ssz.X86_64.ssz_hash_tree_root (preB slot_access movE jmpI)

/-- The two whole runs of `ssz_serialize_size` up to and with `ret`. -/
theorem pair (hE : SerTop.CalleeEqual) (hN : ssz_encode_value.TraceN) {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (h₁ : SerTop.Setup serialize_size e₁ m₁ (toG a) (readable m₁ a))
    (h₂ : SerTop.Setup serialize_size e₂ m₂ (toG a) (readable m₂ a)) (E : SameEnv e₁ e₂)
    (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    ∃ T₁ F₁ T₂ F₂, Ssz.X86_64.Run e₁.link e₁.cpu T₁ F₁ ∧ closes 0 T₁ = true ∧
      Ssz.X86_64.Run e₂.link e₂.cpu T₂ F₂ ∧ closes 0 T₂ = true ∧
      SameObs e₁ e₂ (observe e₁.cpu (T₁.map Prod.snd)) (observe e₂.cpu (T₂.map Prod.snd)) ∧
      T₁.length = T₂.length := by
  have hl : e₁.link = e₂.link := E.link
  have sp : SerTop.SP e₂ = SerTop.SP e₁ := by unfold SerTop.SP; rw [E.rsp]
  have agD : ∀ p, descriptorBytes m₁ (toG a).type p → m₁ p = m₂ p := fun p hp => ag p (Or.inl hp)
  have agV : ∀ p, valueBytes m₁ (toG a).type (toG a).value p → m₁ p = m₂ p := fun p hp => ag p (Or.inr (Or.inl hp))
  have agS : ∀ p, Within (toG a).scratch 8 p → m₁ p = m₂ p := fun p hp => ag p (Or.inr (Or.inr hp))
  have hD := SerTop.descSame' h₁ agD
  have hR := SerTop.rootAddr_same' h₁ agD
  have hrn := SerTop.rootNode_same' h₁ agD
  have hz := SerTop.scratchSize_same' h₁ agD agS
  have rm₁ := h₁.room
  have rm₂ := h₂.room
  -- the head
  obtain ⟨tr0₁, u₁, P0₁, M₁, acc0₁, c0₁⟩ := h₁.head_x SerTop.sizeCode
  obtain ⟨tr0₂, u₂, P0₂, M₂, acc0₂, c0₂⟩ := h₂.head_x SerTop.sizeCode
  have S0 : SameObs e₁ e₂ (observe e₁.cpu (tr0₁.map Prod.snd)) (observe e₂.cpu (tr0₂.map Prod.snd)) :=
    SameObs.of_access E (by
      rw [acc0₁, acc0₂, enter_access e₁.cpu h₁.adm.live, enter_access e₂.cpu h₂.adm.live, E.rsp, hR]) (by rw [c0₁, c0₂])
  by_cases hs : scratchSize m₁ (toG a).scratch < (rootNode m₁ (toG a).type).scratch
  · -- BUFFER_TOO_SMALL
    have hs₂ : scratchSize m₂ (toG a).scratch < (rootNode m₂ (toG a).type).scratch := by rw [hz, hrn]; exact hs
    rw [if_pos hs] at M₁
    rw [if_pos hs₂] at M₂
    obtain ⟨tr1₁, g₁, P1₁, X₁, -, E1₁⟩ := h₁.err_x SerTop.sizeCode M₁
    obtain ⟨tr1₂, g₂, P1₂, X₂, -, E1₂⟩ := h₂.err_x SerTop.sizeCode M₂
    have S1 := ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E E1₁ E1₂
      (fun i hi => by simp at hi; subst hi; rfl) (by simp [observe, accessList, movE, accessOf_movImmD])
    obtain ⟨y₁, F₁, y₂, F₂, Ry₁, Cy₁, Ry₂, Cy₂, Sy, Ly⟩ := SerTop.tail_same SerTop.sizeCode h₁ h₂ E X₁ X₂
    refine ⟨tr0₁ ++ (tr1₁ ++ y₁), F₁, tr0₂ ++ (tr1₂ ++ y₂), F₂,
      P0₁.run.append (P1₁.run.append Ry₁), by rw [P0₁.closes, P1₁.closes]; exact Cy₁,
      P0₂.run.append (P1₂.run.append Ry₂), by rw [P0₂.closes, P1₂.closes]; exact Cy₂,
      SameObs.run_app P0₁.run P0₂.run S0 (SameObs.run_app P1₁.run P1₂.run S1 Sy), ?_⟩
    simp only [List.length_append, P0₁.len, P0₂.len, P1₁.len, P1₂.len, Ly]
  · have hb₁ : SerTop.Big m₁ (toG a) := hs
    have hb₂ : SerTop.Big m₂ (toG a) := by show ¬_; rw [hz, hrn]; exact hs
    rw [if_neg hs] at M₁
    rw [if_neg (show ¬scratchSize m₂ (toG a).scratch < (rootNode m₂ (toG a).type).scratch from hb₂)] at M₂
    -- SETUP_CTX
    obtain ⟨tr1₁, v₁, P1₁, C₁, E1₁⟩ := h₁.ctx_x SerTop.sizeCode M₁ hb₁
    obtain ⟨tr1₂, v₂, P1₂, C₂, E1₂⟩ := h₂.ctx_x SerTop.sizeCode M₂ hb₂
    have S1 := ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E E1₁ E1₂
      (fun i hi => (SerTop.ctx_plain _ i hi).2) (by
        rw [SerTop.ctx_access u₁ M₁.live, SerTop.ctx_access u₂ M₂.live, M₁.rbp, M₂.rbp, M₁.rdi, M₂.rdi])
    -- TOP_SLOT, the cursor word and the arguments
    obtain ⟨tr2₁, w₁, P2₁, A₁, E2₁, acc2₁⟩ := h₁.call_x SerTop.sizeCode C₁ hb₁
    obtain ⟨tr2₂, w₂, P2₂, A₂, E2₂, acc2₂⟩ := h₂.call_x SerTop.sizeCode C₂ hb₂
    rw [E2₁] at acc2₁
    rw [E2₂] at acc2₂
    have S2 := ssz_subtree_root.sameObs_block (s₁ := v₁) (s₂ := v₂) E E2₁ E2₂ SerTop.call_plain (by
      rw [acc2₁, acc2₂, slot_access v₁ C₁.live, slot_access v₂ C₂.live, C₁.rsp, C₂.rsp, C₁.r12, C₂.r12, sp, hR])
    -- the verdict of the walk is the same
    obtain ⟨bytes₁, ok₁, hbytes₁, hwalk₁, hwc₁, hext₁⟩ :=
      CallSite.EncodeTop.top_enc m₁ a.type a.value h₁.typed.1 h₁.typed.2
    obtain ⟨bytes₂, ok₂, hbytes₂, hwalk₂, hwc₂, hext₂⟩ :=
      CallSite.EncodeTop.top_enc m₂ a.type a.value h₂.typed.1 h₂.typed.2
    have hok : ok₂ = ok₁ := by
      obtain ⟨x, hx⟩ := h₁.typed.2
      have hw : encodeWalkC (descriptorAt m₂ a.type) m₂ (descriptorAt m₂ a.type).root
          (Ssz.Reference.topSlot (descriptorAt m₂ a.type) a.value) =
          encodeWalkC (descriptorAt m₁ a.type) m₁ (descriptorAt m₁ a.type).root
          (Ssz.Reference.topSlot (descriptorAt m₁ a.type) a.value) :=
        Frame.encodeWalkC_top_frame (m := m₁) (m' := m₂) h₁.typed.1 hx
          (fun p hp => (agD p hp).symm) (fun p hp => (agV p hp).symm)
      rw [hwc₂, hwc₁] at hw
      cases ok₁ <;> cases ok₂ <;> first | rfl | (simp [EncodeComposes.verdict] at hw)
    subst hok
    have hlt₁ : bytes₁.size ≤ 2 ^ 56 := by
      have hv : a.value + valueExtent m₁ a.type a.value ≤ 2 ^ 56 := h₁.vend
      omega
    have hlt₂ : bytes₂.size ≤ 2 ^ 56 := by
      have hv : a.value + valueExtent m₂ a.type a.value ≤ 2 ^ 56 := h₂.vend
      omega
    -- the `ssz_encode_value` call
    obtain ⟨tr3₁, f₁, k₁, hk₁, P3₁, cf₁, t3₁, e3₁, l3₁, ex₁, ad₁, en₁⟩ :=
      h₁.call_run_x SerTop.sizeCode SerTop.sizeCode.call hb₁ w₁ A₁ (Or.inl rfl) hE hbytes₁ hwalk₁
        (fun h1 => absurd h1 (by decide)) (by omega) (fun h1 => absurd h1 (by decide))
    obtain ⟨tr3₂, f₂, k₂, hk₂, P3₂, cf₂, t3₂, e3₂, l3₂, ex₂, ad₂, en₂⟩ :=
      h₂.call_run_x SerTop.sizeCode SerTop.sizeCode.call hb₂ w₂ A₂ (Or.inl rfl) hE hbytes₂ hwalk₂
        (fun h1 => absurd h1 (by decide)) (by omega) (fun h1 => absurd h1 (by decide))
    have ceE : SameEnv (SerTop.cenv e₁ SerTop.sizeCode.call.dc w₁) (SerTop.cenv e₂ SerTop.sizeCode.call.dc w₂) :=
      ⟨hl, by rw [h₁.cenv_rsp _ w₁ A₁, h₂.cenv_rsp _ w₂ A₂, E.rsp], rfl⟩
    have agr := SerTop.call_agree h₁ h₂ E SerTop.sizeCode.call hb₁ hb₂ (Or.inl rfl) A₁ A₂ hD hz agD agV
    have hca : SerTop.cargs m₂ (toG a) e₂ = SerTop.cargs m₁ (toG a) e₁ := by
      have hsl : SerTop.slN e₂ = SerTop.slN e₁ := by unfold SerTop.slN; rw [E.rsp]
      have hcn : SerTop.curN e₂ = SerTop.curN e₁ := by unfold SerTop.curN; rw [E.rsp]
      show CallSite.EncodeTop.encArgs m₂ a.type a.scratch (SerTop.slN e₂) (SerTop.curN e₂) =
        CallSite.EncodeTop.encArgs m₁ a.type a.scratch (SerTop.slN e₁) (SerTop.curN e₁)
      unfold CallSite.EncodeTop.encArgs
      have hD' : Frame.DescSame (descriptorAt m₁ a.type) (descriptorAt m₂ a.type) := hD
      rw [hsl, hcn, Frame.nodeAddr_same hD', hD'.root]
    have SR := hN (SerTop.cenv e₁ SerTop.sizeCode.call.dc w₁) (SerTop.cenv e₂ SerTop.sizeCode.call.dc w₂)
      (SerTop.mcOf SerTop.sizeCode.call.dc w₁) (SerTop.mcOf SerTop.sizeCode.call.dc w₂) (SerTop.cargs m₁ (toG a) e₁)
      f₁ f₂ _ _ en₁ (by rw [← hca]; exact en₂) ad₁ (by rw [← hca]; exact ad₂) ceE agr ex₁ ex₂
    have S3 := call_same_run (s₁ := w₁) (s₂ := w₂) (i₁ := SerTop.callI SerTop.sizeCode.call.dc)
      (i₂ := SerTop.callI SerTop.sizeCode.call.dc) SR ceE E rfl rfl (h₁.cstack_sub _ w₁ A₁) (h₂.cstack_sub _ w₂ A₂)
      (by simp only [SerTop.callI, accessOf_call]; rw [A₁.rsp, A₂.rsp, sp])
      (by simp only [callName, SerTop.callI]; rw [A₁.rip, A₂.rip, hl])
    have l3 : ((w₁.rip, SerTop.callI SerTop.sizeCode.call.dc) :: t3₁).length =
        ((w₂.rip, SerTop.callI SerTop.sizeCode.call.dc) :: t3₂).length := by simp [S3.2]
    obtain rfl : tr3₁ = (w₁.rip, SerTop.callI SerTop.sizeCode.call.dc) :: t3₁ := e3₁
    obtain rfl : tr3₂ = (w₂.rip, SerTop.callI SerTop.sizeCode.call.dc) :: t3₂ := e3₂
    -- `test` and `jne`
    obtain ⟨tr4₁, g₁, P4₁, gl₁, gm₁, gr₁, gd₁, gz₁, gnz₁, E4₁⟩ :=
      h₁.chk_x SerTop.sizeCode cf₁.live cf₁.text cf₁.df cf₁.rip cf₁.rsp
    obtain ⟨tr4₂, g₂, P4₂, gl₂, gm₂, gr₂, gd₂, gz₂, gnz₂, E4₂⟩ :=
      h₂.chk_x SerTop.sizeCode cf₂.live cf₂.text cf₂.df cf₂.rip cf₂.rsp
    have S4 := ssz_subtree_root.sameObs_block (s₁ := f₁) (s₂ := f₂) E E4₁ E4₂ (SerTop.chk_plain _)
      (by rw [SerTop.chk_access, SerTop.chk_access])
    have svf₁ : Saved e₁ f₁.mem := fun p lo hi => by
      rw [cf₁.same p (Or.inl (by omega)) (by unfold SerTop.curN Within; omega) (fun h1 => absurd h1 (by decide))]
      exact A₁.saved p lo hi
    have svf₂ : Saved e₂ f₂.mem := fun p lo hi => by
      rw [cf₂.same p (Or.inl (by omega)) (by unfold SerTop.curN Within; omega) (fun h1 => absurd h1 (by decide))]
      exact A₂.saved p lo hi
    by_cases hok : ok₂ = true
    · subst hok
      have ax0₁ : f₁.regs.get .rax = 0 := by
        have := cf₁.status
        rw [if_pos rfl] at this
        exact BitVec.eq_of_toNat_eq (by rw [this]; rfl)
      have ax0₂ : f₂.regs.get .rax = 0 := by
        have := cf₂.status
        rw [if_pos rfl] at this
        exact BitVec.eq_of_toNat_eq (by rw [this]; rfl)
      have c0₁ : HoldsU64 (fun p => g₁.mem.read p) (SerTop.curN e₁) bytes₁.size := by
        have := cf₁.cur rfl; rw [Nat.zero_add] at this; rw [gm₁]; exact this
      have c0₂ : HoldsU64 (fun p => g₂.mem.read p) (SerTop.curN e₂) bytes₂.size := by
        have := cf₂.cur rfl; rw [Nat.zero_add] at this; rw [gm₂]; exact this
      obtain ⟨tr5₁, h₁', P5₁, X₁, -, E5₁, acc5₁⟩ := h₁.size_tail_x bytes₁.size (by omega) gl₁
        (by rw [gm₁]; exact cf₁.text) gd₁ (gz₁ ax0₁) (by rw [gr₁]; exact cf₁.rsp)
        (by rw [gr₁, cf₁.regs .r15 (by simp [calleeSaved]), A₁.r15]) c0₁ (by rw [gm₁]; exact svf₁)
      obtain ⟨tr5₂, h₂', P5₂, X₂, -, E5₂, acc5₂⟩ := h₂.size_tail_x bytes₂.size (by omega) gl₂
        (by rw [gm₂]; exact cf₂.text) gd₂ (gz₂ ax0₂) (by rw [gr₂]; exact cf₂.rsp)
        (by rw [gr₂, cf₂.regs .r15 (by simp [calleeSaved]), A₂.r15]) c0₂ (by rw [gm₂]; exact svf₂)
      have cn : ∀ (l : Link) (s : Cpu), Machine.calls l (observe s (SerTop.sizeTail ++ [zeroD, jmpI])) = [] := fun l s =>
        ssz_subtree_root.calls_block _ _ _ (by
          intro i hi
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with hi | rfl | rfl
          · exact (SerTop.tail_plain i hi).2
          · rfl
          · rfl)
      have S5 : SameObs e₁ e₂ (observe g₁ (tr5₁.map Prod.snd)) (observe g₂ (tr5₂.map Prod.snd)) :=
        SameObs.of_access E (by
            rw [acc5₁, acc5₂, show (e₂.cpu.regs.get .rsp).toNat = (e₁.cpu.regs.get .rsp).toNat by rw [E.rsp]])
          (by rw [E5₁, E5₂, cn, cn])
      obtain ⟨y₁, F₁, y₂, F₂, Ry₁, Cy₁, Ry₂, Cy₂, Sy, Ly⟩ := SerTop.tail_same SerTop.sizeCode h₁ h₂ E X₁ X₂
      refine ⟨tr0₁ ++ (tr1₁ ++ (tr2₁ ++ (((w₁.rip, SerTop.callI SerTop.sizeCode.call.dc) :: t3₁) ++ (tr4₁ ++ (tr5₁ ++ y₁))))), F₁,
        tr0₂ ++ (tr1₂ ++ (tr2₂ ++ (((w₂.rip, SerTop.callI SerTop.sizeCode.call.dc) :: t3₂) ++ (tr4₂ ++ (tr5₂ ++ y₂))))), F₂,
        P0₁.run.append (P1₁.run.append (P2₁.run.append (P3₁.run.append (P4₁.run.append (P5₁.run.append Ry₁))))),
        by rw [P0₁.closes, P1₁.closes, P2₁.closes, P3₁.closes, P4₁.closes, P5₁.closes]; exact Cy₁,
        P0₂.run.append (P1₂.run.append (P2₂.run.append (P3₂.run.append (P4₂.run.append (P5₂.run.append Ry₂))))),
        by rw [P0₂.closes, P1₂.closes, P2₂.closes, P3₂.closes, P4₂.closes, P5₂.closes]; exact Cy₂,
        SameObs.run_app P0₁.run P0₂.run S0 (SameObs.run_app P1₁.run P1₂.run S1 (SameObs.run_app P2₁.run P2₂.run S2
          (SameObs.run_app P3₁.run P3₂.run S3.1 (SameObs.run_app P4₁.run P4₂.run S4
            (SameObs.run_app P5₁.run P5₂.run S5 Sy))))), ?_⟩
      simp only [List.length_append, P0₁.len, P0₂.len, P1₁.len, P1₂.len, P2₁.len, P2₂.len, P4₁.len, P4₂.len,
        P5₁.len, P5₂.len, Ly, l3]
    · have hok' : ok₂ = false := by simpa using hok
      subst hok'
      have axn₁ : f₁.regs.get .rax ≠ 0 := by
        intro z
        have := cf₁.status
        rw [z] at this
        simp [Status.RANGE] at this
      have axn₂ : f₂.regs.get .rax ≠ 0 := by
        intro z
        have := cf₂.status
        rw [z] at this
        simp [Status.RANGE] at this
      have X₁ : SerTop.Exit serialize_size e₁ (SerTop.sizeCode.jE + 5) g₁ :=
        ⟨gl₁, by rw [gm₁]; exact cf₁.text, gd₁, gnz₁ axn₁, by rw [gr₁]; exact cf₁.rsp, by rw [gm₁]; exact svf₁⟩
      have X₂ : SerTop.Exit serialize_size e₂ (SerTop.sizeCode.jE + 5) g₂ :=
        ⟨gl₂, by rw [gm₂]; exact cf₂.text, gd₂, gnz₂ axn₂, by rw [gr₂]; exact cf₂.rsp, by rw [gm₂]; exact svf₂⟩
      obtain ⟨y₁, F₁, y₂, F₂, Ry₁, Cy₁, Ry₂, Cy₂, Sy, Ly⟩ := SerTop.tail_same SerTop.sizeCode h₁ h₂ E X₁ X₂
      refine ⟨tr0₁ ++ (tr1₁ ++ (tr2₁ ++ (((w₁.rip, SerTop.callI SerTop.sizeCode.call.dc) :: t3₁) ++ (tr4₁ ++ y₁)))), F₁,
        tr0₂ ++ (tr1₂ ++ (tr2₂ ++ (((w₂.rip, SerTop.callI SerTop.sizeCode.call.dc) :: t3₂) ++ (tr4₂ ++ y₂)))), F₂,
        P0₁.run.append (P1₁.run.append (P2₁.run.append (P3₁.run.append (P4₁.run.append Ry₁)))),
        by rw [P0₁.closes, P1₁.closes, P2₁.closes, P3₁.closes, P4₁.closes]; exact Cy₁,
        P0₂.run.append (P1₂.run.append (P2₂.run.append (P3₂.run.append (P4₂.run.append Ry₂)))),
        by rw [P0₂.closes, P1₂.closes, P2₂.closes, P3₂.closes, P4₂.closes]; exact Cy₂,
        SameObs.run_app P0₁.run P0₂.run S0 (SameObs.run_app P1₁.run P1₂.run S1 (SameObs.run_app P2₁.run P2₂.run S2
          (SameObs.run_app P3₁.run P3₂.run S3.1 (SameObs.run_app P4₁.run P4₂.run S4 Sy)))), ?_⟩
      simp only [List.length_append, P0₁.len, P0₂.len, P1₁.len, P1₂.len, P2₁.len, P2₂.len, P4₁.len, P4₂.len,
        Ly, l3]

/-- **`ssz_serialize_size` on x86-64: public trace** from the callee's `equal` and narrow trace statement. -/
theorem public_trace_of_callee (hE : SerTop.CalleeEqual) (hN : ssz_encode_value.TraceN) :
    Ssz.Contract.SerializeSize.spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ same agree ex₁ ex₂
  have E := SameEnv.of_public same
  have h₁ := setup_of ent₁ adm₁
  have h₂ := setup_of ent₂ adm₂
  obtain ⟨T₁, F₁, T₂, F₂, R₁, C₁, R₂, C₂, S, L⟩ := pair hE hN h₁ h₂ E (fun p hp => agree p hp id)
  obtain ⟨t₁, run₁, cl₁, rfl⟩ := ex₁
  obtain ⟨t₂, run₂, cl₂, rfl⟩ := ex₂
  obtain ⟨rfl, rfl⟩ := finished_unique run₁ cl₁ R₁ C₁
  obtain ⟨rfl, rfl⟩ := finished_unique run₂ cl₂ R₂ C₂
  exact sameRun_of_obs S L

end Ssz.X86_64.ssz_serialize_size
