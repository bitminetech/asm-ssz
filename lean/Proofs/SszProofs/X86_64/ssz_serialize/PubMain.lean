import SszProofs.X86_64.ssz_serialize.PubSer

/-! `ssz_serialize` on x86-64: the public trace from the callee's `equal` and its narrow trace
statement (`ssz_encode_value.TraceN`).

Two runs from entries with the same public state and memories that agree on the readable bytes
take the same branches: the size check (the scratch size word and the root node's `scratch`
word), the status test and the `ja` on the output size (the walk's verdict and length are
functions of the descriptor and the value, `encodeWalkC_top_frame`; the output size word is
readable). The local parts have equal access lists; the two `ssz_encode_value` call parts follow
`TraceN` at call memories that agree on `pubRead` (`call_agree`). -/
namespace Ssz.X86_64.ssz_serialize
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.Serialize Ssz.Contract.L2 MerkleRec Ssz.Reference
  Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved zeroD retI)
open Ssz.X86_64.ssz_hash_tree_root (preB slot_access movE jmpI)

/-- The result of two runs from two states: the same observations and length, finished. -/
def FinRes (e₁ e₂ : Env) (g₁ g₂ : Cpu) : Prop :=
  ∃ y₁ F₁ y₂ F₂, Ssz.X86_64.Run e₁.link g₁ y₁ F₁ ∧ closes 0 y₁ = true ∧
    Ssz.X86_64.Run e₂.link g₂ y₂ F₂ ∧ closes 0 y₂ = true ∧
    SameObs e₁ e₂ (observe g₁ (y₁.map Prod.snd)) (observe g₂ (y₂.map Prod.snd)) ∧ y₁.length = y₂.length

section
variable {e₁ e₂ : Env} {m₁ m₂ : Bytes} {G : SerTop.Args} {R₁ R₂ : Address → Prop}

/-- From the states before the header block: the header, the writing call, `xor`, `jmp` and the exit. -/
theorem pair_write (hE : SerTop.CalleeEqual) (hN : ssz_encode_value.TraceN)
    (h₁ : SerTop.Setup serialize e₁ m₁ G R₁) (h₂ : SerTop.Setup serialize e₂ m₂ G R₂) (E : SameEnv e₁ e₂)
    (hb₁ : SerTop.Big m₁ G) (hb₂ : SerTop.Big m₂ G)
    (hD : Frame.DescSame (descriptorAt m₁ G.type) (descriptorAt m₂ G.type))
    (hz : scratchSize m₂ G.scratch = scratchSize m₁ G.scratch)
    (agD : ∀ p, descriptorBytes m₁ G.type p → m₁ p = m₂ p) (agV : ∀ p, valueBytes m₁ G.type G.value p → m₁ p = m₂ p)
    {bytes : ByteArray}
    (hbytes₁ : encodeValue (descriptorAt m₁ G.type) m₁ (descriptorAt m₁ G.type).root
      (Ssz.Reference.topSlot (descriptorAt m₁ G.type) G.value) = Ssz.Proofs.Reference.EncodeComposes.verdict true bytes)
    (hwalk₁ : encodeWalk (descriptorAt m₁ G.type) m₁ (descriptorAt m₁ G.type).root
      (Ssz.Reference.topSlot (descriptorAt m₁ G.type) G.value) = bytes)
    (hbytes₂ : encodeValue (descriptorAt m₂ G.type) m₂ (descriptorAt m₂ G.type).root
      (Ssz.Reference.topSlot (descriptorAt m₂ G.type) G.value) = Ssz.Proofs.Reference.EncodeComposes.verdict true bytes)
    (hwalk₂ : encodeWalk (descriptorAt m₂ G.type) m₂ (descriptorAt m₂ G.type).root
      (Ssz.Reference.topSlot (descriptorAt m₂ G.type) G.value) = bytes)
    (hlt : bytes.size ≤ 2 ^ 56) (hfit : bytes.size + 24 ≤ G.outN) (oS : G.out + G.outN < 2 ^ 64)
    {g₁ g₂ : Cpu} (m3₁ : M2 serialize e₁ m₁ G 0xd2 bytes.size g₁) (m3₂ : M2 serialize e₂ m₂ G 0xd2 bytes.size g₂)
    (g13₁ : g₁.regs.get .r13 = nv bytes.size) (g13₂ : g₂.regs.get .r13 = nv bytes.size) :
    FinRes e₁ e₂ g₁ g₂ := by
  have hl : e₁.link = e₂.link := E.link
  have sp : SerTop.SP e₂ = SerTop.SP e₁ := by unfold SerTop.SP; rw [E.rsp]
  have rm₁ := h₁.room
  have rm₂ := h₂.room
  have oF := h₁.outFit
  have o8 := h₁.outN8
  -- the header block and the arguments
  obtain ⟨tr5₁, w₁, P5₁, cw₁, w8₁, w16₁⟩ := Setup'.hdr h₁ hb₁ hlt hfit m3₁ g13₁
  obtain ⟨tr5₂, w₂, P5₂, cw₂, w8₂, w16₂⟩ := Setup'.hdr h₂ hb₂ hlt hfit m3₂ g13₂
  have E5₁ := Setup'.hdr_x h₁ hb₁ hfit m3₁ P5₁
  have E5₂ := Setup'.hdr_x h₂ hb₂ hfit m3₂ P5₂
  have S5 := ssz_subtree_root.sameObs_block (s₁ := g₁) (s₂ := g₂) E E5₁ E5₂ hdr_call_plain (by
    rw [Setup'.hdr_arg_access h₁ m3₁.live, Setup'.hdr_arg_access h₂ m3₂.live, m3₁.r15, m3₂.r15, m3₁.rbx, m3₂.rbx,
      m3₁.rsp, m3₂.rsp, sp])
  -- the writing call
  obtain ⟨tr6₁, f₁, k₁, hk₁, P6₁, cf₁, t6₁, e6₁, l6₁, ex₁, ad₁, en₁⟩ :=
    h₁.call_run_x serCode site2 hb₁ w₁ cw₁ (Or.inr rfl) hE hbytes₁ hwalk₁ (fun _ => rfl) (by omega)
      (fun _ => ⟨by omega, by omega⟩)
  obtain ⟨tr6₂, f₂, k₂, hk₂, P6₂, cf₂, t6₂, e6₂, l6₂, ex₂, ad₂, en₂⟩ :=
    h₂.call_run_x serCode site2 hb₂ w₂ cw₂ (Or.inr rfl) hE hbytes₂ hwalk₂ (fun _ => rfl) (by omega)
      (fun _ => ⟨by omega, by omega⟩)
  have ceE : SameEnv (SerTop.cenv e₁ site2.dc w₁) (SerTop.cenv e₂ site2.dc w₂) :=
    ⟨hl, by rw [h₁.cenv_rsp _ w₁ cw₁, h₂.cenv_rsp _ w₂ cw₂, E.rsp], rfl⟩
  have agr := SerTop.call_agree h₁ h₂ E site2 hb₁ hb₂ (Or.inr rfl) cw₁ cw₂ hD hz agD agV
  have hca : SerTop.cargs m₂ G e₂ = SerTop.cargs m₁ G e₁ := by
    have hsl : SerTop.slN e₂ = SerTop.slN e₁ := by unfold SerTop.slN; rw [E.rsp]
    have hcn : SerTop.curN e₂ = SerTop.curN e₁ := by unfold SerTop.curN; rw [E.rsp]
    show CallSite.EncodeTop.encArgs m₂ G.type G.scratch (SerTop.slN e₂) (SerTop.curN e₂) =
      CallSite.EncodeTop.encArgs m₁ G.type G.scratch (SerTop.slN e₁) (SerTop.curN e₁)
    unfold CallSite.EncodeTop.encArgs
    rw [hsl, hcn, Frame.nodeAddr_same hD, hD.root]
  have SR := hN (SerTop.cenv e₁ site2.dc w₁) (SerTop.cenv e₂ site2.dc w₂) (SerTop.mcOf site2.dc w₁)
    (SerTop.mcOf site2.dc w₂) (SerTop.cargs m₁ G e₁) f₁ f₂ _ _ en₁ (by rw [← hca]; exact en₂) ad₁
    (by rw [← hca]; exact ad₂) ceE agr ex₁ ex₂
  have S6 := call_same_run (s₁ := w₁) (s₂ := w₂) (i₁ := SerTop.callI site2.dc) (i₂ := SerTop.callI site2.dc) SR ceE E
    rfl rfl (h₁.cstack_sub _ w₁ cw₁) (h₂.cstack_sub _ w₂ cw₂)
    (by simp only [SerTop.callI, accessOf_call]; rw [cw₁.rsp, cw₂.rsp, sp])
    (by simp only [callName, SerTop.callI]; rw [cw₁.rip, cw₂.rip, hl])
  have l6 : ((w₁.rip, SerTop.callI site2.dc) :: t6₁).length = ((w₂.rip, SerTop.callI site2.dc) :: t6₂).length := by
    simp [S6.2]
  obtain rfl : tr6₁ = (w₁.rip, SerTop.callI site2.dc) :: t6₁ := e6₁
  obtain rfl : tr6₂ = (w₂.rip, SerTop.callI site2.dc) :: t6₂ := e6₂
  -- `xor` and `jmp`
  have outIn₁ : ∀ p, Within (G.out + 24) bytes.size p → SerTop.W m₁ G p := fun p q =>
    Or.inl (by unfold Within at q ⊢; omega)
  have outIn₂ : ∀ p, Within (G.out + 24) bytes.size p → SerTop.W m₂ G p := fun p q =>
    Or.inl (by unfold Within at q ⊢; omega)
  have sv₁ : Saved e₁ f₁.mem := fun p lo hi => by
    have st := h₁.stack_frame p (by omega) hi
    rw [cf₁.same p (Or.inl (by omega)) (by unfold SerTop.curN Within; omega)
      (fun _ q => h₁.writable_not_stack (outIn₁ p q) st)]
    exact cw₁.saved p lo hi
  have sv₂ : Saved e₂ f₂.mem := fun p lo hi => by
    have st := h₂.stack_frame p (by omega) hi
    rw [cf₂.same p (Or.inl (by omega)) (by unfold SerTop.curN Within; omega)
      (fun _ q => h₂.writable_not_stack (outIn₂ p q) st)]
    exact cw₂.saved p lo hi
  obtain ⟨tr7₁, k₁', P7₁, X₁, -, -⟩ := Setup'.fin2 h₁ cf₁.live cf₁.text cf₁.df cf₁.rip cf₁.rsp sv₁
  obtain ⟨tr7₂, k₂', P7₂, X₂, -, -⟩ := Setup'.fin2 h₂ cf₂.live cf₂.text cf₂.df cf₂.rip cf₂.rsp sv₂
  have E7₁ := Setup'.fin2_x h₁ cf₁.live cf₁.text cf₁.rip P7₁
  have E7₂ := Setup'.fin2_x h₂ cf₂.live cf₂.text cf₂.rip P7₂
  have S7 := ssz_subtree_root.sameObs_block (s₁ := f₁) (s₂ := f₂) E E7₁ E7₂
    (by intro i hi; simp only [List.mem_cons, List.not_mem_nil, or_false] at hi; rcases hi with rfl | rfl <;> rfl)
    (by rw [zj_access, zj_access])
  obtain ⟨y₁, F₁, y₂, F₂, Ry₁, Cy₁, Ry₂, Cy₂, Sy, Ly⟩ := SerTop.tail_same serCode h₁ h₂ E X₁ X₂
  refine ⟨tr5₁ ++ (((w₁.rip, SerTop.callI site2.dc) :: t6₁) ++ (tr7₁ ++ y₁)), F₁,
    tr5₂ ++ (((w₂.rip, SerTop.callI site2.dc) :: t6₂) ++ (tr7₂ ++ y₂)), F₂,
    P5₁.run.append (P6₁.run.append (P7₁.run.append Ry₁)),
    by rw [P5₁.closes, P6₁.closes, P7₁.closes]; exact Cy₁,
    P5₂.run.append (P6₂.run.append (P7₂.run.append Ry₂)),
    by rw [P5₂.closes, P6₂.closes, P7₂.closes]; exact Cy₂,
    SameObs.run_app P5₁.run P5₂.run S5 (SameObs.run_app P6₁.run P6₂.run S6.1
      (SameObs.run_app P7₁.run P7₂.run S7 Sy)), ?_⟩
  simp only [List.length_append, P5₁.len, P5₂.len, P7₁.len, P7₂.len, Ly, l6]

/-- From the states after the measuring call: the size check and what follows. -/
theorem pair_mid (hE : SerTop.CalleeEqual) (hN : ssz_encode_value.TraceN)
    (h₁ : SerTop.Setup serialize e₁ m₁ G R₁) (h₂ : SerTop.Setup serialize e₂ m₂ G R₂) (E : SameEnv e₁ e₂)
    (hb₁ : SerTop.Big m₁ G) (hb₂ : SerTop.Big m₂ G)
    (hD : Frame.DescSame (descriptorAt m₁ G.type) (descriptorAt m₂ G.type))
    (hz : scratchSize m₂ G.scratch = scratchSize m₁ G.scratch)
    (agD : ∀ p, descriptorBytes m₁ G.type p → m₁ p = m₂ p) (agV : ∀ p, valueBytes m₁ G.type G.value p → m₁ p = m₂ p)
    (hR8₁ : ∀ j < 8, R₁ (nv (G.out + j))) (hR8₂ : ∀ j < 8, R₂ (nv (G.out + j)))
    (hNo₁ : G.outN = u64At m₁ G.out) (hNo₂ : G.outN = u64At m₂ G.out)
    {bytes : ByteArray}
    (hbytes₁ : encodeValue (descriptorAt m₁ G.type) m₁ (descriptorAt m₁ G.type).root
      (Ssz.Reference.topSlot (descriptorAt m₁ G.type) G.value) = Ssz.Proofs.Reference.EncodeComposes.verdict true bytes)
    (hwalk₁ : encodeWalk (descriptorAt m₁ G.type) m₁ (descriptorAt m₁ G.type).root
      (Ssz.Reference.topSlot (descriptorAt m₁ G.type) G.value) = bytes)
    (hbytes₂ : encodeValue (descriptorAt m₂ G.type) m₂ (descriptorAt m₂ G.type).root
      (Ssz.Reference.topSlot (descriptorAt m₂ G.type) G.value) = Ssz.Proofs.Reference.EncodeComposes.verdict true bytes)
    (hwalk₂ : encodeWalk (descriptorAt m₂ G.type) m₂ (descriptorAt m₂ G.type).root
      (Ssz.Reference.topSlot (descriptorAt m₂ G.type) G.value) = bytes)
    (hlt : bytes.size ≤ 2 ^ 56) (oS : G.out + G.outN < 2 ^ 64)
    {f₁ f₂ : Cpu} (m2₁ : M2 serialize e₁ m₁ G 0xc4 bytes.size f₁) (m2₂ : M2 serialize e₂ m₂ G 0xc4 bytes.size f₂) :
    FinRes e₁ e₂ f₁ f₂ := by
  have sp : SerTop.SP e₂ = SerTop.SP e₁ := by unfold SerTop.SP; rw [E.rsp]
  have rm₁ := h₁.room
  have rm₂ := h₂.room
  rcases Setup'.mid h₁ hb₁ hR8₁ hNo₁ hlt m2₁ with ⟨big₁, tr4₁, g₁, p4₁, gl₁, gp₁, gs₁, gd₁, gm₁, gt₁⟩ |
      ⟨fit₁, tr4₁, g₁, p4₁, m3₁, g13₁⟩ <;>
    rcases Setup'.mid h₂ hb₂ hR8₂ hNo₂ hlt m2₂ with ⟨big₂, tr4₂, g₂, p4₂, gl₂, gp₂, gs₂, gd₂, gm₂, gt₂⟩ |
      ⟨fit₂, tr4₂, g₂, p4₂, m3₂, g13₂⟩
  · -- the output buffer is too small
    have E4₁ := Setup'.mid_x h₁ m2₁ p4₁
    have E4₂ := Setup'.mid_x h₂ m2₂ p4₂
    have S4 := ssz_subtree_root.sameObs_block (s₁ := f₁) (s₂ := f₂) E E4₁ E4₂ mid_call_plain (by
      rw [mid_ja_access f₁ m2₁.live, mid_ja_access f₂ m2₂.live, m2₁.rsp, m2₂.rsp, m2₁.r15, m2₂.r15, sp])
    obtain ⟨tr5₁, k₁, P5₁, X₁, -, -⟩ := Setup'.err_at h₁ gl₁ gt₁ gd₁ gp₁ gs₁ (by rw [gm₁]; exact m2₁.saved)
    obtain ⟨tr5₂, k₂, P5₂, X₂, -, -⟩ := Setup'.err_at h₂ gl₂ gt₂ gd₂ gp₂ gs₂ (by rw [gm₂]; exact m2₂.saved)
    have E5₁ := Setup'.err_at_x h₁ gl₁ gt₁ gp₁ P5₁
    have E5₂ := Setup'.err_at_x h₂ gl₂ gt₂ gp₂ P5₂
    have S5 := ssz_subtree_root.sameObs_block (s₁ := g₁) (s₂ := g₂) E E5₁ E5₂
      (fun i hi => by simp at hi; subst hi; rfl) (by simp [observe, accessList, movE, accessOf_movImmD])
    obtain ⟨y₁, F₁, y₂, F₂, Ry₁, Cy₁, Ry₂, Cy₂, Sy, Ly⟩ := SerTop.tail_same serCode h₁ h₂ E X₁ X₂
    refine ⟨tr4₁ ++ (tr5₁ ++ y₁), F₁, tr4₂ ++ (tr5₂ ++ y₂), F₂, p4₁.run.append (P5₁.run.append Ry₁),
      by rw [p4₁.closes, P5₁.closes]; exact Cy₁, p4₂.run.append (P5₂.run.append Ry₂),
      by rw [p4₂.closes, P5₂.closes]; exact Cy₂,
      SameObs.run_app p4₁.run p4₂.run S4 (SameObs.run_app P5₁.run P5₂.run S5 Sy), ?_⟩
    simp only [List.length_append, p4₁.len, p4₂.len, P5₁.len, P5₂.len, Ly]
  · omega
  · omega
  · -- the writing branch
    have E4₁ := Setup'.mid_x h₁ m2₁ p4₁
    have E4₂ := Setup'.mid_x h₂ m2₂ p4₂
    have S4 := ssz_subtree_root.sameObs_block (s₁ := f₁) (s₂ := f₂) E E4₁ E4₂ mid_call_plain (by
      rw [mid_ja_access f₁ m2₁.live, mid_ja_access f₂ m2₂.live, m2₁.rsp, m2₂.rsp, m2₁.r15, m2₂.r15, sp])
    obtain ⟨y₁, F₁, y₂, F₂, Ry₁, Cy₁, Ry₂, Cy₂, Sy, Ly⟩ := pair_write hE hN h₁ h₂ E hb₁ hb₂ hD hz agD agV hbytes₁ hwalk₁
      hbytes₂ hwalk₂ hlt (by omega) oS m3₁ m3₂ g13₁ g13₂
    refine ⟨tr4₁ ++ y₁, F₁, tr4₂ ++ y₂, F₂, p4₁.run.append Ry₁, by rw [p4₁.closes]; exact Cy₁,
      p4₂.run.append Ry₂, by rw [p4₂.closes]; exact Cy₂, SameObs.run_app p4₁.run p4₂.run S4 Sy, ?_⟩
    simp only [List.length_append, p4₁.len, p4₂.len, Ly]

end

/-- The two whole runs of `ssz_serialize` up to and with `ret`. -/
theorem pair (hE : SerTop.CalleeEqual) (hN : ssz_encode_value.TraceN) {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (h₁ : SerTop.Setup serialize e₁ m₁ (toG m₁ a) (readable m₁ a))
    (h₂ : SerTop.Setup serialize e₂ m₂ (toG m₂ a) (readable m₂ a)) (E : SameEnv e₁ e₂)
    (ag : ∀ p, readable m₁ a p → m₁ p = m₂ p) (oS : a.serialized + outSize m₁ a < 2 ^ 64) :
    ∃ T₁ F₁ T₂ F₂, Ssz.X86_64.Run e₁.link e₁.cpu T₁ F₁ ∧ closes 0 T₁ = true ∧
      Ssz.X86_64.Run e₂.link e₂.cpu T₂ F₂ ∧ closes 0 T₂ = true ∧
      SameObs e₁ e₂ (observe e₁.cpu (T₁.map Prod.snd)) (observe e₂.cpu (T₂.map Prod.snd)) ∧
      T₁.length = T₂.length := by
  have agD : ∀ p, descriptorBytes m₁ a.type p → m₁ p = m₂ p := fun p hp => ag p (Or.inl hp)
  have agV : ∀ p, valueBytes m₁ a.type a.value p → m₁ p = m₂ p := fun p hp => ag p (Or.inr (Or.inl hp))
  have agS : ∀ p, Within a.scratch 8 p → m₁ p = m₂ p := fun p hp => ag p (Or.inr (Or.inr (Or.inl hp)))
  have agO : ∀ p, Within a.serialized 8 p → m₁ p = m₂ p := fun p hp => ag p (Or.inr (Or.inr (Or.inr hp)))
  have hout : outSize m₂ a = outSize m₁ a := by
    have of := h₁.outFit
    have o8 := h₁.outN8
    show u64At m₂ a.serialized = u64At m₁ a.serialized
    exact Frame.u64At_same (Frame.sameBytes_of_agree (fun p hp => (agO p hp).symm)
      (by simp only [toG] at of o8; omega))
  have hG : toG m₂ a = toG m₁ a := by unfold toG; rw [hout]
  have h₂' : SerTop.Setup serialize e₂ m₂ (toG m₁ a) (readable m₂ a) := by rw [← hG]; exact h₂
  clear h₂
  have hl : e₁.link = e₂.link := E.link
  have sp : SerTop.SP e₂ = SerTop.SP e₁ := by unfold SerTop.SP; rw [E.rsp]
  have hD := SerTop.descSame' h₁ agD
  have hR := SerTop.rootAddr_same' h₁ agD
  have hrn := SerTop.rootNode_same' h₁ agD
  have hz := SerTop.scratchSize_same' h₁ agD agS
  have rm₁ := h₁.room
  have rm₂ := h₂'.room
  -- the head
  obtain ⟨tr0₁, u₁, P0₁, M₁, acc0₁, c0₁⟩ := h₁.head_x serCode
  obtain ⟨tr0₂, u₂, P0₂, M₂, acc0₂, c0₂⟩ := h₂'.head_x serCode
  have S0 : SameObs e₁ e₂ (observe e₁.cpu (tr0₁.map Prod.snd)) (observe e₂.cpu (tr0₂.map Prod.snd)) :=
    SameObs.of_access E (by
      rw [acc0₁, acc0₂, enter_access e₁.cpu h₁.adm.live, enter_access e₂.cpu h₂'.adm.live, E.rsp, hR]) (by rw [c0₁, c0₂])
  by_cases hs : scratchSize m₁ (toG m₁ a).scratch < (rootNode m₁ (toG m₁ a).type).scratch
  · -- BUFFER_TOO_SMALL
    have hs₂ : scratchSize m₂ (toG m₁ a).scratch < (rootNode m₂ (toG m₁ a).type).scratch := by rw [hz, hrn]; exact hs
    rw [if_pos hs] at M₁
    rw [if_pos hs₂] at M₂
    obtain ⟨tr1₁, g₁, P1₁, X₁, -, E1₁⟩ := h₁.err_x serCode M₁
    obtain ⟨tr1₂, g₂, P1₂, X₂, -, E1₂⟩ := h₂'.err_x serCode M₂
    have S1 := ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E E1₁ E1₂
      (fun i hi => by simp at hi; subst hi; rfl) (by simp [observe, accessList, movE, accessOf_movImmD])
    obtain ⟨y₁, F₁, y₂, F₂, Ry₁, Cy₁, Ry₂, Cy₂, Sy, Ly⟩ := SerTop.tail_same serCode h₁ h₂' E X₁ X₂
    refine ⟨tr0₁ ++ (tr1₁ ++ y₁), F₁, tr0₂ ++ (tr1₂ ++ y₂), F₂,
      P0₁.run.append (P1₁.run.append Ry₁), by rw [P0₁.closes, P1₁.closes]; exact Cy₁,
      P0₂.run.append (P1₂.run.append Ry₂), by rw [P0₂.closes, P1₂.closes]; exact Cy₂,
      SameObs.run_app P0₁.run P0₂.run S0 (SameObs.run_app P1₁.run P1₂.run S1 Sy), ?_⟩
    simp only [List.length_append, P0₁.len, P0₂.len, P1₁.len, P1₂.len, Ly]
  · have hb₁ : SerTop.Big m₁ (toG m₁ a) := hs
    have hb₂ : SerTop.Big m₂ (toG m₁ a) := by show ¬_; rw [hz, hrn]; exact hs
    rw [if_neg hs] at M₁
    rw [if_neg (show ¬scratchSize m₂ (toG m₁ a).scratch < (rootNode m₂ (toG m₁ a).type).scratch from hb₂)] at M₂
    -- SETUP_CTX
    obtain ⟨tr1₁, v₁, P1₁, C₁, E1₁⟩ := h₁.ctx_x serCode M₁ hb₁
    obtain ⟨tr1₂, v₂, P1₂, C₂, E1₂⟩ := h₂'.ctx_x serCode M₂ hb₂
    have S1 := ssz_subtree_root.sameObs_block (s₁ := u₁) (s₂ := u₂) E E1₁ E1₂
      (fun i hi => (SerTop.ctx_plain _ i hi).2) (by
        rw [SerTop.ctx_access u₁ M₁.live, SerTop.ctx_access u₂ M₂.live, M₁.rbp, M₂.rbp, M₁.rdi, M₂.rdi])
    -- TOP_SLOT, the cursor word and the arguments
    obtain ⟨tr2₁, w₁, P2₁, A₁, E2₁, acc2₁⟩ := h₁.call_x serCode C₁ hb₁
    obtain ⟨tr2₂, w₂, P2₂, A₂, E2₂, acc2₂⟩ := h₂'.call_x serCode C₂ hb₂
    rw [E2₁] at acc2₁
    rw [E2₂] at acc2₂
    have S2 := ssz_subtree_root.sameObs_block (s₁ := v₁) (s₂ := v₂) E E2₁ E2₂ SerTop.call_plain (by
      rw [acc2₁, acc2₂, slot_access v₁ C₁.live, slot_access v₂ C₂.live, C₁.rsp, C₂.rsp, C₁.r12, C₂.r12, sp, hR])
    -- the verdict of the walk is the same
    obtain ⟨bytes₁, ok₁, hbytes₁, hwalk₁, hwc₁, hext₁⟩ :=
      CallSite.EncodeTop.top_enc m₁ a.type a.value h₁.typed.1 h₁.typed.2
    obtain ⟨bytes₂, ok₂, hbytes₂, hwalk₂, hwc₂, hext₂⟩ :=
      CallSite.EncodeTop.top_enc m₂ a.type a.value h₂'.typed.1 h₂'.typed.2
    have hv : EncodeComposes.verdict ok₂ bytes₂ = EncodeComposes.verdict ok₁ bytes₁ := by
      obtain ⟨x, hx⟩ := h₁.typed.2
      have hw : encodeWalkC (descriptorAt m₂ a.type) m₂ (descriptorAt m₂ a.type).root
          (Ssz.Reference.topSlot (descriptorAt m₂ a.type) a.value) =
          encodeWalkC (descriptorAt m₁ a.type) m₁ (descriptorAt m₁ a.type).root
          (Ssz.Reference.topSlot (descriptorAt m₁ a.type) a.value) :=
        Frame.encodeWalkC_top_frame (m := m₁) (m' := m₂) h₁.typed.1 hx
          (fun p hp => (agD p hp).symm) (fun p hp => (agV p hp).symm)
      rw [hwc₂, hwc₁] at hw; exact hw
    have hok : ok₂ = ok₁ := by
      cases ok₁ <;> cases ok₂ <;> first | rfl | (simp [EncodeComposes.verdict] at hv)
    subst hok
    have hlt₁ : bytes₁.size ≤ 2 ^ 56 := by
      have hv : a.value + valueExtent m₁ a.type a.value ≤ 2 ^ 56 := h₁.vend
      omega
    have hlt₂ : bytes₂.size ≤ 2 ^ 56 := by
      have hv : a.value + valueExtent m₂ a.type a.value ≤ 2 ^ 56 := h₂'.vend
      omega
    -- the measuring call
    obtain ⟨tr3₁, f₁, k₁, hk₁, P3₁, cf₁, t3₁, e3₁, l3₁, ex₁, ad₁, en₁⟩ :=
      h₁.call_run_x serCode serCode.call hb₁ w₁ A₁ (Or.inl rfl) hE hbytes₁ hwalk₁
        (fun h1 => absurd h1 (by decide)) (by omega) (fun h1 => absurd h1 (by decide))
    obtain ⟨tr3₂, f₂, k₂, hk₂, P3₂, cf₂, t3₂, e3₂, l3₂, ex₂, ad₂, en₂⟩ :=
      h₂'.call_run_x serCode serCode.call hb₂ w₂ A₂ (Or.inl rfl) hE hbytes₂ hwalk₂
        (fun h1 => absurd h1 (by decide)) (by omega) (fun h1 => absurd h1 (by decide))
    have ceE : SameEnv (SerTop.cenv e₁ serCode.call.dc w₁) (SerTop.cenv e₂ serCode.call.dc w₂) :=
      ⟨hl, by rw [h₁.cenv_rsp _ w₁ A₁, h₂'.cenv_rsp _ w₂ A₂, E.rsp], rfl⟩
    have agr := SerTop.call_agree h₁ h₂' E serCode.call hb₁ hb₂ (Or.inl rfl) A₁ A₂ hD hz agD agV
    have hca : SerTop.cargs m₂ (toG m₁ a) e₂ = SerTop.cargs m₁ (toG m₁ a) e₁ := by
      have hsl : SerTop.slN e₂ = SerTop.slN e₁ := by unfold SerTop.slN; rw [E.rsp]
      have hcn : SerTop.curN e₂ = SerTop.curN e₁ := by unfold SerTop.curN; rw [E.rsp]
      show CallSite.EncodeTop.encArgs m₂ a.type a.scratch (SerTop.slN e₂) (SerTop.curN e₂) =
        CallSite.EncodeTop.encArgs m₁ a.type a.scratch (SerTop.slN e₁) (SerTop.curN e₁)
      unfold CallSite.EncodeTop.encArgs
      have hD' : Frame.DescSame (descriptorAt m₁ a.type) (descriptorAt m₂ a.type) := hD
      rw [hsl, hcn, Frame.nodeAddr_same hD', hD'.root]
    have SR := hN (SerTop.cenv e₁ serCode.call.dc w₁) (SerTop.cenv e₂ serCode.call.dc w₂)
      (SerTop.mcOf serCode.call.dc w₁) (SerTop.mcOf serCode.call.dc w₂) (SerTop.cargs m₁ (toG m₁ a) e₁)
      f₁ f₂ _ _ en₁ (by rw [← hca]; exact en₂) ad₁ (by rw [← hca]; exact ad₂) ceE agr ex₁ ex₂
    have S3 := call_same_run (s₁ := w₁) (s₂ := w₂) (i₁ := SerTop.callI serCode.call.dc)
      (i₂ := SerTop.callI serCode.call.dc) SR ceE E rfl rfl (h₁.cstack_sub _ w₁ A₁) (h₂'.cstack_sub _ w₂ A₂)
      (by simp only [SerTop.callI, accessOf_call]; rw [A₁.rsp, A₂.rsp, sp])
      (by simp only [callName, SerTop.callI]; rw [A₁.rip, A₂.rip, hl])
    have l3 : ((w₁.rip, SerTop.callI serCode.call.dc) :: t3₁).length =
        ((w₂.rip, SerTop.callI serCode.call.dc) :: t3₂).length := by simp [S3.2]
    obtain rfl : tr3₁ = (w₁.rip, SerTop.callI serCode.call.dc) :: t3₁ := e3₁
    obtain rfl : tr3₂ = (w₂.rip, SerTop.callI serCode.call.dc) :: t3₂ := e3₂
    -- `test` and `jne`
    obtain ⟨tr4₁, g₁, P4₁, gl₁, gm₁, gr₁, gd₁, gz₁, gnz₁, E4₁⟩ :=
      h₁.chk_x serCode cf₁.live cf₁.text cf₁.df cf₁.rip cf₁.rsp
    obtain ⟨tr4₂, g₂, P4₂, gl₂, gm₂, gr₂, gd₂, gz₂, gnz₂, E4₂⟩ :=
      h₂'.chk_x serCode cf₂.live cf₂.text cf₂.df cf₂.rip cf₂.rsp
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
      obtain rfl : bytes₂ = bytes₁ := by simpa [EncodeComposes.verdict] using hv
      have ax0₁ : f₁.regs.get .rax = 0 := by
        have := cf₁.status
        rw [if_pos rfl] at this
        exact BitVec.eq_of_toNat_eq (by rw [this]; rfl)
      have ax0₂ : f₂.regs.get .rax = 0 := by
        have := cf₂.status
        rw [if_pos rfl] at this
        exact BitVec.eq_of_toNat_eq (by rw [this]; rfl)
      have m2₁ := (Setup'.after1 h₁ hb₁ A₁ cf₁).shift gl₁ gm₁ gr₁ gd₁ (gz₁ ax0₁)
      have m2₂ := (Setup'.after1 h₂' hb₂ A₂ cf₂).shift gl₂ gm₂ gr₂ gd₂ (gz₂ ax0₂)
      have hR8₁ : ∀ j < 8, readable m₁ a (nv ((toG m₁ a).out + j)) := fun j hj =>
        Or.inr (Or.inr (Or.inr (SerTop.within_nv (show a.serialized + 8 ≤ 2 ^ 64 by
          have := h₁.outN8; have := h₁.outFit; simp only [toG] at *; omega) hj)))
      have hR8₂ : ∀ j < 8, readable m₂ a (nv ((toG m₁ a).out + j)) := fun j hj =>
        Or.inr (Or.inr (Or.inr (SerTop.within_nv (show a.serialized + 8 ≤ 2 ^ 64 by
          have := h₁.outN8; have := h₁.outFit; simp only [toG] at *; omega) hj)))
      have hNo₂ : (toG m₁ a).outN = u64At m₂ (toG m₁ a).out := by
        show outSize m₁ a = u64At m₂ a.serialized
        rw [← hout]; rfl
      obtain ⟨y₁, F₁, y₂, F₂, Ry₁, Cy₁, Ry₂, Cy₂, Sy, Ly⟩ := pair_mid hE hN h₁ h₂' E hb₁ hb₂ hD hz agD agV hR8₁ hR8₂ rfl hNo₂
        hbytes₁ hwalk₁ hbytes₂ hwalk₂ hlt₁ oS m2₁ m2₂
      refine ⟨tr0₁ ++ (tr1₁ ++ (tr2₁ ++ (((w₁.rip, SerTop.callI serCode.call.dc) :: t3₁) ++ (tr4₁ ++ y₁)))), F₁,
        tr0₂ ++ (tr1₂ ++ (tr2₂ ++ (((w₂.rip, SerTop.callI serCode.call.dc) :: t3₂) ++ (tr4₂ ++ y₂)))), F₂,
        P0₁.run.append (P1₁.run.append (P2₁.run.append (P3₁.run.append (P4₁.run.append Ry₁)))),
        by rw [P0₁.closes, P1₁.closes, P2₁.closes, P3₁.closes, P4₁.closes]; exact Cy₁,
        P0₂.run.append (P1₂.run.append (P2₂.run.append (P3₂.run.append (P4₂.run.append Ry₂)))),
        by rw [P0₂.closes, P1₂.closes, P2₂.closes, P3₂.closes, P4₂.closes]; exact Cy₂,
        SameObs.run_app P0₁.run P0₂.run S0 (SameObs.run_app P1₁.run P1₂.run S1 (SameObs.run_app P2₁.run P2₂.run S2
          (SameObs.run_app P3₁.run P3₂.run S3.1 (SameObs.run_app P4₁.run P4₂.run S4 Sy)))), ?_⟩
      simp only [List.length_append, P0₁.len, P0₂.len, P1₁.len, P1₂.len, P2₁.len, P2₂.len, P4₁.len, P4₂.len,
        Ly, l3]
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
      have X₁ : SerTop.Exit serialize e₁ (serCode.jE + 5) g₁ :=
        ⟨gl₁, by rw [gm₁]; exact cf₁.text, gd₁, gnz₁ axn₁, by rw [gr₁]; exact cf₁.rsp, by rw [gm₁]; exact svf₁⟩
      have X₂ : SerTop.Exit serialize e₂ (serCode.jE + 5) g₂ :=
        ⟨gl₂, by rw [gm₂]; exact cf₂.text, gd₂, gnz₂ axn₂, by rw [gr₂]; exact cf₂.rsp, by rw [gm₂]; exact svf₂⟩
      obtain ⟨y₁, F₁, y₂, F₂, Ry₁, Cy₁, Ry₂, Cy₂, Sy, Ly⟩ := SerTop.tail_same serCode h₁ h₂' E X₁ X₂
      refine ⟨tr0₁ ++ (tr1₁ ++ (tr2₁ ++ (((w₁.rip, SerTop.callI serCode.call.dc) :: t3₁) ++ (tr4₁ ++ y₁)))), F₁,
        tr0₂ ++ (tr1₂ ++ (tr2₂ ++ (((w₂.rip, SerTop.callI serCode.call.dc) :: t3₂) ++ (tr4₂ ++ y₂)))), F₂,
        P0₁.run.append (P1₁.run.append (P2₁.run.append (P3₁.run.append (P4₁.run.append Ry₁)))),
        by rw [P0₁.closes, P1₁.closes, P2₁.closes, P3₁.closes, P4₁.closes]; exact Cy₁,
        P0₂.run.append (P1₂.run.append (P2₂.run.append (P3₂.run.append (P4₂.run.append Ry₂)))),
        by rw [P0₂.closes, P1₂.closes, P2₂.closes, P3₂.closes, P4₂.closes]; exact Cy₂,
        SameObs.run_app P0₁.run P0₂.run S0 (SameObs.run_app P1₁.run P1₂.run S1 (SameObs.run_app P2₁.run P2₂.run S2
          (SameObs.run_app P3₁.run P3₂.run S3.1 (SameObs.run_app P4₁.run P4₂.run S4 Sy)))), ?_⟩
      simp only [List.length_append, P0₁.len, P0₂.len, P1₁.len, P1₂.len, P2₁.len, P2₂.len, P4₁.len, P4₂.len,
        Ly, l3]

/-- **`ssz_serialize` on x86-64: public trace** from the callee's `equal` and narrow trace statement. -/
theorem public_trace_of_callee (hE : SerTop.CalleeEqual) (hN : ssz_encode_value.TraceN) :
    Ssz.Contract.Serialize.spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ same agree ex₁ ex₂
  have E := SameEnv.of_public same
  have h₁ := setup_of ent₁ adm₁
  have h₂ := setup_of ent₂ adm₂
  obtain ⟨T₁, F₁, T₂, F₂, R₁, C₁, R₂, C₂, S, L⟩ :=
    pair hE hN h₁ h₂ E (fun p hp => agree p hp id) ent₁.2.2.2.2.1
  obtain ⟨t₁, run₁, cl₁, rfl⟩ := ex₁
  obtain ⟨t₂, run₂, cl₂, rfl⟩ := ex₂
  obtain ⟨rfl, rfl⟩ := finished_unique run₁ cl₁ R₁ C₁
  obtain ⟨rfl, rfl⟩ := finished_unique run₂ cl₂ R₂ C₂
  exact sameRun_of_obs S L

end Ssz.X86_64.ssz_serialize
