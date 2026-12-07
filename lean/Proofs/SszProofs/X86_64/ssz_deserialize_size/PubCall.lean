import SszProofs.X86_64.ssz_deserialize_size.PubBase
import SszProofs.X86_64.ssz_deserialize_size.CallD
import SszProofs.X86_64.MerkleRecPub3

/-! The public bytes at a top measurement call of `ssz_decode_value`. -/
namespace Ssz.X86_64.DeSer

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.DeserializeSize Ssz.Contract.L0 MerkleRec
open Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite.DecodeTop (TopSetup topArgs top_nums deSlot deState)
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.ssz_hash_tree_root (u64_of_read)

private abbrev DecodeArgs := Ssz.Contract.DecodeValue.Args

/-- The top measurement call reads the input cursor's second word only for a placed root. -/
def decodePublicBytes (m : Bytes) (a : DecodeArgs) (p : Address) : Prop :=
  descriptorBytes m a.desc p ∨ Within a.ctx 32 p ∨ Within a.slot 32 p ∨ Within a.cursor 8 p ∨
    ((Ssz.Contract.DecodeValue.slotRef m a).form = formPlace ∧ Within (a.cursor + 8) 8 p) ∨
    Within (Ssz.Contract.DecodeValue.pos m a)
      (Ssz.Contract.DecodeValue.endAddr m a - Ssz.Contract.DecodeValue.pos m a) p

/-- The bounded trace theorem needed when the caller asks the decoder to measure a root. -/
def DecodeMeasureTrace : Prop :=
  ∀ (e₁ e₂ : Env) (m₁ m₂ : Bytes) (a : DecodeArgs) (f₁ f₂ : Cpu)
    (r₁ r₂ : Ssz.Contract.Run),
    Ssz.Contract.DecodeValue.entry m₁ a → Ssz.Contract.DecodeValue.entry m₂ a →
    bmachine.admissible e₁ m₁ a → bmachine.admissible e₂ m₂ a →
    ctxWrite m₁ a.ctx = 0 → ctxWrite m₂ a.ctx = 0 → SameEnv e₁ e₂ →
    (∀ p, decodePublicBytes m₁ a p → m₁ p = m₂ p) →
    Exec e₁ f₁ r₁ → Exec e₂ f₂ r₂ → MerkleRec.SameRun r₁ r₂

theorem callee_args_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (E : SameEnv e₁ e₂) (A : InputsAgree m₁ m₂ a) (hv : DescriptorValid m₁ a.type) :
    cargs m₂ a e₂ = cargs m₁ a e₁ := by
  have nd := A.rootAddr hv
  unfold rootAddr at nd
  unfold cargs topArgs slN curN
  rw [← E.rsp, nd]

/-- The top-entry public bytes lie in the caller's descriptor, initialized words, and
serialized payload. The last cursor word is absent for the variable-size root. -/
theorem decodePublicBytes_top {m mc : Bytes} {d ctx sl c start count nx : Nat}
    (S : TopSetup m mc d ctx sl c start count 0 nx) (p : Address)
    (hp : decodePublicBytes mc (topArgs m d ctx sl c 0) p) :
    descriptorBytes m d p ∨ Within ctx 32 p ∨ Within sl 32 p ∨ Within c 8 p ∨
      ((nodeRec (descriptorAt m d) (descriptorAt m d).root).sszSize ≠ 0 ∧ Within (c + 8) 8 p) ∨
      Within start count p := by
  obtain ⟨dSame, _, slRef, _, pos, _, endAddr⟩ := top_nums (room := 0) S
  rcases hp with hd | hctx | hsl | hpos | ⟨hform, hnext⟩ | hser
  · left
    change Within d (descriptorAt mc d).size p at hd
    rw [dSame.size] at hd
    exact hd
  · exact Or.inr (Or.inl hctx)
  · exact Or.inr (Or.inr (Or.inl hsl))
  · exact Or.inr (Or.inr (Or.inr (Or.inl hpos)))
  · right; right; right; right; left
    refine ⟨?_, hnext⟩
    rw [slRef] at hform
    unfold deSlot at hform
    split at hform
    · assumption
    · exact absurd hform (by decide)
  · right; right; right; right; right
    rw [pos, endAddr] at hser
    rwa [Nat.add_sub_cancel_left] at hser

private theorem word_agree {M₁ M₂ : Mem} {x : Nat} (fit : x + 8 ≤ 2 ^ 64)
    (eq : M₁.readSize .q (nv x) = M₂.readSize .q (nv x)) {p : Address} (hp : Within x 8 p) :
    M₁.read p = M₂.read p := by
  unfold Within at hp
  have addr : p = nv x + BitVec.ofNat 64 (p.toNat - x) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    omega
  rw [addr]
  exact read_of_load eq _ (by omega)

/-- The two callee memories agree on every byte used by top measurement. -/
theorem measure_calls_agree {r : Routine} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    (A : InputsAgree m₁ m₂ a) (hp : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    {X₁ X₂ : Address → Prop} {j form nx₁ nx₂ : Nat} (S : DecSite r j)
    (hb₁ : Big m₁ a) (hb₂ : Big m₂ a)
    {w₁ w₂ : Cpu} (c₁ : AtCall r e₁ m₁ a 0 X₁ 0 j form w₁)
    (c₂ : AtCall r e₂ m₂ a 0 X₂ 0 j form w₂)
    (T₁ : TopSetup m₁ (mcD S.dc w₁) a.type (a.scratch + 96) (slN e₁) (curN e₁)
      (startOf m₁ a) (countOf m₁ a) 0 nx₁)
    (T₂ : TopSetup m₂ (mcD S.dc w₂) a.type (a.scratch + 96) (slN e₂) (curN e₂)
      (startOf m₂ a) (countOf m₂ a) 0 nx₂) :
    ∀ p, decodePublicBytes (mcD S.dc w₁) (cargs m₁ a e₁) p → mcD S.dc w₁ p = mcD S.dc w₂ p := by
  let M₁ := (X86.step (callI S.dc) w₁).mem
  let M₂ := (X86.step (callI S.dc) w₂).mem
  have sl : slN e₂ = slN e₁ := by unfold slN; rw [E.rsp]
  have cur : curN e₂ = curN e₁ := by unfold curN; rw [E.rsp]
  have desc := descSame_of_agree h₁.desc_valid A.descriptor
  have node := A.rootNode h₁.desc_valid
  have dc := h₁.nodeRec_root
  have rm := h₁.room
  obtain ⟨min₁, sf₁, _⟩ := h₁.scr_big hb₁
  obtain ⟨min₂, sf₂, _⟩ := h₂.scr_big hb₂
  have cx₁ : CtxWords e₁ m₁ a 0 M₁ := h₁.mc_ctx S hb₁ w₁ c₁
  have cx₂ : CtxWords e₂ m₂ a 0 M₂ := h₂.mc_ctx S hb₂ w₂ c₂
  have ctxEndEq : M₁.readSize .q (nv (a.scratch + 120)) = M₂.readSize .q (nv (a.scratch + 120)) := by
    change (X86.step (callI S.dc) w₁).mem.readSize .q _ = (X86.step (callI S.dc) w₂).mem.readSize .q _
    rw [h₁.mc_scr S hb₁ w₁ c₁ _ (by omega) (by omega),
      h₂.mc_scr S hb₂ w₂ c₂ _ (by omega) (by omega), c₁.words.fin, c₂.words.fin, A.start, A.count]
  have frame (k : Nat) (hk : k ≤ 40)
      (eq : w₁.mem.readSize .q (SP e₁ + BitVec.ofNat 64 k) =
        w₂.mem.readSize .q (SP e₂ + BitVec.ofNat 64 k)) :
      M₁.readSize .q (nv (slN e₁ + k)) = M₂.readSize .q (nv (slN e₁ + k)) := by
    change w₁.mem.readSize .q (nv (slN e₁) + BitVec.ofNat 64 k) =
      w₂.mem.readSize .q (nv (slN e₂) + BitVec.ofNat 64 k) at eq
    rw [nv_nv (slN e₁) k, nv_nv (slN e₂) k] at eq
    calc
      _ = w₁.mem.readSize .q (nv (slN e₁ + k)) := h₁.mc_frame S w₁ c₁ k hk
      _ = w₂.mem.readSize .q (nv (slN e₂ + k)) := eq
      _ = M₂.readSize .q (nv (slN e₂ + k)) := (h₂.mc_frame S w₂ c₂ k hk).symm
      _ = _ := by rw [sl]
  have slotFit : slN e₁ + 48 ≤ 2 ^ 64 := by unfold slN; omega
  have cur' : curN e₁ = slN e₁ + 32 := by unfold curN slN; omega
  intro p h
  change M₁.read p = M₂.read p
  rcases decodePublicBytes_top T₁ p h with hd | hc | hs | hpos | ⟨hfixed, hnext⟩ | he
  · change mcD S.dc w₁ p = mcD S.dc w₂ p
    rw [T₁.desc p hd, T₂.desc p (by
      change Within a.type (descriptorAt m₂ a.type).size p
      rw [desc.size]
      exact hd)]
    exact hp p (Or.inl hd)
  · unfold Within at hc
    by_cases ha : p.toNat < a.scratch + 104
    · exact word_agree (x := a.scratch + 96) (by omega)
        (by rw [cx₁.nodes, cx₂.nodes, desc.nodesOffset]) (by unfold Within; omega)
    · by_cases ha' : p.toNat < a.scratch + 112
      · exact word_agree (x := a.scratch + 104) (by omega)
          (by rw [cx₁.fields, cx₂.fields, desc.fieldsOffset]) (by unfold Within; omega)
      · by_cases ha'' : p.toNat < a.scratch + 120
        · exact word_agree (x := a.scratch + 112) (by omega)
            (by rw [cx₁.write, cx₂.write]) (by unfold Within; omega)
        · exact word_agree (x := a.scratch + 120) (by omega) ctxEndEq (by unfold Within; omega)
  · unfold Within at hs
    by_cases ha : p.toNat < slN e₁ + 8
    · refine word_agree (x := slN e₁ + 0) (by omega) (frame 0 (by decide) ?_) (by unfold Within; omega)
      change w₁.mem.readSize .q (SP e₁ + 0) = w₂.mem.readSize .q (SP e₂ + 0)
      have z (x : Val) : x + (0 : Val) = x := BitVec.add_zero x
      rw [z (SP e₁), z (SP e₂)]
      exact c₁.words.p.trans c₂.words.p.symm
    · by_cases ha' : p.toNat < slN e₁ + 16
      · exact word_agree (x := slN e₁ + 8) (by omega)
          (frame 8 (by decide) (c₁.words.b.trans c₂.words.b.symm)) (by unfold Within; omega)
      · by_cases ha'' : p.toNat < slN e₁ + 24
        · exact word_agree (x := slN e₁ + 16) (by omega)
            (frame 16 (by decide) (c₁.formW.trans c₂.formW.symm)) (by unfold Within; omega)
        · exact word_agree (x := slN e₁ + 24) (by omega)
            (frame 24 (by decide) (c₁.words.scope.trans (by
              have eq := c₂.words.scope.symm
              rw [A.count] at eq
              exact eq))) (by unfold Within; omega)
  · rw [cur'] at hpos
    exact word_agree (x := slN e₁ + 32) (by omega)
      (frame 32 (by decide) (c₁.words.pos.trans (by
        have eq := c₂.words.pos.symm
        rw [A.start] at eq
        exact eq))) hpos
  · rw [dc] at hfixed
    have hfixed₂ : (rootNode m₂ a.type).sszSize ≠ 0 := by rwa [node]
    rw [cur', show slN e₁ + 32 + 8 = slN e₁ + 40 by omega] at hnext
    exact word_agree (x := slN e₁ + 40) (by omega)
      (frame 40 (by decide) ((c₁.nextW hfixed).trans (by
        have eq := (c₂.nextW hfixed₂).symm
        rw [node] at eq
        exact eq))) hnext
  · change mcD S.dc w₁ p = mcD S.dc w₂ p
    rw [T₁.enc p he, T₂.enc p (by rw [A.start, A.count]; exact he)]
    exact hp p (Or.inr (Or.inr (Or.inl he)))

section
open Ssz.Proofs.Reference.CallSite.Measure (levelsOf)

private theorem top_bound_same {m₁ m₂ mc₁ mc₂ : Bytes} {d ctx sl c start₁ start₂ count₁ count₂ nx₁ nx₂ : Nat}
    (T₁ : TopSetup m₁ mc₁ d ctx sl c start₁ count₁ 0 nx₁)
    (T₂ : TopSetup m₂ mc₂ d ctx sl c start₂ count₂ 0 nx₂)
    (desc : AgreeOn (descriptorBytes m₁ d) m₁ m₂) :
    ssz_decode_value.boundW mc₁ (topArgs m₁ d ctx sl c 0) =
      ssz_decode_value.boundW mc₂ (topArgs m₂ d ctx sl c 0) := by
  have hD := descSame_of_agree T₁.valid desc
  obtain ⟨D₁, i₁, s₁, _⟩ := top_nums (room := 0) T₁
  obtain ⟨D₂, i₂, s₂, _⟩ := top_nums (room := 0) T₂
  have mcD := D₁.symm.trans (hD.trans D₂)
  have root := T₁.valid.2.2.2.2.2.2.2.1
  have nr := nodeRec_same hD root
  have fit : (descriptorAt m₁ d).root < (descriptorAt mc₁ d).nodesCount := by
    rw [D₁.nodesCount]
    exact root
  have slot : deSlot (descriptorAt m₂ d) 0 = deSlot (descriptorAt m₁ d) 0 := by
    unfold deSlot
    rw [hD.root, nr]
  unfold ssz_decode_value.boundW
  rw [i₁, i₂, s₁, s₂, hD.root, slot]
  unfold Ssz.Contract.DecodeValue.D topArgs levelsOf Ssz.Contract.DecodeValue.extra
  rw [fuel_same mcD, info_same mcD, nodeRec_same mcD fit]

end

set_option maxHeartbeats 3000000 in
set_option linter.constructorNameAsVariable false in
/-- The top measure walk's status and final cursor values depend on the public input. -/
theorem mwalk_same {e : Env} {m₁ m₂ : Bytes} {a : Args} (h : Setup e m₁ a)
    (A : InputsAgree m₁ m₂ a) : Ssz.Proofs.Reference.Frame.SameRun (mwalk m₁ a) (mwalk m₂ a) := by
  have valid := h.desc_valid
  obtain ⟨_, _, _, _, _, _, _, root, _, _, wf, _, _⟩ := valid
  have hD := descSame_of_agree h.desc_valid A.descriptor
  have nr := nodeRec_same hD root
  have slot : deSlot (descriptorAt m₂ a.type) 0 = deSlot (descriptorAt m₁ a.type) 0 := by
    unfold deSlot
    rw [hD.root, nr]
  have state : deState (descriptorAt m₂ a.type) 0 (startOf m₁ a) =
      deState (descriptorAt m₁ a.type) 0 (startOf m₁ a) := by
    unfold deState
    rw [hD.root, nr]
  have bytes : SameBytes m₁ m₂ (startOf m₁ a) (startOf m₁ a + countOf m₁ a - startOf m₁ a) := by
    rw [Nat.add_sub_cancel_left]
    exact A.serialized
  have form : (deSlot (descriptorAt m₁ a.type) 0).form = formPlace ∨
      ((nodeRec (descriptorAt m₁ a.type) (descriptorAt m₁ a.type).root).sszSize = 0 ∧
        ((deSlot (descriptorAt m₁ a.type) 0).form = formNested ∨
         (deSlot (descriptorAt m₁ a.type) 0).form = formTop)) := by
    unfold deSlot
    split
    · exact Or.inl rfl
    · rename_i hz
      exact Or.inr ⟨by by_contra n; exact hz n, Or.inr rfl⟩
  have part : (deSlot (descriptorAt m₁ a.type) 0).form = formPlace →
      (nodeRec (descriptorAt m₁ a.type) (descriptorAt m₁ a.type).root).sszSize = 0 →
      (deSlot (descriptorAt m₁ a.type) 0).p + 16 ≤ (deState (descriptorAt m₁ a.type) 0 (startOf m₁ a)).next := by
    intro place zero
    unfold deSlot at place
    rw [if_neg (by simp [zero])] at place
    exact absurd place (by decide)
  unfold mwalk
  rw [A.start, A.count, hD.root, slot, state]
  exact decWalk_frame h.desc_valid A.descriptor bytes root (by omega) form wf part

set_option maxHeartbeats 3000000 in
/-- If the measured decoder has a public trace, a pair of caller measurement calls has
the same observations, including the caller's call instruction. -/
theorem measure_pair_trace {r : Routine} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (D : DecodeMeasureTrace) (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    (A : InputsAgree m₁ m₂ a) (hp : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    {X₁ X₂ : Address → Prop} {j form : Nat} (S : DecSite r j)
    (hb₁ : Big m₁ a) (hb₂ : Big m₂ a) {w₁ w₂ f₁ f₂ : Cpu}
    (c₁ : AtCall r e₁ m₁ a 0 X₁ 0 j form w₁) (c₂ : AtCall r e₂ m₂ a 0 X₂ 0 j form w₂)
    (hform : form = (deSlot (descriptorAt m₁ a.type) 0).form)
    {tr₁ tr₂ : List (Val × Instr)}
    (M₁ : MeasureCall e₁ m₁ a S.dc w₁ f₁ tr₁) (M₂ : MeasureCall e₂ m₂ a S.dc w₂ f₂ tr₂) :
    SameObs e₁ e₂ (observe w₁ (tr₁.map Prod.snd)) (observe w₂ (tr₂.map Prod.snd)) ∧
      tr₁.length = tr₂.length := by
  have dm := descSame_of_agree h₁.desc_valid A.descriptor
  have rn := nodeRec_same dm h₁.desc_valid.2.2.2.2.2.2.2.1
  have form₂ : form = (deSlot (descriptorAt m₂ a.type) 0).form := by
    unfold deSlot
    rw [dm.root, rn]
    exact hform
  have T₁ := h₁.topSetup S hb₁ w₁ c₁ (Or.inl rfl) (by decide) hform (fun _ => by
    rw [Nat.zero_add, h₁.rootNode_eq]
    exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt m₁ (rootAddr m₁ a + 32))
  have T₂ := h₂.topSetup S hb₂ w₂ c₂ (Or.inl rfl) (by decide) form₂ (fun _ => by
    rw [Nat.zero_add, h₂.rootNode_eq]
    exact Ssz.Proofs.Reference.MerkleWalkBounds.u64At_lt m₂ (rootAddr m₂ a + 32))
  have word₁ := (h₁.mc_ctx S hb₁ w₁ c₁).write
  have word₂ := (h₂.mc_ctx S hb₂ w₂ c₂).write
  obtain ⟨min₁, fit₁, _⟩ := h₁.scr_big hb₁
  obtain ⟨min₂, fit₂, _⟩ := h₂.scr_big hb₂
  have wr₁ : ctxWrite (mcD S.dc w₁) (a.scratch + 96) = 0 := by
    unfold ctxWrite
    exact u64_of_read _ _ _ (by omega) (by decide) (by
      rw [show a.scratch + 96 + 16 = a.scratch + 112 by omega]; exact word₁)
  have wr₂ : ctxWrite (mcD S.dc w₂) (a.scratch + 96) = 0 := by
    unfold ctxWrite
    exact u64_of_read _ _ _ (by omega) (by decide) (by
      rw [show a.scratch + 96 + 16 = a.scratch + 112 by omega]; exact word₂)
  obtain ⟨B₁, ext₁, rfl, b₁, en₁, ad₁, ex₁⟩ := M₁
  obtain ⟨B₂, ext₂, rfl, b₂, en₂, ad₂, ex₂⟩ := M₂
  have sl : slN e₂ = slN e₁ := by unfold slN; rw [E.rsp]
  have cur : curN e₂ = curN e₁ := by unfold curN; rw [E.rsp]
  have bsame : B₁ = B₂ := by
    have a₁ : B₁ = ssz_decode_value.boundW (mcD S.dc w₁) (cargs m₁ a e₁) := ad₁.2
    have a₂ : B₂ = ssz_decode_value.boundW (mcD S.dc w₂) (cargs m₂ a e₂) := ad₂.2
    rw [a₁, a₂]
    unfold cargs
    rw [sl, cur]
    rw [sl, cur] at T₂
    exact top_bound_same T₁ T₂ A.descriptor
  have cenv : SameEnv (cenvD e₁ S.dc w₁ B₁) (cenvD e₂ S.dc w₂ B₂) :=
    ⟨E.link, by rw [h₁.cenv_rsp S w₁ c₁, h₂.cenv_rsp S w₂ c₂, E.rsp], bsame⟩
  have ea := callee_args_same E A h₁.desc_valid
  have t := D _ _ _ _ (cargs m₁ a e₁) _ _ _ _ en₁ (ea ▸ en₂) ad₁ (ea ▸ ad₂)
    wr₁ wr₂ cenv (measure_calls_agree h₁ h₂ E A hp S hb₁ hb₂ c₁ c₂ T₁ T₂) ex₁ ex₂
  have cs := call_same_run (s₁ := w₁) (s₂ := w₂) (i₁ := callI S.dc) (i₂ := callI S.dc)
    t cenv E rfl rfl (h₁.cstack_sub S w₁ c₁ b₁) (h₂.cstack_sub S w₂ c₂ b₂)
    (by simp only [callI, accessOf_call, c₁.rsp, c₂.rsp]; unfold SP; rw [E.rsp])
    (by simp only [callI, callName]; rw [c₁.rip, c₂.rip, E.link])
  exact ⟨cs.1, congrArg Nat.succ cs.2⟩

end Ssz.X86_64.DeSer
