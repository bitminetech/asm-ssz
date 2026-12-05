import SszProofs.X86_64.ssz_deserialize.PubInputs
import SszProofs.X86_64.ssz_deserialize.CallDSetup
import SszProofs.X86_64.ssz_deserialize_size.PubCall

/-! Public byte agreement at the native measurement and writing decoder call sites. -/
namespace Ssz.X86_64.ssz_deserialize

open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.Deserialize MerkleRec
open Ssz.Reference Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite.DecodeTop (TopSetup topArgs top_nums deSlot deState)
open Ssz.X86_64.ssz_level_root (nv)
open Ssz.X86_64.DeSer (DecSite mcD cenvD slN curN callI decodePublicBytes)

/-- The top-entry public bytes lie in the caller's descriptor, initialized words, and
serialized payload. The last cursor word is absent for the variable-size root. -/
theorem decodePublicBytes_top {m mc : Bytes} {d ctx sl c start count v nx room : Nat}
    (S : TopSetup m mc d ctx sl c start count v nx) (p : Address)
    (hp : decodePublicBytes mc (topArgs m d ctx sl c room) p) :
    descriptorBytes m d p ∨ Within ctx 32 p ∨ Within sl 32 p ∨ Within c 8 p ∨
      ((nodeRec (descriptorAt m d) (descriptorAt m d).root).sszSize ≠ 0 ∧ Within (c + 8) 8 p) ∨
      Within start count p := by
  obtain ⟨dSame, _, slRef, _, pos, _, endAddr⟩ := top_nums (room := room) S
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
    · exact absurd hform (show formTop ≠ formPlace by decide)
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

/-- All decoder input bytes agree at a pair of calls on the same public root. -/
theorem topCallsAgree {r : Routine} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (h₁ : Setup e₁ m₁ a) (h₂ : Setup e₂ m₂ a) (E : SameEnv e₁ e₂)
    (A : InputsAgree m₁ m₂ a) (hp : ∀ p, readable m₁ a p → m₁ p = m₂ p)
    {X₁ X₂ : Address → Prop} {j form wr v nx₁ nx₂ room : Nat} (S : DecSite r j)
    (hb₁ : Big m₁ a) (hb₂ : Big m₂ a)
    {w₁ w₂ : Cpu} (c₁ : AtCall r e₁ m₁ a wr X₁ v j form w₁)
    (c₂ : AtCall r e₂ m₂ a wr X₂ v j form w₂)
    (T₁ : TopSetup m₁ (mcD S.dc w₁) a.type (a.scratch + 96) (slN e₁) (curN e₁)
      (startOf m₁ a) (countOf m₁ a) v nx₁)
    (T₂ : TopSetup m₂ (mcD S.dc w₂) a.type (a.scratch + 96) (slN e₂) (curN e₂)
      (startOf m₂ a) (countOf m₂ a) v nx₂) :
    ∀ p, decodePublicBytes (mcD S.dc w₁) (topArgs m₁ a.type (a.scratch + 96) (slN e₁) (curN e₁) room) p → mcD S.dc w₁ p = mcD S.dc w₂ p := by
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
  have cx₁ : CtxWords e₁ m₁ a wr M₁ := h₁.mc_ctx S hb₁ w₁ c₁
  have cx₂ : CtxWords e₂ m₂ a wr M₂ := h₂.mc_ctx S hb₂ w₂ c₂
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
  rcases decodePublicBytes_top (room := room) T₁ p h with hd | hc | hs | hpos | ⟨hfixed, hnext⟩ | he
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

end Ssz.X86_64.ssz_deserialize
