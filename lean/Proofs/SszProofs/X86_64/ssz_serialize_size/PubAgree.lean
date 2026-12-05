import SszProofs.X86_64.ssz_serialize_size.PubLocal2
import SszProofs.X86_64.ssz_encode_value.PubNarrowDef

/-! For the public trace of the callers of `ssz_encode_value`: the bytes that fix the callee's
trace (`ssz_encode_value.pubRead`) at a top call lie in the caller's descriptor, the first 24
bytes of the `Ctx`, the first 24 bytes of the slot, `cursor.out` and the caller's value
(`pubRead_top`); the call memories of two runs agree on them (`call_agree`). -/
namespace Ssz.X86_64.SerTop
open X86 Ssz.X86_64 Machine Ssz.Layout Ssz.Contract.L2 MerkleRec Ssz.Reference Ssz.Proofs.Reference
open Ssz.X86_64.ssz_level_root (nv nv_add M1 Keep0 Saved)
open Ssz.Proofs.Reference.Frame
open Ssz.Proofs.Reference.CallSite.EncodeTop (TopCall encArgs topSlot_eq)

/-- The callee's trace bytes at a top call. -/
theorem pubRead_top {m m' : Bytes} {type value scratch sl c : Nat}
    (hs : TopCall m m' type value scratch sl c) (p : Address)
    (hp : ssz_encode_value.pubRead m' (encArgs m type scratch sl c) p) :
    descriptorBytes m type p ∨ Within (scratch + scrCtx) 24 p ∨ Within sl 24 p ∨ Within c 8 p ∨
      valueBytes m type value p := by
  obtain ⟨x, hx⟩ := hs.valOk
  have hr : (descriptorAt m type).root < (descriptorAt m type).nodesCount := hs.valid.2.2.2.2.2.2.2.1
  have hts := topSlot_eq m type value hr
  have hA := topAgree hs.valid hx hs.desc hs.val
  rw [← hts] at hA
  have hS := hA.same
  have hspan : Ssz.Contract.L0.slotSpan (descriptorAt m' type) m' (descriptorAt m type).root (topSlot (descriptorAt m type) value) =
      valueBytes m type value := by
    rw [hA.slotSame.span, hts]; exact topSpan_eq m type value hr
  have hni : Ssz.Contract.EncodeValue.nodeIndex m' (encArgs m type scratch sl c) = (descriptorAt m type).root := by
    show (descriptorAt m' type).nodeIndex ((descriptorAt m type).nodeAddr (descriptorAt m type).root) = _
    rw [nodeIndex_same hS, MerkleLevels.nodeIndex_nodeAddr]
  have hsr : Ssz.Contract.EncodeValue.slotRef m' (encArgs m type scratch sl c) = topSlot (descriptorAt m type) value :=
    hs.slot
  rcases hp with h | h | h | h | h
  · left
    show Within type (descriptorAt m type).size p
    have h' : Within type (descriptorAt m' type).size p := h
    rwa [hS.size] at h'
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · right; right; right; right
    have h' : Ssz.Contract.L0.slotSpan (descriptorAt m' type)
        m' (Ssz.Contract.EncodeValue.nodeIndex m' (encArgs m type scratch sl c))
        (Ssz.Contract.EncodeValue.slotRef m' (encArgs m type scratch sl c)) p := h
    rw [hni, hsr, hspan] at h'
    exact h'

/-- Two memories whose word at `x` holds the same number agree on its bytes. -/
theorem bytes_of_word {M₁ M₂ : Mem} {x : Nat} (hx : x + 8 ≤ 2 ^ 64)
    (h : M₁.readSize .q (nv x) = M₂.readSize .q (nv x)) (p : Address) (hp : Within x 8 p) :
    M₁.read p = M₂.read p := by
  unfold Within at hp
  have e : p = nv x + BitVec.ofNat 64 (p.toNat - x) := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, toNat_ofNat_lt (by omega), toNat_ofNat_lt (by omega)]
    have := p.isLt
    omega
  rw [e]
  exact read_of_load h _ (by omega)

namespace Setup
variable {r : Routine} {e : Env} {m : Bytes} {a : Args} {R : Address → Prop} (h : Setup r e m a R)
include h

/-- The inputs lie outside the write footprint. -/
theorem inputs_not_W {p : Address} (hp : descriptorBytes m a.type p ∨ valueBytes m a.type a.value p) :
    ¬W m a p := by
  intro w
  rcases w with q | q
  · rcases hp with hp | hp
    · have := h.apOI.1; unfold Apart at this; unfold descriptorBytes Within at hp; unfold Within at q; omega
    · exact h.apOI.2 p hp q
  · rcases hp with hp | hp
    · have := h.apSI.1; unfold Apart at this
      unfold descriptorBytes Within at hp; unfold scratchBytes Within at q; omega
    · exact h.apSI.2 p hp q

end Setup

section
variable {r : Routine} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {R₁ R₂ : Address → Prop}

/-- The write footprint is the same in two memories with the same scratch size word. -/
theorem W_same (hz : scratchSize m₂ a.scratch = scratchSize m₁ a.scratch) : W m₂ a = W m₁ a := by
  funext q
  unfold W scratchBytes
  rw [hz]

/-- The two call memories of two runs agree on the bytes that fix the callee's trace. -/
theorem call_agree (h₁ : Setup r e₁ m₁ a R₁) (h₂ : Setup r e₂ m₂ a R₂) (E : SameEnv e₁ e₂)
    {X₁ X₂ : Address → Prop} {j wr o : Nat} (S : Site r j) (hb₁ : Big m₁ a) (hb₂ : Big m₂ a)
    (hw : wr = 0 ∨ wr = 1) {w₁ w₂ : Cpu} (c₁ : AtCall r e₁ m₁ a X₁ j wr o w₁) (c₂ : AtCall r e₂ m₂ a X₂ j wr o w₂)
    (hD : DescSame (descriptorAt m₁ a.type) (descriptorAt m₂ a.type))
    (hz : scratchSize m₂ a.scratch = scratchSize m₁ a.scratch)
    (agD : ∀ p, descriptorBytes m₁ a.type p → m₁ p = m₂ p) (agV : ∀ p, valueBytes m₁ a.type a.value p → m₁ p = m₂ p) :
    ∀ p, ssz_encode_value.pubRead (mcOf S.dc w₁) (cargs m₁ a e₁) p → mcOf S.dc w₁ p = mcOf S.dc w₂ p := by
  intro p hp
  have T := CallSite.EncodeTop.topCall_of h₁.typed.1 h₁.typed.2 h₁.scr.1 hb₁ (h₁.stack_setup S hb₁ w₁ c₁ hw)
  have hWe := W_same (a := a) hz
  have stk : ∀ q, stack e₂ q ↔ stack e₁ q := fun q => (E.stack q).symm
  have spe : SP e₂ = SP e₁ := by unfold SP; rw [E.rsp]
  have rsp : (e₂.cpu.regs.get .rsp).toNat = (e₁.cpu.regs.get .rsp).toNat := by rw [E.rsp]
  have rm := h₁.room
  have rm2 := h₂.room
  obtain ⟨s256, sfit, s8⟩ := h₁.scr_big hb₁
  have hnd : (descriptorAt m₂ a.type).nodesOffset = (descriptorAt m₁ a.type).nodesOffset := hD.nodesOffset
  have hfl : (descriptorAt m₂ a.type).fieldsOffset = (descriptorAt m₁ a.type).fieldsOffset := hD.fieldsOffset
  have hrn : rootNode m₂ a.type = rootNode m₁ a.type :=
    rootNode_frame h₁.typed.1 (fun q hq => (agD q hq).symm)
  have hform : topForm m₂ a = topForm m₁ a := by unfold topForm; rw [hrn]
  -- an input byte
  have input (q : Address) (hq : descriptorBytes m₁ a.type q ∨ valueBytes m₁ a.type a.value q) :
      mcOf S.dc w₁ q = mcOf S.dc w₂ q := by
    have Rq : R₁ q := by
      rcases hq with hq | hq
      · exact h₁.hR q (Or.inl hq)
      · exact h₁.hR q (Or.inr (Or.inl hq))
    have ns₁ : ¬stack e₁ q := h₁.readable_not_stack Rq
    have ns₂ : ¬stack e₂ q := fun s' => ns₁ ((stk q).mp s')
    have nW₁ := h₁.inputs_not_W hq
    have nW₂ : ¬W m₂ a q := by rw [hWe]; exact nW₁
    rw [h₁.mc_off S w₁ c₁ q ns₁, h₂.mc_off S w₂ c₂ q ns₂, c₁.keep q ns₁ (fun x => nW₁ (c₁.xw q x)),
      c₂.keep q ns₂ (fun x => nW₂ (c₂.xw q x))]
    rcases hq with hq | hq
    · exact agD q hq
    · exact agV q hq
  rcases pubRead_top T p hp with q | q | q | q | q
  · exact input p (Or.inl q)
  · -- the first 24 bytes of the Ctx
    have cb : CtxBytes a p := Or.inr (by unfold scrCtx at q; unfold Within at q ⊢; omega)
    have ns₁ : ¬stack e₁ p := fun s' => h₁.writable_not_stack (h₁.ctx_w hb₁ p cb) s'
    have ns₂ : ¬stack e₂ p := fun s' => ns₁ ((stk p).mp s')
    rw [h₁.mc_off S w₁ c₁ p ns₁, h₂.mc_off S w₂ c₂ p ns₂]
    unfold scrCtx at q
    have fit : a.scratch + 96 + 24 ≤ 2 ^ 64 := by omega
    by_cases h1 : p.toNat < a.scratch + 96 + 8
    · refine bytes_of_word (x := a.scratch + 96) (by omega) ?_ p (by unfold Within at q ⊢; omega)
      rw [c₁.ctx.nodes, c₂.ctx.nodes, hnd]
    · by_cases h2 : p.toNat < a.scratch + 96 + 16
      · refine bytes_of_word (x := a.scratch + 96 + 8) (by omega) ?_ p (by unfold Within at q ⊢; omega)
        have e1 := c₁.ctx.fields
        have e2 := c₂.ctx.fields
        rw [show a.scratch + 96 + 8 = a.scratch + 104 by omega]
        rw [e1, e2, hfl]
      · refine bytes_of_word (x := a.scratch + 96 + 16) (by omega) ?_ p (by unfold Within at q ⊢; omega)
        have e1 := c₁.ctx.write
        have e2 := c₂.ctx.write
        rw [show a.scratch + 96 + 16 = a.scratch + 112 by omega]
        rw [e1, e2]
  · -- the first 24 bytes of the slot
    have sl : slN e₁ = (e₁.cpu.regs.get .rsp).toNat - 104 := rfl
    have mc1 := h₁.mc_eq S w₁ c₁ p (Or.inr (by unfold Within at q; omega))
    have mc2 := h₂.mc_eq S w₂ c₂ p (Or.inr (by unfold Within at q; rw [rsp]; omega))
    rw [mc1, mc2]
    have spv : SP e₁ = nv ((e₁.cpu.regs.get .rsp).toNat - 104) := rfl
    by_cases h1 : p.toNat < slN e₁ + 8
    · refine bytes_of_word (x := slN e₁) (by omega) ?_ p (by unfold Within at q ⊢; omega)
      have e1 := c₁.slot.p
      have e2 := c₂.slot.p
      rw [spe] at e2
      rw [spv] at e1 e2
      rw [sl, e1, e2]
    · by_cases h2 : p.toNat < slN e₁ + 16
      · refine bytes_of_word (x := slN e₁ + 8) (by omega) ?_ p (by unfold Within at q ⊢; omega)
        have e1 := c₁.slot.b
        have e2 := c₂.slot.b
        rw [spe] at e2
        rw [spv, ofNat_add_lit] at e1 e2
        rw [sl]
        rw [e1, e2]
      · refine bytes_of_word (x := slN e₁ + 16) (by omega) ?_ p (by unfold Within at q ⊢; omega)
        have e1 := c₁.slot.form
        have e2 := c₂.slot.form
        rw [spe] at e2
        rw [spv, ofNat_add_lit] at e1 e2
        rw [sl]
        rw [e1, e2, hform]
  · -- cursor.out
    have cN : curN e₁ = (e₁.cpu.regs.get .rsp).toNat - 72 := rfl
    have mc1 := h₁.mc_eq S w₁ c₁ p (Or.inr (by unfold Within at q; omega))
    have mc2 := h₂.mc_eq S w₂ c₂ p (Or.inr (by unfold Within at q; rw [rsp]; omega))
    rw [mc1, mc2]
    refine bytes_of_word (x := curN e₁) (by omega) ?_ p q
    have e1 := c₁.cur
    have e2 := c₂.cur
    have : curN e₂ = curN e₁ := by unfold curN; rw [rsp]
    rw [this] at e2
    rw [e1, e2]
  · exact input p (Or.inr q)

end

end Ssz.X86_64.SerTop
