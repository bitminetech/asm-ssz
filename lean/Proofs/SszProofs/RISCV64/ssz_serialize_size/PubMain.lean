import SszProofs.RISCV64.ssz_serialize_size.PubRun
import SszProofs.RISCV64.ssz_serialize_size.PubRead
import SszProofs.RISCV64.ssz_serialize_size.Main

/-! `ssz_serialize_size` on RISC-V, section 8 confidentiality: two runs from entries with the
same public state and the same readable bytes have the same reads, writes, calls and step
count (`public_trace_of`, from the callee's `equal` and trace statements). -/

namespace Ssz.RISCV64.ssz_serialize_size

open Crypto.RISCV64
open Ssz.Contract.SerializeSize
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (Event runCall)
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Mem (writes)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)
open Ssz.Proofs.Reference.CallSite.EncodeTop (topCall_of)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- A readable word holds the same number in two memories that agree on readable bytes. -/
theorem u64_agree {m₁ m₂ : Bytes} {a : Args} {x : Nat} (h : ReadOk m₁ a x)
    (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) : u64At m₂ x = u64At m₁ x := by
  apply Ssz.Proofs.Reference.Frame.u64At_same
  apply Ssz.Proofs.Reference.Frame.sameBytes_of_agree _ h.fit
  intro p hp
  unfold Within at hp
  have hpe : p = ofN (x + (p.toNat - x)) := by
    apply BitVec.eq_of_toNat_eq; rw [toNat_of (by omega)]; omega
  rw [hpe]
  exact (agree _ (h.rd _ (by omega))).symm

/-- The public values of two entries that agree on the readable bytes are equal. -/
theorem pub_same {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} (ent₁ : entry m₁ a)
    (hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2) (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p) :
    pubOf e₂ m₂ a = pubOf e₁ m₁ a := by
  have r8 := u64_agree (rd_desc ent₁ (k := 8) (by decide) (by decide)) agree
  have r40 := u64_agree (rd_desc ent₁ (k := 40) (by decide) (by decide)) agree
  have r24 := u64_agree (rd_desc ent₁ (k := 24) (by decide) (by decide)) agree
  have rs := u64_agree (rd_scr ent₁) agree
  have hnd : nd m₂ a = nd m₁ a := by unfold nd nOff rootI; rw [r8, r40]
  have n64 := u64_agree (rd_node ent₁ (k := 64) (by decide) (by decide)) agree
  have n24 := u64_agree (rd_node ent₁ (k := 24) (by decide) (by decide)) agree
  unfold pubOf nOff rootI fOff scr nScr nSsz
  rw [hsp, r8, r40, r24, rs, hnd, n64, n24]

/-- The callee's arguments in the public values. -/
theorem calleeA_eq {base : Addr} {e : Env} {m : Bytes} {a : Args} {P : Pub} (g : Good base e m a P)
    (W : WordFacts e m a P) : calleeA m a P = ⟨a.scratch + scrCtx, ndP a P, slN P, slN P + 32, a.type⟩ := by
  unfold calleeA Ssz.Proofs.Reference.CallSite.EncodeTop.encArgs; rw [nodeAddr_eq g W]

section
variable {base : Addr} {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args} {P : Pub}
  (g₁ : Good base e₁ m₁ a P) (g₂ : Good base e₂ m₂ a P) (hp : P.nScr ≤ P.scr)
  (agree : ∀ p, readable m₁ a p → m₁ p = m₂ p)
include g₁ g₂ hp agree

/-- A readable byte outside the scratch words holds the same value in the two call memories. -/
theorem keep_both {p : Crypto.Baseline.Address} (hr : readable m₁ a p)
    (hc : ¬(a.scratch + 8 ≤ p.toNat ∧ p.toNat < a.scratch + 144)) :
    mcOf base e₂ a P p = mcOf base e₁ a P p := by
  have W₁ := wordFacts g₁ hp
  have W₂ := wordFacts g₂ hp
  have ns₁ := notStack g₁.adm hr
  have ns₂ : ¬Machine.stack bound e₂ p := by
    rw [stk_iff g₂ W₂]; rw [stk_iff g₁ W₁] at ns₁; exact ns₁
  rw [mc_eq g₂ W₂ p ns₂ hc, mc_eq g₁ W₁ p ns₁ hc]
  exact (agree p hr).symm

/-- The two call memories agree on the bytes that fix the callee's trace. -/
theorem call_agree : ∀ p, ssz_encode_value.pubRead (mcOf base e₁ a P) (calleeA m₁ a P) p →
    mcOf base e₂ a P p = mcOf base e₁ a P p := by
  have W₁ := wordFacts g₁ hp
  have W₂ := wordFacts g₂ hp
  have ent := g₁.ent
  have hv := ent.1.1
  have V := pubv g₁
  have big : ¬scratchSize m₁ a.scratch < (rootNode m₁ a.type).scratch := by
    have : (rootNode m₁ a.type).scratch = nScr m₁ a := by
      have hr := hv.2.2.2.2.2.2.2.1
      unfold rootNode; simp only [Descriptor.node?, if_pos hr, Option.getD_some]; rfl
    rw [this]; unfold scratchSize; have := V.2.2.2.2.1; have := V.2.2.2.2.2.1; unfold scr at *; omega
  have T := topCall_of hv ent.1.2 ent.2.1.1 big (setup g₁ W₁ hp)
  have sF := W₁.C.sF; have sb := W₁.C.big; unfold scr at sF sb
  have sl := slN_eq g₁ W₁
  have bigS := spBig W₁
  obtain ⟨-, -, -, -, -, -, ⟨apD, apV⟩, -⟩ := ent
  intro p hp'
  rcases pubRead_top T p hp' with h | h | h | h | h
  · refine keep_both g₁ g₂ hp agree (Or.inl h) ?_
    unfold descriptorBytes Within at h; unfold Apart scratchSize at apD; omega
  · unfold scrCtx at h
    have nO := no_lt g₁ W₁
    have fO := fo_lt g₁ W₁
    by_cases h1 : p.toNat < a.scratch + 104
    · exact word_bytes (by omega) (w_nodes W₂ nO) (w_nodes W₁ nO) p (by unfold Within at *; omega)
    · by_cases h2 : p.toNat < a.scratch + 112
      · exact word_bytes (by omega) (w_fields W₂ fO) (w_fields W₁ fO) p (by unfold Within at *; omega)
      · exact word_bytes (by omega) (w_write W₂) (w_write W₁) p (by unfold Within at *; omega)
  · have e8 : (P.sp - ofN 136).toNat = slN P + 8 := by rw [sl]; generalize P.sp = sp at *; bv_omega
    have e16 : (P.sp - ofN 128).toNat = slN P + 16 := by rw [sl]; generalize P.sp = sp at *; bv_omega
    by_cases h1 : p.toNat < slN P + 8
    · exact word_bytes (x := slN P) (by rw [sl]; omega) (w_p W₂) (w_p W₁) p (by unfold Within at *; omega)
    · by_cases h2 : p.toNat < slN P + 16
      · exact word_bytes (x := (P.sp - ofN 136).toNat) (by rw [e8, sl]; omega) (w_b W₂) (w_b W₁) p
          (by unfold Within at *; rw [e8]; omega)
      · exact word_bytes (x := (P.sp - ofN 128).toNat) (by rw [e16, sl]; omega) (w_form W₂) (w_form W₁) p
          (by unfold Within at *; rw [e16]; omega)
  · have e32 : (P.sp - ofN 112).toNat = slN P + 32 := by rw [sl]; generalize P.sp = sp at *; bv_omega
    exact word_bytes (x := (P.sp - ofN 112).toNat) (by rw [e32, sl]; omega) (w_cur W₂) (w_cur W₁) p
      (by rw [e32]; exact h)
  · refine keep_both g₁ g₂ hp agree (Or.inr (Or.inl h)) ?_
    intro hc; apply apV p h; unfold Within scratchSize; omega

end

/-- Section 8, confidentiality, from the callee's statement. -/
theorem public_trace_of (hEq : EncEq) (hTr : EncTr) : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ same agree ex₁ ex₂
  obtain ⟨hb, -, hregs⟩ := same
  have hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2 := hregs 2 (by decide)
  have adm₁' : Adm e₁ m₁ a := adm₁
  have adm₂' : Adm e₂ m₂ a := adm₂
  have agree' : ∀ p, readable m₁ a p → m₁ p = m₂ p := fun p hp => agree p hp (fun h => h)
  have g₁ : Good e₁.base e₁ m₁ a (pubOf e₁ m₁ a) := good_of ent₁ adm₁'
  have g₂ : Good e₁.base e₂ m₂ a (pubOf e₁ m₁ a) := ⟨hb.symm, ent₂, adm₂', pub_same ent₁ hsp agree'⟩
  -- the two runs have the same accesses, length and calls
  suffices H : ∀ t₁ evs₁ t₂ evs₂, runCall e₁.base e₁.cpu 0 evs₁.length = some (t₁, evs₁) →
      runCall e₁.base e₂.cpu 0 evs₂.length = some (t₂, evs₂) → Machine.accesses evs₁ = Machine.accesses evs₂ →
      evs₁.length = evs₂.length → Machine.calls e₁.base evs₁ = Machine.calls e₁.base evs₂ →
      r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧ r₁.steps = r₂.steps by
    by_cases hp : (pubOf e₁ m₁ a).nScr ≤ (pubOf e₁ m₁ a).scr
    · have W₁ := wordFacts g₁ hp
      have W₂ := wordFacts g₂ hp
      obtain ⟨A1, n1, -, H1⟩ := okRun e₁.base a (pubOf e₁ m₁ a) hp
      obtain ⟨bytes₁, ok₁, CF₁⟩ := callee g₁ W₁ hp
      obtain ⟨bytes₂, ok₂, CF₂⟩ := callee g₂ W₂ hp
      -- both runs have the same verdict: the walk reads only the descriptor and the value
      have hok : ok₂ = ok₁ := by
        obtain ⟨x, hx⟩ := g₁.ent.1.2
        have hw := Ssz.Proofs.Reference.Frame.encodeWalkC_top_frame (m := m₁) (m' := m₂) g₁.ent.1.1 hx
          (fun p hp => (agree' p (Or.inl hp)).symm) (fun p hp => (agree' p (Or.inr (Or.inl hp))).symm)
        rw [CF₂.walk, CF₁.walk] at hw
        cases ok₁ <;> cases ok₂ <;> first | rfl | (simp [Ssz.Proofs.Reference.EncodeComposes.verdict] at hw)
      subst hok
      obtain ⟨t₁, evs₁, c₁, o₁, tr₁, run₁, acc₁, len₁, cal₁, cb₁, csp₁, cadm₁, crun₁⟩ :=
        runT hEq (fun e m g => H1 e m g) g₁ hp CF₁
      obtain ⟨t₂, evs₂, c₂, o₂, tr₂, run₂, acc₂, len₂, cal₂, cb₂, csp₂, cadm₂, crun₂⟩ :=
        runT hEq (fun e m g => H1 e m g) g₂ hp CF₂
      have ha : calleeA m₂ a (pubOf e₁ m₁ a) = calleeA m₁ a (pubOf e₁ m₁ a) := by
        rw [calleeA_eq g₁ W₁, calleeA_eq g₂ W₂]
      obtain ⟨A, n, cs, HT⟩ := hTr _ _ CF₁.entry e₁.base (spc (pubOf e₁ m₁ a))
      obtain ⟨a1, l1, k1⟩ := HT c₁ _ cb₁ csp₁ CF₁.entry cadm₁ (fun _ _ => rfl) _ _ _ (by rw [cb₁]; exact crun₁)
      obtain ⟨a2, l2, k2⟩ := HT c₂ _ cb₂ csp₂ (by rw [← ha]; exact CF₂.entry) (by rw [← ha]; exact cadm₂)
        (call_agree g₁ g₂ hp agree') _ _ _ (by rw [cb₂]; exact crun₂)
      rw [cb₁] at k1
      rw [cb₂] at k2
      exact H t₁ evs₁ t₂ evs₂ run₁ run₂ (by rw [acc₁, acc₂, a1, a2]) (by rw [len₁, len₂, l1, l2])
        (by rw [cal₁, cal₂, k1, k2])
    · obtain ⟨A, n, -, H0⟩ := smallRun e₁.base a (pubOf e₁ m₁ a) (by omega)
      obtain ⟨t₁, evs₁, run₁, acc₁, len₁, cal₁⟩ := runSmallT (fun e m g => H0 e m g) g₁
      obtain ⟨t₂, evs₂, run₂, acc₂, len₂, cal₂⟩ := runSmallT (fun e m g => H0 e m g) g₂
      exact H t₁ evs₁ t₂ evs₂ run₁ run₂ (by rw [acc₁, acc₂]) (by rw [len₁, len₂]) (by rw [cal₁, cal₂])
  intro t₁ evs₁ t₂ evs₂ run₁ run₂ hacc hlen hcalls
  obtain ⟨-, rfl⟩ := Machine.exec_unique ex₁ run₁
  obtain ⟨-, rfl⟩ := Machine.exec_unique ex₂ (by rw [← hb]; exact run₂)
  refine ⟨Footprint.dataBytes_congr hacc hsp hb, Footprint.dataBytes_congr hacc hsp hb, ?_, hlen⟩
  show Machine.calls e₁.base evs₁ = Machine.calls e₂.base evs₂
  rw [← hb]; exact hcalls

end Ssz.RISCV64.ssz_serialize_size
