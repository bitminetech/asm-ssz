import SszProofs.RISCV64.ssz_serialize.PubAgree

/-! `ssz_serialize` on RISC-V, section 8 confidentiality: two runs from entries with the same
public state and the same readable bytes have the same reads, writes, calls and step count
(`public_trace_of`, from the callee's `equal` and trace statements). -/

namespace Ssz.RISCV64.ssz_serialize

open Crypto.RISCV64
open Ssz.Contract.Serialize
open Ssz.Layout
open Ssz.Contract.L2
open Ssz.RISCV64 (Event runCall)
open Ssz.RISCV64.VL
open Ssz.RISCV64.Machine (Env)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.FrameMacros (slot savedReg enterWrites leaveAcc)
open Ssz.RISCV64.ssz_child_level (toNat_of u64_lt)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

/-- The run without the calls, its trace exposed. -/
theorem runSmallT {base : Addr} {a : Args} {P : Pub} {A : List Access} {n : Nat}
    (H : ∀ e m, Good base e m a P → RQ base e m a 0x1440 [] (view0 a e.cpu) 0x151c (enterWrites e.cpu) (viewC a P) A n)
    {e : Env} {m : Bytes} (g : Good base e m a P) :
    ∃ (t : CPU) (evs : List Event), runCall base e.cpu 0 evs.length = some (t, evs) ∧
      Machine.accesses evs = A ++ ([.fetch (base + ofN 0x151c) 2] ++ leaveAcc base 0x151e P.sp) ∧
      evs.length = n + 14 ∧ Machine.calls base evs = [] ++ [] := by
  obtain ⟨R, -⟩ := H e m g
  have F := facts g.ent g.adm
  have V := pubv g
  have placed : Placed base e.cpu.mem := g.base ▸ g.adm.placed
  obtain ⟨s, seg, st⟩ := R placed e.cpu (st0 g)
  have big : 144 ≤ P.sp.toNat := by rw [V.1]; have := F.sp; unfold bound at this; omega
  have spA : P.sp.toNat % 16 = 0 := by rw [V.1]; exact F.spA
  have canR : ∀ j, 0 < j → j ≤ 96 → e.cpu.mem.canRead (P.sp - BitVec.ofNat 64 j) 1 = true := by
    intro j h0 hj
    refine (g.adm.stackPerm _ ?_).1
    unfold Machine.stack bound; rw [← V.1]
    generalize P.sp = sp at big
    bv_omega
  obtain ⟨t, dT, -⟩ := finSmall placed seg.auth st.pc P.sp (st.known 2 _ rfl) big spA canR
  obtain ⟨evs, hrun, hacc, hlen, hcalls⟩ := seg.done dT
  exact ⟨t, evs, by rw [hlen]; exact hrun, hacc, hlen, hcalls⟩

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
  suffices H : ∀ t₁ evs₁ t₂ evs₂, runCall e₁.base e₁.cpu 0 evs₁.length = some (t₁, evs₁) →
      runCall e₁.base e₂.cpu 0 evs₂.length = some (t₂, evs₂) → Machine.accesses evs₁ = Machine.accesses evs₂ →
      evs₁.length = evs₂.length → Machine.calls e₁.base evs₁ = Machine.calls e₁.base evs₂ →
      r₁.reads = r₂.reads ∧ r₁.writes = r₂.writes ∧ r₁.calls = r₂.calls ∧ r₁.steps = r₂.steps by
    by_cases hp : (pubOf e₁ m₁ a).nScr ≤ (pubOf e₁ m₁ a).scr
    · have W₁ := wordFacts g₁ hp
      have W₂ := wordFacts g₂ hp
      obtain ⟨A1, n1, hn1, H1⟩ := okData e₁.base a (pubOf e₁ m₁ a) hp
      obtain ⟨bytes₁, ok₁, CF₁⟩ := callee g₁ W₁ hp
      obtain ⟨bytes₂, ok₂, CF₂⟩ := callee g₂ W₂ hp
      obtain ⟨x, hx⟩ := g₁.ent.1.2
      have hda : Ssz.Proofs.Reference.Frame.AgreeOn (descriptorBytes m₁ a.type) m₁ m₂ := fun p hp => (agree' p (Or.inl hp)).symm
      have hva : Ssz.Proofs.Reference.Frame.AgreeOn (valueBytes m₁ a.type a.value) m₁ m₂ := fun p hp => (agree' p (Or.inr (Or.inl hp))).symm
      have hbb : bytes₂ = bytes₁ := by
        have h := Ssz.Proofs.Reference.Frame.encodeWalk_top_frame (m := m₁) (m' := m₂) g₁.ent.1.1 hx hda hva
        rw [CF₂.walkB, CF₁.walkB] at h; exact h
      subst hbb
      have hok : ok₂ = ok₁ := by
        have hw := Ssz.Proofs.Reference.Frame.encodeWalkC_top_frame (m := m₁) (m' := m₂) g₁.ent.1.1 hx hda hva
        rw [CF₂.walk, CF₁.walk] at hw
        cases ok₁ <;> cases ok₂ <;> first | rfl | (simp [Ssz.Proofs.Reference.EncodeComposes.verdict] at hw)
      subst hok
      have hos := out_same ent₁ agree'
      have ha : calleeA m₂ a (pubOf e₁ m₁ a) = calleeA m₁ a (pubOf e₁ m₁ a) := by
        rw [calleeA_eq g₁ W₁, calleeA_eq g₂ W₂]
      obtain ⟨T1, n1', cs1, HT1⟩ := hTr _ _ CF₁.entry e₁.base (spc (pubOf e₁ m₁ a))
      have hosz : outSize m₁ a < 2 ^ 64 := u64_lt _ _
      cases ok₂ with
      | false =>
        obtain ⟨d₁, c₁, t₁, tr₁, dT₁, -, -, -, db₁, dsp₁, dadm₁, drun₁, -⟩ := toRefuse hEq H1 g₁ hp CF₁ rfl
        obtain ⟨d₂, c₂, t₂, tr₂, dT₂, -, -, -, db₂, dsp₂, dadm₂, drun₂, -⟩ := toRefuse hEq H1 g₂ hp CF₂ rfl
        obtain ⟨evs₁, run₁, acc₁, len₁, cal₁⟩ := dT₁
        obtain ⟨evs₂, run₂, acc₂, len₂, cal₂⟩ := dT₂
        obtain ⟨a1, l1, k1⟩ := HT1 d₁ _ db₁ dsp₁ CF₁.entry dadm₁ (fun _ _ => rfl) _ _ _ (by rw [db₁]; exact drun₁)
        obtain ⟨a2, l2, k2⟩ := HT1 d₂ _ db₂ dsp₂ (by rw [← ha]; exact CF₂.entry) (by rw [← ha]; exact dadm₂)
          (call_agree1 g₁ g₂ hp agree') _ _ _ (by rw [db₂]; exact drun₂)
        rw [db₁] at k1
        rw [db₂] at k2
        exact H t₁ evs₁ t₂ evs₂ (by rw [len₁]; exact run₁) (by rw [len₂]; exact run₂)
          (by rw [show Machine.accesses evs₁ = List.flatMap (fun x => x.1) evs₁ from rfl,
            show Machine.accesses evs₂ = List.flatMap (fun x => x.1) evs₂ from rfl, acc₁, acc₂, a1, a2])
          (by rw [len₁, len₂, l1, l2]) (by rw [cal₁, cal₂, k1, k2])
      | true =>
        by_cases fits : 24 + bytes₂.size ≤ outSize m₁ a
        · obtain ⟨AM, nM, hnM, HM⟩ := midOkData e₁.base a _ bytes₂.size (outSize m₁ a) CF₁.lt hosz (by omega)
          obtain ⟨t₁, evs₁, d₁, d₁', c₁, q₁, o₁, u₁, v₁, run₁, acc₁, len₁, cal₁, db₁, dsp₁, dadm₁, drun₁, db₁', dsp₁', dent₁',
            dadm₁', drun₁', K₁, -⟩ := runOkOk hEq hn1 H1 hnM HM g₁ hp CF₁ rfl rfl rfl fits
          obtain ⟨t₂, evs₂, d₂, d₂', c₂, q₂, o₂, u₂, v₂, run₂, acc₂, len₂, cal₂, db₂, dsp₂, dadm₂, drun₂, db₂', dsp₂', dent₂',
            dadm₂', drun₂', K₂, -⟩ := runOkOk hEq hn1 H1 hnM HM g₂ hp CF₂ rfl rfl hos (by rw [hos]; exact fits)
          have h24 : 24 ≤ outSize m₁ a := by omega
          have h24' : 24 ≤ outSize m₂ a := by rw [hos]; omega
          obtain ⟨lvE2, lvL2⟩ := lv_of g₁ W₁ (setup2 g₁ W₁ hp K₁ h24 (len := bytes₂.size)).desc
          obtain ⟨T2, n2', cs2, HT2⟩ := hTr _ _ dent₁' e₁.base (spc (pubOf e₁ m₁ a))
          obtain ⟨a1, l1, k1⟩ := HT1 d₁ _ db₁ dsp₁ CF₁.entry dadm₁ (fun _ _ => rfl) _ _ _ (by rw [db₁]; exact drun₁)
          obtain ⟨a2, l2, k2⟩ := HT1 d₂ _ db₂ dsp₂ (by rw [← ha]; exact CF₂.entry) (by rw [← ha]; exact dadm₂)
            (call_agree1 g₁ g₂ hp agree') _ _ _ (by rw [db₂]; exact drun₂)
          obtain ⟨a3, l3, k3⟩ := HT2 d₁' _ db₁' dsp₁' dent₁' dadm₁' (fun _ _ => rfl) _ _ _ (by rw [db₁']; exact drun₁')
          obtain ⟨a4, l4, k4⟩ := HT2 d₂' _ db₂' dsp₂' (by rw [← ha]; exact dent₂') (by rw [← ha]; exact dadm₂')
            (call_agree2 g₁ g₂ hp agree' K₁ K₂ h24 h24') _ _ _ (by rw [db₂']; exact drun₂')
          rw [db₁] at k1
          rw [db₂] at k2
          rw [db₁'] at k3
          rw [db₂'] at k4
          exact H t₁ evs₁ t₂ evs₂ run₁ run₂ (by rw [acc₁, acc₂, a1, a2, a3, a4]) (by rw [len₁, len₂, l1, l2, l3, l4])
            (by rw [cal₁, cal₂, k1, k2, k3, k4])
        · obtain ⟨AM, nM, hnM, HM⟩ := midSmallData e₁.base a _ bytes₂.size (outSize m₁ a) CF₁.lt hosz (by omega)
          obtain ⟨t₁, evs₁, d₁, c₁, q₁, u₁, run₁, acc₁, len₁, cal₁, db₁, dsp₁, dadm₁, drun₁, -⟩ :=
            runOkSmall hEq hn1 H1 hnM HM g₁ hp CF₁ rfl rfl rfl
          obtain ⟨t₂, evs₂, d₂, c₂, q₂, u₂, run₂, acc₂, len₂, cal₂, db₂, dsp₂, dadm₂, drun₂, -⟩ :=
            runOkSmall hEq hn1 H1 hnM HM g₂ hp CF₂ rfl rfl hos
          obtain ⟨a1, l1, k1⟩ := HT1 d₁ _ db₁ dsp₁ CF₁.entry dadm₁ (fun _ _ => rfl) _ _ _ (by rw [db₁]; exact drun₁)
          obtain ⟨a2, l2, k2⟩ := HT1 d₂ _ db₂ dsp₂ (by rw [← ha]; exact CF₂.entry) (by rw [← ha]; exact dadm₂)
            (call_agree1 g₁ g₂ hp agree') _ _ _ (by rw [db₂]; exact drun₂)
          rw [db₁] at k1
          rw [db₂] at k2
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

end Ssz.RISCV64.ssz_serialize
