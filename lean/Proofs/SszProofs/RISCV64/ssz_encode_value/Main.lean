import SszProofs.RISCV64.ssz_encode_value.Steps

/-! `ssz_encode_value` on RISC-V: the whole call (ENTER, the dispatch, the body, LEAVE),
`EncAt` at every stack bound by induction on the type's levels, `equal` against the
contract machine and `public_trace`. -/

namespace Ssz.RISCV64.ssz_encode_value

open Crypto.RISCV64
open Ssz.Contract.EncodeValue
open Ssz.Layout
open Ssz.Reference
open Ssz.RISCV64 (localAt)
open Ssz.RISCV64.Machine (Env Bytes)
open Ssz.RISCV64.SailRun (Placed imageSpan)
open Ssz.RISCV64.Seg (Seg Done)
open Ssz.RISCV64.FrameMacros (slot savedReg leaveAcc)
open Ssz.RISCV64.ssz_child_level (regsOf regsOf_weaken)
open Ssz.RISCV64.ssz_encode_value.G (V Mp upd)
open Ssz.Proofs.Reference.CallSite.EncodeChild (entry_parts)

local notation "ofN" => BitVec.ofNat 64

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

theorem levels_le {m : Bytes} {a : Args} (he : entry m a) : levels m a ≤ 12 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := id he
  exact h

section
variable {C : Call} {e : Env} {m' : Bytes} (g : Good C e m')
include g

/-- The registers at the entry. -/
theorem known0 : ∀ x v, view0 C e m' x = some v → e.cpu.reg x = v := by
  have r10 : e.cpu.reg 10 = ofN C.a.ctx := g.adm.argRegs 0 (by simp [args])
  have r11 : e.cpu.reg 11 = ofN C.a.node := g.adm.argRegs 1 (by simp [args])
  have r12 : e.cpu.reg 12 = ofN C.a.slot := g.adm.argRegs 2 (by simp [args])
  have r13 : e.cpu.reg 13 = ofN C.a.cursor := g.adm.argRegs 3 (by simp [args])
  intro x v hx
  have := regsOf_weaken (R := fun x => some (e.cpu.reg x)) (l := [(0, 0), (2, C.sp), (1, e.cpu.reg 1),
      (9, e.cpu.reg 9), (18, e.cpu.reg 18), (19, e.cpu.reg 19), (20, e.cpu.reg 20), (21, e.cpu.reg 21),
      (22, e.cpu.reg 22), (23, e.cpu.reg 23), (24, e.cpu.reg 24), (25, e.cpu.reg 25), (26, e.cpu.reg 26),
      (8, e.cpu.reg 8), (27, e.cpu.reg 27), (10, ofN C.a.ctx), (11, ofN C.a.node), (12, ofN C.a.slot),
      (13, ofN C.a.cursor)]) (by
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    and_intros <;> first
      | decide | rfl | exact congrArg some g.sp
      | exact congrArg some r10 | exact congrArg some r11 | exact congrArg some r12 | exact congrArg some r13
      | (simp [CPU.reg]; done)) x v hx
  simpa using this

/-- The accesses of LEAVE: fetches and reads of the frame. -/
theorem finQ : ∀ x ∈ leaveAcc C.base 0x134c C.sp, Q C e m' x := by
  have big := g.big
  have hB := g.hB
  intro x hx
  simp only [leaveAcc, List.mem_cons, List.mem_append, List.mem_flatMap, List.mem_range'_1,
    List.not_mem_nil, or_false] at hx
  rcases hx with ⟨k, hk, hx⟩ | hx | hx
  · rcases hx with rfl | rfl
    · exact qFetch _ _
    · have := g.qStack false (q := slot C.sp k) (w := .double) fun i hi =>
        g.stackSlot (by omega) (by simpa [Width.bytes] using hi)
      simpa using this
  · subst hx; exact qFetch _ _
  · subst hx; exact qFetch _ _

end

section
variable {C : Call} (IH : IHyp C) (hBl : frameBytes * levels C.m C.a ≤ C.B) (hBb : C.B ≤ bound)
  (href : entry C.m C.a)
include IH hBl hBb href

theorem wholeG : RunO C (OkTop C) 0x1010 (view0 C) mem0 0x1340 (viewEnd C)
    (fun e m' => Inv C e m' (Wfin C) (fun _ => False)) (12 + 10 + stepsBody C) :=
  RunO.cons ((enterG C).trans (headG C href)) (bodyG IH hBl hBb href)

/-- The whole call: a uniform trace, and for every good entry a finished run that returns 0 with
the walk's whole result in memory when the reference accepts, and `RANGE` with `cursor.out` as at
entry when it refuses. -/
theorem doneG : ∃ A n cs, n ≤ 37 + stepsBody C ∧ (∀ x ∈ cs, x = "ssz_encode_value") ∧
    ∀ e m', Good C e m' → (∀ x ∈ A, Q C e m' x) ∧
      ∃ t, Done C.base e.cpu t A n cs ∧ Ends e t ∧
        (OkTop C → t.reg 10 = 0 ∧ Inv C e m' (Wfin C) (fun _ => False) t.mem) ∧
        (¬OkTop C → t.reg 10 = ofN Status.RANGE ∧ Inv C e m' .empty (fun _ => False) t.mem) := by
  classical
  have W := wholeG IH hBl hBb href
  by_cases hok : OkTop C
  · obtain ⟨A, n, cs, hn, hcs, H⟩ := (W.1 hok).trans okExit
    refine ⟨A ++ leaveAcc C.base 0x134c C.sp, n + 13, cs ++ [], by omega, by simpa using hcs, fun e m' g => ?_⟩
    have pl : Placed C.base e.cpu.mem := g.base ▸ g.adm.placed
    have st0 : E.St C.base e.cpu.mem 0x1010 (view0 C e m') (mem0 e m') e.cpu :=
      ⟨by rw [g.adm.pc, g.base]; rfl, Ssz.RISCV64.Bytes.Auth.refl _, known0 g, rfl⟩
    obtain ⟨R, Qa⟩ := H e m' g
    obtain ⟨s, sg, st⟩ := R pl e.cpu st0
    obtain ⟨t, dT, t10, E, tm⟩ := finish g pl st
    refine ⟨fun x hx => ?_, t, (sg.done dT).cast rfl rfl rfl, E, fun _ => ⟨?_, ?_⟩, fun h => absurd hok h⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact Qa e.cpu pl st0 x hx
      · exact finQ g x hx
    · rw [t10]; rfl
    · rw [tm]; exact st.mem
  · obtain ⟨A, n, cs, hn, hcs, H⟩ := W.2 hok
    refine ⟨A ++ leaveAcc C.base 0x134c C.sp, n + 13, cs ++ [], by omega, by simpa using hcs, fun e m' g => ?_⟩
    have pl : Placed C.base e.cpu.mem := g.base ▸ g.adm.placed
    have st0 : E.St C.base e.cpu.mem 0x1010 (view0 C e m') (mem0 e m') e.cpu :=
      ⟨by rw [g.adm.pc, g.base]; rfl, Ssz.RISCV64.Bytes.Auth.refl _, known0 g, rfl⟩
    obtain ⟨R, Qa⟩ := H e m' g
    obtain ⟨s, sg, st⟩ := R pl e.cpu st0
    obtain ⟨t, dT, t10, E, tm⟩ := finish g pl st
    refine ⟨fun x hx => ?_, t, (sg.done dT).cast rfl rfl rfl, E, fun h => absurd h hok, fun _ => ⟨t10, ?_⟩⟩
    · rcases List.mem_append.mp hx with hx | hx
      · exact Qa e.cpu pl st0 x hx
      · exact finQ g x hx
    · rw [tm]; exact st.mem

end

/-- After a refusal the 16 bytes of `cursor` are as at entry. -/
theorem rollback_state {C : Call} {e : Env} {mem : Memory} (g : Good C e C.m)
    (I : Inv C e C.m .empty (fun _ => False) mem) (hnw : writes C.m C.a = false)
    {p : Crypto.Baseline.Address} (hp : Within C.a.cursor 16 p) : mem.read8 p = C.m p := by
  by_cases h8 : Within C.a.cursor 8 p
  · have hf := g.curFit
    have hc : (ofN C.a.cursor).toNat = C.a.cursor := toNat_of (by omega)
    unfold Within at h8
    have hk : (p - ofN C.a.cursor).toNat < 8 := by bv_omega
    have hpe : p = ofN C.a.cursor + ofN (p - ofN C.a.cursor).toNat := by
      rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]; bv_omega
    have w1 : mem.read64 (ofN C.a.cursor) = ofN (out C.m C.a) := by
      have := I.toInvE.cur64 g; rw [ByteArray.size_empty, Nat.add_zero] at this; exact this
    have w2 : e.cpu.mem.read64 (ofN C.a.cursor) = ofN (out C.m C.a) :=
      read64_of fun i hi => g.adm.memory _
    rw [hpe]
    have := bytes_of_read64 (w1.trans w2.symm) hk
    rw [this, g.adm.memory]
  · exact I.rest p (g.notStack (Or.inl (Or.inr (Or.inr (Or.inl hp))))) h8 (fun ⟨hw, _⟩ => by rw [hnw] at hw; cases hw)

/-- One level of the induction: `EncAt` from `EncAt` at every smaller number of levels. -/
theorem encAt {B : Nat} {m : Bytes} {a : Args} (ent : entry m a) (hBl : frameBytes * levels m a ≤ B)
    (hBb : B ≤ bound)
    (IH : ∀ B' mc ca, entry mc ca → levels mc ca < levels m a → frameBytes * levels mc ca ≤ B' → B' ≤ bound →
      EncAt B' mc ca) : EncAt B m a := by
  have hB : 144 ≤ B := by have := levels_pos ent; unfold frameBytes at hBl; omega
  constructor
  · intro e adm
    have g : Good ⟨e.base, e.cpu.reg 2, B, m, a⟩ e m := ⟨rfl, rfl, ent, ent, adm, fun _ _ => rfl, hB⟩
    obtain ⟨A, n, cs, hn, hcs, H⟩ := doneG (C := ⟨e.base, e.cpu.reg 2, B, m, a⟩) IH hBl hBb ent
    obtain ⟨hq, t, ⟨evs, hrun, hacc, hlen, hcalls⟩, E, hOK, hERR⟩ := H e m g
    refine ⟨?_, ?_⟩
    · obtain ⟨fn, ex, -⟩ := MachineL.exec_of_runCall adm hrun
      exact ⟨fn, _, ex⟩
    · intro fn r ex
      obtain ⟨hf, hr⟩ := Machine.exec_unique ex hrun
      subst hr
      have fp : ∀ x ∈ Machine.accesses evs, Footprint.Ok B e (readable m a) (writable m a) x := by
        intro x hx; exact hq x (by rw [← hacc]; exact hx)
      have hlen' := len_fin (C := ⟨e.base, e.cpu.reg 2, B, m, a⟩) ent
      have hfit : out m a + encodedLength m a < 2 ^ 64 := by
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, h, -⟩ := id ent; exact h
      obtain ⟨hv, hsv⟩ := entry_parts ent
      have hcomp := Ssz.Proofs.Reference.EncodeComposes.encodeComposes m a.desc _ _ hv hsv.1 hsv.2.1
      refine ⟨⟨?_, Footprint.writes_of fp, Footprint.reads_of fp, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · show result m a (t.reg 10).toNat (fun p => t.mem.read8 p)
        unfold result
        by_cases hok : OkTop (⟨e.base, e.cpu.reg 2, B, m, a⟩ : Call)
        · obtain ⟨t10, I⟩ := hOK hok
          obtain ⟨r, hr⟩ := hok
          have hrw : r = Wfin ⟨e.base, e.cpu.reg 2, B, m, a⟩ := (hcomp.2.1 r hr).symm.trans rfl
          show match encodeValue (D m a) m (nodeIndex m a) (slotRef m a) with | _ => _
          rw [hr]
          rw [hrw]
          have st0 : (t.reg 10).toNat = 0 := by rw [t10]; rfl
          exact ⟨st0, ⟨by rw [← hlen']; exact hfit, I.cur⟩, fun hw i => I.ob hw i.val i.isLt (fun h => h)⟩
        · obtain ⟨t10, I⟩ := hERR hok
          cases hv' : encodeValue (D m a) m (nodeIndex m a) (slotRef m a) with
          | ok r => exact absurd ⟨r, hv'⟩ hok
          | error c =>
            have hc := hcomp.2.2 c hv'
            show (t.reg 10).toNat = c
            rw [t10, hc]; rfl
      · intro p hw hs
        show t.mem.read8 p = m p
        by_cases hok : OkTop (⟨e.base, e.cpu.reg 2, B, m, a⟩ : Call)
        · exact (hOK hok).2.rest p hs (fun h => hw (Or.inl h)) (fun h => hw (Or.inr h))
        · exact (hERR hok).2.rest p hs (fun h => hw (Or.inl h)) (fun h => hw (Or.inr h))
      · intro hne p hp
        by_cases hok : OkTop (⟨e.base, e.cpu.reg 2, B, m, a⟩ : Call)
        · obtain ⟨t10, -⟩ := hOK hok
          exact absurd (by show (t.reg 10).toNat = 0; rw [t10]; rfl) hne
        · obtain ⟨t10, I⟩ := hERR hok
          have hnw : writes m a = false := by
            by_contra hw
            have hw' : writes m a = true := by simpa using hw
            obtain ⟨-, -, -, -, -, -, -, -, -, -, hacc', -⟩ := id ent
            obtain ⟨b, hb⟩ := hacc' hw'
            exact hok ⟨b, hb⟩
          exact rollback_state (C := ⟨e.base, e.cpu.reg 2, B, m, a⟩) g I hnw hp
      · intro c hc
        have hc' : c ∈ Machine.calls e.base evs := hc
        rw [hcalls] at hc'
        rw [hcs c hc']; exact List.mem_singleton.mpr rfl
      · exact (Machine.stackUse_le B e evs).trans (hBb.trans (le_of_eq bound_eq))
      · show evs.length ≤ stepBound m a
        have := steps_ok (C := ⟨e.base, e.cpu.reg 2, B, m, a⟩) ent
        rw [hlen]; exact Nat.le_trans hn this
      · show fn.cpu.pc = _ ∧ _
        rw [hf]
        exact ⟨E.pc, E.sp, E.saved⟩
  · intro base sp
    obtain ⟨A, n, cs, -, -, H⟩ := doneG (C := ⟨base, sp, B, m, a⟩) IH hBl hBb ent
    refine ⟨A, n, cs, fun e m' hb hsp ent' adm agree fuel out trace hrun => ?_⟩
    have g : Good ⟨base, sp, B, m, a⟩ e m' := ⟨hb, hsp, ent, ent', adm, agree, hB⟩
    obtain ⟨-, t, ⟨evs, hrun', hacc, hlen, hcalls⟩, -⟩ := H e m' g
    rw [hb] at hrun
    have hu := Ssz.RISCV64.runWith_unique hrun' hrun
    simp only [Prod.mk.injEq] at hu
    obtain ⟨-, rfl⟩ := hu
    exact ⟨hacc, hlen, by rw [hb]; exact hcalls⟩

/-- `EncAt` at every entry and every stack bound that holds the frames of its levels. -/
theorem encAll : EncAll := by
  suffices h : ∀ n B m a, levels m a < n → entry m a → frameBytes * levels m a ≤ B → B ≤ bound → EncAt B m a from
    fun B m a ent h1 h2 => h _ B m a (Nat.lt_succ_self _) ent h1 h2
  intro n
  induction n with
  | zero => intro B m a h; omega
  | succ n ih =>
    intro B m a hl ent h1 h2
    exact encAt ent h1 h2 fun B' mc ca ent' hlt h1' h2' => ih B' mc ca (by omega) ent' h1' h2'

/-- Section 8, all groups: from every admissible entry that meets the contract's entry
conditions, the modeled call terminates, and every run returns `SSZ_OK` with `cursor.out`
moved past the encoding and the encoding written when `ctx.write` is 1, writes only its
footprint, reads only readable or writable bytes, changes nothing else outside its stack
region, calls only itself, stays in 1728 stack bytes and `stepBound` instructions, and
returns under the LP64D ABI. -/
theorem equal : spec.Equal .riscv64 stepBound machine := by
  rw [MachineL.equal_iff]
  intro m a ent
  have := levels_le ent
  exact (encAll bound m a ent (by unfold frameBytes bound; omega) le_rfl).1

/-- Section 8, confidentiality: two runs from entries with the same public state and the
same readable bytes have the same reads, writes, calls and step count. -/
theorem public_trace : spec.PublicTrace machine := by
  intro e₁ e₂ m₁ m₂ a f₁ f₂ r₁ r₂ ent₁ ent₂ adm₁ adm₂ same agree ex₁ ex₂
  obtain ⟨hb, -, hregs⟩ := same
  have hsp : e₁.cpu.reg 2 = e₂.cpu.reg 2 := hregs 2 (by decide)
  have hl := levels_le ent₁
  have T := (encAll bound m₁ a ent₁ (by unfold frameBytes bound; omega) le_rfl).2 e₁.base (e₁.cpu.reg 2)
  obtain ⟨A, n, cs, H⟩ := T
  have g₁ : Good ⟨e₁.base, e₁.cpu.reg 2, bound, m₁, a⟩ e₁ m₁ :=
    ⟨rfl, rfl, ent₁, ent₁, adm₁, fun _ _ => rfl, show 144 ≤ 1728 by decide⟩
  have agree' : ∀ p, pubRead m₁ a p → m₂ p = m₁ p := fun p hp => (agree p (g₁.rd hp) (fun h => h)).symm
  obtain ⟨fuel₁, tr₁, run₁, -, -, rfl⟩ := ex₁
  obtain ⟨fuel₂, tr₂, run₂, -, -, rfl⟩ := ex₂
  obtain ⟨acc₁, len₁, calls₁⟩ := H e₁ m₁ rfl rfl ent₁ adm₁ (fun _ _ => rfl) fuel₁ _ tr₁ run₁
  obtain ⟨acc₂, len₂, calls₂⟩ := H e₂ m₂ hb.symm hsp.symm ent₂ adm₂ agree' fuel₂ _ tr₂ run₂
  have hacc : Machine.accesses tr₁ = Machine.accesses tr₂ := by rw [acc₁, acc₂]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Footprint.dataBytes_congr hacc hsp hb
  · exact Footprint.dataBytes_congr hacc hsp hb
  · show Machine.calls e₁.base tr₁ = Machine.calls e₂.base tr₂
    rw [calls₁, calls₂]
  · show tr₁.length = tr₂.length
    rw [len₁, len₂]

end Ssz.RISCV64.ssz_encode_value
