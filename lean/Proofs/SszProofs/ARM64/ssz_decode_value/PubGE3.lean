import SszProofs.ARM64.ssz_decode_value.PubGB3
import SszProofs.ARM64.ssz_decode_value.PubGE2

namespace Ssz.ARM64.ssz_decode_value.Pub

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut)
open Ssz.Layout (u64At roundUp8 SlotRef)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Reference (DState decStep decFinish decFixedEntries DecChild nodeRec partRefWrite checkOffsets)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall elemStart varTable nestedStep nestedStart)
open Ssz.ARM64.ssz_decode_value

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem Acc.regE {u₀ u v : State} {evs₀ L E : List Event} {o : Nat} {rd : BitVec 5} {val : BitVec 64}
    (acc : Acc e m a u₀ evs₀ u L) (sg : Seg e.base e.sha (ret e) u v E)
    (ctx : Ctx e.base e.sha (T0 e) F18 (WS e m a) v)
    (good : Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a) E)
    (r : RegOut e.base o u v rd val) (hr : rd ≠ 19#5 ∧ rd ≠ 20#5 ∧ rd ≠ 21#5 := by decide) :
    Acc e m a u₀ evs₀ v (L ++ E) :=
  acc.ext sg ctx good (fun j hj => r.other _ (by
    rcases hj with rfl | rfl | rfl
    · exact fun h => hr.1 h.symm
    · exact fun h => hr.2.1 h.symm
    · exact fun h => hr.2.2 h.symm)) (fun p _ => by rw [r.mem])

private theorem prCode6572 : PartRefCode 7820 28#5 27#5 := ⟨by decide, i7820, i7824, i7828, i7832, i7836⟩

/-- Allocation and cursor update before the fixed-element loop. -/
def ev6568 (base sp : BitVec 64) (ctx cursor r elem : Nat) (w : Bool) : List Event :=
  [aev base 7816 sp false (BitVec.ofNat 64 cursor + 8#64)] ++ prEv base sp 7820 ctx r w ++
    [aev base 7840 sp false (BitVec.ofNat 64 elem + 32#64),
      pev base 7844 sp, pev base 7848 sp, pev base 7852 sp, pev base 7856 sp,
      aev base 7860 sp true (BitVec.ofNat 64 cursor + 8#64)]

theorem pe6568_trace (he : entry m a) (A : Adm e m a) {u : State} {evs : List Event}
    {r b : Nat} {stp : DState} (core : Core e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 7816) (pe : PEAt m a u r b stp)
    (hes : (en m a).sszSize ≠ 0) (h0 : scope m a ≠ 0) (hdiv : scope m a % (en m a).sszSize = 0)
    (hlen : cnt m a ≤ (nd m a).length)
    (x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (cnt m a)) :
    let L := ev6568 e.base (T0 e).sp a.ctx a.cursor r ((D m a).nodeAddr (nd m a).element) (writes m a)
    ∃ (_ : EF m a r b stp) (v : State),
      EIP e m a r b stp 0 v (evs ++ L) (elemStart (D m a) (nodeIndex m a) r b (scope m a) stp) ∧
      Seg e.base e.sha (ret e) u v L := by
  have acc := Acc.start core
  have hlen' : cnt m a ≤ (nd m a).length := hlen
  have hs := pe.seq
  have hel := pe_elem he hs
  have scl := pe_scope_lt he pe.part
  have mw2 := pe_start_lt he hs hes
  have F : EF m a r b stp := ⟨pe.part, pe.walk, hs, hes, h0, hdiv, hlen', hel, scl, pe_ess_lt he hs⟩
  have cl := e_cnt_lt F
  have nlt : stp.next < 2 ^ 64 := part_next_lt he pe.part
  have hpw : (partRefWrite r stp.next b (cnt m a)).2.size = 16 := pe_pr_size _ _
  have hes1 : (elemStart (D m a) (nodeIndex m a) r b (scope m a) stp).writes =
      [partRefWrite r stp.next b (cnt m a)] := by
    show stp.writes ++ [partRefWrite r stp.next b (cnt m a)] = _
    rw [pe_nil pe.part]; rfl
  have hr : writes m a = true → r + 16 ≤ 2 ^ 64 ∧ ∀ j, j < 16 → valueRegion m a (BitVec.ofNat 64 (r + j)) := by
    intro hw
    have hstep : wv m a = decFinish (slotRef m a) (decFixedEntries (kid m a) (nd m a).element (cnt m a) stp.next
        (en m a).memSize b (en m a).sszSize (elemStart (D m a) (nodeIndex m a) r b (scope m a) stp)) := by
      rw [wv_eq, pe.walk, pe_elems_fixed hes h0 hdiv hlen']
    obtain ⟨h1, h2⟩ := pe_final_mem he hw hstep
      (fun s h => by unfold decFixedEntries at h; exact fold_prefix _ (fun _ _ _ h' => kid_prefix h') _ _ _ h)
      (w := partRefWrite r stp.next b (cnt m a)) (by rw [hes1]; exact List.mem_singleton_self _)
    rw [hpw] at h1 h2
    exact ⟨by have := h1 (r + 15) (by show r ≤ r + 15; omega) (by show r + 15 < r + 16; omega); omega,
      fun j hj => h2 j hj⟩
  -- 7816: X28 = next
  obtain ⟨u1, s1, c1, r1, g1⟩ := pe_curN he A acc.core pe.cur pc (by decide) i7816 rfl (by decide)
  have core1 := acc.regE s1 c1 g1 r1
  have pe1 := pe.keep (fun j hj => r1.other _ (pe_free hj (by decide))) r1.mem
  -- 7820 to 7836: the `PartRef`
  obtain ⟨v, core', pcv, regs, bytes, keep⟩ := partref_dec_ev he A prCode6572 (by decide) (by decide)
    core1 r1.pc pe1.regs.x22 pe1.regs.x23 r1.val (cnt := cnt m a)
    (by rw [r1.other _ (by decide), x27])
    (fun hw => pe_base partBase he hw pe.part) nlt (by omega) hr
  have cur2 : CurAt m a v (stp.store (partRefWrite r stp.next b (cnt m a))) :=
    pe_cur_store he A hpw pe1.cur hr (fun _ q y hl => by rw [pe_nil pe.part] at hl; simp [lastStore] at hl)
      bytes keep
  have kv : ∀ j : BitVec 5, j ≠ 16#5 → j ≠ 28#5 → v.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j h1 h2 => by
    rw [regs j h1, r1.other _ h2]
  -- 7840: X11 = the element's mem_size
  obtain ⟨nf3, nr3⟩ := node_bytes he _ hel 32 (by omega)
  have ok3 := rdok he A nf3 nr3
  have v3 := rd_val0 A nf3 nr3
  have g3 := good_rd A nf3 nr3 7840
  rw [← ofNat_add] at ok3 v3 g3
  obtain ⟨u3, q3, c3, r3⟩ := step_ld (ret := ret e) core'.ctx pcv (by decide) i7840 (by decide) (by decide)
    (by rw [kv _ (by decide) (by decide)]; exact pe.x26) ok3
  have core3 := core'.regE q3 c3 g3 r3
  have x11a : u3.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (en m a).memSize := by rw [r3.val, v3]; rfl
  -- 7844: X11 = mem_size × count
  obtain ⟨u4, q4, c4, r4⟩ := step_madd (ret := ret e) c3 r3.pc (by decide) i7844 (by decide) (by decide)
  have core4 := core3.regE q4 c4 (good_pev1 A 7844) r4
  have x11b : u4.readReg64 (.gpr 11#5) = BitVec.ofNat 64 ((en m a).memSize * cnt m a) := by
    rw [r4.val, pe_hz, BitVec.zero_add, x11a, r3.other _ (by decide), regs _ (by decide), r1.other _ (by decide), x27,
      ← BitVec.ofNat_mul]
  -- 7848, 7852: ROUND8
  obtain ⟨u5, q5, c5, r5⟩ := step_addi (ret := ret e) c4 r4.pc (by decide) i7848 (by decide) (by decide)
  have core5 := core4.regE q5 c5 (good_pev1 A 7848) r5
  have x11c : u5.readReg64 (.gpr 11#5) = BitVec.ofNat 64 ((en m a).memSize * cnt m a + 7) := by
    rw [r5.val, x11b, show ((7#12 : BitVec 12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, ofNat_add]
  obtain ⟨u6, q6, c6, r6⟩ := step_andi (ret := ret e) c5 r5.pc (by decide) i7852 (by decide) (by decide)
  have core6 := core5.regE q6 c6 (good_pev1 A 7852) r6
  have x11d : u6.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (((en m a).memSize * cnt m a + 7) % 2 ^ 64 / 8 * 8) := by
    rw [r6.val, x11c]; exact pe_round8w _ _ (by decide)
  -- 7856: X11 = next + ROUND8
  obtain ⟨u7, q7, c7, r7⟩ := step_addr (ret := ret e) c6 r6.pc (by decide) i7856 (by decide) (by decide)
  have core7 := core6.regE q7 c7 (good_pev1 A 7856) r7
  have k7 : ∀ j : BitVec 5, j ≠ 11#5 → u7.readReg64 (.gpr j) = v.readReg64 (.gpr j) := fun j hj => by
    rw [r7.other _ hj, r6.other _ hj, r5.other _ hj, r4.other _ hj, r3.other _ hj]
  have x11e : u7.readReg64 (.gpr 11#5) =
      BitVec.ofNat 64 (stp.next + roundUp8 ((en m a).memSize * cnt m a)) := by
    rw [r7.val, x11d, r6.other _ (by decide), r5.other _ (by decide), r4.other _ (by decide),
      r3.other _ (by decide), regs _ (by decide), r1.val, ofNat_add]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat]
    unfold roundUp8
    omega
  -- 7860: cursor.next := X11
  have x21 : u7.readReg64 (.gpr 21#5) = BitVec.ofNat 64 a.cursor := core7.x21
  obtain ⟨u8, s8, c8, pc8, m8, rg8, _⟩ := step_str (ret := ret e) core7.ctx r7.pc (by decide) i7860
    (by rw [x21]; exact cur_wr8E he A core7.ctx) (by rw [x21]; exact cur_ws8 he)
  rw [x21] at s8 m8
  have hc16 : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  have core8 := core7.ext s8 c8 (good_cur he A (c := 8) (by omega) 7860 true) (fun j _ => rg8 j) (fun p hp => by
    rw [m8, read8_write64_out]
    intro hw
    have hs1 : Contract.stack e p := in_frame A (by unfold Within at hp; unfold S0 at hp ⊢; bv_omega)
    exact cur_not_stack A (by unfold Ssz.Layout.Within; unfold Within at hw; bv_omega) hs1)
  have m7 : u7.mem = v.mem := by rw [r7.mem, r6.mem, r5.mem, r4.mem, r3.mem]
  have si2 : StoresIn m a (stp.store (partRefWrite r stp.next b (cnt m a))) :=
    pe_storesIn_one hpw (by show stp.writes ++ _ = _; rw [pe_nil pe.part]; rfl) hr
  have cur8 : CurAt m a u8 (elemStart (D m a) (nodeIndex m a) r b (scope m a) stp) :=
    pe_next_store he A (g_cur cur2 m7) si2 (by rw [m8, x11e])
  have k8 : ∀ j : BitVec 5, j ≠ 11#5 → j ≠ 16#5 → j ≠ 28#5 → u8.readReg64 (.gpr j) = u.readReg64 (.gpr j) :=
    fun j h1 h2 h3 => by rw [rg8, k7 _ h1, kv _ h2 h3]
  refine ⟨F, u8, ?_, ?_⟩
  · refine ⟨?_, pc8, Nat.zero_le _, ?_, ?_, ?_, ?_, cur8, pe_storesIn_one hpw hes1 hr, rfl⟩
    · simpa only [ev6568, List.append_assoc, List.cons_append, List.nil_append, sp_T0] using core8.core
    · rw [k8 _ (by decide) (by decide) (by decide), x27, Nat.sub_zero]
    · rw [rg8, k7 _ (by decide), regs _ (by decide), r1.val, Nat.zero_mul, Nat.add_zero]
    · rw [k8 _ (by decide) (by decide) (by decide)]; exact pe.x26
    · rw [k8 _ (by decide) (by decide) (by decide)]; exact pe.regs.x23
  · simpa only [ev6568, List.append_assoc, List.cons_append, List.nil_append, sp_T0] using core8.seg

end

/-- Pair the allocation and follow the fixed-element loop. -/
theorem pe6568_pair {e₁ e₂ : Env} {m₁ m₂ : Bytes} {a : Args}
    (pr : Pr e₁ e₂ m₁ m₂ a) (ih : IHypP m₁ a) (J : J288P e₁ e₂ m₁ m₂ a)
    {u₁ u₂ : State} {evs₁ evs₂ : List Event} {r b : Nat} {stp : DState}
    (core₁ : Core e₁ m₁ a u₁ evs₁) (core₂ : Core e₂ m₂ a u₂ evs₂)
    (pc₁ : u₁.pc = e₁.base + BitVec.ofNat 64 7816) (pc₂ : u₂.pc = e₂.base + BitVec.ofNat 64 7816)
    (pe₁ : PEAt m₁ a u₁ r b stp) (pe₂ : PEAt m₂ a u₂ r b stp)
    (hes : (en m₁ a).sszSize ≠ 0) (h0 : scope m₁ a ≠ 0) (hdiv : scope m₁ a % (en m₁ a).sszSize = 0)
    (hlen : cnt m₁ a ≤ (nd m₁ a).length)
    (x27₁ : u₁.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (cnt m₁ a))
    (x27₂ : u₂.readReg64 (.gpr 27#5) = BitVec.ofNat 64 (cnt m₂ a)) : RestTwo e₁ e₂ u₁ u₂ := by
  obtain ⟨ndEq, elemEq, addrEq, scopeEq, cntEq⟩ := sameE_of_pr pr pe₁.seq
  have he₂ : (en m₂ a).sszSize ≠ 0 := by rw [elemEq]; exact hes
  have h0₂ : scope m₂ a ≠ 0 := by rw [scopeEq]; exact h0
  have hd₂ : scope m₂ a % (en m₂ a).sszSize = 0 := by rw [scopeEq, elemEq]; exact hdiv
  have hl₂ : cnt m₂ a ≤ (nd m₂ a).length := by rw [cntEq, ndEq]; exact hlen
  obtain ⟨F₁, v₁, I₁, s₁⟩ := pe6568_trace pr.he₁ pr.A₁ core₁ pc₁ pe₁ hes h0 hdiv hlen x27₁
  obtain ⟨F₂, v₂, I₂, s₂⟩ := pe6568_trace pr.he₂ pr.A₂ core₂ pc₂ pe₂ he₂ h0₂ hd₂ hl₂ x27₂
  have ra := refAgree_of_pr pr
  have sameStart : elemStart (D m₂ a) (nodeIndex m₂ a) r b (scope m₂ a) stp =
      elemStart (D m₁ a) (nodeIndex m₁ a) r b (scope m₁ a) stp := by
    unfold elemStart
    change { stp.store (partRefWrite r stp.next b (cnt m₂ a)) with
      next := stp.next + roundUp8 ((en m₂ a).memSize * cnt m₂ a) } =
      { stp.store (partRefWrite r stp.next b (cnt m₁ a)) with
        next := stp.next + roundUp8 ((en m₁ a).memSize * cnt m₁ a) }
    rw [elemEq, cntEq]
  rw [sameStart] at I₂
  have front := two_of_pr s₁ s₂ (by rw [pr.base, pge_T0 pr, ndEq, addrEq, ra.writes])
  exact front.rest (pge_e_loop errNZ callStores pr ih J F₁ F₂ _ 0 v₁ _ v₂ _ _ rfl I₁ I₂)

/-- The state at 8204 after `k` entries. -/
structure NIP (e : Env) (m : Bytes) (a : Args) (r b : Nat) (stp : DState) (count k : Nat) (u : State)
    (evs : List Event) (stk : DState) : Prop where
  core : Core e m a u evs
  pc : u.pc = e.base + BitVec.ofNat 64 8204
  kle : k ≤ count
  x24 : u.readReg64 (.gpr 24#5) = BitVec.ofNat 64 k
  x25 : u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (scope m a)
  x26 : u.readReg64 (.gpr 26#5) = BitVec.ofNat 64 ((D m a).nodeAddr (nd m a).element)
  x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 count
  w168 : u.mem.read64 (S0 e.state + BitVec.ofNat 64 168) = BitVec.ofNat 64 (pos m a)
  cur : CurAt m a u stk
  si : StoresIn m a stk
  walk : (List.range k).foldlM (nestedStep m (kid m a) (nd m a).element (pos m a) (scope m a) count)
    (nestedStart r b stp count) = .ok stk

section
variable {e : Env} {m : Bytes} {a : Args}
private theorem prCode6920 : PartRefCode 8168 28#5 27#5 := ⟨by decide, i8168, i8172, i8176, i8180, i8184⟩

/-- Save the offset-table base and start the loop over variable-size elements. -/
def ev6916 (base sp stack : BitVec 64) (ctx cursor r : Nat) (w : Bool) : List Event :=
  [aev base 8164 sp false (BitVec.ofNat 64 cursor + 8#64)] ++ prEv base sp 8168 ctx r w ++
    [pev base 8188 sp, aev base 8192 sp true (BitVec.ofNat 64 cursor + 0#64),
      aev base 8196 sp true (stack + 168#64), pev base 8200 sp]

theorem pe6916_trace (he : entry m a) (A : Adm e m a) {u : State} {evs : List Event}
    {r b count : Nat} {stp : DState} (core : Core e m a u evs)
    (pc : u.pc = e.base + BitVec.ofNat 64 8164) (pe : PEAt m a u r b stp)
    (hes : (en m a).sszSize = 0) (hne : ¬((nd m a).kind ≠ Ssz.Layout.kindVector ∧ scope m a = 0))
    (htab : varTable m (nd m a) (scope m a) (endAddr m a) (pos m a) = .ok count)
    (hchk : checkOffsets m (pos m a) (scope m a) count = .ok ())
    (x27 : u.readReg64 (.gpr 27#5) = BitVec.ofNat 64 count)
    (x11 : u.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (pos m a)) :
    let L := ev6916 e.base (T0 e).sp (S0 e.state) a.ctx a.cursor r (writes m a)
    ∃ (_ : NF m a r b stp count) (v : State),
      NIP e m a r b stp count 0 v (evs ++ L) (nestedStart r b stp count) ∧
      Seg e.base e.sha (ret e) u v L := by
  have acc := Acc.start core
  have hs := pe.seq
  have scl := pe_scope_lt he pe.part
  obtain ⟨fit, fsc⟩ := pe_tab_fit htab
  have F : NF m a r b stp count := ⟨pe.part, pe.walk, hs, hes, hne, htab, hchk, scl, fit, fsc⟩
  have e63 := pe_e63 he
  have hpp : stp.pos = pos m a := pe_pos pe.part
  have hr := pe_nested_hr he pe.part pe.walk hes hne htab hchk
  have nlt : stp.next < 2 ^ 64 := part_next_lt he pe.part
  have hpw : (partRefWrite r stp.next b count).2.size = 16 := pe_pr_size _ _
  have hc16 : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  -- 8164: X28 = next
  obtain ⟨u1, s1, c1, r1, g1⟩ := pe_curN he A acc.core pe.cur pc (by decide) i8164 rfl (by decide)
  have core1 := acc.regE s1 c1 g1 r1
  have pe1 := pe.keep (fun j hj => r1.other _ (pe_free hj (by decide))) r1.mem
  -- 8168 to 8184: the `PartRef`
  obtain ⟨v, core', pcv, regs, bytes, keep⟩ := partref_dec_ev he A prCode6920 (by decide) (by decide)
    core1 r1.pc pe1.regs.x22 pe1.regs.x23 r1.val (cnt := count)
    (by rw [r1.other _ (by decide), x27])
    (fun hw => pe_base partBase he hw pe.part) nlt (by omega) hr
  have cur2 : CurAt m a v (stp.store (partRefWrite r stp.next b count)) :=
    pe_cur_store he A hpw pe1.cur hr (fun _ q y hl => by rw [pe_nil pe.part] at hl; simp [lastStore] at hl)
      bytes keep
  have si2 : StoresIn m a (stp.store (partRefWrite r stp.next b count)) :=
    pe_storesIn_one hpw (by show stp.writes ++ _ = _; rw [pe_nil pe.part]; rfl) hr
  have kv : ∀ j : BitVec 5, j ≠ 16#5 → j ≠ 28#5 → v.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j h1 h2 => by
    rw [regs j h1, r1.other _ h2]
  -- 8188: X12 = t + 4 × count
  obtain ⟨u3, q3, c3, r3⟩ := step_addl (ret := ret e) core'.ctx pcv (by decide) i8188 (by decide) (by decide)
    (by decide)
  have core3 := core'.regE q3 c3 (good_pev1 A 8188) r3
  have v12 : u3.readReg64 (.gpr 12#5) = BitVec.ofNat 64 (pos m a + 4 * count) := by
    rw [r3.val, kv _ (by decide) (by decide), kv _ (by decide) (by decide), x11, x27]
    exact pe_reg4 (by omega)
  -- 8192: cursor.pos := X12
  have x21 : u3.readReg64 (.gpr 21#5) = BitVec.ofNat 64 a.cursor := core3.x21
  obtain ⟨u4, s4, c4, pc4, m4, rg4, _⟩ := step_str (ret := ret e) core3.ctx r3.pc (by decide) i8192
    (by rw [x21]; exact cur_wr he A core3.ctx) (by rw [x21]; exact cur_wsF he)
  rw [x21] at s4 m4
  have core4 := core3.ext s4 c4 (good_cur he A (c := 0) (by omega) 8192 true) (fun j _ => rg4 j) (fun p hp => by
    rw [m4, read8_write64_out]
    intro hw
    have hs1 : Contract.stack e p := in_frame A (by unfold Within at hp; unfold S0 at hp ⊢; bv_omega)
    exact cur_not_stack A (by unfold Ssz.Layout.Within; unfold Within at hw; bv_omega) hs1)
  have cur4 : CurAt m a u4 { stp.store (partRefWrite r stp.next b count) with pos := pos m a + 4 * count } :=
    pe_pos_store he A (by omega) (g_cur cur2 r3.mem) si2 (by rw [m4, v12])
  -- 8196: str X11, [sp, #168]
  obtain ⟨u5, s5, c5, pc5, m5, rg5⟩ := st_loc A c4 pc4 (by decide) i8196 (k := 168) (by omega) (by omega)
  have core5 := core4.ext s5 c5 (fr_good A (c := 168) (by omega) 8196 true) (fun j _ => rg5 j) (fun p hp => by
    rw [m5, read8_write64_out]
    intro hw; unfold Within at hp hw; unfold S0 at hp hw; bv_omega)
  have si5 : StoresIn m a { stp.store (partRefWrite r stp.next b count) with pos := pos m a + 4 * count } :=
    pe_storesIn_one hpw (by show stp.writes ++ _ = _; rw [pe_nil pe.part]; rfl) hr
  have cur5 := curAt_keep he A cur4 si5 (frame_out A (c := 168) (by omega) m5)
  have w168 : u5.mem.read64 (S0 e.state + BitVec.ofNat 64 168) = BitVec.ofNat 64 (pos m a) := by
    rw [m5, read64_write64_same, rg4, r3.other _ (by decide), kv _ (by decide) (by decide), x11]
  -- 8200: X24 = 0
  obtain ⟨u6, q6, c6, r6⟩ := step_movz (ret := ret e) c5 pc5 (by decide) i8200 (by decide) (by decide)
  have core6 := core5.regE q6 c6 (good_pev1 A 8200) r6
  have k6 : ∀ j : BitVec 5, j ≠ 12#5 → j ≠ 16#5 → j ≠ 24#5 → j ≠ 28#5 →
      u6.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j h12 h16 h24 h28 => by
    rw [r6.other _ h24, rg5, rg4, r3.other _ h12, kv _ h16 h28]
  have hns : nestedStart r b stp count =
      { stp.store (partRefWrite r stp.next b count) with pos := pos m a + 4 * count } := by
    unfold nestedStart; rw [← hpp]; rfl
  refine ⟨F, u6, ?_, ?_⟩
  · refine ⟨?_, r6.pc, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_,
      by rw [hns]; exact g_cur cur5 r6.mem, by rw [hns]; exact si5, rfl⟩
    · simpa only [ev6916, List.append_assoc, List.cons_append, List.nil_append, sp_T0] using core6.core
    · rw [r6.val]; rfl
    · rw [k6 _ (by decide) (by decide) (by decide) (by decide)]; exact pe.regs.x25
    · rw [k6 _ (by decide) (by decide) (by decide) (by decide)]; exact pe.x26
    · rw [k6 _ (by decide) (by decide) (by decide) (by decide)]; exact x27
    · rw [r6.mem]; exact w168
  · simpa only [ev6916, List.append_assoc, List.cons_append, List.nil_append, sp_T0] using core6.seg

end

end Ssz.ARM64.ssz_decode_value.Pub
