import SszProofs.ARM64.ssz_decode_value.PathE10

/-!
Group (e), 7816 to 7860: the `PartRef` of a part of fixed-size elements (`WRITE_PARTREF`
7820 to 7836, count X27), then `cursor.next := next + ROUND8 (mem_size × count)` (7840 to
7860), then the loop of label 52 (`e_loop`).

- `pe_next_store`: `CurAt` after the store of `cursor.next`.
- `pe6568 : PE6568 stB` (the `stB` of `Paths`), from the reference facts `ErrNZ` and
  `CallStores`.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At roundUp8 SlotRef)
open Ssz.Proofs.Reference.DecodeWalk (HoldsStores lastStore)
open Ssz.Reference (DState decStep decFinish decFixedEntries DecChild nodeRec partRefWrite)
open Ssz.Proofs.Reference.CallSite.DecodeRel (PartAt DecCall elemStart)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

section
variable {e : Env} {m : Bytes} {a : Args}

theorem cur_wr8E (he : entry m a) (A : Adm e m a) {u : State} {F : Nat → Bool} {W : BitVec 64 → Prop}
    (c : Ctx e.base e.sha (T0 e) F W u) : u.mem.canWrite (BitVec.ofNat 64 a.cursor + 8#64) 8 = true := by
  have hc : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  have h : ∀ k, k < 16 → u.mem.canWrite (BitVec.ofNat 64 a.cursor + 0#64 + BitVec.ofNat 64 k) 1 = true := by
    intro k hk
    rw [(c.keep _).2, (enter_regs e.state 192).2.2.2.2.2, enter_canWrite, BitVec.add_zero]
    apply (A.writePerm _ (Or.inl _)).2
    unfold Ssz.Layout.Within; bv_omega
  have := canWrite_range _ _ 16 8 8 (by omega) h
  rw [BitVec.add_zero] at this
  exact this

theorem cur_ws8 (he : entry m a) : ∀ p, Within (BitVec.ofNat 64 a.cursor + 8#64) 8 p → WS e m a p := by
  have hc : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  intro p hp
  exact Or.inl (Or.inl (by unfold Ssz.Layout.Within; unfold Within at hp; bv_omega))

/-- `CurAt` after the store of `cursor.next`. -/
theorem pe_next_store (he : entry m a) (A : Adm e m a) {t u : State} {st : DState} {x : Nat}
    (cur : CurAt m a t st) (si : StoresIn m a st)
    (hm : u.mem = t.mem.write64 (BitVec.ofNat 64 a.cursor + 8#64) (BitVec.ofNat 64 x)) :
    CurAt m a u { st with next := x } := by
  have hc : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  have out : ∀ p, ¬Ssz.Layout.Within (a.cursor + 8) 8 p → u.mem.read8 p = t.mem.read8 p := fun p hp => by
    rw [hm, read8_write64_out]
    intro hw; apply hp; unfold Ssz.Layout.Within; unfold Within at hw; bv_omega
  refine ⟨?_, ?_, fun hw => ?_⟩
  · show u64At _ a.cursor = st.pos
    rw [← cur.pos]
    exact u64At_congr fun i hi => out _ (by
      unfold Ssz.Layout.Within Ssz.Layout.addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega)
  · show u64At _ (a.cursor + 8) = x % 2 ^ 64
    have e8 : BitVec.ofNat 64 (a.cursor + 8) = BitVec.ofNat 64 a.cursor + 8#64 := by
      rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ofNat_add]
    rw [u64At_read64 _ u.mem (fun _ => rfl), e8, hm, read64_write64_same, BitVec.toNat_ofNat]
  · intro p y hl
    rw [← cur.stores hw p y hl]
    obtain ⟨hp64, hv⟩ := si hw p y hl
    have hnc := (vr_facts he A hw hv).2.2.2.2.1
    simp only [Ssz.Layout.byteAt, Ssz.Layout.addr]
    rw [out _ (fun h => hnc (by
      unfold Ssz.Layout.Within at h ⊢; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp64] at *; omega))]

theorem pe_hz (t : State) : t.readReg64 .xzr = 0#64 := rfl

/-- 7816 to 7864, then the loop. -/
theorem pe6568 (en' : ErrNZ) (cs : CallStores) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a)
    (j288 : J288 stB e m a) : PE6568 stB e m a := by
  intro u evs r b stp core hl pc pe hes h0 hdiv hlen x27
  have hlen' : cnt m a ≤ (nd m a).length := hlen
  have hs := pe.seq
  have hel := pe_elem he hs
  have scl := pe_scope_lt he pe.part
  have mw2 := pe_start_lt he hs hes
  have F : EF m a r b stp := ⟨pe.part, pe.walk, hs, hes, h0, hdiv, hlen', hel, scl, pe_ess_lt he hs⟩
  have cl := e_cnt_lt F
  have nlt : stp.next < 2 ^ 64 := part_next_lt he pe.part
  have hst := stB_big m a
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
  obtain ⟨u1, s1, c1, r1, g1⟩ := pe_curN he A core pe.cur pc (by decide) i7816 rfl (by decide)
  have core1 := core.reg s1 c1 g1 r1
  have pe1 := pe.keep (fun j hj => r1.other _ (pe_free hj (by decide))) r1.mem
  -- 7820 to 7836: the `PartRef`
  obtain ⟨v, evs', core', hl', pcv, regs, bytes, keep⟩ := pe_partref he A peCode6572 (by decide) core1 r1.pc
    pe1.regs.x22 pe1.regs.x23 r1.val (cnt := cnt m a)
    (fun t ht => by rw [ht _ (by decide), r1.other _ (by decide), x27])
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
  have core3 := core'.reg q3 c3 g3 r3
  have x11a : u3.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (en m a).memSize := by rw [r3.val, v3]; rfl
  -- 7844: X11 = mem_size × count
  obtain ⟨u4, q4, c4, r4⟩ := step_madd (ret := ret e) c3 r3.pc (by decide) i7844 (by decide) (by decide)
  have core4 := core3.reg q4 c4 (good_pev1 A 7844) r4
  have x11b : u4.readReg64 (.gpr 11#5) = BitVec.ofNat 64 ((en m a).memSize * cnt m a) := by
    rw [r4.val, pe_hz, BitVec.zero_add, x11a, r3.other _ (by decide), regs _ (by decide), r1.other _ (by decide), x27,
      ← BitVec.ofNat_mul]
  -- 7848, 7852: ROUND8
  obtain ⟨u5, q5, c5, r5⟩ := step_addi (ret := ret e) c4 r4.pc (by decide) i7848 (by decide) (by decide)
  have core5 := core4.reg q5 c5 (good_pev1 A 7848) r5
  have x11c : u5.readReg64 (.gpr 11#5) = BitVec.ofNat 64 ((en m a).memSize * cnt m a + 7) := by
    rw [r5.val, x11b, show ((7#12 : BitVec 12).zeroExtend 64 : BitVec 64) = BitVec.ofNat 64 7 from rfl, ofNat_add]
  obtain ⟨u6, q6, c6, r6⟩ := step_andi (ret := ret e) c5 r5.pc (by decide) i7852 (by decide) (by decide)
  have core6 := core5.reg q6 c6 (good_pev1 A 7852) r6
  have x11d : u6.readReg64 (.gpr 11#5) = BitVec.ofNat 64 (((en m a).memSize * cnt m a + 7) % 2 ^ 64 / 8 * 8) := by
    rw [r6.val, x11c]; exact pe_round8w _ _ (by decide)
  -- 7856: X11 = next + ROUND8
  obtain ⟨u7, q7, c7, r7⟩ := step_addr (ret := ret e) c6 r6.pc (by decide) i7856 (by decide) (by decide)
  have core7 := core6.reg q7 c7 (good_pev1 A 7856) r7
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
  refine e_loop en' cs he A ih j288 F _ 0 u8 _ _ rfl ⟨core8, ?_, by rw [pc8], Nat.zero_le _, ?_, ?_, ?_, ?_, cur8,
    pe_storesIn_one hpw hes1 hr, rfl⟩
  · simp only [List.length_append, List.length_cons, List.length_nil]; omega
  · rw [k8 _ (by decide) (by decide) (by decide), x27, Nat.sub_zero]
  · rw [rg8, k7 _ (by decide), regs _ (by decide), r1.val, Nat.zero_mul, Nat.add_zero]
  · rw [k8 _ (by decide) (by decide) (by decide)]; exact pe.x26
  · rw [k8 _ (by decide) (by decide) (by decide)]; exact pe.regs.x23

end

end Ssz.ARM64.ssz_decode_value
