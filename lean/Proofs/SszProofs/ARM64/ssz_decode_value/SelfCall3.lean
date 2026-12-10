import SszProofs.ARM64.ssz_decode_value.SelfCall2

/-!
The `DE_CHILD` macro of `ssz_decode_value` at any of its six sites, generic in the
offset `o` and the registers (for groups C to F):

    o      str  rp,  [sp, #96]     slot.p
    o + 4  str  rb,  [sp, #104]    slot.b
    o + 8  movz x17, #f            slot.form
    o + 12 str  x17, [sp, #112]
    o + 16 str  rs,  [sp, #120]    scope
    o + 20 mov  x0, x19            ctx
    o + 24 mov  x1, rn             node
    o + 28 add  x2, sp, #96        slot
    o + 32 mov  x3, x21            cursor
    o + 36 bl   ssz_decode_value

- `DeCode o rp rb f rs rn`: the nine words before the BL.
- `de_setup`: from `Core` at `o` to `Core` at `o + 36` with the BL's registers and the
  slot words (`self_call`'s hypotheses).
- `de_call`: from `Core` at `o` through the BL and the callee to `Core` at `o + 40`, with
  X19 to X29 kept, the frame `[S0 + 128, S0 + 192)` kept, at most `10 + 2 ^ (72 × rank)`
  events, and the walk's verdict of the call (X0 = code, not 0; or X0 = 0 and `CurAt`).
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.Layout (u64At SlotRef)
open Ssz.Reference (DState)
open Ssz.Proofs.Reference.CallSite.DecodeChild (TopCall)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The nine words of `DE_CHILD` before its BL at `o + 36`. -/
structure DeCode (o : Nat) (rp rb : BitVec 5) (f : BitVec 16) (rs rn : BitVec 5) : Prop where
  c0 : instrAt o = some (.str .X64 (.gpr rp) (.Offset .sp 0x60#64))
  c1 : instrAt (o + 4) = some (.str .X64 (.gpr rb) (.Offset .sp 0x68#64))
  c2 : instrAt (o + 8) = some (.moveWide .W64 .MOVZ (.gpr 17#5) f 0)
  c3 : instrAt (o + 12) = some (.str .X64 (.gpr 17#5) (.Offset .sp 0x70#64))
  c4 : instrAt (o + 16) = some (.str .X64 (.gpr rs) (.Offset .sp 0x78#64))
  c5 : instrAt (o + 20) = some (.logicalShift .W64 .ORR (.gpr 0#5) .xzr (.gpr 19#5) .LSL 0)
  c6 : instrAt (o + 24) = some (.logicalShift .W64 .ORR (.gpr 1#5) .xzr (.gpr rn) .LSL 0)
  c7 : instrAt (o + 28) = some (.addSubImm .W64 .ADD (.gpr 2#5) .sp 0x060#12 false)
  c8 : instrAt (o + 32) = some (.logicalShift .W64 .ORR (.gpr 3#5) .xzr (.gpr 21#5) .LSL 0)

/-- Write mode: every byte the stores of `st` leave is below 2^64 and in the value region. -/
def StoresIn (m : Bytes) (a : Args) (st : DState) : Prop :=
  writes m a = true → ∀ x y, Ssz.Proofs.Reference.DecodeWalk.lastStore st.writes x = some y →
    x < 2 ^ 64 ∧ valueRegion m a (BitVec.ofNat 64 x)

section
variable {e : Env} {m : Bytes} {a : Args}

theorem storesIn_nil (m : Bytes) (a : Args) (p n : Nat) : StoresIn m a ⟨p, n, []⟩ := by
  intro _ x y h; simp [Ssz.Proofs.Reference.DecodeWalk.lastStore] at h

/-- `StoresIn` after a child call (write mode: the child's stores lie in its region,
inside the caller's value region). -/
theorem call_storesIn (he : entry m a) {j : Nat} {t : SlotRef} {sc : Nat} {st' st'' : DState}
    (h : TopCall m a j t sc st') (hok : kid m a j t sc st' = .ok st'') (si : StoresIn m a st') :
    StoresIn m a st'' := by
  intro hw x y hx
  obtain ⟨_, _, _, _, v, N, hN64, _, hmap, hstep⟩ := Ssz.Proofs.Reference.DecodeEntry3.write_inside_entry m a he hw
  obtain ⟨_, hN, hE⟩ := Ssz.Proofs.Reference.DecodeEntry2.callOk_of_entry m a he []
  have hacc := Ssz.Proofs.Reference.CallSite.DecodeRel.call_acc hN hE hstep h
  obtain ⟨_, hreg, st2, hw2, _, ws, hws, hin⟩ :=
    Ssz.Proofs.Reference.DecodeEntry2.room_clause hN hE _ j t sc st' hacc hN64
  have e2 : st2 = st'' := by
    have : kid m a j t sc st' = .ok st2 := hw2
    rw [hok] at this; cases this; rfl
  subst e2
  rw [hws, Ssz.Proofs.Reference.DecodeStores.lastStore_append] at hx
  cases hl : Ssz.Proofs.Reference.DecodeWalk.lastStore ws x with
  | some z =>
    obtain ⟨h1, h2⟩ := hreg x (hin x (by rw [hl]; simp))
    have hx64 : x < 2 ^ 64 := by omega
    refine ⟨hx64, Ssz.Proofs.Reference.CallSite.DecodeChild.parent_region m a
      (Ssz.Proofs.Reference.DecodeEntry3.nodeIndex_lt_of_entry m a he) hmap _ ?_ ?_⟩
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx64]; exact h1
    · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx64]; exact h2
  | none =>
    rw [hl] at hx
    simp only [Option.none_or] at hx
    exact si hw x y hx

/-- A frame byte is writable at any label. -/
theorem fr_cw (A : Adm e m a) {u : State} {F : Nat → Bool} {W : BitVec 64 → Prop}
    (c : Ctx e.base e.sha (T0 e) F W u) {k : Nat} (hk : k < 192) :
    u.mem.canWrite (S0 e.state + BitVec.ofNat 64 k) 1 = true := by
  rw [(c.keep _).2, (enter_regs e.state 192).2.2.2.2.2, enter_canWrite]
  exact (A.stackPerm _ (frame_k A hk)).2

/-- One access of 8 bytes of the frame. -/
theorem fr_good (A : Adm e m a) {c : Nat} (hc : c + 8 ≤ 192) (o : Nat) (w : Bool) :
    Good e (readable m a) (writable m a) ["ssz_decode_value"] (levelStack m a)
      [aev e.base o (T0 e).sp w (S0 e.state + BitVec.ofNat 64 c)] := by
  apply good_of_own
  rw [sp_T0]
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
  exact ownOk_aev (low0 A) fun p hp => Or.inl (within_frame A hc hp)

/-- `str r, [sp, #c]` to the child slot from `Core`. -/
theorem de_str (A : Adm e m a) {u : State} {evs : List Event} (core : Core e m a u evs) {o c : Nat} {r : BitVec 5}
    (hc : 96 ≤ c ∧ c + 8 ≤ 128) (pc : u.pc = e.base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.str .X64 (.gpr r) (.Offset .sp (BitVec.ofNat 64 c)))) :
    ∃ v, Core e m a v (evs ++ [aev e.base o (T0 e).sp true (S0 e.state + BitVec.ofNat 64 c)]) ∧
      v.pc = e.base + BitVec.ofNat 64 (o + 4) ∧
      v.mem = u.mem.write64 (S0 e.state + BitVec.ofNat 64 c) (u.readReg64 (.gpr r)) ∧
      (∀ j, v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) := by
  have usp : u.sp = S0 e.state := by rw [core.ctx.sp, sp_T0]
  obtain ⟨s1N, s2N, s3N⟩ := s0_nat A
  have al : u.sp.toNat % 16 = 0 := by rw [usp]; exact s3N
  obtain ⟨v, q, cv, pv, mv, rv, _⟩ := step_str_sp (ret := ret e) core.ctx pc ho code al
    (by rw [usp]; exact canWrite_range _ _ 192 c 8 (by omega) (fun k hk => fr_cw A core.ctx hk))
    (fun p hp => by
      rw [usp] at hp
      refine Or.inr ⟨within_frame A (by omega) hp, fun hw => ?_⟩
      unfold Within at hp hw
      unfold S0 at hp hw
      bv_omega)
  rw [usp] at q mv
  refine ⟨v, core.ext q cv (fr_good A (by omega) o true) (fun j _ => rv j) (fun p hp => ?_), pv, mv, rv⟩
  rw [mv]
  apply read8_write64_out
  unfold Within at hp ⊢
  bv_omega

/-- A plain word inside `DE_CHILD`. -/
theorem de_plain {o k : Nat} (ho : Plain o) (ho' : Plain (o + 36)) (hk : k ≤ 9) : Plain (o + 4 * k) := by
  unfold Plain at *; omega

/-- `DE_CHILD` before its BL: from `Core` at `o` to `Core` at `o + 36`. -/
theorem de_setup (A : Adm e m a) {u : State} {evs : List Event} (core : Core e m a u evs) {o : Nat}
    {rp rb rs rn : BitVec 5} {f : BitVec 16} (dc : DeCode o rp rb f rs rn)
    (pc : u.pc = e.base + BitVec.ofNat 64 o) (ho : Plain o) (ho' : Plain (o + 36))
    (hs17 : rs ≠ 17#5) (hn0 : rn ≠ 0#5) (hn17 : rn ≠ 17#5) :
    ∃ v evs', Core e m a v (evs ++ evs') ∧ evs'.length = 9 ∧ v.pc = e.base + BitVec.ofNat 64 (o + 36) ∧
      v.readReg64 (.gpr 0#5) = u.readReg64 (.gpr 19#5) ∧
      v.readReg64 (.gpr 1#5) = u.readReg64 (.gpr rn) ∧
      v.readReg64 (.gpr 2#5) = S0 e.state + 96#64 ∧
      v.readReg64 (.gpr 3#5) = u.readReg64 (.gpr 21#5) ∧
      v.mem.read64 (S0 e.state + 96#64) = u.readReg64 (.gpr rp) ∧
      v.mem.read64 (S0 e.state + 96#64 + 8#64) = u.readReg64 (.gpr rb) ∧
      v.mem.read64 (S0 e.state + 96#64 + 16#64) = f.zeroExtend 64 ∧
      v.mem.read64 (S0 e.state + 96#64 + 24#64) = u.readReg64 (.gpr rs) ∧
      (∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 17#5 →
        v.readReg64 (.gpr j) = u.readReg64 (.gpr j)) ∧
      (∀ p, ¬Within (S0 e.state + 96#64) 32 p → v.mem.read8 p = u.mem.read8 p) := by
  have P := fun k (hk : k ≤ 9) => de_plain ho ho' hk
  have usp : u.sp = S0 e.state := by rw [core.ctx.sp, sp_T0]
  obtain ⟨v1, cr1, p1, m1, r1⟩ := de_str A core (c := 96) (by omega) pc ho dc.c0
  obtain ⟨v2, cr2, p2, m2, r2⟩ := de_str A cr1 (c := 104) (by omega) p1 (P 1 (by omega)) dc.c1
  obtain ⟨v3, q3, c3, o3⟩ := step_movz (ret := ret e) cr2.ctx p2 (P 2 (by omega)) dc.c2 (by decide) (by decide)
  have cr3 := cr2.ext q3 c3 (good_pev1 A _) (fun j hj => o3.other j (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [o3.mem])
  obtain ⟨v4, cr4, p4, m4, r4⟩ := de_str A cr3 (c := 112) (by omega) o3.pc (P 3 (by omega)) dc.c3
  obtain ⟨v5, cr5, p5, m5, r5⟩ := de_str A cr4 (c := 120) (by omega) p4 (P 4 (by omega)) dc.c4
  obtain ⟨v6, q6, c6, o6⟩ := step_mov (ret := ret e) cr5.ctx p5 (P 5 (by omega)) dc.c5 (by decide) (by decide)
  have cr6 := cr5.ext q6 c6 (good_pev1 A _) (fun j hj => o6.other j (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [o6.mem])
  obtain ⟨v7, q7, c7, o7⟩ := step_mov (ret := ret e) cr6.ctx o6.pc (P 6 (by omega)) dc.c6 (by decide) (by decide)
  have cr7 := cr6.ext q7 c7 (good_pev1 A _) (fun j hj => o7.other j (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [o7.mem])
  obtain ⟨v8, q8, c8, o8⟩ := step_addi (ret := ret e) cr7.ctx o7.pc (P 7 (by omega)) dc.c7 (by decide) (by decide)
  have cr8 := cr7.ext q8 c8 (good_pev1 A _) (fun j hj => o8.other j (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [o8.mem])
  obtain ⟨v9, q9, c9, o9⟩ := step_mov (ret := ret e) cr8.ctx o8.pc (P 8 (by omega)) dc.c8 (by decide) (by decide)
  have cr9 := cr8.ext q9 c9 (good_pev1 A _) (fun j hj => o9.other j (by rcases hj with rfl | rfl | rfl <;> decide))
    (fun p _ => by rw [o9.mem])
  -- registers
  have rk : ∀ j : BitVec 5, j ≠ 0#5 → j ≠ 1#5 → j ≠ 2#5 → j ≠ 3#5 → j ≠ 17#5 →
      v9.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
    intro j h0 h1 h2 h3 h17
    rw [o9.other _ h3, o8.other _ h2, o7.other _ h1, o6.other _ h0, r5, r4, o3.other _ h17, r2, r1]
  have mem9 : v9.mem = (((u.mem.write64 (S0 e.state + BitVec.ofNat 64 96) (u.readReg64 (.gpr rp))).write64
      (S0 e.state + BitVec.ofNat 64 104) (u.readReg64 (.gpr rb))).write64 (S0 e.state + BitVec.ofNat 64 112)
      (f.zeroExtend 64)).write64 (S0 e.state + BitVec.ofNat 64 120) (u.readReg64 (.gpr rs)) := by
    rw [o9.mem, o8.mem, o7.mem, o6.mem, m5, m4, o3.mem, m2, m1, r4, o3.val, r1, o3.other _ hs17, r2, r1]
  refine ⟨v9, _, by simpa only [List.append_assoc] using cr9, by simp, by rw [o9.pc], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    rk, ?_⟩
  · rw [o9.other _ (by decide), o8.other _ (by decide), o7.other _ (by decide), o6.val, r5, r4, o3.other _ (by decide),
      r2, r1]
  · rw [o9.other _ (by decide), o8.other _ (by decide), o7.val, o6.other _ hn0, r5, r4, o3.other _ hn17, r2, r1]
  · rw [o9.other _ (by decide), o8.val]
    show v7.sp + (0x060#12 : BitVec 12).zeroExtend 64 = S0 e.state + 96#64
    rw [c7.sp, sp_T0]; rfl
  · rw [o9.val, o8.other _ (by decide), o7.other _ (by decide), o6.other _ (by decide), r5, r4,
      o3.other _ (by decide), r2, r1]
  · rw [mem9, read64_write64_sep _ _ _ _ (by unfold Sep8; bv_omega), read64_write64_sep _ _ _ _ (by unfold Sep8; bv_omega),
      read64_write64_sep _ _ _ _ (by unfold Sep8; bv_omega), read64_write64_same]
  · rw [show S0 e.state + 96#64 + 8#64 = S0 e.state + BitVec.ofNat 64 104 by bv_omega, mem9,
      read64_write64_sep _ _ _ _ (by unfold Sep8; bv_omega), read64_write64_sep _ _ _ _ (by unfold Sep8; bv_omega),
      read64_write64_same]
  · rw [show S0 e.state + 96#64 + 16#64 = S0 e.state + BitVec.ofNat 64 112 by bv_omega, mem9,
      read64_write64_sep _ _ _ _ (by unfold Sep8; bv_omega), read64_write64_same]
  · rw [show S0 e.state + 96#64 + 24#64 = S0 e.state + BitVec.ofNat 64 120 by bv_omega, mem9, read64_write64_same]
  · intro p hp
    unfold Within at hp
    rw [mem9, read8_write64_out _ _ _ _ (by unfold Within; bv_omega), read8_write64_out _ _ _ _ (by unfold Within; bv_omega),
      read8_write64_out _ _ _ _ (by unfold Within; bv_omega), read8_write64_out _ _ _ _ (by unfold Within; bv_omega)]

/-- `CurAt` survives a stretch that keeps every byte off the stack. -/
theorem curAt_keep (he : entry m a) (A : Adm e m a) {u v : State} {st : DState} (cur : CurAt m a u st)
    (si : StoresIn m a st) (hm : ∀ q, ¬Contract.stack e q → v.mem.read8 q = u.mem.read8 q) : CurAt m a v st := by
  have hcf : a.cursor + 16 ≤ 2 ^ 64 := he.2.2.2.2.2.1
  have cb : ∀ i, i < 16 → v.mem.read8 (Ssz.Layout.addr (a.cursor + i)) = u.mem.read8 (Ssz.Layout.addr (a.cursor + i)) :=
    fun i hi => hm _ (cur_not_stack A (by
      unfold Ssz.Layout.Within Ssz.Layout.addr; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; omega))
  refine ⟨?_, ?_, fun hw x y hx => ?_⟩
  · rw [← cur.pos]; exact Ssz.ARM64.Contract.u64At_congr fun i hi => cb i (by omega)
  · rw [← cur.next]; apply Ssz.ARM64.Contract.u64At_congr; intro i hi
    rw [show a.cursor + 8 + i = a.cursor + (8 + i) by omega]; exact cb (8 + i) (by omega)
  · obtain ⟨_, hv⟩ := si hw x y hx
    have o := cur.stores hw x y hx
    rw [← o]
    unfold Ssz.Layout.byteAt
    have e := hm (Ssz.Layout.addr x) (fun hs => (A.stackApart _ hs).2.2 (Or.inr ⟨hw, hv⟩))
    simp only [e]

/-- `DE_CHILD` and its BL: from `Core` at `o` through the callee to `Core` at `o + 40`. The slot word is the
walk's `t.p` and the cursor word its `next`, both modulo 2^64 (no bound on either: `self_call_any`). -/
theorem de_call_any (en : ErrNZ) (cs : CallStores) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a)
    {u : State} {evs : List Event} (core : Core e m a u evs) {o : Nat} {rp rb rs rn : BitVec 5} {f : BitVec 16}
    (dc : DeCode o rp rb f rs rn) (pc : u.pc = e.base + BitVec.ofNat 64 o) (ho : Plain o) (ho' : Plain (o + 36))
    {off : BitVec 64} (cbl : instrAt (o + 36) = some (.bl off))
    (hd : BitVec.ofNat 64 (o + 36) + off = BitVec.ofNat 64 6448)
    (hs17 : rs ≠ 17#5) (hn0 : rn ≠ 0#5) (hn17 : rn ≠ 17#5)
    {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (vp : u.readReg64 (.gpr rp) = BitVec.ofNat 64 t.p) (vb : u.readReg64 (.gpr rb) = BitVec.ofNat 64 t.b)
    (vf : f.zeroExtend 64 = BitVec.ofNat 64 t.form) (vs : u.readReg64 (.gpr rs) = BitVec.ofNat 64 sc)
    (vn : u.readReg64 (.gpr rn) = BitVec.ofNat 64 ((D m a).nodeAddr j))
    (cur : CurAt m a u st') (si : StoresIn m a st')
    (h : TopCall m a j t sc st') :
    ∃ g evs', Core e m a g (evs ++ evs') ∧ g.pc = e.base + BitVec.ofNat 64 (o + 40) ∧
      evs'.length ≤ 10 + 2 ^ (72 * rank m a) ∧
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → g.readReg64 (.gpr j) = u.readReg64 (.gpr j)) ∧
      (∀ p, Within (S0 e.state + 128#64) 64 p → g.mem.read8 p = u.mem.read8 p) ∧
      (match kid m a j t sc st' with
        | .error c => (g.readReg64 (x 0)).toNat = c ∧ c ≠ 0
        | .ok st'' => g.readReg64 (x 0) = 0#64 ∧ CurAt m a g st'' ∧ StoresIn m a st'') := by
  obtain ⟨v, evs1, cv, hl1, pcv, x0v, x1v, x2v, x3v, wpv, wbv, wfv, wsv, kv, mv⟩ :=
    de_setup A core dc pc ho ho' hs17 hn0 hn17
  have slotSt : ∀ q, Within (S0 e.state + 96#64) 32 q → Contract.stack e q := fun q hq =>
    in_frame A (by unfold Within at hq; unfold S0 at hq ⊢; bv_omega)
  have curv : CurAt m a v st' := curAt_keep he A cur si (fun q hq => mv q (fun hw => hq (slotSt q hw)))
  have tgt : v.pc + off = e.base + BitVec.ofNat 64 6448 := by rw [pcv, BitVec.add_assoc, hd]
  obtain ⟨g, evs', co⟩ := self_call_any en cs he A ih cv pcv ho' cbl tgt (by rw [x0v, core.x19]) (by rw [x1v, vn]) x2v
    (by rw [x3v, core.x21]) (by rw [wpv, vp]) (by rw [wbv, vb]) (by rw [wfv, vf]) (by rw [wsv, vs])
    curv h
  have kept : ∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → g.readReg64 (.gpr j) = u.readReg64 (.gpr j) := by
    intro j h1 h2
    rw [co.kept j (Or.inr ⟨h1, h2⟩)]
    apply kv j <;> intro hj <;> subst hj <;> simp at h1
  have fr : ∀ p, Within (S0 e.state + 128#64) 64 p → g.mem.read8 p = u.mem.read8 p := by
    intro p hp
    rw [co.frame p (by unfold Within at hp ⊢; unfold S0 at hp ⊢; bv_omega)]
    exact mv p (by unfold Within at hp ⊢; bv_omega)
  refine ⟨g, evs1 ++ (mkEvent e.sha (.bl off) v :: evs'), ?_, ?_, ?_, kept, fr, ?_⟩
  · have c2 := cv.ext co.seg co.ctx co.good
      (fun j hj => by rcases hj with rfl | rfl | rfl <;> exact co.kept _ (Or.inr ⟨by decide, by decide⟩))
      (fun p hp => by rw [co.frame p (by unfold Within at hp ⊢; unfold S0 at hp ⊢; bv_omega)])
    simpa only [List.append_assoc] using c2
  · rw [co.pc, show o + 36 + 4 = o + 40 by omega]
  · have := co.len
    simp only [List.length_append, List.length_cons] at this ⊢
    omega
  · have r := co.res
    revert r
    cases hk : kid m a j t sc st' with
    | error c => exact id
    | ok st'' =>
      intro r
      exact ⟨r.1, r.2, call_storesIn he h hk si⟩

/-- `de_call_any` with the slot and cursor numbers below 2^64 given (kept for callers that have them; the
bounds are not used). -/
theorem de_call (en : ErrNZ) (cs : CallStores) (he : entry m a) (A : Adm e m a) (ih : IHyp stB m a)
    {u : State} {evs : List Event} (core : Core e m a u evs) {o : Nat} {rp rb rs rn : BitVec 5} {f : BitVec 16}
    (dc : DeCode o rp rb f rs rn) (pc : u.pc = e.base + BitVec.ofNat 64 o) (ho : Plain o) (ho' : Plain (o + 36))
    {off : BitVec 64} (cbl : instrAt (o + 36) = some (.bl off))
    (hd : BitVec.ofNat 64 (o + 36) + off = BitVec.ofNat 64 6448)
    (hs17 : rs ≠ 17#5) (hn0 : rn ≠ 0#5) (hn17 : rn ≠ 17#5)
    {j : Nat} {t : SlotRef} {sc : Nat} {st' : DState}
    (vp : u.readReg64 (.gpr rp) = BitVec.ofNat 64 t.p) (vb : u.readReg64 (.gpr rb) = BitVec.ofNat 64 t.b)
    (vf : f.zeroExtend 64 = BitVec.ofNat 64 t.form) (vs : u.readReg64 (.gpr rs) = BitVec.ofNat 64 sc)
    (vn : u.readReg64 (.gpr rn) = BitVec.ofNat 64 ((D m a).nodeAddr j))
    (_tp : t.p < 2 ^ 64) (_tb : t.b < 2 ^ 64) (_tf : t.form < 2 ^ 64) (_tsc : sc < 2 ^ 64)
    (cur : CurAt m a u st') (si : StoresIn m a st') (_hpos : st'.pos < 2 ^ 64) (_hnext : st'.next < 2 ^ 64)
    (h : TopCall m a j t sc st') :
    ∃ g evs', Core e m a g (evs ++ evs') ∧ g.pc = e.base + BitVec.ofNat 64 (o + 40) ∧
      evs'.length ≤ 10 + 2 ^ (72 * rank m a) ∧
      (∀ j : BitVec 5, 19 ≤ j.toNat → j.toNat ≤ 29 → g.readReg64 (.gpr j) = u.readReg64 (.gpr j)) ∧
      (∀ p, Within (S0 e.state + 128#64) 64 p → g.mem.read8 p = u.mem.read8 p) ∧
      (match kid m a j t sc st' with
        | .error c => (g.readReg64 (x 0)).toNat = c ∧ c ≠ 0
        | .ok st'' => g.readReg64 (x 0) = 0#64 ∧ CurAt m a g st'' ∧ StoresIn m a st'') :=
  de_call_any en cs he A ih core dc pc ho ho' cbl hd hs17 hn0 hn17 vp vb vf vs vn cur si h

end

end Ssz.ARM64.ssz_decode_value
