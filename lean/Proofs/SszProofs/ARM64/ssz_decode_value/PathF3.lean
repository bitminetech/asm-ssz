import SszProofs.ARM64.ssz_decode_value.PathF2

/-!
Group (f), the state of pass 1 and the call hypothesis.

- `ld_loc`, `st_loc`: a load or store of a frame word `[sp, #k]`.
- `PS e m a v stf k st u`: the facts of pass 1 after `k` fields in state `st` (the walk,
  the cursor, X22, X25, X28 and the frame words at `S0 + 168`, `176`, `184`); `PS.keep`.
- `J44`: the state at 6208 after pass 1.
- `exit41`: at 6068 with `k = length`, 6068 to 6076 and the branch to 6208.
-/

namespace Ssz.ARM64.ssz_decode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract Ssz.ARM64.Bridge
open Ssz.Contract.DecodeValue Ssz.Contract.L0
open Ssz.ARM64.ssz_value_level (Ctx pev aev RdOk)
open Ssz.ARM64.ssz_verify_merkle_proof (RegOut subFlags flags_c)
open Ssz.Layout (u64At TypeField SlotRef)
open Ssz.Reference (DState nodeRec fieldRecs fieldVariable decFixedPass)
open Ssz.Proofs.Reference.CallSite.DecodeRel (FieldsAt DecCall)
open Ssz.Proofs.Reference.CallSite.DecodeChild (childFuel)
open Ssz.Proofs.Reference.EncodeComposes (fw)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem cs_iffF (a b : BitVec 64) : ConditionHolds .CS (subFlags a b) = decide (b.toNat ≤ a.toNat) := by
  simp only [ConditionHolds, flags_c]

/-- The facts of pass 1 after `k` fields in state `st`, the word `w` at `S0 + 176`. -/
structure PSx (e : Env) (m : Bytes) (a : Args) (v : Nat) (stf : DState) (k : Nat) (st : DState) (w : Nat)
    (u : State) : Prop where
  hF : FieldsAt (D m a) (nodeIndex m a) (slotRef m a) (st0 m a) v stf
  hk : k ≤ (nd m a).length
  pass : decFixedPass (D m a) (kid m a) v (endAddr m a) ((fsl m a).take k) stf = .ok st
  pos : st.pos = stf.pos + (((fsl m a).take k).map (fw (D m a))).sum
  pe : st.pos ≤ endAddr m a
  x22 : u.readReg64 (.gpr 22#5) = BitVec.ofNat 64 v
  x25 : u.readReg64 (.gpr 25#5) = BitVec.ofNat 64 (scope m a)
  x28 : u.readReg64 (.gpr 28#5) = BitVec.ofNat 64 (fa m a k)
  l184 : u.mem.read64 (S0 e.state + 184#64) = BitVec.ofNat 64 (fa m a (nd m a).length)
  l168 : u.mem.read64 (S0 e.state + 168#64) = BitVec.ofNat 64 stf.pos
  l176 : u.mem.read64 (S0 e.state + 176#64) = BitVec.ofNat 64 w
  cur : CurAt m a u st
  so : StoresIn m a st

/-- The facts of pass 1 after `k` fields in state `st`. -/
abbrev PS (e : Env) (m : Bytes) (a : Args) (v : Nat) (stf : DState) (k : Nat) (st : DState) (u : State) : Prop :=
  PSx e m a v stf k st (fv m a k) u

/-- 6208 (label 44), after pass 1 in state `st`. -/
def J44 (stB : Bytes → Args → Nat) (e : Env) (m : Bytes) (a : Args) : Prop :=
  ∀ u evs v stf st, Core e m a u evs → evs.length ≤ 136 + (nd m a).length * (Cb m a + 64) →
    u.pc = e.base + BitVec.ofNat 64 6208 → PS e m a v stf (nd m a).length st u → Done e m a stB

section
variable {stB : Bytes → Args → Nat} {e : Env} {m : Bytes} {a : Args}

theorem spS {u : State} {W : BitVec 64 → Prop} (c : Ctx e.base e.sha (T0 e) F18 W u) : u.sp = S0 e.state := by
  rw [c.sp, sp_T0]

/-- `ldr rd, [sp, #k]`. -/
theorem ld_loc (A : Adm e m a) {t : State} {o k : Nat} {rd : BitVec 5}
    (c : Ctx e.base e.sha (T0 e) F18 (WS e m a) t) (pc : t.pc = e.base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.ldr .W64 .X64 false (.gpr rd) (.Offset .sp (BitVec.ofNat 64 k))))
    (hF : F18 rd.toNat = false) (h31 : rd ≠ 31#5) (hk : k + 8 ≤ 192) :
    ∃ u, Seg e.base e.sha (ret e) t u [aev e.base o (T0 e).sp false (S0 e.state + BitVec.ofNat 64 k)] ∧
      Ctx e.base e.sha (T0 e) F18 (WS e m a) u ∧ RegOut e.base o t u rd (t.mem.read64 (S0 e.state + BitVec.ofNat 64 k)) := by
  have s := spS c
  obtain ⟨u, sg, cu, r⟩ := step_ldr_sp (ret := ret e) c pc ho code hF h31 (by rw [s, ← sp_T0]; exact al_T0 A)
    (by rw [s]; exact loc_rd A c hk)
  rw [s] at sg r
  exact ⟨u, sg, cu, r⟩

/-- `str rt, [sp, #k]`. -/
theorem st_loc (A : Adm e m a) {t : State} {o k : Nat} {rt : Reg}
    (c : Ctx e.base e.sha (T0 e) F18 (WS e m a) t) (pc : t.pc = e.base + BitVec.ofNat 64 o) (ho : Plain o)
    (code : instrAt o = some (.str .X64 rt (.Offset .sp (BitVec.ofNat 64 k)))) (h1 : 96 ≤ k) (hk : k + 8 ≤ 192) :
    ∃ u, Seg e.base e.sha (ret e) t u [aev e.base o (T0 e).sp true (S0 e.state + BitVec.ofNat 64 k)] ∧
      Ctx e.base e.sha (T0 e) F18 (WS e m a) u ∧ u.pc = e.base + BitVec.ofNat 64 (o + 4) ∧
      u.mem = t.mem.write64 (S0 e.state + BitVec.ofNat 64 k) (t.readReg64 rt) ∧
      (∀ j, u.readReg64 (.gpr j) = t.readReg64 (.gpr j)) := by
  have s := spS c
  obtain ⟨u, sg, cu, pc', mu, g, _⟩ := step_str_sp (ret := ret e) c pc ho code (by rw [s, ← sp_T0]; exact al_T0 A)
    (by rw [s]; exact loc_wr A c hk) (by rw [s]; exact loc_ws A h1 hk)
  rw [s] at sg mu
  exact ⟨u, sg, cu, pc', mu, g⟩

theorem loc_in {c : Nat} (h1 : 160 ≤ c) (h2 : c + 8 ≤ 192) (k : Nat) (hk : k < 8) :
    Within (S0 e.state + 160#64) 32 (S0 e.state + BitVec.ofNat 64 c + BitVec.ofNat 64 k) := by
  unfold Within; bv_omega

/-- `PS` over a stretch that keeps X22, X25, X28, the frame words from `S0 + 160` and
every byte off the stack. -/
theorem PSx.keep (he : entry m a) (A : Adm e m a) {v : Nat} {stf st : DState} {k n : Nat} {u w : State}
    (p : PSx e m a v stf k st n u)
    (r : ∀ j : BitVec 5, j = 22#5 ∨ j = 25#5 ∨ j = 28#5 → w.readReg64 (.gpr j) = u.readReg64 (.gpr j))
    (fr : ∀ q, Within (S0 e.state + 160#64) 32 q → w.mem.read8 q = u.mem.read8 q)
    (hm : ∀ q, ¬Contract.stack e q → w.mem.read8 q = u.mem.read8 q) : PSx e m a v stf k st n w := by
  have l : ∀ c, 160 ≤ c → c + 8 ≤ 192 →
      w.mem.read64 (S0 e.state + BitVec.ofNat 64 c) = u.mem.read64 (S0 e.state + BitVec.ofNat 64 c) :=
    fun c h1 h2 => read64_congr fun k hk => fr _ (loc_in h1 h2 k hk)
  refine ⟨p.hF, p.hk, p.pass, p.pos, p.pe, by rw [r _ (Or.inl rfl)]; exact p.x22,
    by rw [r _ (Or.inr (Or.inl rfl))]; exact p.x25, by rw [r _ (Or.inr (Or.inr rfl))]; exact p.x28,
    by rw [l 184 (by omega) (by omega)]; exact p.l184, by rw [l 168 (by omega) (by omega)]; exact p.l168,
    by rw [l 176 (by omega) (by omega)]; exact p.l176, cur_frame he A hm p.so p.cur, p.so⟩

theorem fa_lt_end (he : entry m a) (hk : (nd m a).kind = Ssz.Layout.kindContainer) {k : Nat}
    (hkl : k < (nd m a).length) : fa m a k + 32 ≤ fa m a (nd m a).length := by
  unfold fa Ssz.Layout.Descriptor.fieldAddr; simp only [Ssz.Layout.fieldStride]
  have : 32 * ((nd m a).element + k) + 32 ≤ 32 * ((nd m a).element + (nd m a).length) := by omega
  omega

/-- 6068 with all fields done: to 6208. -/
theorem exit41 (he : entry m a) (A : Adm e m a) (j44 : J44 stB e m a) {v : Nat} {stf st : DState} {u : State}
    {evs : List Event} (core : Core e m a u evs) (hl : evs.length ≤ 128 + (nd m a).length * (Cb m a + 64))
    (pc : u.pc = e.base + BitVec.ofNat 64 6068) (p : PS e m a v stf (nd m a).length st u) : Done e m a stB := by
  obtain ⟨u1, s1, c1, r1⟩ := ld_loc A core.ctx pc (by decide) i6068 rfl (by decide) (k := 184) (by omega)
  obtain ⟨u2, s2, c2, f2⟩ := step_cmp (ret := ret e) c1 r1.pc (by decide) i6072
  obtain ⟨u3, s3, c3, j3⟩ := step_bcond_taken (ret := ret e) (d := 6208) c2 f2.pc (by decide) i6076 (by decide)
    (by rw [f2.pstate, cs_iffF, r1.val, r1.other _ (by decide), p.x28, p.l184]; simp)
  have k3 : ∀ j, j ≠ 10#5 → u3.readReg64 (.gpr j) = u.readReg64 (.gpr j) := fun j hj => by
    rw [j3.regs, f2.regs, r1.other _ hj]
  have m3 : u3.mem = u.mem := by rw [j3.mem, f2.mem, r1.mem]
  have core3 := core.ext (s1.trans (s2.trans s3)) c3
    ((good_loc A (c := 184) (by omega) 6068 false).append ((good_pev1 A 6072).append (good_pev1 A 6076)))
    (keep_regs k3) (fun q _ => by rw [m3])
  exact j44 u3 _ v stf st core3 (by simp only [List.length_append, List.length_cons, List.length_nil]; omega)
    j3.pc (PSx.keep he A p (fun j hj => k3 j (by rcases hj with rfl | rfl | rfl <;> decide)) (fun q _ => by rw [m3])
      (fun q _ => by rw [m3]))

end

end Ssz.ARM64.ssz_decode_value
