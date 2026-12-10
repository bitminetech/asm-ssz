import SszProofs.ARM64.ssz_encode_value.OffsetRefusal
import SszProofs.ARM64.Copy32
import SszProofs.ARM64.ssz_encode_value.CopyDone

/-! The guarantee construction for a run reaching the rollback path.
The prologue's saved word is carried by the body invariant. -/

namespace Ssz.ARM64.ssz_encode_value

open Arm64 Ssz.ARM64 Crypto.ARM64.Imported Ssz.ARM64.Contract
open Ssz.Contract.EncodeValue
open Ssz.ARM64.ssz_value_level (aev)
open Ssz.Layout (u64At)

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

structure Refused (e : Env) (m : Bytes) (a : Args) (u : State) (evs : List Event) : Prop where
  at_ : At e m a u evs
  pc : u.pc = e.base + BitVec.ofNat 64 5820
  status : u.readReg64 (.gpr 0#5) = 31#64
  saved : u.mem.read64 (S0 e.state + 136#64) = Oc m a
  len : evs.length + 16 ≤ stepBound m a

def refuseTailTrace (e : Env) (a : Args) : List Event :=
  aev e.base 5820 (S0 e.state) false (S0 e.state + 136#64) ::
  aev e.base 5824 (S0 e.state) true (Kc a) :: leaveTrace e.base 5828 (S0 e.state) 144

theorem equalAt_of_refused {e : Env} {m : Bytes} {a : Args}
    (he : entry m a) (A : Adm e m a)
    (refuses : ¬∃ bytes, Ssz.Reference.encodeValue (D m a) m (nodeIndex m a) (slotRef m a) = .ok bytes)
    (reached : ∃ u evs, Refused e m a u evs) : EqualAt bspec stepBound bmachine e m a := by
  obtain ⟨u, evs, U⟩ := reached
  have noWrite : writes m a ≠ true := fun h => refuses (he.2.2.2.2.2.2.2.2.2.2.1 h)
  have frameOut : ∀ p, Within (S0 e.state) 96 p → ¬WS e m a p := by
    intro p hp hw
    have ha : Contract.stack e p := in_frame A he (by unfold Within at hp; omega)
    rcases hw with hw | ⟨_, hn⟩
    · exact (A.stackApart p ha).2.2 hw
    · exact hn hp
  have frameRd : ∀ k, k < 96 → e.state.mem.canRead (S0 e.state + BitVec.ofNat 64 k) 1 = true :=
    fun k hk => (A.stackPerm _ (frame_k A he (by omega))).1
  have al : (S0 e.state).toNat % 16 = 0 := by
    have h1 := A.spAligned
    have h2 := Nat.le_trans (stack144 he) A.stackRoom
    unfold S0
    bv_omega
  have savedRead : u.mem.canRead (S0 e.state + 136#64) 8 = true := by
    apply caller_read_of_bytes
    intro i hi
    apply (U.at_.ctx.keep _).1
    rw [(enter_regs e.state 144).2.2.2.2.2]
    apply enter_canRead
    have eq : S0 e.state + 136#64 + BitVec.ofNat 64 i =
        e.state.sp + (0 - BitVec.ofNat 64 144) + BitVec.ofNat 64 (136 + i) := by
      unfold S0
      simp only [BitVec.ofNat_add, BitVec.add_assoc]
    rw [eq]
    exact (A.stackPerm _ (frame_k A he (by omega))).1
  have cw : u.mem.canWrite (Kc a) 8 = true := by
    have c := ((curS he A).cur U.at_.ctx).2.1
    simpa only [k0] using c
  have cwReg : ∀ p, Within (Kc a) 8 p → WS e m a p := by
    intro p hp
    exact Or.inl (cur_w he p (by simpa only [k0] using hp))
  obtain ⟨fin, tailWalk, fm, fs, fp, fr, f18, f0⟩ :=
    refusal_tail U.at_.ctx U.pc (by decide) (by decide) U.at_.x21 U.saved savedRead cw cwReg frameOut frameRd al
  have localGood : GoodE e m a
      [aev e.base 5820 (S0 e.state) false (S0 e.state + 136#64),
       aev e.base 5824 (S0 e.state) true (Kc a)] := by
    apply good_of_own
    simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true]
    exact ⟨ownOk_aev (low0 A he) (fun p hp => Or.inl (within_frame A he (c := 136) (by decide) hp)),
      ok_wr (low0 A he) (fun p hp => cur_w he p (by simpa only [k0] using hp))⟩
  have evsGood : GoodE e m a (refuseTailTrace e a) :=
    localGood.append (good_leave A he)
  let T := enterTrace e.base 4880 e.state.sp 144 ++ (evs ++ refuseTailTrace e a)
  have allGood : GoodE e m a T := (good_enter A he).append (U.at_.good.append evsGood)
  have len : T.length ≤ stepBound m a := by
    unfold T refuseTailTrace
    simp [enterTrace, leaveTrace]
    have h := U.len
    omega
  have entrySeg := (enter (ret := ret e) (W := WS e m a) (ready A he)).1
  have walk : Walk e.base e.sha (ret e) e.state fin T := entrySeg.walk (U.at_.seg.walk tailWalk)
  have memOut : ∀ p, ¬writable m a p → ¬Contract.stack e p → u.mem.read8 p = m p := by
    intro p nw ns
    rw [U.at_.ctx.same p (fun h => h.elim nw (fun h => ns h.1))]
    rw [(enter_regs e.state 144).2.2.2.2.2, enter_outside _ _ _ _ (fun hp =>
      ns (in_frame A he (by unfold Within at hp; unfold S0; omega))), A.memory]
  have sameOutside : ∀ p, ¬writable m a p → ¬Contract.stack e p → fin.mem.read8 p = m p := by
    intro p nw ns
    rw [fm, read8_write64_out _ _ _ _ (fun hp => nw (cur_w he p (by simpa only [k0] using hp)))]
    exact memOut p nw ns
  have rolled : ∀ p, Ssz.Layout.Within a.cursor 16 p → fin.mem.read8 p = m p := by
    intro p hp
    by_cases first : Within (Kc a) 8 p
    · let i := (p - Kc a).toNat
      have hi : i < 8 := first
      have eq : p = Kc a + BitVec.ofNat 64 i := by unfold i; bv_omega
      have old : e.state.mem.read64 (Kc a) = Oc m a := by
        rw [Ssz.ARM64.Bridge.read64_u64At m e.state.mem A.memory a.cursor]
        rfl
      rw [fm, ← old, eq, copy8 _ _ _ _ _ hi, A.memory]
    · apply sameOutside p
      · rintro (h | h)
        · exact first (by
            rw [Ssz.ARM64.Bridge.within_nat_iff (by have := cur_fits he; omega) p]
            exact h)
        · exact noWrite h.1
      · exact fun hs => (A.stackApart p hs).2.1 (Or.inr (Or.inr (Or.inl hp)))
  refine ⟨⟨fin, project e fin T, T, walk.1, rfl⟩, fun f run ex => ?_⟩
  obtain ⟨rfl, rfl⟩ := exec_unique ex walk
  refine ⟨?_, fp, fs, (fun n h1 h2 => fr n h1 (by omega)), f18⟩
  refine ⟨?_, allGood.wr, allGood.rd, sameOutside, (fun _ => rolled), allGood.cl, stackUse_le allGood.st, len⟩
  show spec.result m a (project e f T).status (project e f T).after
  have res : (project e f T).status = 31 := by
    show (f.readReg64 (x 0)).toNat = 31
    rw [f0]
    change (u.readReg64 (.gpr 0#5)).toNat = 31
    rw [U.status]; rfl
  change result m a (project e f T).status (project e f T).after
  unfold result
  cases h : Ssz.Reference.encodeValue (D m a) m (nodeIndex m a) (slotRef m a) with
  | ok bytes => exact False.elim (refuses ⟨bytes, h⟩)
  | error c =>
    have hc := (Ssz.Proofs.Reference.EncodeComposes.encodeComposes m a.desc _ _ he.1.1
      he.2.2.2.2.1.1 he.2.2.2.2.1.2.1).2.2 c h
    rw [res, hc]; rfl

end Ssz.ARM64.ssz_encode_value
